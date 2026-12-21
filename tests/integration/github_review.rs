use crate::support;
use std::fs;
use support::{code, git, repo, slopzero};

const WORKFLOW: &str = ".github/workflows/slopzero.yml";
const COMMENT_WORKFLOW: &str = ".github/workflows/slopzero-comment.yml";

#[test]
fn setup_writes_the_reviewed_workflow_once_at_the_git_root() {
    let td = repo(&[("src/a.ts", "export const test = true")]);
    let root = td.path();
    let setup = || slopzero(&root.join("src"), &["--init-github"]);
    let first = setup();
    assert_eq!(code(&first), 0, "{}", String::from_utf8_lossy(&first.stderr));
    let path = root.join(WORKFLOW);
    let comment_path = root.join(COMMENT_WORKFLOW);
    assert_eq!(fs::read_to_string(&path).unwrap(), include_str!("../../.github/workflows/slopzero.yml"));
    assert_eq!(fs::read_to_string(&comment_path).unwrap(), include_str!("../../.github/workflows/slopzero-comment.yml"));
    fs::write(&path, "custom").unwrap();
    assert_eq!(code(&setup()), 2);
    assert_eq!(fs::read_to_string(path).unwrap(), "custom");
}

#[test]
fn github_editor_prefills_the_workflow_on_the_remote_default_branch_without_writing() {
    let td = repo(&[("a.ts", "")]);
    let root = td.path();
    git(root, &["remote", "add", "origin", "git@github.com:example/my-repo.git"]);
    git(root, &["symbolic-ref", "refs/remotes/origin/HEAD", "refs/remotes/origin/trunk"]);
    let link = || slopzero(root, &["--init-github=link"]);
    let out = link();
    assert_eq!(code(&out), 0, "{}", String::from_utf8_lossy(&out.stderr));
    let urls: Vec<&str> = std::str::from_utf8(&out.stdout).unwrap().lines().collect();
    assert_eq!(urls.len(), 2);
    assert!(
        urls[0].starts_with(
            "https://github.com/example/my-repo/new/trunk?filename=.github/workflows/slopzero.yml&value=name%3A%20slopzero%0A"
        )
    );
    assert!(urls[0].contains("ready_for_review"));
    assert!(urls[1].starts_with(
        "https://github.com/example/my-repo/new/trunk?filename=.github/workflows/slopzero-comment.yml&value=name%3A%20slopzero%20comment%0A"
    ));
    assert!(urls[1].contains("workflow_run"));
    assert!(!root.join(WORKFLOW).exists());
    assert!(!root.join(COMMENT_WORKFLOW).exists());
    git(root, &["remote", "set-url", "origin", "https://example.net/private/repo.git"]);
    assert_eq!(code(&link()), 2);
}

#[cfg(unix)]
#[test]
fn do_not_follow_a_workflow_directory_out_of_the_repository() {
    let td = repo(&[("a.ts", "")]);
    let other = tempfile::tempdir().unwrap();
    std::os::unix::fs::symlink(other.path(), td.path().join(".github")).unwrap();
    assert_eq!(code(&slopzero(td.path(), &["--init-github"])), 2);
    assert!(!other.path().join("workflows").exists());
}

#[test]
fn preexisting_companion_refuses_without_writing_first_file() {
    let td = repo(&[("a.ts", "")]);
    let root = td.path();
    fs::create_dir_all(root.join(".github/workflows")).unwrap();
    fs::write(root.join(COMMENT_WORKFLOW), "existing").unwrap();
    assert_eq!(code(&slopzero(root, &["--init-github"])), 2);
    assert!(!root.join(WORKFLOW).exists());
    assert_eq!(fs::read_to_string(root.join(COMMENT_WORKFLOW)).unwrap(), "existing");
}

#[cfg(unix)]
#[test]
fn failed_second_write_rolls_back_and_allows_retry() {
    let td = repo(&[("a.ts", "")]);
    let root = td.path();
    let bin = std::env::var("CARGO_BIN_EXE_slopzero")
        .unwrap_or_else(|_| std::env::current_exe().unwrap().parent().unwrap().parent().unwrap().join("slopzero").display().to_string());
    // Cap file size at 512 bytes (1 block) with SIGXFSZ ignored so write() returns EFBIG on the >512-byte companion.
    let status = std::process::Command::new("sh")
        .arg("-c")
        .arg("trap '' XFSZ && ulimit -f 1 && exec \"$1\" --init-github")
        .arg("sh")
        .arg(&bin)
        .current_dir(root)
        .output()
        .unwrap();
    assert_eq!(status.status.code(), Some(2), "stderr: {}", String::from_utf8_lossy(&status.stderr));
    assert!(!root.join(WORKFLOW).exists(), "first workflow must not be left behind on failure");
    assert!(!root.join(COMMENT_WORKFLOW).exists(), "partial companion must not be left behind on failure");
    let entries: Vec<_> = fs::read_dir(root.join(".github/workflows")).unwrap().collect();
    assert!(entries.is_empty(), "temp files must be cleaned up on failure");
    let retry = slopzero(root, &["--init-github"]);
    assert_eq!(code(&retry), 0, "{}", String::from_utf8_lossy(&retry.stderr));
    assert_eq!(fs::read_to_string(root.join(WORKFLOW)).unwrap(), include_str!("../../.github/workflows/slopzero.yml"));
    assert_eq!(fs::read_to_string(root.join(COMMENT_WORKFLOW)).unwrap(), include_str!("../../.github/workflows/slopzero-comment.yml"));
}

#[cfg(unix)]
#[test]
fn preexisting_staging_temp_file_survives_rollback() {
    let td = repo(&[("a.ts", "")]);
    let root = td.path();
    let bin = std::env::var("CARGO_BIN_EXE_slopzero")
        .unwrap_or_else(|_| std::env::current_exe().unwrap().parent().unwrap().parent().unwrap().join("slopzero").display().to_string());
    fs::create_dir_all(root.join(".github/workflows")).unwrap();
    // Pre-create the second staging path using the shell PID before exec replaces it with slopzero.
    let status = std::process::Command::new("sh")
        .arg("-c")
        .arg("printf 'keep-this' > \".github/workflows/.slopzero-init-$$-1.tmp\" && exec \"$1\" --init-github")
        .arg("sh")
        .arg(&bin)
        .current_dir(root)
        .output()
        .unwrap();
    assert_eq!(status.status.code(), Some(2), "stderr: {}", String::from_utf8_lossy(&status.stderr));
    assert!(!root.join(WORKFLOW).exists());
    assert!(!root.join(COMMENT_WORKFLOW).exists());
    let entries: Vec<String> =
        fs::read_dir(root.join(".github/workflows")).unwrap().map(|e| e.unwrap().file_name().to_string_lossy().into_owned()).collect();
    assert_eq!(entries.len(), 1, "only pre-existing temp file should remain, found {entries:?}");
    assert!(entries[0].ends_with("-1.tmp"));
    assert_eq!(fs::read_to_string(root.join(".github/workflows").join(&entries[0])).unwrap(), "keep-this");
}
