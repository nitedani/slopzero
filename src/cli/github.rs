//! Install the same callers this repository uses, or let the owner review them on GitHub.
use crate::snapshot;
use std::fmt::Write as _;
use std::fs;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::ExitCode;

const FILES: [(&str, &str); 2] = [
    (".github/workflows/slopzero.yml", include_str!("../../.github/workflows/slopzero.yml")),
    (".github/workflows/slopzero-comment.yml", include_str!("../../.github/workflows/slopzero-comment.yml")),
];

#[derive(Clone, Copy, clap::ValueEnum)]
pub(super) enum Setup {
    File,
    Link,
}

pub(super) fn init(path: &Path, setup: Setup) -> Result<ExitCode, String> {
    let location = snapshot::locate(path)?;
    let root = &location.root;
    if matches!(setup, Setup::Link) {
        for url in editors(root)? {
            println!("{url}");
        }
        return Ok(ExitCode::SUCCESS);
    }
    for name in [".github", ".github/workflows"] {
        let dir = root.join(name);
        if dir.is_symlink() {
            return Err(format!("cannot install the workflows through a symlink at {}", dir.display()));
        }
        if !dir.is_dir() {
            fs::create_dir(&dir).map_err(|e| format!("cannot create {}: {e}", dir.display()))?;
        }
    }
    for (rel, _) in FILES {
        let file = root.join(rel);
        if file.symlink_metadata().is_ok() {
            return Err(format!("{} already exists. Your workflows are unchanged.", file.display()));
        }
    }
    install_pair(root)?;
    println!("Wrote {} and {}. Commit them to the default branch to review ready pull requests (including forks).", FILES[0].0, FILES[1].0);
    Ok(ExitCode::SUCCESS)
}

fn install_pair(root: &Path) -> Result<(), String> {
    let workflows_dir = root.join(".github/workflows");
    let pid = std::process::id();
    let mut staged: Vec<(PathBuf, PathBuf)> = Vec::with_capacity(FILES.len());
    let mut installed: Vec<PathBuf> = Vec::with_capacity(FILES.len());

    let rollback = |staged: &[(PathBuf, PathBuf)], installed: &[PathBuf], err: String| -> String {
        let mut cleanup_errors = Vec::new();
        for path in installed {
            if let Err(e) = fs::remove_file(path) {
                cleanup_errors.push(format!("rollback {}: {e}", path.display()));
            }
        }
        for (tmp, _) in staged {
            if tmp.symlink_metadata().is_ok()
                && let Err(e) = fs::remove_file(tmp)
            {
                cleanup_errors.push(format!("cleanup {}: {e}", tmp.display()));
            }
        }
        if cleanup_errors.is_empty() { err } else { format!("{err} (cleanup failed: {})", cleanup_errors.join("; ")) }
    };

    for (idx, (rel, content)) in FILES.iter().enumerate() {
        let tmp = workflows_dir.join(format!(".slopzero-init-{pid}-{idx}.tmp"));
        let dest = root.join(rel);
        let mut out = match fs::File::create_new(&tmp) {
            Ok(file) => file,
            Err(e) => return Err(rollback(&staged, &installed, format!("cannot stage {}: {e}", dest.display()))),
        };
        staged.push((tmp, dest.clone()));
        if let Err(e) = out.write_all(content.as_bytes()).and_then(|()| out.flush()) {
            return Err(rollback(&staged, &installed, format!("cannot write {}: {e}", dest.display())));
        }
    }

    for (tmp, dest) in &staged {
        if let Err(e) = fs::hard_link(tmp, dest) {
            let err = match e.kind() {
                std::io::ErrorKind::AlreadyExists => format!("{} already exists. Your workflows are unchanged.", dest.display()),
                _ => format!("cannot create {}: {e}", dest.display()),
            };
            return Err(rollback(&staged, &installed, err));
        }
        installed.push(dest.clone());
    }

    let mut cleanup_errors = Vec::new();
    for (tmp, _) in &staged {
        if let Err(e) = fs::remove_file(tmp) {
            cleanup_errors.push(format!("cleanup {}: {e}", tmp.display()));
        }
    }
    if !cleanup_errors.is_empty() {
        return Err(format!("installed workflows, but temporary cleanup failed: {}", cleanup_errors.join("; ")));
    }
    Ok(())
}

fn editors(root: &Path) -> Result<Vec<String>, String> {
    let remote = snapshot::git(root, &["remote", "get-url", "origin"])?;
    let slug = ["https://github.com/", "git@github.com:", "ssh://git@github.com/"]
        .iter()
        .find_map(|prefix| remote.trim().strip_prefix(prefix))
        .map(|slug| slug.trim_end_matches('/'))
        .map(|slug| slug.strip_suffix(".git").unwrap_or(slug))
        .filter(|slug| {
            slug.split('/').count() == 2
                && slug
                    .split('/')
                    .all(|part| !matches!(part, "" | "." | "..") && part.bytes().all(|b| b.is_ascii_alphanumeric() || b"-_.".contains(&b)))
        })
        .ok_or("origin must name a GitHub repository. Use --init-github to write the workflows locally.")?;
    let head = snapshot::git(root, &["symbolic-ref", "--quiet", "refs/remotes/origin/HEAD"])
        .map_err(|_| "origin has no default branch recorded locally. Use --init-github to write the workflows locally.")?;
    let branch = head.trim().strip_prefix("refs/remotes/origin/").ok_or("invalid origin/HEAD")?;
    Ok(FILES
        .iter()
        .map(|(file, content)| format!("https://github.com/{slug}/new/{}?filename={file}&value={}", encode(branch), encode(content)))
        .collect())
}

fn encode(value: &str) -> String {
    let mut out = String::new();
    for byte in value.bytes() {
        if byte.is_ascii_alphanumeric() || b"-._~".contains(&byte) {
            out.push(char::from(byte));
        } else {
            write!(out, "%{byte:02X}").unwrap();
        }
    }
    out
}
