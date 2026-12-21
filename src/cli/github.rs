//! Install the same caller this repository uses, or let the owner review it on GitHub.
use crate::snapshot;
use std::fmt::Write as _;
use std::fs;
use std::io::Write;
use std::path::Path;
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
            return Err(format!("cannot install the workflow through a symlink at {}", dir.display()));
        }
        if !dir.is_dir() {
            fs::create_dir(&dir).map_err(|e| format!("cannot create {}: {e}", dir.display()))?;
        }
    }
    for (rel, _) in FILES {
        let file = root.join(rel);
        if file.exists() {
            return Err(format!("{} already exists. Your workflow is unchanged.", file.display()));
        }
    }
    for (rel, content) in FILES {
        let file = root.join(rel);
        let mut out = fs::File::create_new(&file).map_err(|e| format!("cannot create {}: {e}", file.display()))?;
        out.write_all(content.as_bytes()).map_err(|e| format!("cannot write {}: {e}", file.display()))?;
    }
    println!("Wrote {} and {}. Commit them to the default branch to review ready pull requests (including forks).", FILES[0].0, FILES[1].0);
    Ok(ExitCode::SUCCESS)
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
        .ok_or("origin must name a GitHub repository. Use --init-github to write the workflow locally.")?;
    let head = snapshot::git(root, &["symbolic-ref", "--quiet", "refs/remotes/origin/HEAD"])
        .map_err(|_| "origin has no default branch recorded locally. Use --init-github to write the workflow locally.")?;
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
