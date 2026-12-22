use super::{Category, Lane, Priority, Rule, Run};
use crate::finding::Finding;
use crate::model::{EdgeKind, FileId, FileKind, ImportKind, Program, Resolution};

pub static RULE: Rule = Rule {
    id: "internal-mock",
    summary: "A test that mocks a module of this repository, so the code it claims to test never runs",
    help: "test the real module, or pass the dependency in and give the test a fake",
    profile: None,
    priority: Priority::P3,
    category: Category::Tests,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Program(run),
    rewitness: None,
};

fn run(program: &Program, out: &mut Vec<Finding>) {
    for (file, facts) in program.files.iter().enumerate() {
        let edges: Vec<_> = program.imports.of(file).collect();
        let mocked: Vec<FileId> = edges.iter().filter(|(_, _, kind)| *kind == EdgeKind::Mock).map(|(_, target, _)| *target).collect();
        if mocked.is_empty() {
            continue;
        }
        let text = program.snapshot.text(&facts.path).map_or("", AsRef::as_ref);
        let test_stem = module_stem(facts.path.as_str());
        // Real internal source modules the test imports without mocking (excluding test helpers/fakes).
        let has_unmocked_subject = edges.iter().any(|(_, target, kind)| {
            *kind != EdgeKind::Mock
                && !mocked.contains(target)
                && program.files[*target].kind == FileKind::Source
                && !is_test_helper_path(program.files[*target].path.as_str())
        });
        for (index, target, kind) in edges {
            if kind != EdgeKind::Mock || boundary(program, target) {
                continue;
            }
            let import = &facts.imports[index];
            if is_partial_mock(text, import.span.start as usize) {
                continue;
            }
            let target_stem = module_stem(program.files[target].path.as_str());
            let mocks_test_subject = !has_unmocked_subject || (!test_stem.is_empty() && test_stem == target_stem);
            if !mocks_test_subject {
                continue;
            }
            let message = format!("`{}` is a module of this repository; mocking it replaces the code under test", import.specifier);
            out.push(Finding::new(&RULE, &facts.path, import.span, &import.anchor, &import.specifier, message));
        }
    }
}

/// Normalize a file path to its primary subject stem (`LogsPage.test.tsx` -> `logspage`,
/// `foo/index.ts` -> `foo`).
fn module_stem(path: &str) -> String {
    let file = path.rsplit('/').next().unwrap_or(path);
    let mut stem = file.split('.').next().unwrap_or(file);
    if stem.eq_ignore_ascii_case("index") {
        let dir = path.rsplit('/').nth(1).unwrap_or("");
        if !dir.is_empty() && !matches!(dir, "src" | "lib" | "dist") {
            stem = dir;
        }
    }
    stem.to_ascii_lowercase()
}

fn is_test_helper_path(path: &str) -> bool {
    path.split(['/', '.', '-', '_']).any(|part| {
        matches!(part.to_ascii_lowercase().as_str(), "testing" | "testutils" | "fixture" | "fixtures" | "fake" | "fakes" | "mock" | "mocks")
    })
}

/// A partial mock factory (`vi.mock('./mod', async (importOriginal) => ({ ...(await importOriginal()), ... }))`)
/// preserves the module's real exports while overriding one collaborator/hook.
fn is_partial_mock(text: &str, start: usize) -> bool {
    let Some(rest) = text.get(start..) else { return false };
    // Scan from the mock call start through the end of its enclosing `(...)` call expression.
    let mut depth = 0i32;
    let mut seen_open = false;
    let mut end = rest.len().min(1200);
    for (i, b) in rest.bytes().enumerate().take(end) {
        match b {
            b'(' => {
                depth += 1;
                seen_open = true;
            }
            b')' => {
                depth -= 1;
                if seen_open && depth <= 0 {
                    end = i + 1;
                    break;
                }
            }
            _ => {}
        }
    }
    let call = &rest[..end];
    call.contains("importOriginal") || call.contains("requireActual") || call.contains("await original") || call.contains("await actual")
}

fn boundary(program: &Program, file: FileId) -> bool {
    let facts = &program.files[file];
    facts.path.as_str().split(['/', '.', '-', '_']).any(|part| matches!(part, "rpc" | "api" | "client"))
        || facts.imports.iter().zip(&program.resolutions[file]).any(|(import, resolution)| {
            !import.type_only
                && import.kind != ImportKind::Mock
                && *resolution == Resolution::Builtin
                && matches!(
                    import.specifier.trim_start_matches("node:").split('/').next(),
                    Some(
                        "http"
                            | "https"
                            | "http2"
                            | "net"
                            | "tls"
                            | "dgram"
                            | "dns"
                            | "child_process"
                            | "cluster"
                            | "worker_threads"
                            | "process"
                    )
                )
        })
}
