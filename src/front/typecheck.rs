//! The type-aware rules: one snapshot type-checked in process by tsrs, a Rust port of TypeScript 7.1.
//!
//! Lint and Oracle share the project loader and the same snapshot filesystem. Only owned
//! diagnostics and type evidence survive a checker's project.

pub use super::extract::exposed_types;
use super::local::LineIndex;
use super::oracle::projects::{Answers, Batch, Request, Saved, with_projects_ignoring};
use super::{fingerprint, narrowing};
use crate::config::Policy;
use crate::finding::{Finding, MODULE_ANCHOR, RuleId, TraceStep, Witness};
use crate::flow::promises::{self, Rejection};
use crate::markdown;
use crate::model::{FileId, FileKind, Program, PromiseFact, RepoPath, Resolution, Trust};
use crate::rules::{Category, Lane, Priority, RULES, Rule, Run};
use crate::snapshot::Snapshot;
use oxc_allocator::Allocator;
use oxc_ast::AstKind;
use oxc_ast::ast::{Argument, BinaryOperator, CallExpression, Expression};
use oxc_parser::Parser;
use oxc_semantic::{AstNode, NodeId, Semantic, SemanticBuilder};
use oxc_span::{GetSpan, SourceType};
use rayon::prelude::*;
use std::collections::{BTreeMap, BTreeSet};
use std::sync::{Arc, Mutex};
use tsrs_ast::{Kind, Node, SourceFile, SymbolFlags};
use tsrs_checker::{Checker, ContextFlags, ObjectFlags, SignatureKind, Type, TypeFlags, TypePredicateKind};
use tsrs_compiler::Context;
use tsrs_core::P;
use tsrs_core::json::{JsonMap, Value};
use tsrs_lint::engine::Options;
use tsrs_lint::payload::ConfiguredRule;
use tsrs_lint::protocol::{Diagnostic as Frame, Range, RuleMessage};
use tsrs_lint::rule::{RuleContext, visit_lint_nodes};
use tsrs_lint::utils::{self, union_type_parts};

macro_rules! type_rule {
    ($name:ident, $id:literal, [$($tsrs:literal),+], $priority:ident, $category:ident, $lane:ident, $summary:literal, $help:literal $(, shadows: $shadows:expr)?) => {
        pub static $name: Rule = Rule {
            id: $id,
            summary: $summary,
            help: $help,
            profile: None,
            priority: Priority::$priority,
            category: Category::$category,
            lane: Lane::$lane,
            shadows: type_rule!(@shadows $($shadows)?),
            suppressible: true,
            max: None,
            run: Run::TypeAware(&[$($tsrs),+]),
            rewitness: None,
        };
    };
    (@shadows) => { &[] };
    (@shadows $shadows:expr) => { $shadows };
}

type_rule!(
    ARRAY_DELETE,
    "array-delete",
    ["no-array-delete"],
    P1,
    Correctness,
    Local,
    "`delete` on an array element, which leaves a hole and keeps the length",
    "use `splice` to remove the element, or assign `undefined` if the index must stay"
);

type_rule!(
    ASYNC_WITHOUT_AWAIT,
    "async-without-await",
    ["require-await"],
    P3,
    Async,
    Local,
    "An `async` function with no `await`, which turns its throws into rejections for nothing",
    "remove `async`, or await what it was meant to wait for"
);

type_rule!(
    AWAIT_NON_PROMISE,
    "await-non-promise",
    ["await-thenable"],
    P3,
    Async,
    Local,
    "`await` on a value whose type is not Promise-like",
    "drop the `await`, or await the promise the value was meant to be"
);

type_rule!(
    DEPRECATED_USE,
    "deprecated-use",
    ["no-deprecated"],
    P3,
    Contracts,
    Local,
    "A use of something marked `@deprecated`",
    "use what the deprecation notice names instead"
);

type_rule!(
    DUPLICATE_TYPE_CONSTITUENT,
    "duplicate-type-constituent",
    ["no-duplicate-type-constituents"],
    P4,
    Types,
    Local,
    "A union or intersection that repeats a member",
    "remove the repeated member"
);

type_rule!(
    EXHAUSTIVE_UNION,
    "exhaustive-union",
    ["switch-exhaustiveness-check"],
    P2,
    Types,
    Local,
    "A `switch` on a union or enum that misses some of its members",
    "add a `case` for each missing member, or a `default` that asserts `never`"
);

type_rule!(
    FILTER_FIRST,
    "filter-first",
    ["prefer-find"],
    P4,
    Readability,
    Local,
    "`.filter(..)[0]` to find one element",
    "use `.find(..)`"
);

type_rule!(
    FLOATING_PROMISE,
    "floating-promise",
    ["no-floating-promises"],
    P1,
    Async,
    Local,
    "A promise that is neither awaited, returned, voided nor caught",
    "await it, return it, or handle its rejection with `.catch`",
    shadows: &["ignored-pure-return"]
);

type_rule!(
    FOR_IN_ARRAY,
    "for-in-array",
    ["no-for-in-array"],
    P2,
    Correctness,
    Local,
    "`for..in` over an array, which walks string keys and inherited properties",
    "use `for..of`, or `.entries()` when the index matters"
);

type_rule!(
    GENERATED_EMPTY_OBJECT_TYPE,
    "generated-empty-object-type",
    ["no-generated-empty-object-type"],
    P3,
    Types,
    Local,
    "A type that resolves to `{}`, which accepts any value but `null` and `undefined`",
    "write the type you mean, or `object` or `unknown`"
);

type_rule!(
    IMPLIED_EVAL,
    "implied-eval",
    ["no-implied-eval"],
    P1,
    Correctness,
    Local,
    "A string of code run by `setTimeout`, `setInterval` or `new Function`",
    "pass a function instead of a string of code"
);

type_rule!(
    INCOMPATIBLE_ACCESSORS,
    "incompatible-accessors",
    ["related-getter-setter-pairs"],
    P3,
    Types,
    Local,
    "A getter whose type its setter does not accept, so `x.a = x.a` fails",
    "make the getter's type assignable to the setter's parameter"
);

type_rule!(
    INDEX_MEMBERSHIP,
    "index-membership",
    ["prefer-includes"],
    P4,
    Readability,
    Local,
    "`indexOf(x) !== -1` to test membership",
    "use `.includes(x)`"
);

type_rule!(
    MANUAL_STARTS_ENDS_WITH,
    "manual-starts-ends-with",
    ["prefer-string-starts-ends-with"],
    P4,
    Readability,
    Local,
    "A prefix or suffix check written with indexes, `slice` or a regular expression",
    "use `startsWith` or `endsWith`"
);

type_rule!(
    MEANINGLESS_VOID,
    "meaningless-void",
    ["no-meaningless-void-operator"],
    P4,
    Readability,
    Local,
    "`void` on a call that already returns nothing",
    "remove the `void`"
);

type_rule!(
    MISUSED_PROMISE,
    "misused-promise",
    ["no-misused-promises"],
    P1,
    Async,
    Local,
    "A promise used as a condition or spread where a plain value is expected",
    "await the promise first"
);

type_rule!(
    MISUSED_SPREAD,
    "misused-spread",
    ["no-misused-spread"],
    P1,
    Correctness,
    Local,
    "A spread into an object that loses what the value is: a promise, `Map`, function, array or class instance",
    "spread the fields you mean, or convert the value first, such as `Object.fromEntries(map)`",
    shadows: &["misused-promise"]
);

type_rule!(
    MIXED_ENUM,
    "mixed-enum",
    ["no-mixed-enums"],
    P3,
    Types,
    Local,
    "An enum with both number and string members",
    "give every member the same kind of value"
);

type_rule!(
    MIXED_PLUS_OPERANDS,
    "mixed-plus-operands",
    ["restrict-plus-operands"],
    P1,
    Correctness,
    Local,
    "`+` on operands that do not add up: an object, a symbol, or a number and a bigint",
    "convert both sides to the same type first"
);

type_rule!(
    MUTABLE_PRIVATE_FIELD,
    "mutable-private-field",
    ["prefer-readonly"],
    P4,
    Types,
    Local,
    "A private field written only where it is declared or in the constructor, but not `readonly`",
    "mark it `readonly`"
);

type_rule!(
    NON_INSTANCE_ASSIGNMENT,
    "non-instance-assignment",
    ["no-unsafe-class-instance-assignment"],
    P2,
    Types,
    Local,
    "A plain object assigned where a class instance is expected, so `instanceof` and private fields fail",
    "construct the class, or type the target as an interface"
);

type_rule!(
    NULLISH_DEFAULT_OPPORTUNITY,
    "nullish-default-opportunity",
    ["prefer-nullish-coalescing"],
    P4,
    Readability,
    Local,
    "`a || b` or `a ? a : b` for a default, which also replaces `0`, `''` and `false`",
    "use `a ?? b`"
);

type_rule!(
    OBJECT_TO_STRING,
    "object-to-string",
    ["no-base-to-string"],
    P2,
    Correctness,
    Local,
    "An object without its own `toString()` turned into a string: `[object Object]`",
    "format the fields you mean, or give the type a `toString()`",
    shadows: &["unsafe-template-value"]
);

type_rule!(
    OPTIONAL_CHAIN_OPPORTUNITY,
    "optional-chain-opportunity",
    ["prefer-optional-chain"],
    P4,
    Readability,
    Local,
    "`a && a.b && a.b.c`: a chain of guards that `?.` says in one",
    "use `a?.b?.c`"
);

type_rule!(
    REDUCE_INITIALIZER_CAST,
    "reduce-initializer-cast",
    ["prefer-reduce-type-parameter"],
    P4,
    Types,
    Local,
    "`reduce(.., [] as T[])`: a cast on the initial value to type the accumulator",
    "pass the type as `reduce<T[]>(.., [])`",
    shadows: &["type-assertion"]
);

type_rule!(
    REDUNDANT_BOOLEAN_COMPARISON,
    "redundant-boolean-comparison",
    ["no-unnecessary-boolean-literal-compare"],
    P4,
    Readability,
    Local,
    "A boolean compared with `true` or `false`",
    "use the boolean itself, or `!` it"
);

type_rule!(
    REDUNDANT_TYPE_CONSTITUENT,
    "redundant-type-constituent",
    ["no-redundant-type-constituents"],
    P3,
    Types,
    Local,
    "A union or intersection member that another member already overrides: `string | any`, `unknown & T`",
    "remove the member that has no effect"
);

type_rule!(
    REJECT_NON_ERROR,
    "reject-non-error",
    ["prefer-promise-reject-errors"],
    P2,
    Errors,
    Local,
    "A promise rejected with a value that is not an `Error`, so it carries no stack",
    "reject with an `Error`, or a subclass of it"
);

type_rule!(
    RETURN_THIS_TYPE,
    "return-this-type",
    ["prefer-return-this-type"],
    P4,
    Types,
    Local,
    "A method that returns `this` typed as its class, which a subclass then loses",
    "type the return as `this`"
);

type_rule!(
    SINGLE_USE_TYPE_PARAMETER,
    "single-use-type-parameter",
    ["no-unnecessary-type-parameters"],
    P3,
    Types,
    Local,
    "A type parameter used once, which relates nothing and hides a cast",
    "replace it with its constraint, or with `unknown`"
);

type_rule!(
    THROW_NON_ERROR,
    "throw-non-error",
    ["only-throw-error"],
    P3,
    Errors,
    Local,
    "Throwing a value that is not an `Error`, so it carries no stack",
    "throw an `Error`, or a subclass of it"
);

type_rule!(
    UNAWAITED_RETURN_IN_TRY,
    "unawaited-return-in-try",
    ["return-await"],
    P1,
    Async,
    Local,
    "A promise returned without `await` inside `try`, so its rejection skips the `catch` and `finally` runs too early",
    "write `return await` inside the `try`"
);

type_rule!(
    UNBOUND_METHOD,
    "unbound-method",
    ["unbound-method"],
    P2,
    Correctness,
    Local,
    "A class method that uses `this`, taken off its object without binding it",
    "call it as a method, bind it, or make it an arrow function property"
);

type_rule!(
    UNCHECKED_REJECTION_PARAMETER,
    "unchecked-rejection-parameter",
    ["use-unknown-in-catch-callback-variable"],
    P3,
    Errors,
    Local,
    "A `.catch` or rejection callback whose parameter is not typed `unknown`, though anything can be thrown",
    "type the parameter `unknown` and narrow it"
);

type_rule!(
    UNNECESSARY_CONDITION,
    "unnecessary-condition",
    ["no-unnecessary-condition"],
    P3,
    Types,
    Local,
    "A condition, `?.` or `??` that the types prove is always the same",
    "remove the check, or fix the type that says it cannot happen"
);

type_rule!(
    UNNECESSARY_QUALIFIER,
    "unnecessary-qualifier",
    ["no-unnecessary-qualifier"],
    P4,
    Readability,
    Local,
    "A namespace or enum qualifier inside that same namespace or enum",
    "remove the qualifier"
);

type_rule!(
    UNNECESSARY_TEMPLATE_EXPRESSION,
    "unnecessary-template-expression",
    ["no-unnecessary-template-expression"],
    P4,
    Readability,
    Local,
    "A template literal that only wraps a string: `${name}`",
    "use the value itself"
);

type_rule!(
    UNNECESSARY_TYPE_ARGUMENTS,
    "unnecessary-type-arguments",
    ["no-unnecessary-type-arguments"],
    P4,
    Types,
    Local,
    "A type argument equal to the parameter's default",
    "remove the type argument"
);

type_rule!(
    UNNECESSARY_TYPE_ASSERTION,
    "unnecessary-type-assertion",
    ["no-unnecessary-type-assertion"],
    P4,
    Types,
    Local,
    "An `as T` or `!` that does not change the expression's type",
    "remove the assertion",
    shadows: &["type-assertion"]
);

type_rule!(
    UNNECESSARY_TYPE_CONVERSION,
    "unnecessary-type-conversion",
    ["no-unnecessary-type-conversion"],
    P3,
    Types,
    Local,
    "A conversion to the type the value already has: `String(str)`, `!!bool`, `+num`",
    "remove the conversion"
);

type_rule!(
    UNSAFE_ANY_LEAK,
    "unsafe-any-leak",
    ["no-unsafe-assignment", "no-unsafe-call", "no-unsafe-member-access", "no-unsafe-return"],
    P2,
    Types,
    Local,
    "An `any` assigned, called, read from or returned, so type checking stops there",
    "narrow the value from `unknown` with a check, or type its source"
);

type_rule!(
    UNSAFE_ARGUMENT,
    "unsafe-argument",
    ["no-unsafe-argument"],
    P2,
    Types,
    Local,
    "An `any` passed as an argument to a typed parameter",
    "narrow the value before passing it, or type its source"
);

type_rule!(
    UNSAFE_ENUM_ASSIGNMENT,
    "unsafe-enum-assignment",
    ["no-unsafe-enum-assignment"],
    P3,
    Types,
    Local,
    "A raw value or another enum's member assigned where an enum is expected",
    "assign a member of the expected enum"
);

type_rule!(
    UNSAFE_ENUM_COMPARISON,
    "unsafe-enum-comparison",
    ["no-unsafe-enum-comparison"],
    P2,
    Types,
    Local,
    "An enum compared with a raw value or with another enum",
    "compare it with a member of the same enum"
);

type_rule!(
    UNSAFE_TEMPLATE_VALUE,
    "unsafe-template-value",
    ["restrict-template-expressions"],
    P2,
    Correctness,
    Local,
    "An object, array or symbol in a template literal, which prints `[object Object]` or throws",
    "format the fields you mean, or convert the value with `String(..)` on purpose"
);

type_rule!(
    UNSAFE_TYPE_ASSERTION,
    "unsafe-type-assertion",
    ["no-unsafe-type-assertion"],
    P2,
    Types,
    Local,
    "An `as T` that narrows a value to a type the checker cannot prove it has",
    "narrow it with a check, or type the source",
    shadows: &["type-assertion"]
);

type_rule!(
    UNSAFE_UNARY_MINUS,
    "unsafe-unary-minus",
    ["no-unsafe-unary-minus"],
    P1,
    Correctness,
    Local,
    "`-x` on a value that is not a number or a bigint, which gives `NaN`",
    "convert the value to a number first, or fix its type"
);

type_rule!(
    USELESS_DEFAULT_ASSIGNMENT,
    "useless-default-assignment",
    ["no-useless-default-assignment"],
    P2,
    Types,
    Local,
    "A default for a value the types say is never `undefined`: a fallback for a case that cannot happen",
    "remove the default, or make the type say the value can be missing"
);

/// The repository root for a snapshot built in memory, which has no directory of its own.
const VIRTUAL_ROOT: &str = "/repo";

/// What a file no `tsconfig.json` above it governs is checked with; `noUncheckedIndexedAccess` keeps
/// a bounds check such as `if (items[0] === undefined)` from reading as an unnecessary condition.
const DEFAULT_OPTIONS: &str = r#"{"strict":true,"noUncheckedIndexedAccess":true,"target":"ESNext","module":"ESNext","moduleResolution":"bundler","jsx":"preserve","noEmit":true}"#;

/// Persistent pool of deep-stack threads for concurrent `tsrs` project checks.
static CHECKER_POOL: std::sync::OnceLock<rayon::ThreadPool> = std::sync::OnceLock::new();
static CHECKER_FAST: std::sync::Once = std::sync::Once::new();

/// The checker's codes for a type it cannot find: a module, a package's types, a global, JSX.
const MISSING_TYPES: &[&str] =
    &["TS2304", "TS2305", "TS2307", "TS2503", "TS2580", "TS2582", "TS2591", "TS2593", "TS2688", "TS2724", "TS2792", "TS7016", "TS7026"];

/// The rules that would report every parameter of a JavaScript file, where each one is `any`
/// or untyped collections widen to `unknown`.
static NEED_ANNOTATIONS: [&Rule; 6] =
    [&IMPLIED_EVAL, &UNSAFE_ANY_LEAK, &UNSAFE_ARGUMENT, &UNCHECKED_REJECTION_PARAMETER, &OBJECT_TO_STRING, &NULLISH_DEFAULT_OPPORTUNITY];

/// The rules a missing type misleads: the checker reads it as `any`, which these take at face value.
static NEED_EVERY_TYPE: [&Rule; 14] = [
    &DUPLICATE_TYPE_CONSTITUENT,
    &IMPLIED_EVAL,
    &NON_INSTANCE_ASSIGNMENT,
    &NULLISH_DEFAULT_OPPORTUNITY,
    &OBJECT_TO_STRING,
    &REDUNDANT_TYPE_CONSTITUENT,
    &REJECT_NON_ERROR,
    &UNCHECKED_REJECTION_PARAMETER,
    &UNNECESSARY_TYPE_ASSERTION,
    &UNNECESSARY_TYPE_CONVERSION,
    &UNSAFE_ANY_LEAK,
    &UNSAFE_ARGUMENT,
    &UNSAFE_TEMPLATE_VALUE,
    &UNSAFE_TYPE_ASSERTION,
];

/// Prepare type-aware rules before opening a project. Only owned diagnostic
/// frames survive it. Flow-sensitive filtering waits for the solved summaries.
#[derive(Default)]
pub struct Checks {
    contracts: BTreeMap<String, FileContracts>,
    pub(super) files: Vec<FileId>,
    configs: BTreeMap<FileId, Vec<ConfiguredRule>>,
    saved: Vec<Arc<Saved>>,
}

pub(super) type TypeErrorCounts = BTreeMap<u32, usize>;
pub(super) type FileTypeErrors = BTreeMap<RepoPath, TypeErrorCounts>;
pub(super) type FrameSlots = Vec<Mutex<Result<Vec<Frame>, String>>>;

impl Checks {
    pub(super) fn schedule(program: &Program, policy: &Policy) -> Self {
        let all: Vec<FileId> = (0..program.files.len()).collect();
        Self::schedule_for(program, policy, &all)
    }

    pub(super) fn schedule_for(program: &Program, policy: &Policy, subset: &[FileId]) -> Self {
        let mut files = Vec::new();
        let mut configs = BTreeMap::new();
        for &id in subset {
            let Some(facts) = program.files.get(id) else { continue };
            if !facts.parsed {
                continue;
            }
            files.push(id);
            if facts.kind != FileKind::Source {
                continue;
            }
            let profile = program.profile(&facts.path);
            let mut rules = Vec::new();
            for rule in RULES {
                if let Run::TypeAware(names) = rule.run
                    && policy.priority(RuleId::of(rule), &facts.path, profile).is_some()
                {
                    rules.extend(names.iter().map(|name| ConfiguredRule { name: name.to_string(), options: options(name) }));
                }
            }
            if !rules.is_empty() {
                configs.insert(id, rules);
            }
        }
        if configs.is_empty() {
            files.clear();
        }
        let root = root(program);
        let mut contracts: BTreeMap<_, _> =
            program.files.iter().enumerate().map(|(id, f)| (format!("{root}/{}", f.path), FileContracts::collect(program, id))).collect();
        for (&(file, index), classes) in &program.implementers {
            let facts = &program.files[file];
            let mut methods = BTreeSet::new();
            for &(source, class) in classes {
                let implementation = &program.files[source];
                let free = &contracts[&format!("{root}/{}", implementation.path)].receiver_free;
                for f in &implementation.functions {
                    if f.class.as_ref() == Some(&implementation.types[class].name)
                        && !free.contains(&f.span.end)
                        && let Some(name) = &f.name
                    {
                        methods.insert(name.clone());
                    }
                }
            }
            if let Some(contract) = contracts.get_mut(&format!("{root}/{}", facts.path)) {
                contract.receiver_methods.insert(facts.types[index].name.clone(), methods);
            }
        }
        Self { files, configs, saved: Vec::new(), contracts }
    }

    pub(super) fn rules_for_file(&self, file: FileId) -> Option<Vec<String>> {
        // options() is a pure function of the rule name.
        Some(self.configs.get(&file)?.iter().map(|r| r.name.clone()).collect())
    }

    pub(super) fn check_semantics(
        &self,
        project: &'static tsrs_compiler::Program,
        sources: &[(FileId, tsrs_core::P<tsrs_ast::SourceFile>)],
    ) -> (FrameSlots, Vec<Mutex<TypeErrorCounts>>) {
        project.bind_source_files();
        let list: Vec<_> = sources.iter().map(|&(_, source)| source).collect();
        let results: Vec<Mutex<Result<Vec<Frame>, String>>> = sources.iter().map(|_| Mutex::new(Ok(Vec::new()))).collect();
        let type_errors: Vec<Mutex<BTreeMap<u32, usize>>> = sources.iter().map(|_| Mutex::new(BTreeMap::new())).collect();
        // Check every source before visiting lint nodes. A rule asking about a type too early
        // could otherwise turn a file diagnostic into a global one with no location.
        let pooled = project.for_each_checker_group(&Context::default(), &list, |checker, index, file| {
            let diagnostics = project.get_semantic_diagnostics_with_checker(&Context::default(), checker, file);
            let mut output = results[index].lock().unwrap_or_else(|e| e.into_inner());
            let mut errs = type_errors[index].lock().unwrap_or_else(|e| e.into_inner());
            for diagnostic in diagnostics {
                if diagnostic.file() != Some(file) {
                    continue;
                }
                let code = diagnostic.code();
                if let Ok(code_u32) = u32::try_from(code) {
                    *errs.entry(code_u32).or_default() += 1;
                }
                let id = format!("TS{code}");
                if MISSING_TYPES.contains(&id.as_str()) {
                    output.as_mut().expect("checking precedes lint").push(Frame {
                        message: RuleMessage { id, ..Default::default() },
                        file_path: Some(file.file_name().to_owned()),
                        ..Default::default()
                    });
                }
            }
        });
        assert!(pooled, "a program tsrs_compiler creates has a checker pool");
        (results, type_errors)
    }

    pub(super) fn lint_source(
        &self,
        project: &'static tsrs_compiler::Program,
        checker: &mut tsrs_checker::Checker,
        file_id: FileId,
        file: tsrs_core::P<tsrs_ast::SourceFile>,
        output: &mut Result<Vec<Frame>, String>,
    ) {
        let diagnostics = output.as_mut().expect("one lint pass per source");
        if project.options().get_emit_declarations() {
            for diagnostic in project.get_declaration_diagnostics_with_checker(&Context::default(), checker, file) {
                let id = format!("TS{}", diagnostic.code());
                if diagnostic.file() == Some(file) && MISSING_TYPES.contains(&id.as_str()) {
                    diagnostics.push(Frame {
                        message: RuleMessage { id, ..Default::default() },
                        file_path: Some(file.file_name().to_owned()),
                        ..Default::default()
                    });
                }
            }
        }
        if let Some(configured) = self.configs.get(&file_id) {
            let mut context = RuleContext {
                source_file: file,
                program: project,
                checker,
                rule_name: "",
                options: Options { suppress_program_diagnostics: true, ..Default::default() },
                diagnostics,
            };
            if let Err(error) = lint(configured, &mut context, self) {
                *output = Err(error);
            }
        }
    }

    pub(super) fn collect(
        &self,
        program: &Program,
        project: &'static tsrs_compiler::Program,
        sources: &[(FileId, tsrs_core::P<tsrs_ast::SourceFile>)],
    ) -> Result<(Vec<Frame>, FileTypeErrors), String> {
        let (results, raw_errs) = self.check_semantics(project, sources);
        let list: Vec<_> = sources.iter().map(|&(_, source)| source).collect();
        project.for_each_checker_group(&Context::default(), &list, |checker, index, file| {
            let mut output = results[index].lock().unwrap_or_else(|e| e.into_inner());
            self.lint_source(project, checker, sources[index].0, file, &mut output);
        });
        let mut frames = Vec::new();
        for output in results {
            frames.extend(output.into_inner().unwrap_or_else(|e| e.into_inner())?);
        }
        let mut type_errors = BTreeMap::new();
        for (&(file_id, _), errs) in sources.iter().zip(raw_errs) {
            let map = errs.into_inner().unwrap_or_else(|e| e.into_inner());
            if !map.is_empty() {
                type_errors.insert(program.files[file_id].path.clone(), map);
            }
        }
        Ok((frames, type_errors))
    }

    pub(super) fn append(&mut self, batch: &Batch) {
        self.saved.extend(batch.saved().cloned());
    }

    #[cfg(test)]
    pub(super) fn separate(&mut self, program: &Program, previous: Option<&Batch>) -> Result<Batch, String> {
        let snapshot_files = sources(program);
        self.separate_files(program, self.files.clone(), snapshot_files, previous, true, None)
    }

    pub(super) fn separate_files(
        &mut self,
        program: &Program,
        files: Vec<FileId>,
        snapshot_files: Arc<BTreeMap<String, Arc<str>>>,
        previous: Option<&Batch>,
        disk_cache: bool,
        ignored_sources: Option<&BTreeSet<String>>,
    ) -> Result<Batch, String> {
        if files.is_empty() {
            return Ok(Batch::default());
        }
        let lint_set: BTreeSet<FileId> = files.iter().copied().collect();
        let request = Request {
            program,
            files,
            lint_only: true,
            disk_cache,
            checks: Some(self),
            lint_files: Some(&lint_set),
            queries: &BTreeMap::new(),
            snapshot_files,
        };
        let batch = with_projects_ignoring(request, previous, ignored_sources, |project, sources, _| {
            let mut answers = Answers::default();
            let (frames, type_errors) = self.collect(program, project, sources)?;
            answers.frames = frames;
            answers.type_errors = type_errors;
            Ok(answers)
        })?;
        self.append(&batch);
        Ok(batch)
    }

    pub fn finish(self, program: &Program) -> Result<Vec<Finding>, String> {
        if self.files.is_empty() {
            return Ok(vec![]);
        }
        findings_on(program, &program.snapshot, &root(program), self.saved, None)
    }

    pub(super) fn finish_fast(
        self,
        base: &Program,
        snapshot: &Snapshot,
        after_facts: &BTreeMap<FileId, &crate::model::FileFacts>,
    ) -> Result<Vec<Finding>, String> {
        if self.files.is_empty() {
            return Ok(vec![]);
        }
        findings_on(base, snapshot, &root(base), self.saved, Some(after_facts))
    }
}

/// Use the native tsrs rule registry without its command-line engine, which always falls
/// back to the host filesystem, even for files removed in this snapshot.
fn lint<'a>(configured: &'a [ConfiguredRule], context: &mut RuleContext<'a>, checks: &Checks) -> Result<(), String> {
    let mut rules = Vec::with_capacity(configured.len());
    for config in configured {
        let mut rule = tsrs_lint::registry::create_rule(config)?;
        context.rule_name = &config.name;
        rule.initialize(context);
        rules.push(rule);
    }
    let mut listeners = std::collections::HashMap::new();
    let bindings = Bindings::default();
    visit_lint_nodes(context.source_file, &mut |event, node| {
        let active = listeners
            .entry(event)
            .or_insert_with(|| rules.iter().enumerate().filter_map(|(i, rule)| rule.listens_to(event).then_some(i)).collect::<Vec<_>>());
        for &i in active.iter() {
            context.rule_name = &configured[i].name;
            let start = context.diagnostics.len();
            rules[i].visit(event, node, context);
            if context.diagnostics.len() > start {
                filter_tsrs_with_checker(context, node, start, checks, &bindings);
            }
        }
    });
    Ok(())
}

/// Each tsrs rule's options, as its constructor reads them.
fn options(tsrs: &str) -> Value {
    let flags =
        |flags: &[(&str, bool)]| Value::Object(JsonMap::from_iter(flags.iter().map(|(name, on)| ((*name).into(), Value::Bool(*on)))));
    match tsrs {
        // `while (true)` is how a loop that ends inside says so.
        "no-unnecessary-condition" => {
            Value::Object(JsonMap::from_iter([("allowConstantLoopConditions".into(), Value::String("only-allowed-literals".into()))]))
        }
        // Only a return whose rejection would skip a `catch` or outlive a `finally`.
        "return-await" => Value::String("error-handling-correctness-only".into()),
        // Void-return async callbacks are checked by `dropped-callback-promise` with rejection proofs.
        "no-misused-promises" => flags(&[("checksVoidReturn", false)]),
        // `[...text]` splits a string into code points on purpose.
        "no-misused-spread" => Value::Object(JsonMap::from_iter([("allow".into(), Value::Array(vec![Value::String("string".into())]))])),
        "switch-exhaustiveness-check" => flags(&[("considerDefaultExhaustiveForUnions", true)]),
        "prefer-string-starts-ends-with" => {
            Value::Object(JsonMap::from_iter([("allowSingleElementEquality".into(), Value::String("always".into()))]))
        }
        "prefer-nullish-coalescing" => Value::Object(JsonMap::from_iter([
            ("ignoreConditionalTests".into(), Value::Bool(true)),
            ("ignoreMixedLogicalExpressions".into(), Value::Bool(true)),
            ("ignoreBooleanCoercion".into(), Value::Bool(true)),
            ("ignorePrimitives".into(), flags(&[("string", true), ("number", true), ("boolean", true), ("bigint", true)])),
        ])),
        _ => Value::Null,
    }
}

/// The snapshot, including in-tree symlinks, sharing `Arc<str>` buffers directly.
pub(super) fn sources(program: &Program) -> std::sync::Arc<BTreeMap<String, std::sync::Arc<str>>> {
    sources_from(&program.snapshot)
}

pub(super) fn sources_from(snapshot: &Snapshot) -> std::sync::Arc<BTreeMap<String, std::sync::Arc<str>>> {
    let mut files: BTreeMap<String, std::sync::Arc<str>> = snapshot
        .texts()
        .filter(|(path, _)| !markdown::is_doc(path))
        .map(|(path, text)| (path.as_str().to_owned(), std::sync::Arc::clone(text)))
        .collect();
    for (link, target) in snapshot.links() {
        if let Some(text) = snapshot.text(target) {
            files.insert(link.as_str().to_owned(), std::sync::Arc::clone(text));
        }
    }
    std::sync::Arc::new(files)
}

/// TypeScript files no `tsconfig.json` above them governs.
pub(super) fn unconfigured_ts(program: &Program) -> Vec<&RepoPath> {
    let configs: Vec<&str> = program
        .snapshot
        .paths()
        .iter()
        .filter(|p| p.file_name() == "tsconfig.json")
        .map(|p| p.as_str().strip_suffix("tsconfig.json").expect("the file name").trim_end_matches('/'))
        .collect();
    program
        .snapshot
        .texts()
        .map(|(path, _)| path)
        .filter(|path| {
            [".ts", ".tsx", ".mts", ".cts"].iter().any(|ext| path.as_str().ends_with(ext)) && !configs.iter().any(|dir| path.is_under(dir))
        })
        .collect()
}

/// A strict root config that lists the TypeScript files no `tsconfig.json` above them governs, so
/// nothing else on disk joins them; `None` when every file has a config.
pub(super) fn default_tsconfig(program: &Program) -> Option<String> {
    let files: Vec<&str> = unconfigured_ts(program).into_iter().map(RepoPath::as_str).collect();
    (!files.is_empty()).then(|| {
        format!(r#"{{"compilerOptions":{DEFAULT_OPTIONS},"files":{}}}"#, serde_json::to_string(&files).expect("strings serialize"))
    })
}

/// Where the snapshot's files are, as tsrs reads them.
pub(super) fn root(program: &Program) -> String {
    match program.snapshot.root.as_deref().and_then(|r| r.to_str()) {
        Some(root) => root.replace('\\', "/").trim_end_matches('/').to_string(),
        None => VIRTUAL_ROOT.to_string(),
    }
}

fn checker_pool() -> &'static rayon::ThreadPool {
    CHECKER_FAST.call_once(|| tsrs_core::fast::set_enabled(true));
    CHECKER_POOL.get_or_init(|| {
        let threads = std::env::var("RAYON_NUM_THREADS")
            .ok()
            .and_then(|v| v.parse::<usize>().ok())
            .filter(|&n| n > 0)
            .unwrap_or_else(|| std::thread::available_parallelism().map_or(2, std::num::NonZero::get).clamp(2, 32));
        rayon::ThreadPoolBuilder::new()
            .num_threads(threads)
            .stack_size(128 << 20)
            .thread_name(|i| format!("slopzero-typecheck-{i}"))
            .build()
            .expect("create typecheck thread pool")
    })
}

/// Runs `work` on the deep-stack checker pool so concurrent trials and TS projects run in parallel.
pub(super) fn on_checker_thread<T: Send>(work: impl FnOnce() -> T + Send) -> Result<T, String> {
    Ok(checker_pool().install(work))
}

/// What a rule says when it cannot judge a file whose config leaves `strictNullChecks` off, where
/// every type may hold `null`: none of its findings there are trusted.
const NO_STRICT_NULL_CHECKS: &str = "noStrictNullCheck";

/// Pre-filtered diagnostic cache for one `Saved` project so cached files without cross-file rules
/// skip Oxc re-parsing on incremental rebuilds.
pub(super) struct PreparedFrames {
    missing: Vec<RepoPath>,
    files: BTreeMap<RepoPath, PreparedFile>,
}

enum PreparedFile {
    Ready(Vec<(&'static Rule, Finding)>),
    NeedsProgram(Vec<(&'static Rule, usize)>),
}

enum FileWork<'a> {
    Cached(&'a [(&'static Rule, Finding)], usize),
    Recompute(Vec<(&'static Rule, &'a Frame)>),
}

fn needs_program(rule: &'static Rule) -> bool {
    std::ptr::eq(rule, &FILTER_FIRST)
        || std::ptr::eq(rule, &UNNECESSARY_CONDITION)
        || std::ptr::eq(rule, &UNSAFE_ANY_LEAK)
        || std::ptr::eq(rule, &UNSAFE_TYPE_ASSERTION)
        || std::ptr::eq(rule, &FLOATING_PROMISE)
        || std::ptr::eq(rule, &UNBOUND_METHOD)
}

fn local_filter_drop(rule: &'static Rule, semantic: &Semantic, node: Option<NodeId>) -> bool {
    std::ptr::eq(rule, &MIXED_PLUS_OPERANDS) && node.is_some_and(|n| never_runs(semantic, n))
}

/// A rule can report a key, operator or return statement rather than the function it visited.
fn filter_tsrs_with_checker(context: &mut RuleContext, visited: P<Node>, start: usize, checks: &Checks, bindings: &Bindings) {
    let file = context.source_file;
    let project = context.program;
    let checker = &mut *context.checker;
    context
        .diagnostics
        .extract_if(start.., |frame| {
            let Some(range) = frame.range else { return false };
            if frame.message.id == NO_STRICT_NULL_CHECKS {
                return false;
            }
            let node = || tsrs_node_at_range(file, range).unwrap_or(visited);
            match context.rule_name {
                "no-floating-promises" => returns_existing_promise(project, checker, node()),
                "no-unsafe-class-instance-assignment" => is_valid_class_relationship(checker, node()),
                "no-unsafe-assignment"
                | "no-unsafe-return"
                | "no-unsafe-call"
                | "no-unsafe-member-access"
                | "no-unsafe-argument"
                | "no-unsafe-type-assertion"
                | "restrict-template-expressions" => {
                    let site = node();
                    let expr = unsafe_operand(context.rule_name, site, &frame.message.id);
                    let source = utils::get_constrained_type_at_location(checker, expr);
                    recovery_type(checker, source)
                        || source.flags().intersects(TypeFlags::Any)
                            && (origin_is_error(checker, expr, &mut std::collections::HashSet::new())
                                || stdlib_object_collection_any(project, checker, expr))
                        || (context.rule_name == "no-unsafe-assignment"
                            && site.kind() == Kind::JsxAttribute
                            && checker.get_jsx_intrinsic_tag_names_at(site).is_empty())
                        || (context.rule_name == "no-unsafe-type-assertion"
                            && (is_error(checker.get_type_at_location(site))
                                || conventional_cast(project, checker, site)
                                || guarded_unknown_record_cast(checker, site, source, bindings)))
                }
                "require-await" => async_contract(checker, visited),
                "no-unnecessary-condition" => {
                    let subject = node();
                    inside_runtime_assert(checker, subject)
                        || exhaustive_test(checker, subject)
                        || checks_json_stringify_undefined(project, checker, subject)
                        || platform_check(project, checker, subject)
                }
                "no-misused-promises" => frame.message.id == "conditional" && fluent_thenable(checker, node()),
                "no-meaningless-void-operator" => {
                    non_paren_parent(visited).is_some_and(tsrs_ast::is_arrow_function) || observable_read(project, checker, visited)
                }
                "prefer-includes" => visited.kind() != Kind::BinaryExpression,
                "prefer-readonly" => ancestors(tsrs_astnav::get_token_at_position(file, range.pos))
                    .find(|n| n.kind() == Kind::PropertyDeclaration)
                    .and_then(|n| n.initializer())
                    .is_some_and(|n| tsrs_ast::is_arrow_function(tsrs_ast::skip_parentheses(n))),
                "no-unnecessary-type-parameters" => meaningful_parameter(checker, visited, node()),
                "no-redundant-type-constituents" => partially_covered_alias(checker, visited, node()),
                "no-unnecessary-type-arguments" => intentional_arguments(project, checker, visited),
                "no-unnecessary-type-conversion" => tty_conversion(visited),
                "no-base-to-string" => object_branch_exited(checker, node(), bindings),
                "no-unnecessary-boolean-literal-compare" => uncertain_boolean(project, checker, visited),
                "prefer-nullish-coalescing" => inside_runtime_assert(checker, node()) || requires_boolean(checker, node()),
                "prefer-optional-chain" => {
                    requires_boolean(checker, node())
                        || inside_runtime_assert(checker, node())
                        || explicit_guard(node())
                        || chain_answers_otherwise(node())
                }
                "no-unnecessary-type-assertion" => needed_assertion(project, checker, visited),
                "unbound-method" => receiver_independent(project, checker, node(), checks),
                "no-deprecated" => checks.internal_api(checker, file, node()),
                "no-misused-spread" => frame.message.id == "noStringSpread" && excluded_by_includes(project, checker, node()),
                "prefer-promise-reject-errors" => {
                    tsrs_ast::is_call_expression(node()) && rejects_caught(project, checker, node(), bindings)
                }
                _ => false,
            }
        })
        .for_each(drop);
}

fn tsrs_node_at_range(file: P<SourceFile>, range: Range) -> Option<P<Node>> {
    let token = tsrs_astnav::get_token_at_position(file, range.pos);
    ancestors(token)
        .take_while(|n| n.end() <= range.end.into())
        .find(|&n| n.end() == range.end.into() && tsrs_lint::rule::trim_node_range(file, n) == range)
        .map(tsrs_ast::skip_parentheses)
}

fn ancestors(node: P<Node>) -> impl Iterator<Item = P<Node>> {
    std::iter::successors(Some(node), |n| n.parent())
}

fn unsafe_operand(rule: &str, site: P<Node>, message: &str) -> P<Node> {
    let operand = match rule {
        "no-unsafe-member-access" if message != "unsafeComputedMemberAccess" => {
            site.parent().filter(|&n| tsrs_ast::is_access_expression(n)).and_then(|n| n.expression())
        }
        "no-unsafe-assignment" if site.kind() == Kind::BinaryExpression => Some(site.as_binary_expression().right()),
        "no-unsafe-assignment"
            if matches!(
                site.kind(),
                Kind::VariableDeclaration
                    | Kind::BindingElement
                    | Kind::Parameter
                    | Kind::PropertyDeclaration
                    | Kind::PropertyAssignment
                    | Kind::JsxAttribute
            ) =>
        {
            site.initializer()
        }
        "no-unsafe-assignment" if site.kind() == Kind::ShorthandPropertyAssignment => site.name(),
        "no-unsafe-type-assertion" if tsrs_ast::is_assertion_expression(site) => site.expression(),
        "no-unsafe-return" if site.kind() == Kind::ReturnStatement => site.expression(),
        "no-unsafe-call" if site.kind() == Kind::NewExpression => site.expression(),
        _ if site.kind() == Kind::SpreadElement => site.expression(),
        _ => None,
    };
    operand.unwrap_or(site)
}

fn is_error(ty: P<Type>) -> bool {
    utils::is_intrinsic_error_type(ty) || ty.flags().intersects(TypeFlags::Any) && ty.alias().is_some()
}

fn reference(ty: P<Type>) -> bool {
    ty.flags().intersects(TypeFlags::Object) && ty.object_flags().intersects(ObjectFlags::Reference)
}

fn recovery_type(checker: &mut Checker, ty: P<Type>) -> bool {
    if is_error(ty) {
        return true;
    }
    if ty.is_union() || ty.is_intersection() {
        return ty.types().iter().any(|&arm| is_error(arm));
    }
    if !reference(ty) {
        return false;
    }
    let args = checker.get_type_arguments(ty);
    args.iter().any(|&a| is_error(a)) && !args.iter().any(|&a| a.flags().intersects(TypeFlags::Any) && !is_error(a))
}

/// `Object.values(obj)` / `Object.entries(obj)` on a non-`any` object return `any[]` / `[string, any][]`
/// in TypeScript's default library (`lib.es2017.object.d.ts`). Follow chains (`.filter(...).pop()`)
/// and one local `const` binding back to that default-lib call.
fn stdlib_object_collection_any(project: &tsrs_compiler::Program, checker: &mut Checker, expr: P<Node>) -> bool {
    let mut cur = tsrs_ast::skip_parentheses(expr);
    for _ in 0..8 {
        if tsrs_ast::is_call_expression(cur) {
            if let Some(callee) = cur.expression().map(tsrs_ast::skip_parentheses) {
                if callee.name().is_some_and(|n| matches!(n.text(), "values" | "entries"))
                    && builtin(project, checker, callee)
                    && cur.arguments().first().is_some_and(|&arg| {
                        let arg_ty = utils::get_constrained_type_at_location(checker, arg);
                        !arg_ty.flags().intersects(TypeFlags::Any)
                    })
                {
                    return true;
                }
                if tsrs_ast::is_access_expression(callee)
                    && let Some(recv) = callee.expression()
                {
                    cur = tsrs_ast::skip_parentheses(recv);
                    continue;
                }
            }
            return false;
        }
        if tsrs_ast::is_access_expression(cur) {
            if let Some(recv) = cur.expression() {
                cur = tsrs_ast::skip_parentheses(recv);
                continue;
            }
            return false;
        }
        if tsrs_ast::is_identifier(cur) {
            let Some(decl) = checker.get_symbol_at_location_exported(cur).and_then(|s| s.value_declaration()) else {
                return false;
            };
            if tsrs_ast::is_variable_declaration(decl)
                && let Some(init) = decl.initializer()
            {
                cur = tsrs_ast::skip_parentheses(init);
                continue;
            }
            return false;
        }
        return false;
    }
    false
}

/// A missing receiver often leaves a plain any on the result. Follow value
/// producers, stopping at an explicit annotation or an unrelated call argument.
fn origin_is_error(checker: &mut Checker, expr: P<Node>, seen: &mut std::collections::HashSet<P<Node>>) -> bool {
    let expr = tsrs_ast::skip_parentheses(expr);
    if seen.len() >= 128 || !seen.insert(expr) {
        return false;
    }
    let ty = checker.get_type_at_location(expr);
    if recovery_type(checker, ty) {
        return true;
    }
    match expr.kind() {
        Kind::Identifier => {
            let Some(symbol) = checker.get_symbol_at_location_exported(expr) else { return false };
            let Some(decl) = checker.skip_alias(symbol).value_declaration() else { return false };
            if let Some(annotation) = decl.type_node() {
                return is_error(checker.get_type_from_type_node_exported(annotation));
            }
            match decl.kind() {
                Kind::VariableDeclaration if tsrs_ast::is_var_const(decl) => {
                    decl.initializer().is_some_and(|n| origin_is_error(checker, n, seen))
                }
                Kind::Parameter => missing_context(checker, decl, seen),
                _ => false,
            }
        }
        Kind::PropertyAccessExpression
        | Kind::ElementAccessExpression
        | Kind::CallExpression
        | Kind::NewExpression
        | Kind::AwaitExpression
        | Kind::NonNullExpression
        | Kind::SpreadElement
        | Kind::SpreadAssignment => expr.expression().is_some_and(|n| origin_is_error(checker, n, seen)),
        Kind::ObjectLiteralExpression | Kind::ArrayLiteralExpression => expr.for_each_child(&mut |n| {
            matches!(n.kind(), Kind::SpreadAssignment | Kind::SpreadElement)
                && n.expression().is_some_and(|e| origin_is_error(checker, e, seen))
        }),
        Kind::ConditionalExpression => {
            let branch = expr.as_conditional_expression();
            origin_is_error(checker, branch.when_true, seen) || origin_is_error(checker, branch.when_false, seen)
        }
        Kind::BinaryExpression => {
            let bin = expr.as_binary_expression();
            origin_is_error(checker, bin.left, seen) || origin_is_error(checker, bin.right(), seen)
        }
        Kind::JsxElement | Kind::JsxSelfClosingElement | Kind::JsxFragment => checker.get_jsx_intrinsic_tag_names_at(expr).is_empty(),
        _ => false,
    }
}

/// Context can reach an unannotated parameter through a returned function,
/// an object literal method or several nested callback arguments.
fn missing_context(checker: &mut Checker, parameter: P<Node>, seen: &mut std::collections::HashSet<P<Node>>) -> bool {
    let Some(callback) = parameter.parent() else { return false };
    for node in ancestors(callback) {
        let Some(owner) = node.parent() else { break };
        match owner.kind() {
            Kind::CallExpression | Kind::NewExpression if owner.arguments().contains(&node) => {
                if owner.expression().is_some_and(|e| origin_is_error(checker, e, seen)) {
                    return true;
                }
            }
            Kind::JsxExpression => return checker.get_jsx_intrinsic_tag_names_at(owner).is_empty(),
            Kind::VariableDeclaration | Kind::PropertyDeclaration | Kind::AsExpression | Kind::SatisfiesExpression => {
                return owner.type_node().is_some_and(|t| is_error(checker.get_type_from_type_node_exported(t)));
            }
            Kind::ReturnStatement
            | Kind::Block
            | Kind::ObjectLiteralExpression
            | Kind::PropertyAssignment
            | Kind::ParenthesizedExpression
            | Kind::ConditionalExpression
            | Kind::ArrayLiteralExpression => {}
            _ if tsrs_ast::is_function_like(owner) => {
                if let Some(t) = owner.type_node() {
                    return is_error(checker.get_type_from_type_node_exported(t));
                }
            }
            _ => break,
        }
    }
    false
}

/// Join compiler reads to Oxc declarations by byte position. Build this only in
/// files with a candidate assertion or rethrow. A copy retains the origin it
/// read, even if a later assignment changes the original binding.
#[derive(Default)]
struct Bindings(std::cell::OnceCell<BTreeMap<u32, u32>>);

impl Bindings {
    fn unchanged(&self, value: P<Node>, declaration: P<Node>) -> bool {
        let Some(file) = tsrs_ast::get_source_file_of_node(value) else { return false };
        let Some(name) = declaration.name().filter(|&n| tsrs_ast::is_identifier(n)) else { return false };
        if tsrs_ast::get_source_file_of_node(name) != Some(file) {
            return false;
        }
        let reads = self.0.get_or_init(|| {
            let allocator = Allocator::default();
            let source = SourceType::from_path(file.file_name()).unwrap_or_default();
            let parsed = Parser::new(&allocator, file.text(), source).parse();
            let semantic = SemanticBuilder::new().with_build_nodes(true).build(&parsed.program).semantic;
            let scope = semantic.scoping();
            let mut origins = BTreeMap::new();
            for symbol in scope.symbol_ids() {
                let start = scope.symbol_span(symbol).end;
                let position = |r: &oxc_semantic::Reference| semantic.nodes().kind(r.node_id()).span().start;
                let written = scope.get_resolved_references(symbol).filter(|r| r.is_write()).map(position).min();
                for reference in scope.get_resolved_references(symbol) {
                    let pos = position(reference);
                    if start <= pos && written.is_none_or(|end| pos < end) {
                        origins.insert(pos, start);
                    }
                }
            }
            origins
        });
        reads.get(&tsrs_lint::rule::trim_node_range(file, value).pos).is_some_and(|&end| name.end().source_offset() == Some(end))
    }
}

fn conventional_cast(project: &tsrs_compiler::Program, checker: &mut Checker, site: P<Node>) -> bool {
    if !tsrs_ast::is_assertion_expression(site) {
        return false;
    }
    let expr = tsrs_ast::skip_parentheses(site.expression().unwrap());
    let target = checker.get_type_at_location(site);
    if tsrs_ast::is_identifier(expr)
        && target.symbol().is_some_and(|s| {
            s.name() == "ErrnoException"
                && s.declarations()
                    .iter()
                    .any(|&d| ancestors(d).any(|n| n.kind() == Kind::ModuleDeclaration && n.name().is_some_and(|n| n.text() == "NodeJS")))
        })
    {
        return checker
            .get_symbol_at_location_exported(expr)
            .and_then(|s| s.value_declaration())
            .and_then(|d| d.parent())
            .is_some_and(|p| p.kind() == Kind::CatchClause);
    }
    let call = tsrs_ast::is_call_expression(expr);
    let member = if call { expr.expression().unwrap() } else { expr };
    if member.kind() != Kind::PropertyAccessExpression || !builtin(project, checker, member) {
        return false;
    }
    let name = member.name().unwrap().text();
    if call
        && matches!(name, "keys" | "entries")
        && checker.is_array_type(target)
        && member.expression().is_some_and(|e| tsrs_ast::is_identifier(e) && e.text() == "Object")
        && let Some(&arg) = expr.arguments().first()
    {
        let input = utils::get_constrained_type_at_location(checker, arg);
        if !input.flags().intersects(TypeFlags::Object) {
            return false;
        }
        let [item] = checker.get_type_arguments(target) else {
            return false;
        };
        let (key, value) = if name == "entries" {
            if !item.is_tuple_type() {
                return false;
            }
            let [key, value] = checker.get_type_arguments(*item) else { return false };
            (*key, Some(*value))
        } else {
            (*item, None)
        };
        let accepts = |checker: &mut Checker, k, v| {
            checker.is_type_assignable_to(k, key) && value.is_none_or(|expected| checker.is_type_assignable_to(v, expected))
        };
        if let Some(record) = input.alias()
            && record.symbol().is_some_and(|s| s.name() == "Record" && utils::is_symbol_from_default_library(project, s))
            && let [k, v] = record.type_arguments()
        {
            return accepts(checker, *k, *v);
        }
        let properties = checker.get_properties_of_type(input);
        return !properties.is_empty()
            && checker.get_index_infos_of_type(input).is_empty()
            && properties.iter().all(|&property| {
                let key = checker.get_string_literal_type_exported(property.name());
                let value = checker.get_type_of_symbol(property);
                accepts(checker, key, value)
            });
    }
    if !matches!((call, name), (true, "getElementById" | "querySelector" | "closest") | (false, "target" | "currentTarget")) {
        return false;
    }
    checker.get_non_nullable_type(target).symbol().is_some_and(|s| {
        let name = s.name();
        (name == "Element" || name.starts_with("HTML") && name.ends_with("Element")) && utils::is_symbol_from_default_library(project, s)
    })
}

/// The type at the reference includes only the narrowing edges that reach this read.
fn guarded_unknown_record_cast(checker: &mut Checker, site: P<Node>, source: P<Type>, bindings: &Bindings) -> bool {
    if !tsrs_ast::is_assertion_expression(site) {
        return false;
    }
    let Some(expr) = site.expression().map(tsrs_ast::skip_parentheses) else { return false };
    if !tsrs_ast::is_identifier(expr)
        || !union_type_parts(&source).iter().all(|t| t.flags().intersects(TypeFlags::Object | TypeFlags::NonPrimitive))
    {
        return false;
    }
    let Some(symbol) = checker.get_symbol_at_location_exported(expr) else { return false };
    if !checker.get_type_of_symbol(symbol).flags().intersects(TypeFlags::Unknown)
        || !symbol.value_declaration().is_some_and(|decl| bindings.unchanged(expr, decl))
    {
        return false;
    }
    let target = checker.get_type_at_location(site);
    let key = checker.get_string_type();
    checker.get_properties_of_type(target).is_empty()
        && checker
            .get_index_info_of_type_exported(target, key)
            .is_some_and(|index| index.value_type().flags().intersects(TypeFlags::Unknown))
        && checker.get_index_infos_of_type(target).len() == 1
}

fn nominal(ty: P<Type>) -> Option<P<Type>> {
    if !ty.flags().intersects(TypeFlags::Object) {
        return None;
    }
    let base = if reference(ty) { ty.target()? } else { ty };
    base.object_flags().intersects(ObjectFlags::Class | ObjectFlags::Interface).then_some(base)
}

fn heritage(decl: P<Node>) -> Option<P<tsrs_ast::NodeList>> {
    match decl.kind() {
        Kind::ClassDeclaration => decl.as_class_declaration().heritage_clauses(),
        Kind::ClassExpression => decl.as_class_expression().heritage_clauses(),
        Kind::InterfaceDeclaration => decl.as_interface_declaration().heritage_clauses(),
        _ => None,
    }
}

/// Keep each path directed. A common base says nothing about either sibling.
fn derives_from(checker: &mut Checker, source: P<Type>, target: P<Type>) -> bool {
    let mut pending = vec![source];
    let mut seen = std::collections::HashSet::new();
    while let Some(ty) = pending.pop() {
        if ty.is_intersection() {
            pending.extend(ty.types());
            continue;
        }
        let Some(base) = nominal(ty) else { continue };
        if base == target {
            return true;
        }
        if !seen.insert(base) {
            continue;
        }
        pending.extend(checker.get_base_types(base));
        for &decl in base.symbol().into_iter().flat_map(|symbol| symbol.declarations()) {
            for &clause in heritage(decl).into_iter().flat_map(|h| h.nodes()) {
                for &arm in clause.as_heritage_clause().types().nodes() {
                    let implemented = checker.get_type_from_type_node_exported(arm);
                    pending.push(implemented);
                }
            }
        }
    }
    false
}

fn constructor_result(checker: &mut Checker, target: P<Type>, source: P<Type>) -> bool {
    let Some(symbol) = target.symbol() else { return false };
    symbol.declarations().iter().any(|&decl| {
        tsrs_ast::is_class_like(decl)
            && decl.members().iter().any(|&member| {
                member.kind() == Kind::Constructor
                    && member.body().is_some_and(|body| {
                        tsrs_ast::for_each_return_statement(body, |ret| {
                            let Some(expr) = ret.expression() else { return false };
                            let result = checker.get_type_at_location(expr);
                            result != target && result.flags().intersects(TypeFlags::Object) && checker.is_type_identical_to(result, source)
                        })
                    })
            })
    })
}

fn class_contract(checker: &mut Checker, source: P<Type>, target: P<Type>) -> bool {
    let Some(required) = nominal(target) else { return true };
    if derives_from(checker, source, required) {
        return true;
    }
    if !required.object_flags().intersects(ObjectFlags::Class) {
        return checker.get_base_types(required).iter().all(|&base| class_contract(checker, source, base));
    }
    if constructor_result(checker, required, source) {
        return true;
    }
    let Some(sym) = required.symbol() else { return false };
    // Empty ambient wrappers publish a base under another name.
    if sym.declarations().iter().all(|&decl| {
        tsrs_ast::get_source_file_of_node(decl).is_some_and(|f| f.is_declaration_file())
            && tsrs_ast::is_class_like(decl)
            && decl.members().is_empty()
    }) {
        let bases = checker.get_base_types(required);
        return !bases.is_empty() && bases.iter().all(|&base| nominal(base).is_some_and(|base| derives_from(checker, source, base)));
    }
    sym.declarations().iter().any(|&decl| {
        decl.kind() == Kind::InterfaceDeclaration
            && heritage(decl).is_some_and(|clauses| {
                clauses.nodes().iter().any(|&clause| {
                    clause.as_heritage_clause().types().nodes().iter().any(|&arm| {
                        let ty = checker.get_type_from_type_node_exported(arm);
                        nominal(ty).is_some_and(|base| derives_from(checker, source, base))
                    })
                })
            })
    })
}

fn class_pair(checker: &mut Checker, source: P<Type>, target: P<Type>, active: &mut std::collections::HashSet<(P<Type>, P<Type>)>) -> bool {
    if source == target || !active.insert((source, target)) {
        return true;
    }
    let valid = if source.is_union() {
        source.types().iter().all(|&arm| class_pair(checker, arm, target, active))
    } else if target.is_union() {
        target.types().iter().any(|&arm| checker.is_type_assignable_to(source, arm) && class_pair(checker, source, arm, active))
    } else if target.is_intersection() {
        target.types().iter().all(|&arm| class_pair(checker, source, arm, active))
    } else if !class_contract(checker, source, target) {
        false
    } else if reference(source) && reference(target) && source.target() == target.target() {
        let args = checker.get_type_arguments(source);
        let expected = checker.get_type_arguments(target);
        args.len() == expected.len() && args.iter().zip(expected).all(|(&a, &b)| class_pair(checker, a, b, active))
    } else {
        [checker.get_number_type(), checker.get_string_type()].into_iter().all(|key| {
            let Some(to) = checker.get_index_info_of_type_exported(target, key) else { return true };
            let Some(from) = checker.get_index_info_of_type_exported(source, key) else { return false };
            class_pair(checker, from.value_type(), to.value_type(), active)
        })
    };
    active.remove(&(source, target));
    valid
}

fn is_valid_class_relationship(checker: &mut Checker, node: P<Node>) -> bool {
    let Some(target) = checker.get_contextual_type_exported(node, ContextFlags::None) else { return false };
    let source = utils::get_constrained_type_at_location(checker, node);
    let target = checker.get_base_constraint_of_type(target).unwrap_or(target);
    checker.is_type_assignable_to(source, target) && class_pair(checker, source, target, &mut Default::default())
}

fn contextual_return_contracts(checker: &mut Checker, function: P<Node>) -> Vec<P<Type>> {
    let mut contracts = Vec::new();
    if let Some(parent) = function.parent().filter(|&p| tsrs_ast::is_call_expression(p) || tsrs_ast::is_new_expression(p))
        && let Some(index) = parent.arguments().iter().position(|&a| a == function)
        && let Some(decl) = checker.get_resolved_signature_exported(parent).declaration()
        && let Some(&parameter) = decl.parameters().get(index)
    {
        contracts.push(checker.get_type_at_location(parameter));
    } else if let Some(context) = checker.get_contextual_type_exported(function, ContextFlags::None) {
        contracts.push(context);
    }
    if function.kind() == Kind::MethodDeclaration
        && let (Some(class), Some(name)) = (function.parent(), function.name().filter(|n| tsrs_ast::is_identifier(*n)))
    {
        if let Some(clauses) = heritage(class) {
            for &clause in clauses.nodes() {
                for &arm in clause.as_heritage_clause().types().nodes() {
                    let base = checker.get_type_at_location(arm);
                    if let Some(member) = checker.get_type_of_property_of_type(base, name.text()) {
                        contracts.push(member);
                    }
                }
            }
        } else if class.kind() == Kind::ObjectLiteralExpression
            && let Some(context) = checker.get_contextual_type_exported(class, ContextFlags::None)
            && let Some(member) = checker.get_type_of_property_of_type(context, name.text())
        {
            contracts.push(member);
        }
    }
    let mut returns = Vec::new();
    for contract in contracts {
        for &sig in checker.get_signatures_of_type(contract, SignatureKind::Call) {
            returns.push(checker.get_return_type_of_signature(sig));
        }
    }
    returns
}

fn return_contracts(checker: &mut Checker, function: P<Node>) -> Vec<P<Type>> {
    if let Some(annotation) = function.type_node() {
        return vec![checker.get_type_from_type_node_exported(annotation)];
    }
    contextual_return_contracts(checker, function)
}

fn terminates(checker: &mut Checker, statement: P<Node>) -> bool {
    match statement.kind() {
        Kind::ReturnStatement | Kind::ThrowStatement => true,
        Kind::Block => statement.statements().last().is_some_and(|&last| terminates(checker, last)),
        Kind::IfStatement => {
            let branch = statement.as_if_statement();
            branch.else_statement.is_some_and(|alt| terminates(checker, alt)) && terminates(checker, branch.then_statement)
        }
        Kind::TryStatement => {
            let block = statement.as_try_statement();
            block.finally_block.is_some_and(|f| terminates(checker, f))
                || terminates(checker, block.try_block) && block.catch_clause.is_none_or(|c| terminates(checker, c.as_catch_clause().block))
        }
        Kind::ExpressionStatement => {
            let call = tsrs_ast::skip_parentheses(statement.expression().unwrap());
            if !tsrs_ast::is_call_expression(call) {
                return false;
            }
            let sig = checker.get_resolved_signature_exported(call);
            checker.get_return_type_of_signature(sig).flags().intersects(TypeFlags::Never)
                || checker.get_type_predicate_of_signature_exported(sig).is_some_and(|p| {
                    p.kind() == TypePredicateKind::AssertsIdentifier
                        && p.type_().is_none()
                        && p.parameter_index().and_then(|i| call.arguments().get(i)).is_some_and(|&arg| {
                            checker.get_type_at_location(arg) == checker.get_false_type() || arg.kind() == Kind::FalseKeyword
                        })
                })
        }
        Kind::SwitchStatement => {
            let switch = statement.as_switch_statement();
            let clauses = switch.case_block.as_case_block().clauses.nodes();
            let mut cases = Vec::new();
            let mut default = false;
            for &clause in clauses {
                if let Some(&last) = clause.statements().last() {
                    if !terminates(checker, last) {
                        return false;
                    }
                } else if Some(&clause) == clauses.last() {
                    return false;
                }
                if clause.kind() == Kind::DefaultClause {
                    default = true;
                } else {
                    cases.push(checker.get_type_at_location(clause.as_case_clause().expression));
                }
            }
            let subject = checker.get_type_at_location(switch.expression);
            default
                || !cases.is_empty()
                    && union_type_parts(&subject).iter().all(|&arm| {
                        arm.flags().intersects(TypeFlags::Literal | TypeFlags::Null | TypeFlags::Undefined)
                            && cases.iter().any(|&case| {
                                case.flags().intersects(TypeFlags::Literal | TypeFlags::Null | TypeFlags::Undefined)
                                    && checker.is_type_assignable_to(arm, case)
                            })
                    })
        }
        _ => false,
    }
}

fn body_throws_to_promise(node: P<Node>) -> bool {
    match node.kind() {
        Kind::ThrowStatement => true,
        Kind::TryStatement => {
            let block = node.as_try_statement();
            let try_throws = block.catch_clause.is_none() && body_throws_to_promise(block.try_block);
            try_throws
                || block.catch_clause.is_some_and(|c| body_throws_to_promise(c.as_catch_clause().block))
                || block.finally_block.is_some_and(body_throws_to_promise)
        }
        _ => node.for_each_child(&mut |child| !tsrs_ast::is_function_like(child) && body_throws_to_promise(child)),
    }
}

/// Classes whose public methods other code calls over RPC, where every call is a promise.
const RPC_CLASSES: &[&str] = &["DurableObject", "WorkerEntrypoint", "WorkflowEntrypoint", "RpcTarget"];

/// A public method of a class that extends one of `RPC_CLASSES`.
fn called_over_rpc(function: P<Node>) -> bool {
    let private = function.modifier_nodes().iter().any(|m| matches!(m.kind(), Kind::PrivateKeyword | Kind::ProtectedKeyword));
    !private
        && function.kind() == Kind::MethodDeclaration
        && function.parent().filter(|&c| tsrs_ast::is_class_like(c)).and_then(heritage).is_some_and(|clauses| {
            clauses.nodes().iter().flat_map(|clause| clause.as_heritage_clause().types().nodes()).any(|arm| {
                // What a class implements is a type and has no expression.
                (arm.kind() == Kind::ExpressionWithTypeArguments).then(|| arm.expression()).flatten().is_some_and(|base| {
                    let name = if tsrs_ast::is_property_access_expression(base) { base.name() } else { Some(base) };
                    name.is_some_and(|n| tsrs_ast::is_identifier(n) && RPC_CLASSES.contains(&n.text()))
                })
            })
        })
}

/// `Promise.allSettled(frames.map(async (frame) => receive(frame)))`: `async` turns what `receive` throws into a
/// rejection of its own promise, which one throw in a plain callback would take from all the others.
fn settles_each(function: P<Node>) -> bool {
    let call_with =
        |argument: P<Node>| non_paren_parent(argument).filter(|&p| tsrs_ast::is_call_expression(p) && p.arguments().contains(&argument));
    let named = |call: P<Node>, names: &[&str]| {
        call.expression()
            .filter(|&c| tsrs_ast::is_property_access_expression(c))
            .and_then(|c| c.name())
            .is_some_and(|n| tsrs_ast::is_identifier(n) && names.contains(&n.text()))
    };
    call_with(function)
        .filter(|&map| named(map, &["map", "from"]))
        .and_then(call_with)
        .is_some_and(|combinator| named(combinator, &["allSettled", "all", "race", "any"]))
}

/// `async *pages(): AsyncGenerator<Page>`: callers iterate it with `for await`, whatever it waits for.
fn declared_async_generator(function: P<Node>) -> bool {
    function.type_node().is_some_and(|t| {
        t.kind() == Kind::TypeReference
            && Some(t.as_type_reference_node().type_name).is_some_and(|n| tsrs_ast::is_identifier(n) && n.text().starts_with("Async"))
    })
}

fn async_contract(checker: &mut Checker, function: P<Node>) -> bool {
    if function.body().is_some_and(body_throws_to_promise)
        || called_over_rpc(function)
        || settles_each(function)
        || declared_async_generator(function)
    {
        return true;
    }
    if contextual_return_contracts(checker, function)
        .into_iter()
        .any(|ret| !ret.flags().intersects(TypeFlags::Any | TypeFlags::Unknown) && checker.get_promised_type_of_promise(ret).is_some())
    {
        return true;
    }
    let server = |statements: &[P<Node>]| {
        statements
            .iter()
            .take_while(|s| tsrs_ast::is_prologue_directive(**s))
            .any(|s| s.expression().is_some_and(|e| e.text() == "use server"))
    };
    if function.body().is_some_and(|b| b.kind() == Kind::Block && server(b.statements())) {
        return true;
    }
    let Some(file) = tsrs_ast::get_source_file_of_node(function) else { return false };
    let server_file =
        server(file.statements().nodes()) || file.file_name().rsplit_once('.').is_some_and(|(stem, _)| stem.ends_with(".telefunc"));
    if !server_file {
        return false;
    }
    exported_function(checker, file, function)
}

fn exported_function(checker: &mut Checker, file: P<SourceFile>, function: P<Node>) -> bool {
    if ancestors(function)
        .take_while(|&n| n == function || !tsrs_ast::is_function_like(n))
        .any(|n| n.modifier_nodes().iter().any(|m| m.kind() == Kind::ExportKeyword))
    {
        return true;
    }
    // Telefunc and `"use server"` modules often export functions via `export { fn }` at the top.
    let Some(module) = file.symbol() else { return false };
    let target = function.symbol().or_else(|| function.parent().filter(|&p| tsrs_ast::is_variable_declaration(p)).and_then(|p| p.symbol()));
    let Some(target) = target else { return false };
    checker.get_exports_of_module_exported(module).iter().any(|&exp| checker.skip_alias(exp) == target)
}

fn inside_runtime_assert(checker: &mut Checker, subject: P<Node>) -> bool {
    for node in ancestors(subject) {
        if tsrs_ast::is_function_like(node) {
            break;
        }
        let Some(call) = node.parent().filter(|&p| tsrs_ast::is_call_expression(p)) else { continue };
        let Some(index) = call.arguments().iter().position(|&a| a == node) else { return false };
        if index == 0 && call.expression().is_some_and(|e| tsrs_ast::is_identifier(e) && matches!(e.text(), "assert" | "assertUsage")) {
            return true;
        }
        let sig = checker.get_resolved_signature_exported(call);
        return checker.get_return_type_of_signature(sig).flags().intersects(TypeFlags::Never)
            || checker.get_type_predicate_of_signature_exported(sig).is_some_and(|predicate| {
                predicate.kind() == TypePredicateKind::AssertsIdentifier && predicate.parameter_index() == Some(index)
            });
    }
    false
}

/// A reaction can create a fresh rejection even on an already resolved promise.
/// Only accept literal returns and assignments to ordinary mutable bindings.
fn harmless_reaction(checker: &mut Checker, callback: P<Node>) -> bool {
    let callback = tsrs_ast::skip_parentheses(callback);
    let callback = if tsrs_ast::is_identifier(callback) {
        let Some(decl) = checker.get_symbol_at_location_exported(callback).and_then(|s| checker.skip_alias(s).value_declaration()) else {
            return false;
        };
        if decl.kind() == Kind::VariableDeclaration && tsrs_ast::is_var_const(decl) { decl.initializer().unwrap_or(decl) } else { decl }
    } else {
        callback
    };
    if !tsrs_ast::is_function_like(callback) {
        return false;
    }
    let Some(body) = callback.body() else { return false };
    if callback.parameters().iter().any(|p| p.initializer().is_some() || !p.name().is_some_and(tsrs_ast::is_identifier)) {
        return false;
    }
    let mut safe = |expr| {
        let expr = tsrs_ast::skip_parentheses(expr);
        if tsrs_ast::is_primitive_literal_value(expr, true) || expr.kind() == Kind::NullKeyword {
            return true;
        }
        if !tsrs_ast::is_assignment_expression(expr, true) {
            return false;
        }
        let bin = expr.as_binary_expression();
        tsrs_ast::is_identifier(bin.left)
            && tsrs_ast::is_primitive_literal_value(bin.right(), true)
            && checker
                .get_symbol_at_location_exported(bin.left)
                .and_then(|s| s.value_declaration())
                .is_some_and(|d| d.kind() == Kind::VariableDeclaration && !tsrs_ast::is_var_const(d))
    };
    if body.kind() != Kind::Block {
        return safe(body);
    }

    body.statements()
        .iter()
        .all(|s| matches!(s.kind(), Kind::ExpressionStatement | Kind::ReturnStatement) && s.expression().is_none_or(&mut safe))
}

/// A one-argument executor can still throw or adopt a rejecting thenable.
/// Recognize direct completion and deferred storage of a void resolver.
fn resolve_only(project: &tsrs_compiler::Program, checker: &mut Checker, expr: P<Node>) -> bool {
    if expr.kind() != Kind::NewExpression
        || !expr.expression().is_some_and(|n| tsrs_ast::is_identifier(n) && n.text() == "Promise" && builtin(project, checker, n))
    {
        return false;
    }
    let [executor] = expr.arguments() else {
        return false;
    };
    if !matches!(executor.kind(), Kind::ArrowFunction | Kind::FunctionExpression) {
        return false;
    }
    let [resolve] = executor.parameters() else {
        return false;
    };
    if resolve.initializer().is_some() {
        return false;
    }
    let Some(name) = resolve.name().filter(|&n| tsrs_ast::is_identifier(n)) else {
        return false;
    };
    let Some(mut action) = executor.body() else {
        return false;
    };
    if action.kind() == Kind::Block {
        let [stmt] = action.statements() else {
            return false;
        };
        if stmt.kind() != Kind::ExpressionStatement {
            return false;
        }
        action = stmt.expression().unwrap();
    }
    let action = tsrs_ast::skip_parentheses(action);
    let resolver = |n: P<Node>| tsrs_ast::is_identifier(n) && n.text() == name.text();
    if tsrs_ast::is_call_expression(action) {
        return action.expression().is_some_and(resolver)
            && action.arguments().iter().all(|&a| tsrs_ast::is_primitive_literal_value(a, true));
    }
    if !tsrs_ast::is_assignment_expression(action, true) {
        return false;
    }
    let assign = action.as_binary_expression();
    resolver(assign.right())
        && expr.type_arguments().first().is_some_and(|t| t.kind() == Kind::VoidKeyword)
        && (tsrs_ast::is_identifier(assign.left)
            || assign.left.kind() == Kind::PropertyAccessExpression
                && assign.left.expression().is_some_and(|n| n.kind() == Kind::ThisKeyword))
}

fn all_return_values(body: P<Node>, mut check: impl FnMut(P<Node>) -> bool) -> bool {
    if body.kind() != Kind::Block {
        return check(body);
    }
    let mut found = false;
    let failed = tsrs_ast::for_each_return_statement(body, |ret| {
        found = true;
        !ret.expression().is_some_and(&mut check)
    });
    found && !failed
}

/// A declared return interface can hide the callback implementation. Look at
/// each object the factory actually returns, including destructured methods.
fn returned_callback(project: &tsrs_compiler::Program, checker: &mut Checker, callee: P<Node>, depth: usize) -> bool {
    let (source, name) = if callee.kind() == Kind::PropertyAccessExpression {
        (callee.expression(), callee.name())
    } else if tsrs_ast::is_identifier(callee)
        && let Some(binding) = checker.get_symbol_at_location_exported(callee).and_then(|s| s.value_declaration())
        && binding.kind() == Kind::BindingElement
        && binding.initializer().is_none()
    {
        (binding.parent().and_then(|p| p.parent()).and_then(|p| p.initializer()), binding.property_name_or_name())
    } else {
        return false;
    };
    let (Some(source), Some(name)) = (source, name.filter(|&n| tsrs_ast::is_identifier(n))) else {
        return false;
    };
    let source = utils::get_constant_variable_initializer(checker, source).unwrap_or(source);
    if !tsrs_ast::is_call_expression(source) {
        return false;
    }
    let Some(body) = checker.get_resolved_signature_exported(source).declaration().and_then(|d| d.body()) else {
        return false;
    };
    all_return_values(body, |object| {
        let ty = checker.get_type_at_location(object);
        let Some(method) = checker.get_type_of_property_of_type(ty, name.text()) else {
            return false;
        };
        let [signature] = checker.get_signatures_of_type(method, SignatureKind::Call) else {
            return false;
        };
        signature.declaration().is_some_and(|d| settled_function(project, checker, d, depth + 1))
    })
}

/// A cached promise can be handed back many times. Every write to the same
/// private field has to provide the same guarantee as its initializer.
fn settled_field(project: &tsrs_compiler::Program, checker: &mut Checker, access: P<Node>, depth: usize) -> bool {
    if !access.expression().is_some_and(|e| e.kind() == Kind::ThisKeyword) {
        return false;
    }
    let Some(symbol) = checker.get_symbol_at_location_exported(access) else {
        return false;
    };
    let Some(field) = symbol.value_declaration() else {
        return false;
    };
    if field.kind() != Kind::PropertyDeclaration || !tsrs_ast::has_syntactic_modifier(field, tsrs_ast::ModifierFlags::Private) {
        return false;
    }
    fn writes(checker: &mut Checker, node: P<Node>, field: P<Node>, values: &mut Vec<P<Node>>) {
        if tsrs_ast::is_assignment_expression(node, false) {
            let bin = node.as_binary_expression();
            if tsrs_ast::is_access_expression(bin.left)
                && checker.get_symbol_at_location_exported(bin.left).and_then(|s| s.value_declaration()) == Some(field)
            {
                values.push(bin.right());
            }
        }
        node.for_each_child(&mut |n| {
            writes(checker, n, field, values);
            false
        });
    }
    let mut values = Vec::from_iter(field.initializer());
    let Some(class) = field.parent() else {
        return false;
    };
    writes(checker, class, field, &mut values);
    !values.is_empty() && values.into_iter().all(|v| settled_call(project, checker, v, depth + 1))
}

fn settled_call(project: &tsrs_compiler::Program, checker: &mut Checker, call: P<Node>, depth: usize) -> bool {
    if depth > 8 {
        return false;
    }
    let call = tsrs_ast::skip_parentheses(call);
    if tsrs_ast::is_identifier(call)
        && let Some(init) = utils::get_constant_variable_initializer(checker, call)
    {
        return settled_call(project, checker, init, depth + 1);
    }
    if call.kind() == Kind::PropertyAccessExpression {
        return settled_field(project, checker, call, depth);
    }
    if tsrs_ast::is_logical_or_coalescing_assignment_expression(call) {
        return settled_call(project, checker, call.as_binary_expression().left, depth + 1);
    }
    if !tsrs_ast::is_call_expression(call) {
        return resolve_only(project, checker, call);
    }
    let callee = call.expression().unwrap();
    if callee.kind() == Kind::PropertyAccessExpression && builtin(project, checker, callee) {
        let receiver = callee.expression().unwrap();
        return match callee.name().unwrap().text() {
            "resolve" => {
                tsrs_ast::is_identifier(receiver)
                    && receiver.text() == "Promise"
                    && call.arguments().iter().all(|&a| tsrs_ast::is_primitive_literal_value(a, true))
            }
            "then" if call.arguments().len() == 1 => {
                settled_call(project, checker, receiver, depth + 1) && harmless_reaction(checker, call.arguments()[0])
            }
            "then" if call.arguments().len() == 2 => call.arguments().iter().all(|&a| harmless_reaction(checker, a)),
            "catch" if call.arguments().len() == 1 => harmless_reaction(checker, call.arguments()[0]),
            _ => false,
        };
    }
    let Some(function) = checker.get_resolved_signature_exported(call).declaration() else {
        return false;
    };
    if function.body().is_none() {
        return returned_callback(project, checker, callee, depth);
    }
    settled_function(project, checker, function, depth)
}

fn settled_function(project: &tsrs_compiler::Program, checker: &mut Checker, function: P<Node>, depth: usize) -> bool {
    let Some(body) = function.body() else {
        return false;
    };
    if !tsrs_ast::has_syntactic_modifier(function, tsrs_ast::ModifierFlags::Async) || body.kind() != Kind::Block {
        return all_return_values(body, |e| settled_call(project, checker, e, depth + 1));
    }
    if body_throws_to_promise(body) {
        return false;
    }
    let mut guarded = false;
    let unsafe_exit = unhandled_exit(project, checker, body, false, depth, &mut guarded);
    guarded && !unsafe_exit
}

/// An await enters its catch, but a returned promise is adopted after the
/// try has exited. A new rejection from the catch or finally also escapes.
fn unhandled_exit(
    project: &tsrs_compiler::Program,
    checker: &mut Checker,
    node: P<Node>,
    caught: bool,
    depth: usize,
    guarded: &mut bool,
) -> bool {
    if tsrs_ast::is_function_like(node) {
        return false;
    }
    match node.kind() {
        Kind::TryStatement => {
            let block = node.as_try_statement();
            return unhandled_exit(project, checker, block.try_block, caught || block.catch_clause.is_some(), depth, guarded)
                || block.catch_clause.is_some_and(|c| unhandled_exit(project, checker, c, caught, depth, guarded))
                || block.finally_block.is_some_and(|f| unhandled_exit(project, checker, f, caught, depth, guarded));
        }
        Kind::AwaitExpression => {
            let awaited = tsrs_ast::skip_parentheses(node.expression().unwrap());
            if !caught && !settled_call(project, checker, awaited, depth + 1) {
                return true;
            }
            // An unguarded await alone says nothing about other work in this
            // function. Leave those callers to the flow proof.
            *guarded |= caught || tsrs_ast::is_new_expression(awaited);
        }
        Kind::CallExpression if !caught => {
            if let Some(decl) = checker.get_resolved_signature_exported(node).declaration()
                && decl.body().is_some_and(body_throws_to_promise)
                && !tsrs_ast::has_syntactic_modifier(decl, tsrs_ast::ModifierFlags::Async)
            {
                return true;
            }
        }
        Kind::ReturnStatement
            if let Some(e) = node.expression().map(tsrs_ast::skip_parentheses)
                && e.kind() != Kind::AwaitExpression =>
        {
            let ty = checker.get_type_at_location(e);
            if ty.flags().intersects(TypeFlags::Any | TypeFlags::Unknown) {
                return true;
            }
            if utils::is_thenable_type(checker, e, ty) {
                if !settled_call(project, checker, e, depth + 1) {
                    return true;
                }
                *guarded = true;
            }
        }
        _ => {}
    }
    node.for_each_child(&mut |n| unhandled_exit(project, checker, n, caught, depth, guarded))
}

fn returns_existing_promise(project: &tsrs_compiler::Program, checker: &mut Checker, node: P<Node>) -> bool {
    let call = match node.kind() {
        Kind::ExpressionStatement => node.expression().map(tsrs_ast::skip_parentheses).unwrap_or(node),
        _ => node,
    };
    if settled_call(project, checker, call, 0) {
        return true;
    }
    if !tsrs_ast::is_call_expression(call) {
        return false;
    }
    let Some(callee) = call.expression().map(tsrs_ast::skip_parentheses) else { return false };
    let Some(name) = callee.name().map(|n| n.text()) else { return false };
    if matches!(name, "defineProperty" | "defineProperties" | "assign" | "freeze" | "seal" | "preventExtensions" | "setPrototypeOf")
        && builtin(project, checker, callee)
    {
        return call.arguments().first().is_some_and(|&arg| {
            matches!(
                tsrs_ast::skip_parentheses(arg).kind(),
                Kind::Identifier | Kind::PropertyAccessExpression | Kind::ElementAccessExpression | Kind::ThisKeyword
            )
        });
    }
    if name == "splice" && builtin(project, checker, callee) {
        return call.arguments().get(1).is_some_and(|&arg| {
            let arg = tsrs_ast::skip_parentheses(arg);
            arg.kind() == Kind::NumericLiteral && arg.text() == "0"
        });
    }
    false
}

fn builtin(project: &tsrs_compiler::Program, checker: &mut Checker, expr: P<Node>) -> bool {
    checker.get_symbol_at_location_exported(expr).is_some_and(|s| utils::is_symbol_from_default_library(project, s))
}

/// Keep the final explicit arm of a discriminated union. A repeated test of an
/// already excluded literal is still a contradiction.
fn exhaustive_test(checker: &mut Checker, node: P<Node>) -> bool {
    if node.kind() != Kind::BinaryExpression
        || !non_paren_parent(node).is_some_and(|p| matches!(p.kind(), Kind::IfStatement | Kind::ConditionalExpression))
    {
        return false;
    }
    let test = node.as_binary_expression();
    if !matches!(test.operator_token.kind(), Kind::EqualsEqualsEqualsToken | Kind::EqualsEqualsToken) {
        return false;
    }
    let current = checker.get_type_at_location(test.left);
    current.flags().intersects(TypeFlags::Literal)
        && current == checker.get_type_at_location(test.right())
        && checker.get_symbol_at_location_exported(test.left).is_some_and(|s| checker.get_type_of_symbol(s).is_union())
}

fn checks_json_stringify_undefined(project: &tsrs_compiler::Program, checker: &mut Checker, node: P<Node>) -> bool {
    if node.kind() != Kind::BinaryExpression {
        return false;
    }
    let bin = node.as_binary_expression();
    if !matches!(
        bin.operator_token.kind(),
        Kind::EqualsEqualsEqualsToken | Kind::ExclamationEqualsEqualsToken | Kind::EqualsEqualsToken | Kind::ExclamationEqualsToken
    ) {
        return false;
    }
    let undefined = |checker: &mut Checker, n| checker.get_type_at_location(n).flags().intersects(TypeFlags::Undefined);
    let other = if undefined(checker, bin.left) {
        bin.right()
    } else if undefined(checker, bin.right()) {
        bin.left
    } else {
        return false;
    };
    let expr = utils::get_constant_variable_initializer(checker, other).unwrap_or(other);
    if !tsrs_ast::is_call_expression(expr) {
        return false;
    }
    let callee = expr.as_call_expression().expression;
    callee.name().is_some_and(|n| n.text() == "stringify") && builtin(project, checker, callee)
}

fn platform_check(project: &tsrs_compiler::Program, checker: &mut Checker, node: P<Node>) -> bool {
    let subject = match node.kind() {
        Kind::CallExpression | Kind::TypeOfExpression => node.expression().unwrap(),
        Kind::QuestionDotToken => node.parent().and_then(|p| p.expression()).unwrap_or(node),
        _ => node,
    };
    let mut root = subject;
    while tsrs_ast::is_access_expression(root) {
        root = root.expression().unwrap();
    }
    let Some(symbol) = checker.get_symbol_at_location_exported(subject) else { return false };
    if symbol.declarations().iter().any(|&decl| ancestors(decl).any(tsrs_ast::is_global_scope_augmentation)) {
        return true;
    }
    if !tsrs_ast::is_identifier(root) {
        return false;
    }
    let Some(global) = checker.get_symbol_at_location_exported(root) else { return false };
    if !global.declarations().iter().all(|&decl| tsrs_ast::get_source_file_of_node(decl).is_some_and(|f| f.is_declaration_file())) {
        return false;
    }
    [symbol, global].into_iter().any(|s| {
        !s.declarations().is_empty()
            && s.declarations().iter().all(|&decl| {
                tsrs_ast::get_source_file_of_node(decl).is_some_and(|file| {
                    file.is_declaration_file()
                        && (!utils::is_source_file_default_library(project, file)
                            || file
                                .file_name()
                                .rsplit('/')
                                .next()
                                .is_some_and(|name| name.starts_with("lib.dom.") || name.starts_with("lib.webworker.")))
                })
            })
    })
}

fn fluent_thenable(checker: &mut Checker, node: P<Node>) -> bool {
    let ty = checker.get_type_at_location(node);
    union_type_parts(&ty).iter().all(|&part| {
        checker.get_properties_of_type(part).iter().any(|&property| {
            if matches!(property.name(), "then" | "catch" | "finally") {
                return false;
            }
            let method = checker.get_type_of_symbol(property);
            !checker.get_signatures_of_type(method, SignatureKind::Call).is_empty()
        })
    })
}

fn observable_read(project: &tsrs_compiler::Program, checker: &mut Checker, node: P<Node>) -> bool {
    let Some(mut member) = node.expression().map(tsrs_ast::skip_parentheses) else { return false };
    if tsrs_ast::is_call_expression(member) {
        member = member.expression().unwrap();
    }
    if member.kind() != Kind::PropertyAccessExpression {
        return false;
    }
    match member.name().unwrap().text() {
        "offsetWidth"
        | "offsetHeight"
        | "clientWidth"
        | "clientHeight"
        | "scrollTop"
        | "scrollLeft"
        | "scrollWidth"
        | "scrollHeight"
        | "getBoundingClientRect" => builtin(project, checker, member),
        "lastError" => checker.get_symbol_at_location_exported(member).is_some_and(|s| {
            s.declarations().iter().any(|&decl| {
                tsrs_ast::get_source_file_of_node(decl).is_some_and(|f| f.is_declaration_file())
                    && ancestors(decl).any(|n| n.kind() == Kind::ModuleDeclaration && n.name().is_some_and(|name| name.text() == "runtime"))
            })
        }),
        _ => false,
    }
}

fn non_paren_parent(node: P<Node>) -> Option<P<Node>> {
    ancestors(node).skip(1).find(|n| n.kind() != Kind::ParenthesizedExpression)
}

fn meaningful_parameter(checker: &mut Checker, owner: P<Node>, parameter: P<Node>) -> bool {
    let Some(parameter) = ancestors(parameter).find(|p| p.kind() == Kind::TypeParameter) else { return false };
    let Some(symbol) = parameter.name().and_then(|n| checker.get_symbol_at_location_exported(n)) else { return false };
    fn references(checker: &mut Checker, node: P<Node>, symbol: P<tsrs_ast::Symbol>) -> bool {
        tsrs_ast::is_identifier(node) && checker.get_symbol_at_location_exported(node) == Some(symbol)
            || node.for_each_child(&mut |n| references(checker, n, symbol))
    }
    if owner.type_parameters().iter().any(|&other| {
        if other == parameter {
            return false;
        }
        other.as_type_parameter_declaration().constraint().is_some_and(|c| references(checker, c, symbol))
            || parameter.as_type_parameter_declaration().constraint().is_some_and(|c| {
                other.name().and_then(|n| checker.get_symbol_at_location_exported(n)).is_some_and(|s| references(checker, c, s))
            })
    }) {
        return true;
    }
    if !tsrs_ast::is_function_like(owner) {
        return false;
    }
    let Some(file) = tsrs_ast::get_source_file_of_node(owner) else { return false };
    let exported = exported_function(checker, file, owner);
    if owner.type_node().is_some_and(|t| references(checker, t, symbol)) {
        // A caller choosing the result of parse<T>(raw: string): T is still making a cast.
        return exported && owner.body().is_none();
    }
    if exported && owner.type_node().is_none() {
        return true;
    }
    if !owner.parameters().iter().any(|&p| references(checker, p, symbol)) {
        return false;
    }
    if exported && owner.type_node().is_some_and(|t| t.kind() == Kind::VoidKeyword) {
        return true;
    }
    let Some(name) = owner.name().or_else(|| owner.parent().filter(|&p| tsrs_ast::is_variable_declaration(p)).and_then(|p| p.name()))
    else {
        return false;
    };
    let Some(callee) = checker.get_symbol_at_location_exported(name) else { return false };
    checker.get_references_to_symbol_in_file(file, callee).into_iter().any(|reference| {
        non_paren_parent(reference).is_some_and(|call| {
            tsrs_ast::is_call_expression(call)
                && !call.type_arguments().is_empty()
                && call.expression().map(tsrs_ast::skip_parentheses) == Some(reference)
        })
    })
}

/// Removing an alias removes every arm, even if only one literal is covered.
fn partially_covered_alias(checker: &mut Checker, owner: P<Node>, member: P<Node>) -> bool {
    let Some(member) = ancestors(member).find(|n| n.parent() == Some(owner)) else {
        return false;
    };
    if owner.kind() != Kind::UnionType || member.kind() != Kind::TypeReference {
        return false;
    }
    let ty = checker.get_type_from_type_node_exported(member);
    ty.is_union()
        && ty.types().iter().any(|&part| {
            !owner.as_union_type_node().types().nodes().iter().any(|&other| {
                if other == member {
                    return false;
                }
                let target = checker.get_type_from_type_node_exported(other);
                checker.is_type_assignable_to(part, target)
            })
        })
}

fn intentional_arguments(project: &tsrs_compiler::Program, checker: &mut Checker, node: P<Node>) -> bool {
    if node.kind() == Kind::NewExpression
        && node
            .expression()
            .is_some_and(|e| tsrs_ast::is_identifier(e) && matches!(e.text(), "WeakMap" | "WeakSet") && builtin(project, checker, e))
    {
        return true;
    }
    fn nested(node: P<Node>) -> bool {
        tsrs_ast::has_type_arguments(node) && !node.type_arguments().is_empty() || node.for_each_child(&mut nested)
    }
    if matches!(node.kind(), Kind::CallExpression | Kind::NewExpression)
        && (node.type_arguments().iter().any(|&arg| nested(arg))
            || checker.get_contextual_type_exported(node, ContextFlags::None).is_some())
    {
        return true;
    }
    node.type_arguments().last().is_some_and(|&arg| {
        arg.kind() == Kind::ConditionalType || checker.get_type_from_type_node_exported(arg).flags().intersects(TypeFlags::Conditional)
    })
}

fn tty_conversion(node: P<Node>) -> bool {
    let arg = match node.kind() {
        Kind::CallExpression => node.arguments().first().copied(),
        Kind::PrefixUnaryExpression => Some(node.as_prefix_unary_expression().operand),
        _ => None,
    };
    fn tty(expr: P<Node>) -> bool {
        let expr = tsrs_ast::skip_parentheses(expr);
        match expr.kind() {
            Kind::PropertyAccessExpression => expr.name().unwrap().text() == "isTTY",
            Kind::PrefixUnaryExpression => {
                let unary = expr.as_prefix_unary_expression();
                unary.operator == Kind::ExclamationToken && tty(unary.operand)
            }
            Kind::BinaryExpression => {
                let b = expr.as_binary_expression();
                matches!(b.operator_token.kind(), Kind::AmpersandAmpersandToken | Kind::BarBarToken) && (tty(b.left) || tty(b.right()))
            }
            _ => false,
        }
    }
    arg.is_some_and(tty)
}

fn object_branch_exited(checker: &mut Checker, value: P<Node>, bindings: &Bindings) -> bool {
    if !tsrs_ast::is_identifier(value) {
        return false;
    }
    let Some(decl) = checker.get_symbol_at_location_exported(value).and_then(|s| s.value_declaration()) else { return false };
    for block in ancestors(value).take_while(|&n| !tsrs_ast::is_function_like(n)).filter(|n| n.kind() == Kind::Block) {
        for &stmt in block.statements().iter().take_while(|s| s.end() <= value.pos()) {
            if stmt.kind() != Kind::IfStatement {
                continue;
            }
            let branch = stmt.as_if_statement();
            let test = tsrs_ast::skip_parentheses(branch.expression);
            if test.kind() != Kind::BinaryExpression {
                continue;
            }
            let binary = test.as_binary_expression();
            if binary.operator_token.kind() == Kind::EqualsEqualsEqualsToken
                && binary.left.kind() == Kind::TypeOfExpression
                && binary.right().kind() == Kind::StringLiteral
                && binary.right().text() == "object"
                && let Some(subject) = binary.left.expression().map(tsrs_ast::skip_parentheses)
                && tsrs_ast::is_identifier(subject)
                && bindings.unchanged(subject, decl)
                && bindings.unchanged(value, decl)
                && terminates(checker, branch.then_statement)
            {
                return true;
            }
        }
    }
    false
}

fn uncertain_boolean(project: &tsrs_compiler::Program, checker: &mut Checker, node: P<Node>) -> bool {
    let comparison = node.as_binary_expression();
    let value = if matches!(comparison.left.kind(), Kind::TrueKeyword | Kind::FalseKeyword) { comparison.right() } else { comparison.left };
    let value = tsrs_ast::skip_parentheses(value);
    tsrs_ast::is_optional_chain(value)
        || union_type_parts(&checker.get_type_at_location(value)).iter().any(|t| !t.flags().intersects(TypeFlags::BooleanLike))
        || checker.get_symbol_at_location_exported(value).is_some_and(|s| s.flags().intersects(SymbolFlags::Optional))
        || (tsrs_ast::is_access_expression(value)
            && (platform_check(project, checker, value)
                || value.expression().is_some_and(|e| {
                    tsrs_ast::is_identifier(e) && e.text() == "globalThis"
                        || checker.get_type_at_location(e).flags().intersects(TypeFlags::Any | TypeFlags::Unknown)
                })))
}

/// `x === null || x.last === null`: where `x` is missing, `x?.last` is `undefined`, and the rest of the test
/// no longer holds as the test of `x` did.
fn chain_answers_otherwise(expr: P<Node>) -> bool {
    let expr = tsrs_ast::skip_parentheses(expr);
    if expr.kind() != Kind::BinaryExpression {
        return false;
    }
    let b = expr.as_binary_expression();
    let either = match b.operator_token.kind() {
        Kind::BarBarToken => true,
        Kind::AmpersandAmpersandToken => false,
        _ => return false,
    };
    /// Whether the test holds for `undefined` in place of what it reads through the chain.
    fn holds_for_undefined(test: P<Node>) -> Option<bool> {
        let test = tsrs_ast::skip_parentheses(test);
        match test.kind() {
            Kind::PrefixUnaryExpression if test.as_prefix_unary_expression().operator == Kind::ExclamationToken => {
                holds_for_undefined(test.as_prefix_unary_expression().operand).map(|holds| !holds)
            }
            Kind::PropertyAccessExpression | Kind::ElementAccessExpression | Kind::CallExpression => Some(false),
            Kind::BinaryExpression => {
                let b = test.as_binary_expression();
                let nullish = |n: P<Node>| n.kind() == Kind::NullKeyword;
                let undefined = |n: P<Node>| tsrs_ast::is_identifier(n) && n.text() == "undefined";
                let right = tsrs_ast::skip_parentheses(b.right());
                match b.operator_token.kind() {
                    Kind::EqualsEqualsEqualsToken => Some(undefined(right)),
                    Kind::EqualsEqualsToken => Some(undefined(right) || nullish(right)),
                    Kind::ExclamationEqualsEqualsToken => Some(!undefined(right)),
                    Kind::ExclamationEqualsToken => Some(!undefined(right) && !nullish(right)),
                    _ => None,
                }
            }
            _ => None,
        }
    }
    // In a longer chain only its last test is of the whole path.
    holds_for_undefined(b.right()).is_some_and(|holds| holds != either)
}

fn explicit_guard(expr: P<Node>) -> bool {
    let expr = tsrs_ast::skip_parentheses(expr);
    if expr.kind() == Kind::PrefixUnaryExpression {
        return expr.as_prefix_unary_expression().operator == Kind::ExclamationToken;
    }
    if expr.kind() != Kind::BinaryExpression {
        return false;
    }
    let b = expr.as_binary_expression();
    match b.operator_token.kind() {
        Kind::AmpersandAmpersandToken | Kind::BarBarToken => explicit_guard(b.left) || explicit_guard(b.right()),
        Kind::ExclamationEqualsEqualsToken => [b.left, b.right()].iter().any(|&n| tsrs_ast::is_identifier(n) && n.text() == "undefined"),
        _ => false,
    }
}

fn requires_boolean(checker: &mut Checker, expr: P<Node>) -> bool {
    if checker.get_contextual_type_exported(expr, ContextFlags::None).is_some_and(|ty| ty == checker.get_boolean_type()) {
        return true;
    }
    let Some(parent) = ancestors(expr).skip(1).find(|n| n.kind() != Kind::ParenthesizedExpression) else { return false };
    if !matches!(parent.kind(), Kind::ReturnStatement | Kind::ArrowFunction) {
        return false;
    }
    let Some(function) = ancestors(parent).find(|&n| tsrs_ast::is_function_like(n)) else { return false };
    function.type_node().is_some_and(tsrs_ast::is_type_predicate_node)
        || return_contracts(checker, function).contains(&checker.get_boolean_type())
}

#[derive(Default)]
struct FileContracts {
    package: Option<String>,
    public: BTreeSet<String>,
    receiver_free: BTreeSet<u32>,
    receiver_methods: BTreeMap<String, BTreeSet<String>>,
}

impl FileContracts {
    fn collect(program: &Program, file: FileId) -> Self {
        let facts = &program.files[file];
        let package = program.workspace.package_of(&facts.path).map(|p| p.dir.clone());
        let public = facts
            .exports
            .iter()
            .enumerate()
            .filter(|(index, _)| program.referrers.get(&(file, *index)).is_some_and(|refs| refs.iter().any(|r| r.interface)))
            .map(|(_, e)| e.name.clone())
            .collect();
        let receiver_free = facts
            .functions
            .iter()
            .zip(&facts.flows)
            .filter_map(|(f, flow)| {
                use crate::model::Term;
                f.class.as_ref()?;
                let flow = flow.as_ref()?;
                let this = flow.this();
                let uses = flow.ops.iter().any(|op| op.uses().contains(&this))
                    || flow
                        .blocks
                        .iter()
                        .any(|b| matches!(b.term,Term::Return(Some(l)) | Term::Throw(l) | Term::Branch{on:l,..} if l==this));
                (!flow.opaque && !uses).then_some(f.span.end)
            })
            .collect();
        Self { package, public, receiver_free, receiver_methods: BTreeMap::new() }
    }
}

impl Checks {
    fn internal_api(&self, checker: &mut Checker, file: P<SourceFile>, node: P<Node>) -> bool {
        if node.parent().is_some_and(|p| {
            matches!(p.kind(), Kind::PropertyAssignment | Kind::PropertyDeclaration | Kind::MethodDeclaration) && p.name() == Some(node)
        }) {
            return true;
        }
        let Some(package) = self.contracts.get(file.file_name()).and_then(|c| c.package.as_deref()) else { return false };
        let Some(symbol) = checker.get_symbol_at_location_exported(node) else { return false };
        let symbol = checker.skip_alias(symbol);
        !symbol.declarations().is_empty()
            && symbol.declarations().iter().all(|&decl| {
                let Some(source) = tsrs_ast::get_source_file_of_node(decl) else { return false };
                let Some(contract) = self.contracts.get(source.file_name()) else {
                    return false;
                };
                if contract.package.as_deref() != Some(package) {
                    return false;
                }
                let Some(module) = source.symbol() else {
                    return false;
                };
                let exports = checker.get_exports_of_module_exported(module);
                ancestors(decl)
                    .filter_map(|n| n.symbol())
                    .any(|owner| exports.iter().any(|&value| contract.public.contains(value.name()) && checker.skip_alias(value) == owner))
            })
    }
}

fn needed_assertion(project: &tsrs_compiler::Program, checker: &mut Checker, node: P<Node>) -> bool {
    let Some(expr) = node.expression().map(tsrs_ast::skip_parentheses) else { return false };
    // A second tsconfig can enable noUncheckedIndexedAccess for the same source.
    if node.kind() == Kind::NonNullExpression && expr.kind() == Kind::ElementAccessExpression {
        return true;
    }
    if tsrs_ast::is_assertion_expression(node) {
        if tsrs_ast::is_assertion_expression(expr) || node.parent().is_some_and(tsrs_ast::is_assertion_expression) {
            return true;
        }
        // Literal assertions can set the type of mutable fields inferred by a generic call.
        if matches!(expr.kind(), Kind::ArrayLiteralExpression | Kind::ObjectLiteralExpression)
            || non_paren_parent(node).is_some_and(|p| match p.kind() {
                Kind::BindingElement => true,
                Kind::Parameter => p.type_node().is_none(),
                Kind::VariableDeclaration => p.type_node().is_none() && tsrs_ast::is_let(p),
                Kind::PropertyAssignment => {
                    matches!(
                        expr.kind(),
                        Kind::TrueKeyword | Kind::FalseKeyword | Kind::NullKeyword | Kind::StringLiteral | Kind::NumericLiteral
                    ) || tsrs_ast::is_identifier(expr) && expr.text() == "undefined"
                }
                _ => false,
            })
            || expr.kind() == Kind::FalseKeyword
                && node.type_node().is_some_and(|t| t.kind() == Kind::BooleanKeyword)
                && inside_runtime_assert(checker, node)
        {
            return true;
        }
        let call = if expr.kind() == Kind::AwaitExpression { expr.expression().unwrap() } else { expr };
        if tsrs_ast::is_call_expression(call)
            && call.expression().and_then(|n| n.name()).is_some_and(|name| name.text() == "json")
            && checker.get_resolved_signature_exported(call).declaration().is_some_and(|d| d.type_parameters().is_empty())
            && checker.get_type_at_location(expr).flags().intersects(TypeFlags::Any | TypeFlags::Unknown)
        {
            return true;
        }
    }
    let options = project.options();
    if options.no_unchecked_indexed_access.is_true() && expr.kind() == Kind::ElementAccessExpression {
        let object = checker.get_type_at_location(expr.expression().unwrap());
        let key = checker.get_type_at_location(expr.as_element_access_expression().argument_expression);
        if !object.is_tuple_type()
            && checker.get_index_infos_of_type(object).iter().any(|index| checker.is_type_assignable_to(key, index.key_type()))
        {
            return true;
        }
    }
    options.exact_optional_property_types.is_true()
        && checker.get_symbol_at_location_exported(expr).is_some_and(|s| s.flags().intersects(SymbolFlags::Optional))
        && union_type_parts(&checker.get_type_at_location(expr)).iter().any(|t| t.flags().intersects(TypeFlags::Undefined))
}

fn receiver_independent(project: &tsrs_compiler::Program, checker: &mut Checker, node: P<Node>, checks: &Checks) -> bool {
    let receiver = match node.kind() {
        Kind::PropertyAccessExpression => node.expression(),
        Kind::Identifier => ancestors(node)
            .find(|n| n.kind() == Kind::ObjectBindingPattern)
            .and_then(|p| p.parent())
            .filter(|d| matches!(d.kind(), Kind::Parameter | Kind::VariableDeclaration | Kind::BindingElement))
            .and_then(|d| d.initializer().or_else(|| d.name())),
        _ => None,
    };
    let Some(receiver) = receiver else { return false };
    let Some(name) = (if tsrs_ast::is_identifier(node) { Some(node) } else { node.name() }) else { return false };
    if !matches!(name.kind(), Kind::Identifier | Kind::StringLiteral | Kind::PrivateIdentifier) {
        return false;
    }
    let ty = checker.get_type_at_location(receiver);
    let solid = checker.get_non_nullable_type(ty);
    union_type_parts(&solid).iter().all(|&arm| {
        if arm.symbol().is_some_and(|s| s.flags().intersects(SymbolFlags::Module)) {
            return true;
        }
        let Some(symbol) = checker.get_property_of_type(arm, name.text()) else { return false };
        let method = checker.get_type_of_symbol(symbol);
        let calls = checker.get_signatures_of_type(method, SignatureKind::Call);
        if !calls.is_empty()
            && calls
                .iter()
                .all(|sig| sig.this_parameter().is_some_and(|p| checker.get_type_of_symbol(p).flags().intersects(TypeFlags::Void)))
        {
            return true;
        }
        let Some(decl) = symbol.value_declaration() else { return false };
        if decl.kind() == Kind::MethodSignature && !utils::is_symbol_from_default_library(project, symbol) {
            let contract = tsrs_ast::get_source_file_of_node(decl).and_then(|f| checks.contracts.get(f.file_name()));
            let interface = decl.parent().and_then(|p| p.name());
            return calls
                .iter()
                .all(|sig| sig.this_parameter().is_none_or(|p| checker.get_type_of_symbol(p).flags().intersects(TypeFlags::Void)))
                && !interface.and_then(|i| contract?.receiver_methods.get(i.text())).is_some_and(|m| m.contains(name.text()));
        }
        if decl.kind() == Kind::PropertySignature {
            return calls.iter().all(|sig| sig.this_parameter().is_none());
        }
        let implementation = match decl.kind() {
            Kind::PropertyAssignment | Kind::PropertyDeclaration => decl.initializer().unwrap_or(decl),
            _ => decl,
        };
        let Some(body) = implementation.body() else { return false };
        let Some(file) = tsrs_ast::get_source_file_of_node(decl) else { return false };
        let class_member = decl.parent().is_some_and(tsrs_ast::is_class_like);
        (!class_member
            || checks
                .contracts
                .get(file.file_name())
                .is_some_and(|c| body.end().source_offset().is_some_and(|end| c.receiver_free.contains(&end))))
            && !uses_receiver(body)
    })
}

fn uses_receiver(node: P<Node>) -> bool {
    matches!(node.kind(), Kind::ThisKeyword | Kind::SuperKeyword)
        || (!tsrs_ast::is_function_like(node) || tsrs_ast::is_arrow_function(node)) && node.for_each_child(&mut uses_receiver)
}

/// With no ambient Node declarations the type of the first parameter is lost.
/// Require a last-argument callback of a Node import, with a separate result
/// parameter and an explicit failure branch on this exact binding.
fn node_failure_arm(checker: &mut Checker, handler: P<Node>, callback: P<Node>, value: P<Node>) -> bool {
    if handler.arguments().last() != Some(&callback) || callback.parameters().len() < 2 {
        return false;
    }
    let Some(mut callee) = handler.expression() else { return false };
    if !is_error(checker.get_type_at_location(callee)) {
        return false;
    }
    while tsrs_ast::is_access_expression(callee) {
        callee = callee.expression().unwrap();
    }
    let Some(symbol) = checker.get_symbol_at_location_exported(callee) else { return false };
    if !symbol.declarations().iter().any(|&declaration| {
        ancestors(declaration).find(|&n| tsrs_ast::is_import_declaration(n)).is_some_and(|import| {
            let spec = import.as_import_declaration().module_specifier;
            spec.kind() == Kind::StringLiteral && spec.text().starts_with("node:")
        })
    }) {
        return false;
    }
    let Some(error) = checker.get_symbol_at_location_exported(value) else { return false };
    ancestors(value).take_while(|&n| n != callback).any(|branch| {
        let Some(test) = branch.parent().filter(|n| n.kind() == Kind::IfStatement) else { return false };
        let test = test.as_if_statement();
        test.then_statement == branch && checker.get_symbol_at_location_exported(test.expression) == Some(error)
    })
}

/// Last words of a name for what a `catch` caught.
const CAUGHT_NOUNS: &[&str] = &["error", "err", "reason", "cause", "failure", "exception"];

/// `this.lastError` or `error`, declared `unknown`, as what a `catch` caught is: it passes on what failed.
fn kept_error(checker: &mut Checker, value: P<Node>) -> bool {
    let name = if tsrs_ast::is_access_expression(value) {
        utils::get_static_member_access_value(checker, value)
    } else {
        tsrs_ast::is_identifier(value).then(|| value.text().to_string())
    };
    let Some(name) = name else { return false };
    super::local::words(&name).last().is_some_and(|last| CAUGHT_NOUNS.contains(&last.as_str()))
        && checker.get_type_at_location(value).flags().intersects(TypeFlags::Unknown)
}

fn rejects_caught(project: &tsrs_compiler::Program, checker: &mut Checker, call: P<Node>, bindings: &Bindings) -> bool {
    let Some(&arg) = call.arguments().first() else { return false };
    let mut value = tsrs_ast::skip_parentheses(arg);
    if kept_error(checker, value) {
        return true;
    }
    let mut seen = std::collections::HashSet::new();
    while tsrs_ast::is_identifier(value) && seen.insert(value) {
        let Some(symbol) = checker.get_symbol_at_location_exported(value) else { return false };
        let Some(decl) = symbol.value_declaration() else { return false };
        if !bindings.unchanged(value, decl) {
            return false;
        }
        if decl.parent().is_some_and(|p| p.kind() == Kind::CatchClause) {
            return true;
        }
        if decl.kind() == Kind::Parameter {
            let Some(function) = decl.parent() else { return false };
            if function.parameters().first() != Some(&decl) {
                return false;
            }
            let Some(handler) = function.parent().filter(|&p| tsrs_ast::is_call_expression(p)) else { return false };
            let Some(callee) = handler.expression() else { return false };
            let position = handler.arguments().iter().position(|&a| a == function);
            if matches!(
                (utils::get_static_member_access_value(checker, callee).as_deref(), position),
                (Some("catch"), Some(0)) | (Some("then"), Some(1))
            ) && tsrs_ast::is_access_expression(callee)
                && callee.expression().is_some_and(|receiver| {
                    let ty = checker.get_type_at_location(receiver);
                    checker.get_promised_type_of_promise(ty).is_some()
                })
            {
                return true;
            }
            let ty = checker.get_type_of_symbol(symbol);
            let error = checker.get_non_nullable_type(ty);
            let error_event = decl.type_node().is_none()
                && position == Some(1)
                && matches!(utils::get_static_member_access_value(checker, callee).as_deref(), Some("on" | "once" | "addEventListener"))
                && handler.arguments().first().is_some_and(|&a| a.kind() == Kind::StringLiteral && a.text() == "error")
                && is_error(checker.get_type_at_location(callee));
            return position.is_some()
                && (utils::is_builtin_symbol_like(project, checker, error, &["Error"])
                    || error_event
                    || decl.type_node().is_none() && node_failure_arm(checker, handler, function, value));
        }
        if !tsrs_ast::is_variable_declaration(decl) {
            return false;
        }
        let Some(init) = decl.initializer() else { return false };
        value = tsrs_ast::skip_parentheses(init);
    }
    false
}

fn mutation_before(node: P<Node>, iteration: P<Node>) -> bool {
    if node == iteration || node.pos() >= iteration.end() {
        return false;
    }
    if node.end() <= iteration.pos() {
        return may_change_elements(node);
    }
    node.for_each_child(&mut |n| mutation_before(n, iteration))
}

fn may_change_elements(node: P<Node>) -> bool {
    matches!(
        node.kind(),
        Kind::CallExpression | Kind::NewExpression | Kind::AwaitExpression | Kind::YieldExpression | Kind::DeleteExpression
    ) || tsrs_ast::is_assignment_expression(node, true)
        || tsrs_ast::is_identifier(node) && tsrs_ast::is_write_access(node)
        || node.for_each_child(&mut may_change_elements)
}

fn excluded_by_includes(project: &tsrs_compiler::Program, checker: &mut Checker, spread: P<Node>) -> bool {
    if spread.kind() != Kind::SpreadElement {
        return false;
    }
    let Some(element) = spread.expression().filter(|&e| tsrs_ast::is_identifier(e)) else { return false };
    let Some(symbol) = checker.get_symbol_at_location_exported(element) else { return false };
    let Some(decl) = symbol.value_declaration() else { return false };
    let Some(file) = tsrs_ast::get_source_file_of_node(element) else { return false };
    if checker.get_references_to_symbol_in_file(file, symbol).into_iter().any(|r| r.pos() < element.pos() && tsrs_ast::is_write_access(r)) {
        return false;
    }
    let (iteration, array) = if decl.kind() == Kind::Parameter {
        let Some(callback) = decl.parent().filter(|f| f.parameters().first() == Some(&decl)) else { return false };
        if tsrs_ast::get_containing_function(element) != Some(callback) {
            return false;
        }
        let Some(call) = callback.parent().filter(|&p| tsrs_ast::is_call_expression(p) && p.arguments().first() == Some(&callback)) else {
            return false;
        };
        let Some(method) = call.expression().filter(|&m| tsrs_ast::is_access_expression(m) && builtin(project, checker, m)) else {
            return false;
        };
        if !matches!(
            utils::get_static_member_access_value(checker, method).as_deref(),
            Some("map" | "flatMap" | "forEach" | "filter" | "some" | "every" | "find")
        ) {
            return false;
        }
        (call, method.expression())
    } else {
        let Some(loop_node) = decl.parent().and_then(|p| p.parent()).filter(|p| p.kind() == Kind::ForOfStatement) else { return false };
        (loop_node, loop_node.expression())
    };
    let Some(array) = array.filter(|&e| tsrs_ast::is_identifier(e)) else { return false };
    let Some(binding) = checker.get_symbol_at_location_exported(array) else { return false };
    let array_type = checker.get_type_at_location(array);
    if !union_type_parts(&array_type).iter().all(|&t| checker.is_array_or_tuple_type(t)) {
        return false;
    }
    let ty = checker.get_type_at_location(element);
    let mut strings = Vec::new();
    for &part in union_type_parts(&ty) {
        if !part.flags().intersects(TypeFlags::StringLike) {
            continue;
        }
        if !part.flags().intersects(TypeFlags::StringLiteral) {
            return false;
        }
        let Some(tsrs_checker::LiteralValue::String(value)) = part.as_literal_type().value() else { return false };
        strings.push(value);
    }
    if strings.is_empty() {
        return false;
    }
    let Some(block) = ancestors(iteration).take_while(|&n| !tsrs_ast::is_function_like(n)).find(|n| n.kind() == Kind::Block) else {
        return false;
    };
    for &stmt in block.statements().iter().rev().filter(|s| s.end() <= iteration.pos()) {
        if stmt.kind() != Kind::IfStatement {
            if may_change_elements(stmt) {
                break;
            }
            continue;
        }
        let guard = stmt.as_if_statement();
        let test = guard.expression;
        if !tsrs_ast::is_call_expression(test) || guard.else_statement.is_some() || !terminates(checker, guard.then_statement) {
            break;
        }
        let Some(method) = test.expression() else { break };
        if test.arguments().len() != 1
            || !tsrs_ast::is_access_expression(method)
            || !builtin(project, checker, method)
            || utils::get_static_member_access_value(checker, method).as_deref() != Some("includes")
            || method.expression().and_then(|obj| checker.get_symbol_at_location_exported(obj)) != Some(binding)
        {
            break;
        }
        let Some(literal) = utils::get_static_string_value(checker, test.arguments()[0]) else { break };
        strings.retain(|&s| s != literal);
        if strings.is_empty() {
            return !block.statements().iter().any(|&statement| {
                statement.pos() <= iteration.pos() && iteration.end() <= statement.end() && mutation_before(statement, iteration)
            });
        }
    }
    false
}

fn build_finding(
    rule: &'static Rule,
    path: &RepoPath,
    lines: &LineIndex,
    semantic: &Semantic,
    node: Option<NodeId>,
    frame: &Frame,
    (message, trace): (String, Vec<TraceStep>),
) -> Finding {
    let range = frame.range.unwrap_or(Range { pos: 0, end: 0 });
    let (anchor, content) = match node {
        Some(node) => (fingerprint::anchor(semantic, node), fingerprint::content(semantic, node)),
        None => (MODULE_ANCHOR.to_string(), 0),
    };
    Finding {
        rule: RuleId::of(rule),
        path: path.clone(),
        span: lines.span(range.pos, range.end),
        anchor,
        content,
        measure: 1,
        message,
        witness: frame
            .labeled_ranges
            .iter()
            .map(|l| Witness { path: path.clone(), span: lines.span(l.range.pos, l.range.end), note: l.label.clone() })
            .collect(),
        evidence: Default::default(),
        trace,
    }
}

fn prepare_saved(frames: &[Frame], snapshot: &Snapshot, root: &str) -> PreparedFrames {
    let mut missing = BTreeSet::new();
    let mut by_file: BTreeMap<RepoPath, Vec<(&'static Rule, usize)>> = BTreeMap::new();
    for (index, frame) in frames.iter().enumerate() {
        let Some(path) = frame.file_path.as_deref().and_then(|p| p.strip_prefix(root)?.strip_prefix('/')) else { continue };
        match frame.rule.as_deref().and_then(slopzero_rule) {
            Some(rule) => by_file.entry(RepoPath::new(path)).or_default().push((rule, index)),
            None if MISSING_TYPES.contains(&frame.message.id.as_str()) => _ = missing.insert(RepoPath::new(path)),
            None => {}
        }
    }
    let entries: Vec<_> = by_file.into_iter().collect();
    let files: BTreeMap<RepoPath, PreparedFile> = entries
        .into_par_iter()
        .map(|(path, indices)| {
            let mut active = indices.clone();
            let blind: Vec<&Rule> =
                active.iter().filter(|(_, i)| frames[*i].message.id == NO_STRICT_NULL_CHECKS).map(|(rule, _)| *rule).collect();
            active.retain(|(rule, _)| !blind.iter().any(|r| std::ptr::eq(*r, *rule)));
            if SourceType::from_path(path.as_str()).is_ok_and(|t| t.is_javascript()) {
                active.retain(|(rule, _)| !NEED_ANNOTATIONS.iter().any(|r| std::ptr::eq(*r, *rule)));
            }
            if active.is_empty() {
                return (path, PreparedFile::Ready(Vec::new()));
            }
            if active.iter().any(|&(rule, _)| needs_program(rule)) {
                return (path, PreparedFile::NeedsProgram(indices));
            }
            let Some(text) = snapshot.text(&path) else {
                return (path, PreparedFile::Ready(Vec::new()));
            };
            let allocator = Allocator::default();
            let source_type = SourceType::from_path(path.as_str()).unwrap_or_default();
            let parsed = Parser::new(&allocator, text, source_type).parse();
            let semantic = SemanticBuilder::new().with_build_nodes(true).build(&parsed.program).semantic;
            let lines = LineIndex::new(text);
            let mut out = Vec::with_capacity(active.len());
            for (rule, i) in active {
                let frame = &frames[i];
                let range = frame.range.unwrap_or(Range { pos: 0, end: 0 });
                let node = innermost(&semantic, range);
                if local_filter_drop(rule, &semantic, node) {
                    continue;
                }
                let finding = build_finding(rule, &path, &lines, &semantic, node, frame, (frame.message.description.clone(), Vec::new()));
                out.push((rule, finding));
            }
            (path, PreparedFile::Ready(out))
        })
        .collect();
    PreparedFrames { missing: missing.into_iter().collect(), files }
}

fn collect_raw_frames<'a>(frames: &'a [Frame], root: &str, target: &RepoPath) -> Vec<(&'static Rule, &'a Frame)> {
    frames
        .iter()
        .filter_map(|frame| {
            let path = frame.file_path.as_deref().and_then(|p| p.strip_prefix(root)?.strip_prefix('/'))?;
            if path != target.as_str() {
                return None;
            }
            Some((slopzero_rule(frame.rule.as_deref()?)?, frame))
        })
        .collect()
}

fn filter_file(
    program: &Program,
    snapshot: &Snapshot,
    after_facts: Option<&BTreeMap<FileId, &crate::model::FileFacts>>,
    partial: &[bool],
    path: RepoPath,
    mut frames: Vec<(&'static Rule, &Frame)>,
) -> Vec<Finding> {
    let blind: Vec<&Rule> = frames.iter().filter(|(_, frame)| frame.message.id == NO_STRICT_NULL_CHECKS).map(|(rule, _)| *rule).collect();
    frames.retain(|(rule, _)| !blind.iter().any(|r| std::ptr::eq(*r, *rule)));
    let file = program.file(&path);
    if file.is_some_and(|file| partial[file]) {
        frames.retain(|(rule, _)| !NEED_EVERY_TYPE.iter().any(|r| std::ptr::eq(*r, *rule)));
    }
    if SourceType::from_path(path.as_str()).is_ok_and(|t| t.is_javascript()) {
        frames.retain(|(rule, _)| !NEED_ANNOTATIONS.iter().any(|r| std::ptr::eq(*r, *rule)));
    }
    if frames.is_empty() {
        return Vec::new();
    }
    let Some(text) = snapshot.text(&path) else { return Vec::new() };
    let allocator = Allocator::default();
    let source_type = SourceType::from_path(path.as_str()).unwrap_or_default();
    let parsed = Parser::new(&allocator, text, source_type).parse();
    let semantic = SemanticBuilder::new().with_build_nodes(true).build(&parsed.program).semantic;
    let lines = LineIndex::new(text);
    let mut findings = Vec::with_capacity(frames.len());
    for (rule, frame) in frames {
        let range = frame.range.unwrap_or(Range { pos: 0, end: 0 });
        if std::ptr::eq(rule, &FILTER_FIRST)
            && !file.is_some_and(|file| {
                let facts = after_facts.and_then(|m| m.get(&file).copied()).unwrap_or(&program.files[file]);
                facts
                    .rewrites
                    .get(&(range.pos, range.end))
                    .is_some_and(|pass| pass.usage == crate::model::ArrayUse::Find && crate::flow::arrays::equivalent(program, file, pass))
            })
        {
            continue;
        }
        let node = innermost(&semantic, range);
        if std::ptr::eq(rule, &UNNECESSARY_CONDITION)
            && node.is_some_and(|n| file.is_none_or(|file| narrowing::blind_spot(program, file, &semantic, n, &frame.message.id)))
        {
            continue;
        }
        if let (Some(file), Some(node)) = (file, node)
            && program_filter_drop(program, file, &semantic, node, rule, frame, &lines)
        {
            continue;
        }
        if local_filter_drop(rule, &semantic, node) {
            continue;
        }
        let (message, trace) = if std::ptr::eq(rule, &FLOATING_PROMISE) {
            (floating_message(&semantic, range, &frame.message.id), Vec::new())
        } else {
            (frame.message.description.clone(), Vec::new())
        };
        findings.push(build_finding(rule, &path, &lines, &semantic, node, frame, (message, trace)));
    }
    findings
}

/// Rule diagnostics as findings; the checker's own messages about the code's types are left to `tsc`.
fn findings_on(
    program: &Program,
    snapshot: &Snapshot,
    root: &str,
    saved: Vec<Arc<Saved>>,
    after_facts: Option<&BTreeMap<FileId, &crate::model::FileFacts>>,
) -> Result<Vec<Finding>, String> {
    saved.par_iter().for_each(|project| {
        project.prepared.get_or_init(|| prepare_saved(&project.answers.frames, snapshot, root));
    });
    let mut missing = BTreeSet::new();
    let mut by_file: BTreeMap<RepoPath, FileWork<'_>> = BTreeMap::new();
    for (project_idx, project) in saved.iter().enumerate() {
        let prepared = project.prepared.get().expect("initialized above");
        missing.extend(prepared.missing.iter().cloned());
        for (path, entry) in &prepared.files {
            match by_file.entry(path.clone()) {
                std::collections::btree_map::Entry::Vacant(slot) => {
                    let work = match entry {
                        PreparedFile::Ready(items) => FileWork::Cached(items, project_idx),
                        PreparedFile::NeedsProgram(indices) => {
                            let frames = indices.iter().map(|&(rule, i)| (rule, &project.answers.frames[i])).collect();
                            FileWork::Recompute(frames)
                        }
                    };
                    slot.insert(work);
                }
                std::collections::btree_map::Entry::Occupied(mut slot) => {
                    let extra = collect_raw_frames(&project.answers.frames, root, path);
                    match slot.get_mut() {
                        FileWork::Recompute(frames) => frames.extend(extra),
                        FileWork::Cached(_, first_idx) => {
                            let mut combined = collect_raw_frames(&saved[*first_idx].answers.frames, root, path);
                            combined.extend(extra);
                            *slot.get_mut() = FileWork::Recompute(combined);
                        }
                    }
                }
            }
        }
    }
    let partial = partially_typed(program, &missing);
    let entries: Vec<_> = by_file.into_iter().collect();
    let per_file: Vec<Vec<Finding>> = entries
        .into_par_iter()
        .map(|(path, work)| match work {
            FileWork::Cached(items, _) => {
                if snapshot.text(&path).is_none() {
                    return Vec::new();
                }
                let is_partial = program.file(&path).is_some_and(|file| partial[file]);
                items
                    .iter()
                    .filter(|(rule, _)| !is_partial || !NEED_EVERY_TYPE.iter().any(|r| std::ptr::eq(*r, *rule)))
                    .map(|(_, finding)| finding.clone())
                    .collect()
            }
            FileWork::Recompute(frames) => filter_file(program, snapshot, after_facts, &partial, path, frames),
        })
        .collect();
    Ok(per_file.into_iter().flatten().collect())
}

/// Why a promise nobody handles is a bug, naming the call that makes it when the call is short.
fn floating_message(semantic: &Semantic, range: Range, id: &str) -> String {
    let unhandled = "the error goes unhandled: Node's default is to crash the process, and a browser only logs it";
    if id.starts_with("floatingPromiseArray") {
        return format!(
            "these promises are neither awaited nor caught, so if one rejects, {unhandled}; `await Promise.all(..)` them, or mark a deliberate fire-and-forget with `void`"
        );
    }
    let callee = semantic.nodes().iter().find_map(|n| {
        let callee = match n.kind() {
            AstKind::CallExpression(c) => &c.callee,
            AstKind::NewExpression(c) => &c.callee,
            _ => return None,
        };
        let span = n.kind().span();
        (range.pos <= span.start && span.end <= range.end).then(|| callee.span().source_text(semantic.source_text()))
    });
    let promise = match callee.filter(|c| c.len() <= 40 && !c.contains('\n')) {
        Some(callee) => format!("the promise from `{callee}(..)`"),
        None => "this promise".to_string(),
    };
    format!(
        "{promise} is neither awaited nor caught, so if it rejects, {unhandled}; `await` it, add `.catch(..)`, or mark a deliberate fire-and-forget with `void`"
    )
}

fn program_filter_drop(
    program: &Program,
    file: FileId,
    semantic: &Semantic,
    node: NodeId,
    rule: &Rule,
    frame: &Frame,
    lines: &LineIndex,
) -> bool {
    let Some(range) = frame.range else { return false };
    let facts = &program.files[file];
    let nodes = semantic.nodes();
    if std::ptr::eq(rule, &UNSAFE_ANY_LEAK) || std::ptr::eq(rule, &UNSAFE_TYPE_ASSERTION) {
        return program.local.get(file).is_some_and(|local| {
            local
                .findings
                .iter()
                .any(|finding| finding.rule.name() == "double-cast" && (finding.span.start, finding.span.end) == (range.pos, range.end))
        });
    }
    if std::ptr::eq(rule, &UNBOUND_METHOD) {
        return bound_uses(semantic, node);
    }
    if !std::ptr::eq(rule, &FLOATING_PROMISE) {
        return false;
    }
    let Some(call) = std::iter::once(node).chain(nodes.ancestor_ids(node)).find_map(|id| match nodes.kind(id) {
        AstKind::ExpressionStatement(s) => match s.expression.get_inner_expression() {
            Expression::CallExpression(call) => Some(call.as_ref()),
            _ => None,
        },
        _ => None,
    }) else {
        return false;
    };
    if (matches!(nodes.parent_kind(node), AstKind::Program(_))
        || nodes.ancestor_ids(node).all(|id| !matches!(nodes.kind(id), AstKind::Function(_) | AstKind::ArrowFunctionExpression(_))))
        && (program.workspace.is_bin(&facts.path)
            || facts.path.as_str().split('/').any(|p| matches!(p, "bin" | "scripts" | "examples" | "workflows"))
            || matches!(
                facts.path.file_name().split('.').next(),
                Some("cli" | "entry" | "bootstrap" | "hydrate" | "entry-client" | "entry-server")
            )
            || matches!(facts.path.file_name().split('.').next(), Some("main" | "server"))
                && matches!(call.callee.get_inner_expression(), Expression::Identifier(id)
                    if matches!(id.name.as_str(),"main"|"start"|"startServer"|"cli"|"hydrate"|"bootstrap")))
        && !program.imports.edges.iter().flatten().flatten().any(|&(target, _)| target == file)
    {
        return true;
    }
    handled_by_callee(program, &facts.path, lines, call)
}

fn bound_uses(semantic: &Semantic, node: NodeId) -> bool {
    let nodes = semantic.nodes();
    let scoping = semantic.scoping();
    let Some(access) =
        std::iter::once(node).chain(nodes.ancestor_ids(node)).find(|&id| matches!(nodes.kind(id), AstKind::StaticMemberExpression(_)))
    else {
        return false;
    };
    let AstKind::StaticMemberExpression(member) = nodes.kind(access) else {
        return false;
    };
    let tested = |id| {
        let span = nodes.kind(id).span();
        match nodes.parent_kind(id) {
            AstKind::IfStatement(s) => s.test.span() == span,
            AstKind::ConditionalExpression(s) => s.test.span() == span,
            AstKind::WhileStatement(s) => s.test.span() == span,
            AstKind::UnaryExpression(u) => {
                matches!(u.operator, oxc_syntax::operator::UnaryOperator::LogicalNot | oxc_syntax::operator::UnaryOperator::Typeof)
            }
            AstKind::BinaryExpression(b) => b.operator.is_equality(),
            AstKind::LogicalExpression(l) => l.operator == oxc_syntax::operator::LogicalOperator::And && l.left.span() == span,
            _ => false,
        }
    };
    if tested(access) {
        return true;
    }
    let object = member.object.get_inner_expression();
    let source = match object {
        Expression::Identifier(receiver) => {
            receiver.reference_id.get().and_then(|r| scoping.get_reference(r).symbol_id()).and_then(|origin| {
                match nodes.kind(scoping.symbol_declaration(origin)) {
                    AstKind::VariableDeclarator(d) => d.init.as_ref().map(Expression::get_inner_expression),
                    _ => None,
                }
            })
        }
        _ => Some(object),
    };
    // A descriptor stores the function. Its receiver is the object supplied to call/apply.
    let descriptor = matches!(member.property.name.as_str(), "get" | "set" | "value")
        && matches!(source, Some(Expression::CallExpression(c))
            if c.callee.is_specific_member_access("Object", "getOwnPropertyDescriptor")
            || c.callee.is_specific_member_access("Reflect", "getOwnPropertyDescriptor"));
    let descriptor_call = |id| {
        let parent = nodes.parent_id(id);
        let AstKind::StaticMemberExpression(m) = nodes.kind(parent) else {
            return false;
        };
        let AstKind::CallExpression(c) = nodes.parent_kind(parent) else {
            return false;
        };
        matches!(m.property.name.as_str(), "call" | "apply") && c.callee.span() == m.span && !c.arguments.is_empty()
    };
    if descriptor && descriptor_call(access) {
        return true;
    }
    let Some(AstKind::VariableDeclarator(d)) =
        nodes.ancestors(node).map(|n| n.kind()).find(|k| matches!(k, AstKind::VariableDeclarator(_)))
    else {
        return false;
    };
    let Some(init) = &d.init else { return false };
    let mut capture = access;
    loop {
        match nodes.parent_kind(capture) {
            AstKind::ParenthesizedExpression(_) | AstKind::ChainExpression(_) => {}
            AstKind::LogicalExpression(l) if descriptor && l.operator == oxc_syntax::operator::LogicalOperator::Coalesce => {}
            _ => break,
        }
        capture = nodes.parent_id(capture);
    }
    if init.span() != nodes.kind(capture).span() {
        return false;
    }
    let Some(local) = d.id.get_binding_identifier().and_then(|id| id.symbol_id.get()) else { return false };
    let mut refs = scoping.get_resolved_references(local).peekable();
    refs.peek().is_some()
        && refs.all(|r| {
            if tested(r.node_id()) || descriptor && descriptor_call(r.node_id()) {
                return true;
            }
            let parent = nodes.parent_id(r.node_id());
            match nodes.kind(parent) {
                AstKind::StaticMemberExpression(m) if matches!(m.property.name.as_str(), "bind" | "call" | "apply") => {
                    let AstKind::CallExpression(c) = nodes.parent_kind(parent) else { return false };
                    c.callee.span() == m.span
                        && c.arguments.first().and_then(Argument::as_expression).is_some_and(|arg| same_receiver(semantic, object, arg))
                }
                _ => false,
            }
        })
}

fn same_receiver(semantic: &Semantic, original: &Expression, supplied: &Expression) -> bool {
    let scope = semantic.scoping();
    match (original.get_inner_expression(), supplied.get_inner_expression()) {
        (Expression::Identifier(a), Expression::Identifier(b)) => {
            let symbol = |id: &oxc_ast::ast::IdentifierReference| id.reference_id.get().and_then(|r| scope.get_reference(r).symbol_id());
            a.name == b.name && symbol(a) == symbol(b) && symbol(a).is_none_or(|s| !scope.get_resolved_references(s).any(|r| r.is_write()))
        }
        (Expression::StaticMemberExpression(a), Expression::StaticMemberExpression(b)) => {
            a.property.name == b.property.name && same_receiver(semantic, &a.object, &b.object)
        }
        (Expression::ComputedMemberExpression(a), Expression::ComputedMemberExpression(b)) => {
            same_receiver(semantic, &a.object, &b.object) && same_receiver(semantic, &a.expression, &b.expression)
        }
        (Expression::StringLiteral(a), Expression::StringLiteral(b)) => a.value == b.value,
        _ => false,
    }
}

/// A setter closes over a specific state cell. Its name alone cannot identify it.
fn setter_only(cx: &crate::flow::interp::Cx) -> bool {
    use crate::model::{CalleeRef, Op, Slot, Term};
    let mut setter = false;
    for &(id, _) in &cx.body.order {
        let block = &cx.body.blocks[id as usize];
        if matches!(block.term, Term::Return(Some(_))) {
            return false;
        }
        if block.unwind.is_some() {
            continue;
        }
        if matches!(block.term, Term::Throw(_)) {
            return false;
        }
        for (at, op) in cx.body.block_ops(id) {
            match op {
                Op::Call { callee: CalleeRef::Value(value), .. } => {
                    let Some(def) = cx.definition(*value, at) else { return false };
                    let Op::LoadOuter { slot: Slot::Captured { function, local }, .. } = cx.body.ops[def as usize] else { return false };
                    let Some(owner) = cx.facts.flows[function].as_ref() else { return false };
                    let var = &owner.locals[local as usize];
                    let Some(name) = var.name else { return false };
                    if owner.ops.iter().filter(|op| op.defines() == Some(local)).count() != 1
                        || cx.facts.flows.iter().flatten().any(|flow| {
                            flow.ops.iter().any(|op| matches!(op, Op::StoreOuter { slot, .. } if slot == &Slot::Captured {function, local}))
                        })
                        || !cx.facts.components.iter().any(|c| {
                            c.function == function
                                && c.cells.iter().any(|cell| cell.setter.as_deref() == Some(cx.atom(name)) && var.span.contains(cell.span))
                        })
                    {
                        return false;
                    }
                    setter = true;
                }
                Op::Call { .. }
                | Op::StoreOuter { .. }
                | Op::Await { .. }
                | Op::Yield { .. }
                | Op::Load { .. }
                | Op::Store { .. }
                | Op::Delete { .. }
                | Op::Iterate { .. }
                | Op::Spread { .. } => return false,
                _ => {}
            }
        }
    }
    setter
}

fn handled_by_callee(program: &Program, path: &RepoPath, lines: &LineIndex, call: &CallExpression) -> bool {
    let callee_expr = call.callee.get_inner_expression();
    if matches!(callee_expr, Expression::ArrowFunctionExpression(f) if f.r#async)
        || matches!(callee_expr, Expression::FunctionExpression(f) if f.r#async)
    {
        let callee_span = lines.span(callee_expr.span().start, callee_expr.span().end);
        if let Some(id) = program.function_at(path, callee_span).filter(|&id| program.function(id).span == callee_span)
            && handled_return(program, id, &[], &mut BTreeSet::new())
        {
            return true;
        }
    }
    let span = lines.span(call.span.start, call.span.end);
    let Some(caller) = program.function_at(path, span) else { return false };
    let Some(&(file, _)) = program.calls.functions.get(caller) else { return false };
    let calls = &program.function(caller).calls;
    let Some(index) = calls.iter().position(|c| c.span.start == span.start && c.span.end == span.end) else { return false };
    let facts = &program.files[file];
    let actuals = &calls[index].shapes;
    let answer = facts.oracle_types.get(&(span.start, span.end));
    let mut candidates = BTreeSet::new();
    if let Some(id) = program.calls.targets.get(caller).and_then(|t| t.get(index)).copied().flatten() {
        candidates.insert(id);
    }
    if let Some(answer) = answer {
        if answer.callee.is_none()
            && let Some(cx) = crate::flow::interp::Cx::new(program, &program.summaries, caller)
            && cx.body.ops.iter().zip(&cx.body.spans).any(|(op, at)| {
                matches!(op, crate::model::Op::Call { this: Some(receiver), .. }
                    if *at == span && *receiver < cx.body.this())
            })
            && (!program.frontier.closed.get(caller).copied().unwrap_or(false)
                || program.demand.callers.get(caller).is_none_or(Vec::is_empty))
        {
            // A public caller can receive an implementation from outside the project.
            return false;
        }
        candidates.extend(answer.callee_candidates.iter().filter_map(|&d| super::oracle::implementation(program, d)));
    }
    !candidates.is_empty() && candidates.into_iter().all(|id| handled_return(program, id, actuals, &mut BTreeSet::new()))
}

/// A handler follows the identity of the returned promise. Check every reachable return,
/// specializing branches only with literal arguments at this call site.
fn handled_return(program: &Program, callee: usize, actuals: &[crate::model::ArgShape], active: &mut BTreeSet<usize>) -> bool {
    if !active.insert(callee) {
        return false;
    }
    let handled = returns_observed(program, callee, actuals, active);
    active.remove(&callee);
    handled
}

fn returns_observed(program: &Program, callee: usize, actuals: &[crate::model::ArgShape], active: &mut BTreeSet<usize>) -> bool {
    use crate::model::{AllocKind, ArgShape, CalleeRef, Key, Op, Term, Test, TyTag};
    let Some(summary) = program.summaries.get(callee) else { return false };
    if program.calls.functions.get(callee).is_none() {
        return false;
    }
    let function = program.function(callee);
    if summary.trust != Trust::Exact {
        return false;
    }
    if function.is_async {
        let Some(cx) = crate::flow::interp::Cx::new(program, &program.summaries, callee) else { return false };
        // An async return can adopt a rejecting value even with no synchronous throw.
        let contained =
            cx.body.blocks.iter().any(|b| b.unwind.is_some()) && matches!(promises::rejection(program, callee), Rejection::Contained);
        let constant_settle =
            summary.ret.promise == PromiseFact::Settles && matches!(summary.ret.tag, TyTag::Bool | TyTag::Number | TyTag::String);
        return contained || constant_settle || (!cx.body.opaque && setter_only(&cx));
    }
    let Some(cx) = crate::flow::interp::Cx::new(program, &program.summaries, callee) else { return false };
    let body = cx.body;
    if body.opaque || body.order.is_empty() {
        return false;
    }
    let mut pending = vec![(0, BTreeSet::new())];
    let mut inputs = BTreeMap::<_, BTreeSet<_>>::new();
    while let Some((block, mut observed)) = pending.pop() {
        if let Some(before) = inputs.get(&block) {
            observed.retain(|l| before.contains(l));
            if before == &observed {
                continue;
            }
        }
        inputs.insert(block, observed.clone());
        let b = &body.blocks[block as usize];
        if let Some(handler) = b.unwind {
            pending.push((handler, BTreeSet::new()));
        }
        for (at, op) in body.block_ops(block) {
            if let Some(local) = op.defines() {
                observed.remove(&local);
            }
            if let Op::Copy { to, from } = op
                && observed.contains(from)
            {
                observed.insert(*to);
            }
            if let Op::Call { callee, this: Some(receiver), args, .. } = op {
                let name = match callee {
                    CalleeRef::Site(site) => function.calls[*site as usize].name.as_str(),
                    CalleeRef::Member { key } => cx.atom(*key),
                    _ => continue,
                };
                let member = body.spans[at as usize];
                if !cx.facts.oracle_types.get(&(member.start, member.end)).is_some_and(|t| t.bundled && t.tag == TyTag::Promise) {
                    continue;
                }
                let callback = match name {
                    "catch" => args.first(),
                    "then" => args.get(1),
                    _ => None,
                };
                if callback.is_some_and(|arg| {
                    !arg.spread
                        && (body.locals[arg.value as usize].tag == TyTag::Function
                            || cx.defs[arg.value as usize].is_some_and(|d| {
                                let span = body.spans[d as usize];
                                matches!(body.ops[d as usize], Op::Closure { .. })
                                    || cx.facts.oracle_types.get(&(span.start, span.end)).is_some_and(|t| t.tag == TyTag::Function)
                            }))
                }) {
                    observed.insert(*receiver);
                }
            }
        }
        match b.term {
            Term::Return(Some(local)) if !observed.contains(&local) => {
                if matches!(body.locals[local as usize].tag, TyTag::Undefined | TyTag::Null) {
                    continue;
                }
                let Some(i) = cx.defs[local as usize] else { return false };
                // A fresh object built solely by fixed fields cannot be a thenable
                // unless it defines then or replaces its prototype.
                if matches!(body.ops[i as usize], Op::Alloc { kind: AllocKind::Object, .. })
                    && body.ops.iter().filter(|op| op.uses().contains(&local)).all(|op| {
                        matches!(op, Op::Store {base, key:Key::Static(k), ..}
                            if *base == local && !matches!(cx.atom(*k), "then" | "__proto__"))
                    })
                {
                    continue;
                }
                let Op::Call { callee: CalleeRef::Site(site), .. } = body.ops[i as usize] else { return false };
                let span = body.spans[i as usize];
                let answer = cx.facts.oracle_types.get(&(span.start, span.end));
                if answer.is_some_and(|ty| {
                    matches!(ty.tag, TyTag::PlainObject | TyTag::String | TyTag::Number | TyTag::Bool | TyTag::Undefined | TyTag::Null)
                }) {
                    continue;
                }
                let next = program.calls.targets[callee][site as usize].or_else(|| super::oracle::implementation(program, answer?.callee?));
                if !next.is_some_and(|next| handled_return(program, next, &function.calls[site as usize].shapes, active)) {
                    return false;
                }
            }
            Term::Branch { on, test: Test::Truthy, then, otherwise }
                if on < body.this()
                    && !body.locals[on as usize].captured
                    && !body.ops.iter().any(|op| op.defines() == Some(on))
                    && matches!(actuals.get(on as usize),Some(ArgShape::Literal(v)) if matches!(v.as_str(),"true"|"false")) =>
            {
                let branch = if matches!(&actuals[on as usize],ArgShape::Literal(v) if v=="true") { then } else { otherwise };
                pending.push((branch, observed));
            }
            _ => pending.extend(body.successors(block).map(|next| (next, observed.clone()))),
        }
    }
    true
}

/// Code in the branch of an `if` that a constant condition never takes, such as
/// `if (1 + 1 === 3) console.log(value)`, written only to be type-checked.
fn never_runs(semantic: &Semantic, node: NodeId) -> bool {
    let nodes = semantic.nodes();
    let span = nodes.kind(node).span();
    nodes.ancestor_ids(node).any(|id| match nodes.kind(id) {
        AstKind::IfStatement(s) => match constant(&s.test) {
            Some(Constant::Bool(true)) => s.alternate.as_ref().is_some_and(|a| a.span().contains_inclusive(span)),
            Some(Constant::Bool(false)) => s.consequent.span().contains_inclusive(span),
            _ => false,
        },
        _ => false,
    })
}

#[derive(PartialEq)]
enum Constant {
    Bool(bool),
    Number(f64),
}

/// The value of a condition built from boolean and number literals: `false`, `1 + 1 === 3`.
fn constant(e: &Expression) -> Option<Constant> {
    Some(match e.get_inner_expression() {
        Expression::BooleanLiteral(b) => Constant::Bool(b.value),
        Expression::NumericLiteral(n) => Constant::Number(n.value),
        Expression::BinaryExpression(b) => match (b.operator, constant(&b.left)?, constant(&b.right)?) {
            (BinaryOperator::StrictEquality, l, r) => Constant::Bool(l == r),
            (BinaryOperator::StrictInequality, l, r) => Constant::Bool(l != r),
            (BinaryOperator::Addition, Constant::Number(l), Constant::Number(r)) => Constant::Number(l + r),
            _ => return None,
        },
        _ => return None,
    })
}

/// The files that read a type the checker could not find, in themselves or through their imports.
fn partially_typed(program: &Program, missing: &BTreeSet<RepoPath>) -> Vec<bool> {
    let mut importers: Vec<Vec<FileId>> = vec![Vec::new(); program.files.len()];
    for (file, resolutions) in program.resolutions.iter().enumerate() {
        for resolution in resolutions {
            if let Resolution::File(target) = resolution
                && let Some(target) = program.file(target)
            {
                importers[target].push(file);
            }
        }
    }
    let mut partial = vec![false; program.files.len()];
    let mut queue: Vec<FileId> = missing.iter().filter_map(|path| program.file(path)).collect();
    while let Some(file) = queue.pop() {
        if !std::mem::replace(&mut partial[file], true) {
            queue.extend(&importers[file]);
        }
    }
    partial
}

fn slopzero_rule(tsrs: &str) -> Option<&'static Rule> {
    RULES.iter().copied().find(|rule| matches!(rule.run, Run::TypeAware(names) if names.contains(&tsrs)))
}

/// The innermost node around `range`: what the finding is keyed by, as every other rule's is.
fn innermost(semantic: &Semantic, range: Range) -> Option<NodeId> {
    let around = |n: &&AstNode| {
        let span = n.kind().span();
        span.start <= range.pos && range.end <= span.end
    };
    semantic.nodes().iter().filter(around).last().map(|n| n.id())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::config::Filters;
    use crate::snapshot::Snapshot;

    fn rules_found(files: &[(&str, &str)]) -> Vec<(String, String, u32)> {
        let snapshot = Snapshot::from_texts(files);
        let filters = Filters { strict: false, only: &[], ignore: &[], allow: None };
        let policy = Policy::load(&snapshot, &filters).unwrap();
        let analysis = crate::program::analyze(&snapshot, &policy).unwrap();
        let mut found: Vec<_> = analysis
            .findings
            .iter()
            .filter(|f| matches!(f.rule.rule().run, Run::TypeAware(_)))
            .map(|f| (f.rule.name().to_string(), f.path.to_string(), f.span.line))
            .collect();
        found.sort();
        found
    }

    #[test]
    fn checks_types_across_files_without_node_modules() {
        let found = rules_found(&[
            ("src/api.ts", "export async function save(): Promise<void> { throw new Error() }\nexport type Shape = 'circle' | 'square';\n"),
            (
                "src/main.ts",
                "import { save, type Shape } from './api';\nexport function area(s: Shape): number {\n  save();\n  switch (s) {\n    case 'circle': return 1;\n  }\n  return 0;\n}\n",
            ),
        ]);
        assert_eq!(
            found,
            [
                ("exhaustive-union".to_string(), "src/main.ts".to_string(), 4),
                ("floating-promise".to_string(), "src/main.ts".to_string(), 3)
            ]
        );
    }

    #[test]
    fn spans_are_byte_offsets_after_non_ascii_text() {
        let text = "// é ü 日本\nexport function f(x: string): string {\n  return x ?? 'é';\n}\n";
        let snapshot = Snapshot::from_texts(&[("a.ts", text)]);
        let filters = Filters { strict: false, only: &[], ignore: &[], allow: None };
        let policy = Policy::load(&snapshot, &filters).unwrap();
        let analysis = crate::program::analyze(&snapshot, &policy).unwrap();
        let finding = analysis.findings.iter().find(|f| f.rule.name() == "unnecessary-condition").expect("a finding");
        assert_eq!(&text[finding.span.start as usize..finding.span.end as usize], "x");
        assert_eq!((finding.span.line, finding.span.column), (3, 10));
    }

    #[test]
    fn a_rule_that_needs_strict_null_checks_is_silent_without_them() {
        let code = "export function greet({ name = 'you' }: { name: string }) {\n  return name\n}\n";
        let strict = rules_found(&[("tsconfig.json", r#"{"compilerOptions":{"strict":true}}"#), ("src/a.ts", code)]);
        assert_eq!(strict, [("useless-default-assignment".to_string(), "src/a.ts".to_string(), 1)]);
        assert_eq!(rules_found(&[("tsconfig.json", r#"{"compilerOptions":{"strict":false}}"#), ("src/a.ts", code)]), []);
    }

    #[test]
    fn a_spread_after_an_includes_guard_spreads_no_string() {
        let code = |guard: &str| {
            format!(
                "type TableSet = 'all' | Set<string>\nexport function union(sets: TableSet[]): TableSet {{\n  {guard}\n  return new Set(sets.flatMap((s) => [...s]))\n}}\n"
            )
        };
        let found = |guard: &str| rules_found(&[("tsconfig.json", r#"{"compilerOptions":{"strict":true}}"#), ("src/a.ts", &code(guard))]);
        assert_eq!(found("if (sets.includes('all')) return 'all'"), []);
        assert_eq!(found("if (sets.length === 0) return 'all'"), [("misused-spread".to_string(), "src/a.ts".to_string(), 4)]);
    }

    #[test]
    fn a_rule_the_policy_turns_off_is_not_checked() {
        let snapshot = Snapshot::from_texts(&[("a.ts", "export async function f() {}\nf();\n")]);
        let ignore = ["floating-promise".to_string()];
        let filters = Filters { strict: false, only: &[], ignore: &ignore, allow: None };
        let policy = Policy::load(&snapshot, &filters).unwrap();
        let analysis = crate::program::analyze(&snapshot, &policy).unwrap();
        let mut checks = Checks::schedule(&analysis.program, &policy);
        checks.separate(&analysis.program, None).unwrap();
        assert!(checks.finish(&analysis.program).unwrap().is_empty());
        assert!(!analysis.findings.iter().any(|f| f.rule.name() == "floating-promise"));
    }
}
