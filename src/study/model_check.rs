//! Native Rust bounded model checker for TypeScript specifications (`*.tla.ts` and
//! `@invariant`/`@always`/`@eventually`/`@fair`/`@refines` annotated modules). Runs BFS
//! state-space exploration with cross-file classes & helpers, `try`/`catch`/`finally`, `switch`,
//! `async`/`await` + `Promise` + `setTimeout` interleaving, `@view` projection, `@symmetric` orbit
//! canonicalization, `@constraint`/`@actionConstraint` pruning, `@refines` refinement checking,
//! deadlock checks, and Tarjan-SCC temporal liveness with shortest counterexample / lasso traces.

use crate::finding::Span;
use rayon::prelude::*;
use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque};
use std::fmt;
use std::hash::{Hash, Hasher};
use std::time::{Duration, Instant};
use xxhash_rust::xxh3::Xxh3;

const MAX_STATES: usize = 1_000_000;
const MAX_INIT_STATES: usize = 4_096;
const MAX_DOMAIN_VALUES: usize = 128;
const MAX_ACTION_ARGS: usize = 512;
const MAX_EVAL_STEPS: usize = 2_000;
const MAX_PENDING_TASKS: usize = 8;
const MAX_WALL_MS: u64 = 10_000;
const PAR_FRONTIER_THRESHOLD: usize = 8;

/// Identity hasher for 128-bit `xxh3_128` state fingerprints (avoids re-hashing with SipHash).
#[derive(Default)]
struct U128PassHasher(u64);

impl Hasher for U128PassHasher {
    fn write(&mut self, bytes: &[u8]) {
        if bytes.len() >= 8 {
            self.0 = u64::from_ne_bytes([bytes[0], bytes[1], bytes[2], bytes[3], bytes[4], bytes[5], bytes[6], bytes[7]]);
        }
    }
    fn write_u128(&mut self, i: u128) {
        self.0 = i as u64;
    }
    fn finish(&self) -> u64 {
        self.0
    }
}

type FingerprintMap = HashMap<u128, usize, std::hash::BuildHasherDefault<U128PassHasher>>;

/// Ordered finite/special JS number so `Val` can be hashed and ordered deterministically.
#[derive(Clone, Copy, Debug)]
pub struct JsNum(pub f64);

impl JsNum {
    fn key_bits(self) -> u64 {
        if self.0.is_nan() {
            0x7ff8_0000_0000_0000
        } else if self.0 == 0.0 {
            0
        } else {
            self.0.to_bits()
        }
    }
}

impl PartialEq for JsNum {
    fn eq(&self, other: &Self) -> bool {
        self.key_bits() == other.key_bits()
    }
}

impl Eq for JsNum {}

impl Hash for JsNum {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.key_bits().hash(state);
    }
}

impl PartialOrd for JsNum {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for JsNum {
    fn cmp(&self, other: &Self) -> Ordering {
        match (self.0.is_nan(), other.0.is_nan()) {
            (true, true) => Ordering::Equal,
            (true, false) => Ordering::Greater,
            (false, true) => Ordering::Less,
            (false, false) => {
                let a = if self.0 == 0.0 { 0.0 } else { self.0 };
                let b = if other.0 == 0.0 { 0.0 } else { other.0 };
                a.total_cmp(&b)
            }
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Val {
    Null,
    Undefined,
    Bool(bool),
    Num(JsNum),
    Str(String),
    Arr(Vec<Val>),
    Obj(BTreeMap<String, Val>),
    Instance(String, BTreeMap<String, Val>),
    Set(BTreeSet<Val>),
    Map(BTreeMap<Val, Val>),
    Promise(Box<PromiseVal>),
    Regex(String, String),
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum PromiseVal {
    Resolved(Val),
    Rejected(String),
}

impl Val {
    pub fn num(n: f64) -> Self {
        Self::Num(JsNum(n))
    }

    pub fn truthy(&self) -> bool {
        match self {
            Self::Null | Self::Undefined => false,
            Self::Bool(b) => *b,
            Self::Num(JsNum(n)) => *n != 0.0 && !n.is_nan(),
            Self::Str(s) => !s.is_empty(),
            Self::Arr(_) | Self::Obj(_) | Self::Instance(_, _) | Self::Set(_) | Self::Map(_) | Self::Promise(_) | Self::Regex(_, _) => true,
        }
    }

    fn as_num(&self) -> f64 {
        match self {
            Self::Num(JsNum(n)) => *n,
            Self::Bool(b) => f64::from(u8::from(*b)),
            Self::Null => 0.0,
            Self::Undefined => f64::NAN,
            Self::Str(s) => {
                let t = s.trim();
                if t.is_empty() { 0.0 } else { t.parse::<f64>().unwrap_or(f64::NAN) }
            }
            _ => f64::NAN,
        }
    }

    fn js_eq(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Num(JsNum(a)), Self::Num(JsNum(b))) => !a.is_nan() && !b.is_nan() && *a == *b,
            _ => self == other,
        }
    }

    fn to_key_string(&self) -> String {
        match self {
            Self::Str(s) => s.clone(),
            Self::Num(JsNum(n)) => format_num(*n),
            Self::Bool(b) => b.to_string(),
            Self::Null => "null".to_owned(),
            Self::Undefined => "undefined".to_owned(),
            other => other.to_string(),
        }
    }

    fn canonicalize(&self, groups: &[Vec<String>], maps: &mut [HashMap<String, String>]) -> Self {
        match self {
            Self::Str(s) => {
                for (gi, group) in groups.iter().enumerate() {
                    if group.contains(s) {
                        let next_idx = maps[gi].len();
                        let mapped = maps[gi].entry(s.clone()).or_insert_with(|| group[next_idx].clone()).clone();
                        return Self::Str(mapped);
                    }
                }
                Self::Str(s.clone())
            }
            Self::Arr(items) => Self::Arr(items.iter().map(|v| v.canonicalize(groups, maps)).collect()),
            Self::Obj(fields) => Self::Obj(canonicalize_map(fields, groups, maps)),
            Self::Instance(cls, fields) => Self::Instance(cls.clone(), canonicalize_map(fields, groups, maps)),
            Self::Set(items) => Self::Set(items.iter().map(|v| v.canonicalize(groups, maps)).collect()),
            Self::Map(entries) => {
                Self::Map(entries.iter().map(|(k, v)| (k.canonicalize(groups, maps), v.canonicalize(groups, maps))).collect())
            }
            Self::Promise(p) => match p.as_ref() {
                PromiseVal::Resolved(v) => Self::Promise(Box::new(PromiseVal::Resolved(v.canonicalize(groups, maps)))),
                PromiseVal::Rejected(s) => Self::Promise(Box::new(PromiseVal::Rejected(s.clone()))),
            },
            other => other.clone(),
        }
    }
}

fn canonicalize_map(fields: &BTreeMap<String, Val>, groups: &[Vec<String>], maps: &mut [HashMap<String, String>]) -> BTreeMap<String, Val> {
    let mut out = BTreeMap::new();
    for (k, v) in fields {
        let nk = match Val::Str(k.clone()).canonicalize(groups, maps) {
            Val::Str(s) => s,
            _ => k.clone(),
        };
        out.insert(nk, v.canonicalize(groups, maps));
    }
    out
}

fn format_num(n: f64) -> String {
    if n.is_nan() {
        "NaN".to_owned()
    } else if n.is_infinite() {
        if n.is_sign_positive() { "Infinity".to_owned() } else { "-Infinity".to_owned() }
    } else if n == 0.0 {
        "0".to_owned()
    } else if n.fract() == 0.0 && n.abs() < 9_007_199_254_740_992.0 {
        format!("{}", n as i64)
    } else {
        format!("{n}")
    }
}

impl fmt::Display for Val {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Null => f.write_str("null"),
            Self::Undefined => f.write_str("undefined"),
            Self::Bool(b) => write!(f, "{b}"),
            Self::Num(JsNum(n)) => f.write_str(&format_num(*n)),
            Self::Str(s) => write!(f, "{s:?}"),
            Self::Arr(items) => {
                f.write_str("[")?;
                for (i, item) in items.iter().enumerate() {
                    if i > 0 {
                        f.write_str(", ")?;
                    }
                    write!(f, "{item}")?;
                }
                f.write_str("]")
            }
            Self::Obj(fields) => format_fields(f, fields),
            Self::Instance(cls, fields) => {
                write!(f, "{cls}")?;
                format_fields(f, fields)
            }
            Self::Set(items) => {
                f.write_str("Set{")?;
                for (i, item) in items.iter().enumerate() {
                    if i > 0 {
                        f.write_str(", ")?;
                    }
                    write!(f, "{item}")?;
                }
                f.write_str("}")
            }
            Self::Map(entries) => {
                f.write_str("Map{")?;
                for (i, (k, v)) in entries.iter().enumerate() {
                    if i > 0 {
                        f.write_str(", ")?;
                    }
                    write!(f, "{k} => {v}")?;
                }
                f.write_str("}")
            }
            Self::Promise(p) => match p.as_ref() {
                PromiseVal::Resolved(v) => write!(f, "Promise<{v}>"),
                PromiseVal::Rejected(e) => write!(f, "Rejected<{e}>"),
            },
            Self::Regex(pat, flags) => write!(f, "/{pat}/{flags}"),
        }
    }
}

fn format_fields(f: &mut fmt::Formatter<'_>, fields: &BTreeMap<String, Val>) -> fmt::Result {
    f.write_str("{ ")?;
    for (i, (k, v)) in fields.iter().enumerate() {
        if i > 0 {
            f.write_str(", ")?;
        }
        write!(f, "{k}: {v}")?;
    }
    f.write_str(" }")
}

#[derive(Clone, Debug)]
pub enum Domain {
    Literals(Vec<Val>),
    Bool,
    Number,
    String,
    Null,
    Undefined,
    Array(Box<Domain>, usize),
    Object(Vec<(String, Domain)>),
    Tuple(Vec<Domain>),
    Union(Vec<Domain>),
}

impl Domain {
    pub fn enumerate(&self, cap: usize) -> Vec<Val> {
        let mut out = Vec::new();
        self.collect(&mut out, cap);
        out
    }

    fn collect(&self, out: &mut Vec<Val>, cap: usize) {
        if out.len() >= cap {
            return;
        }
        match self {
            Self::Literals(vs) => {
                for v in vs {
                    if out.len() >= cap {
                        break;
                    }
                    if !out.contains(v) {
                        out.push(v.clone());
                    }
                }
            }
            Self::Bool => {
                for b in [false, true] {
                    if out.len() < cap {
                        out.push(Val::Bool(b));
                    }
                }
            }
            Self::Number => {
                for n in -3..=3 {
                    if out.len() < cap {
                        out.push(Val::num(f64::from(n)));
                    }
                }
            }
            Self::String => {
                for s in ["", "a", "b"] {
                    if out.len() < cap {
                        out.push(Val::Str(s.to_owned()));
                    }
                }
            }
            Self::Null => out.push(Val::Null),
            Self::Undefined => out.push(Val::Undefined),
            Self::Union(parts) => {
                for part in parts {
                    let sub = part.enumerate(cap.saturating_sub(out.len()));
                    for v in sub {
                        if out.len() >= cap {
                            break;
                        }
                        if !out.contains(&v) {
                            out.push(v);
                        }
                    }
                }
            }
            Self::Array(elem, max_len) => {
                let elems = elem.enumerate(cap.min(8));
                let mut cur: Vec<Vec<Val>> = vec![Vec::new()];
                if out.len() < cap {
                    out.push(Val::Arr(Vec::new()));
                }
                for _ in 0..(*max_len).min(3) {
                    let mut next = Vec::new();
                    for prefix in &cur {
                        for e in &elems {
                            if out.len() >= cap {
                                return;
                            }
                            let mut extended = prefix.clone();
                            extended.push(e.clone());
                            out.push(Val::Arr(extended.clone()));
                            next.push(extended);
                        }
                    }
                    cur = next;
                }
            }
            Self::Tuple(items) => {
                let mut acc: Vec<Vec<Val>> = vec![Vec::new()];
                for item in items {
                    let vals = item.enumerate(cap);
                    let mut next = Vec::new();
                    for prefix in &acc {
                        for v in &vals {
                            if next.len() >= cap {
                                break;
                            }
                            let mut ext = prefix.clone();
                            ext.push(v.clone());
                            next.push(ext);
                        }
                    }
                    acc = next;
                }
                for tuple in acc {
                    if out.len() >= cap {
                        break;
                    }
                    out.push(Val::Arr(tuple));
                }
            }
            Self::Object(fields) => {
                let mut acc: Vec<BTreeMap<String, Val>> = vec![BTreeMap::new()];
                for (name, dom) in fields {
                    let vals = dom.enumerate(cap);
                    let mut next = Vec::new();
                    for prefix in &acc {
                        for v in &vals {
                            if next.len() >= cap {
                                break;
                            }
                            let mut ext = prefix.clone();
                            ext.insert(name.clone(), v.clone());
                            next.push(ext);
                        }
                    }
                    acc = next;
                }
                for obj in acc {
                    if out.len() >= cap {
                        break;
                    }
                    out.push(Val::Obj(obj));
                }
            }
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum UnOp {
    Not,
    Neg,
    Pos,
    Typeof,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum BinOp {
    Add,
    Sub,
    Mul,
    Div,
    Rem,
    Eq,
    Neq,
    Lt,
    Lte,
    Gt,
    Gte,
    And,
    Or,
    Nullish,
    In,
    Instanceof,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum AssignOp {
    Set,
    Add,
    Sub,
    Mul,
    Div,
    Rem,
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum LValue {
    Var(String),
    This,
    Member(Box<LValue>, String),
    Index(Box<LValue>, Expr),
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Expr {
    Lit(Val),
    Var(String),
    This,
    Array(Vec<ArrayItem>),
    Object(Vec<ObjEntry>),
    NewSet(Option<Box<Expr>>),
    NewMap(Option<Box<Expr>>),
    NewInstance { class: String, args: Vec<Expr> },
    Member { obj: Box<Expr>, prop: String, optional: bool },
    Index { obj: Box<Expr>, idx: Box<Expr>, optional: bool },
    Unary(UnOp, Box<Expr>),
    Binary(BinOp, Box<Expr>, Box<Expr>),
    Cond { test: Box<Expr>, cons: Box<Expr>, alt: Box<Expr> },
    Call { callee: String, args: Vec<Expr> },
    Method { obj: Box<Expr>, name: String, args: Vec<Expr>, optional: bool },
    Arrow { params: Vec<String>, body: Vec<Stmt> },
    Await(Box<Expr>),
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ArrayItem {
    Elem(Expr),
    Spread(Expr),
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ObjEntry {
    Prop(String, Expr),
    Computed(Expr, Expr),
    Spread(Expr),
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Stmt {
    Let { name: String, init: Expr },
    Assign { target: LValue, op: AssignOp, value: Expr },
    Delete(LValue),
    Expr(Expr),
    If { test: Expr, cons: Vec<Stmt>, alt: Vec<Stmt> },
    Switch { disc: Expr, cases: Vec<(Option<Expr>, Vec<Stmt>)> },
    For { init: Option<Box<Stmt>>, test: Option<Expr>, update: Option<Box<Stmt>>, body: Vec<Stmt> },
    ForOf { var: String, iter: Expr, body: Vec<Stmt> },
    While { test: Expr, body: Vec<Stmt> },
    Try { body: Vec<Stmt>, catch_var: Option<String>, catch_body: Vec<Stmt>, finally_body: Vec<Stmt> },
    Return(Option<Expr>),
    Throw(Expr),
    Break,
    Continue,
}

#[derive(Clone, Debug)]
pub struct ClassSpec {
    pub name: String,
    pub fields: Vec<(String, Option<Expr>)>,
    pub constructor: Option<FnSpec>,
    pub methods: Vec<FnSpec>,
}

#[derive(Clone, Debug)]
pub struct StateVar {
    pub name: String,
    pub span: Span,
    pub init: Option<Expr>,
    pub domain: Option<Domain>,
}

#[derive(Clone, Debug)]
pub struct FnSpec {
    pub name: String,
    pub span: Span,
    pub params: Vec<(String, Option<Domain>)>,
    pub body: Vec<Stmt>,
    pub is_async: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PropKind {
    Invariant,
    Check,
    Always,
    Eventually,
    Constraint,
    ActionConstraint,
    View,
    Refines,
}

#[derive(Clone, Debug)]
pub struct PropertySpec {
    pub kind: PropKind,
    pub func: FnSpec,
    pub target: Option<String>,
}

#[derive(Clone, Debug)]
pub struct ActionSpec {
    pub func: FnSpec,
    pub fair: bool,
}

#[derive(Clone, Debug)]
pub struct SpecModule {
    pub vars: Vec<StateVar>,
    pub consts: Vec<(String, Expr)>,
    pub classes: Vec<ClassSpec>,
    pub helpers: Vec<FnSpec>,
    pub actions: Vec<ActionSpec>,
    pub properties: Vec<PropertySpec>,
    pub symmetric_groups: Vec<Vec<String>>,
    pub check_deadlock: bool,
    pub strict_throws: bool,
    /// Production `.ts` files with inline `@invariant` tags may call unmodeled external helpers
    /// or touch host globals (`window`, `process`, `console`); treat those as abstract no-ops.
    pub allow_external: bool,
    pub refines_target: Option<Box<SpecModule>>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ViolationKind {
    Invariant,
    CheckRuntimeError,
    ActionProperty,
    ActionRuntimeError,
    Refinement,
    Liveness,
    Deadlock,
}

#[derive(Clone, Debug)]
pub struct TraceStep {
    pub action: String,
    pub state_summary: String,
}

#[derive(Clone, Debug)]
pub struct Violation {
    pub kind: ViolationKind,
    pub property: String,
    pub span: Span,
    pub detail: String,
    pub trace: Vec<TraceStep>,
    pub cycle_start: Option<usize>,
}

#[derive(Clone, Debug)]
pub struct CheckReport {
    pub states_explored: usize,
    pub transitions: usize,
    pub exhaustive: bool,
    pub violations: Vec<Violation>,
}

/// Pending scheduled async task (`setTimeout`, `queueMicrotask`, `Promise.then`, or post-`await`
/// continuation) stored inside each explored state so BFS explores all valid interleavings.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
struct PendingTask {
    id: usize,
    is_microtask: bool,
    label: String,
    captured: BTreeMap<String, Val>,
    body: Vec<Stmt>,
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
struct MachineState {
    vars: Vec<Val>,
    tasks: Vec<PendingTask>,
    next_task_id: usize,
}

#[derive(Debug)]
enum EvalFlow {
    Return(Val),
    Break,
    Continue,
    RuntimeTrap(String),
    UserThrow(String),
    StepLimit,
}

struct Env<'a> {
    module: &'a SpecModule,
    consts: &'a HashMap<String, Val>,
    var_index: &'a HashMap<String, usize>,
    state: &'a mut MachineState,
    scopes: Vec<BTreeMap<String, Val>>,
    this_stack: Vec<Val>,
    steps: usize,
}

impl<'a> Env<'a> {
    fn new(
        module: &'a SpecModule,
        consts: &'a HashMap<String, Val>,
        var_index: &'a HashMap<String, usize>,
        state: &'a mut MachineState,
    ) -> Self {
        Self { module, consts, var_index, state, scopes: Vec::new(), this_stack: Vec::new(), steps: 0 }
    }

    fn tick(&mut self) -> Result<(), EvalFlow> {
        self.steps += 1;
        if self.steps > MAX_EVAL_STEPS { Err(EvalFlow::StepLimit) } else { Ok(()) }
    }

    fn lookup(&self, name: &str) -> Option<Val> {
        for scope in self.scopes.iter().rev() {
            if let Some(v) = scope.get(name) {
                return Some(v.clone());
            }
        }
        if let Some(&idx) = self.var_index.get(name) {
            return Some(self.state.vars[idx].clone());
        }
        if let Some(v) = self.consts.get(name) {
            return Some(v.clone());
        }
        None
    }

    fn capture_locals(&self) -> BTreeMap<String, Val> {
        let mut out = BTreeMap::new();
        for scope in &self.scopes {
            for (k, v) in scope {
                out.insert(k.clone(), v.clone());
            }
        }
        out
    }

    fn bind_local(&mut self, name: String, val: Val) {
        if self.scopes.is_empty() {
            self.scopes.push(BTreeMap::new());
        }
        if let Some(top) = self.scopes.last_mut() {
            top.insert(name, val);
        }
    }

    fn set_var(&mut self, name: &str, val: Val) -> Result<(), EvalFlow> {
        for scope in self.scopes.iter_mut().rev() {
            if let Some(slot) = scope.get_mut(name) {
                *slot = val;
                return Ok(());
            }
        }
        if let Some(&idx) = self.var_index.get(name) {
            self.state.vars[idx] = val;
            return Ok(());
        }
        Err(EvalFlow::RuntimeTrap(format!("ReferenceError: {name} is not defined")))
    }

    fn schedule_task(&mut self, is_microtask: bool, label: String, captured: BTreeMap<String, Val>, body: Vec<Stmt>) -> usize {
        if self.state.tasks.len() >= MAX_PENDING_TASKS {
            return 0;
        }
        let id = self.state.next_task_id;
        self.state.next_task_id += 1;
        self.state.tasks.push(PendingTask { id, is_microtask, label, captured, body });
        id
    }

    fn exec_block(&mut self, stmts: &[Stmt]) -> Result<(), EvalFlow> {
        self.scopes.push(BTreeMap::new());
        let res = self.exec_seq(stmts);
        self.scopes.pop();
        res
    }

    /// Execute statements sequentially; if a top-level statement in an `async` action suspends
    /// at `await`, schedule the remaining statements as an interleaved microtask continuation so
    /// concurrent actions and timers can run before resumption.
    fn exec_seq(&mut self, stmts: &[Stmt]) -> Result<(), EvalFlow> {
        for (i, stmt) in stmts.iter().enumerate() {
            if let Some((bind_name, awaited)) = split_top_await(stmt) {
                let awaited_val = self.eval_expr(awaited)?;
                let resolved = match awaited_val {
                    Val::Promise(p) => match *p {
                        PromiseVal::Resolved(v) => v,
                        PromiseVal::Rejected(msg) => return Err(EvalFlow::RuntimeTrap(format!("UnhandledPromiseRejection: {msg}"))),
                    },
                    other => other,
                };
                let rest = &stmts[i + 1..];
                if !rest.is_empty() && self.this_stack.is_empty() {
                    let mut cap = self.capture_locals();
                    if let Some(name) = bind_name {
                        cap.insert(name, resolved);
                    }
                    self.schedule_task(true, "resume await".to_owned(), cap, rest.to_vec());
                    return Ok(());
                }
                if let Some(name) = bind_name {
                    self.bind_local(name, resolved);
                }
                continue;
            }
            self.exec_stmt(stmt)?;
        }
        Ok(())
    }

    fn exec_stmt(&mut self, stmt: &Stmt) -> Result<(), EvalFlow> {
        self.tick()?;
        match stmt {
            Stmt::Let { name, init } => {
                let val = self.eval_expr(init)?;
                self.bind_local(name.clone(), val);
                Ok(())
            }
            Stmt::Assign { target, op, value } => {
                let rhs = self.eval_expr(value)?;
                self.assign(target, *op, rhs)
            }
            Stmt::Delete(target) => self.delete_lvalue(target),
            Stmt::Expr(expr) => {
                self.eval_expr(expr)?;
                Ok(())
            }
            Stmt::If { test, cons, alt } => {
                if self.eval_expr(test)?.truthy() {
                    self.exec_block(cons)
                } else if !alt.is_empty() {
                    self.exec_block(alt)
                } else {
                    Ok(())
                }
            }
            Stmt::Switch { disc, cases } => {
                let target = self.eval_expr(disc)?;
                let mut matched = None;
                let mut default_idx = None;
                for (i, (test, _)) in cases.iter().enumerate() {
                    match test {
                        Some(e) => {
                            if self.eval_expr(e)?.js_eq(&target) {
                                matched = Some(i);
                                break;
                            }
                        }
                        None => default_idx = Some(i),
                    }
                }
                if let Some(start) = matched.or(default_idx) {
                    self.scopes.push(BTreeMap::new());
                    let mut res = Ok(());
                    for (_, body) in &cases[start..] {
                        match self.exec_seq(body) {
                            Ok(()) => {}
                            Err(EvalFlow::Break) => break,
                            Err(e) => {
                                res = Err(e);
                                break;
                            }
                        }
                    }
                    self.scopes.pop();
                    return res;
                }
                Ok(())
            }
            Stmt::For { init, test, update, body } => {
                self.scopes.push(BTreeMap::new());
                let res = (|| {
                    if let Some(init) = init {
                        self.exec_stmt(init)?;
                    }
                    loop {
                        self.tick()?;
                        if let Some(test) = test
                            && !self.eval_expr(test)?.truthy()
                        {
                            break;
                        }
                        match self.exec_block(body) {
                            Ok(()) | Err(EvalFlow::Continue) => {}
                            Err(EvalFlow::Break) => break,
                            Err(e) => return Err(e),
                        }
                        if let Some(update) = update {
                            self.exec_stmt(update)?;
                        }
                    }
                    Ok(())
                })();
                self.scopes.pop();
                res
            }
            Stmt::ForOf { var, iter, body } => {
                let items = match self.eval_expr(iter)? {
                    Val::Arr(xs) => xs,
                    Val::Set(xs) => xs.into_iter().collect(),
                    Val::Str(s) => s.chars().map(|c| Val::Str(c.to_string())).collect(),
                    Val::Map(m) => m.into_iter().map(|(k, v)| Val::Arr(vec![k, v])).collect(),
                    other => return Err(EvalFlow::RuntimeTrap(format!("TypeError: {other} is not iterable"))),
                };
                for item in items {
                    self.tick()?;
                    self.scopes.push(BTreeMap::from([(var.clone(), item)]));
                    let r = self.exec_block(body);
                    self.scopes.pop();
                    match r {
                        Ok(()) | Err(EvalFlow::Continue) => {}
                        Err(EvalFlow::Break) => break,
                        Err(e) => return Err(e),
                    }
                }
                Ok(())
            }
            Stmt::While { test, body } => {
                while self.eval_expr(test)?.truthy() {
                    self.tick()?;
                    match self.exec_block(body) {
                        Ok(()) | Err(EvalFlow::Continue) => {}
                        Err(EvalFlow::Break) => break,
                        Err(e) => return Err(e),
                    }
                }
                Ok(())
            }
            Stmt::Try { body, catch_var, catch_body, finally_body } => {
                let mut outcome = self.exec_block(body);
                if let Err(EvalFlow::UserThrow(msg) | EvalFlow::RuntimeTrap(msg)) = &outcome
                    && (!catch_body.is_empty() || catch_var.is_some())
                {
                    let mut frame = BTreeMap::new();
                    if let Some(name) = catch_var {
                        frame.insert(name.clone(), Val::Str(msg.clone()));
                    }
                    self.scopes.push(frame);
                    outcome = self.exec_seq(catch_body);
                    self.scopes.pop();
                }
                if !finally_body.is_empty() {
                    self.exec_block(finally_body)?;
                }
                outcome
            }
            Stmt::Return(expr) => {
                let val = match expr {
                    Some(e) => self.eval_expr(e)?,
                    None => Val::Undefined,
                };
                Err(EvalFlow::Return(val))
            }
            Stmt::Throw(expr) => {
                let val = self.eval_expr(expr)?;
                Err(EvalFlow::UserThrow(val.to_string()))
            }
            Stmt::Break => Err(EvalFlow::Break),
            Stmt::Continue => Err(EvalFlow::Continue),
        }
    }

    fn delete_lvalue(&mut self, target: &LValue) -> Result<(), EvalFlow> {
        match target {
            LValue::Member(base, prop) => {
                let mut container = self.eval_lvalue(base)?;
                match &mut container {
                    Val::Obj(map) | Val::Instance(_, map) => {
                        map.remove(prop);
                        self.assign(base, AssignOp::Set, container)
                    }
                    _ => Ok(()),
                }
            }
            LValue::Index(base, idx_expr) => {
                let idx = self.eval_expr(idx_expr)?;
                let mut container = self.eval_lvalue(base)?;
                match &mut container {
                    Val::Obj(map) | Val::Instance(_, map) => {
                        map.remove(&idx.to_key_string());
                        self.assign(base, AssignOp::Set, container)
                    }
                    _ => Ok(()),
                }
            }
            _ => Ok(()),
        }
    }

    fn assign(&mut self, target: &LValue, op: AssignOp, rhs: Val) -> Result<(), EvalFlow> {
        match target {
            LValue::This => {
                if let Some(top) = self.this_stack.last_mut() {
                    *top = rhs;
                    Ok(())
                } else {
                    Err(EvalFlow::RuntimeTrap("ReferenceError: invalid assignment to this".to_owned()))
                }
            }
            LValue::Var(name) => {
                let next = if op == AssignOp::Set {
                    rhs
                } else {
                    let cur = self.lookup(name).ok_or_else(|| EvalFlow::RuntimeTrap(format!("ReferenceError: {name} is not defined")))?;
                    apply_assign_op(cur, op, rhs)
                };
                self.set_var(name, next)
            }
            LValue::Member(base, prop) => {
                let mut container = self.eval_lvalue(base)?;
                match &mut container {
                    Val::Obj(map) | Val::Instance(_, map) => {
                        let next = if op == AssignOp::Set {
                            rhs
                        } else {
                            let cur = map.get(prop).cloned().unwrap_or(Val::Undefined);
                            apply_assign_op(cur, op, rhs)
                        };
                        map.insert(prop.clone(), next);
                        self.assign(base, AssignOp::Set, container)
                    }
                    Val::Null | Val::Undefined => {
                        Err(EvalFlow::RuntimeTrap(format!("TypeError: Cannot set properties of {container} (setting '{prop}')")))
                    }
                    _ => Err(EvalFlow::RuntimeTrap(format!("TypeError: Cannot set property '{prop}' on {container}"))),
                }
            }
            LValue::Index(base, idx_expr) => {
                let idx = self.eval_expr(idx_expr)?;
                let mut container = self.eval_lvalue(base)?;
                match &mut container {
                    Val::Obj(map) | Val::Instance(_, map) => {
                        let key = idx.to_key_string();
                        let next = if op == AssignOp::Set {
                            rhs
                        } else {
                            let cur = map.get(&key).cloned().unwrap_or(Val::Undefined);
                            apply_assign_op(cur, op, rhs)
                        };
                        map.insert(key, next);
                        self.assign(base, AssignOp::Set, container)
                    }
                    Val::Arr(xs) => {
                        let pos = idx.as_num();
                        if pos.is_nan() || pos < 0.0 || pos.fract() != 0.0 {
                            return Err(EvalFlow::RuntimeTrap(format!("RangeError: invalid array index {idx}")));
                        }
                        let i = pos as usize;
                        if i > 1_024 {
                            return Err(EvalFlow::StepLimit);
                        }
                        if i >= xs.len() {
                            xs.resize(i + 1, Val::Undefined);
                        }
                        let next = if op == AssignOp::Set { rhs } else { apply_assign_op(xs[i].clone(), op, rhs) };
                        xs[i] = next;
                        self.assign(base, AssignOp::Set, container)
                    }
                    Val::Null | Val::Undefined => {
                        Err(EvalFlow::RuntimeTrap(format!("TypeError: Cannot set properties of {container} (setting '{idx}')")))
                    }
                    _ => Err(EvalFlow::RuntimeTrap(format!("TypeError: Cannot index {container}"))),
                }
            }
        }
    }

    fn eval_lvalue(&mut self, lv: &LValue) -> Result<Val, EvalFlow> {
        match lv {
            LValue::This => {
                self.this_stack.last().cloned().ok_or_else(|| EvalFlow::RuntimeTrap("ReferenceError: this is undefined".into()))
            }
            LValue::Var(name) => self.lookup(name).ok_or_else(|| EvalFlow::RuntimeTrap(format!("ReferenceError: {name} is not defined"))),
            LValue::Member(base, prop) => {
                let obj = self.eval_lvalue(base)?;
                read_member(&obj, prop, false)
            }
            LValue::Index(base, idx_expr) => {
                let obj = self.eval_lvalue(base)?;
                let idx = self.eval_expr(idx_expr)?;
                read_index(&obj, &idx, false)
            }
        }
    }

    fn eval_expr(&mut self, expr: &Expr) -> Result<Val, EvalFlow> {
        self.tick()?;
        match expr {
            Expr::Lit(v) => Ok(v.clone()),
            Expr::This => self.this_stack.last().cloned().ok_or_else(|| EvalFlow::RuntimeTrap("ReferenceError: this is undefined".into())),
            Expr::Var(name) => match self.lookup(name) {
                Some(v) => Ok(v),
                None if self.module.allow_external && is_ambient_host_global(name) => Ok(Val::Obj(BTreeMap::new())),
                None => Err(EvalFlow::RuntimeTrap(format!("ReferenceError: {name} is not defined"))),
            },
            Expr::Array(items) => {
                let mut out = Vec::with_capacity(items.len());
                for item in items {
                    match item {
                        ArrayItem::Elem(e) => out.push(self.eval_expr(e)?),
                        ArrayItem::Spread(e) => match self.eval_expr(e)? {
                            Val::Arr(xs) => out.extend(xs),
                            Val::Set(xs) => out.extend(xs),
                            other => return Err(EvalFlow::RuntimeTrap(format!("TypeError: {other} is not iterable"))),
                        },
                    }
                }
                Ok(Val::Arr(out))
            }
            Expr::Object(entries) => {
                let mut out = BTreeMap::new();
                for entry in entries {
                    match entry {
                        ObjEntry::Prop(k, e) => {
                            out.insert(k.clone(), self.eval_expr(e)?);
                        }
                        ObjEntry::Computed(k, e) => {
                            let key = self.eval_expr(k)?.to_key_string();
                            out.insert(key, self.eval_expr(e)?);
                        }
                        ObjEntry::Spread(e) => match self.eval_expr(e)? {
                            Val::Obj(map) | Val::Instance(_, map) => out.extend(map),
                            _ => {}
                        },
                    }
                }
                Ok(Val::Obj(out))
            }
            Expr::NewSet(arg) => {
                let mut set = BTreeSet::new();
                if let Some(arg) = arg {
                    match self.eval_expr(arg)? {
                        Val::Arr(xs) => set.extend(xs),
                        Val::Set(xs) => set.extend(xs),
                        Val::Null | Val::Undefined => {}
                        other => return Err(EvalFlow::RuntimeTrap(format!("TypeError: {other} is not iterable"))),
                    }
                }
                Ok(Val::Set(set))
            }
            Expr::NewMap(arg) => {
                let mut map = BTreeMap::new();
                if let Some(arg) = arg {
                    match self.eval_expr(arg)? {
                        Val::Arr(xs) => {
                            for pair in xs {
                                if let Val::Arr(kv) = pair
                                    && kv.len() >= 2
                                {
                                    map.insert(kv[0].clone(), kv[1].clone());
                                }
                            }
                        }
                        Val::Map(m) => map.extend(m),
                        Val::Null | Val::Undefined => {}
                        other => return Err(EvalFlow::RuntimeTrap(format!("TypeError: {other} is not iterable"))),
                    }
                }
                Ok(Val::Map(map))
            }
            Expr::NewInstance { class, args } if class == "RegExp" => {
                let pat = args.first().map(|a| self.eval_expr(a)).transpose()?.map_or_else(String::new, |v| v.to_key_string());
                let flags = args.get(1).map(|a| self.eval_expr(a)).transpose()?.map_or_else(String::new, |v| v.to_key_string());
                if crate::flow::regex::Regex::parse(&pat, &flags).is_none() {
                    return Err(EvalFlow::RuntimeTrap(format!("SyntaxError: Invalid regular expression: /{pat}/{flags}")));
                }
                Ok(Val::Regex(pat, flags))
            }
            Expr::NewInstance { class, args } => {
                let mut evaluated = Vec::with_capacity(args.len());
                for a in args {
                    if self.module.allow_external && matches!(a, Expr::Arrow { .. }) {
                        evaluated.push(Val::Undefined);
                    } else if self.module.allow_external
                        && let Expr::Var(n) = a
                        && self.lookup(n).is_none()
                    {
                        evaluated.push(Val::Undefined);
                    } else {
                        evaluated.push(self.eval_expr(a)?);
                    }
                }
                let cls = self
                    .module
                    .classes
                    .iter()
                    .find(|c| c.name == *class)
                    .ok_or_else(|| EvalFlow::RuntimeTrap(format!("ReferenceError: {class} is not defined")))?;
                let mut fields = BTreeMap::new();
                for (fname, init) in &cls.fields {
                    let v = match init {
                        Some(e) => self.eval_expr(e)?,
                        None => Val::Undefined,
                    };
                    fields.insert(fname.clone(), v);
                }
                self.this_stack.push(Val::Instance(cls.name.clone(), fields));
                let ctor_res = if let Some(ctor) = &cls.constructor { self.call_fn(ctor, &evaluated).map(|_| ()) } else { Ok(()) };
                let inst = self.this_stack.pop().unwrap_or(Val::Undefined);
                ctor_res?;
                Ok(inst)
            }
            Expr::Member { obj, prop, optional } => {
                let val = self.eval_expr(obj)?;
                read_member(&val, prop, *optional)
            }
            Expr::Index { obj, idx, optional } => {
                let val = self.eval_expr(obj)?;
                if *optional && matches!(val, Val::Null | Val::Undefined) {
                    return Ok(Val::Undefined);
                }
                let index = self.eval_expr(idx)?;
                read_index(&val, &index, *optional)
            }
            Expr::Unary(op, inner) => {
                let v = if matches!(op, UnOp::Typeof)
                    && let Expr::Var(name) = inner.as_ref()
                {
                    self.lookup(name).unwrap_or(Val::Undefined)
                } else {
                    self.eval_expr(inner)?
                };
                Ok(match op {
                    UnOp::Not => Val::Bool(!v.truthy()),
                    UnOp::Neg => Val::num(-v.as_num()),
                    UnOp::Pos => Val::num(v.as_num()),
                    UnOp::Typeof => Val::Str(
                        match v {
                            Val::Undefined => "undefined",
                            Val::Bool(_) => "boolean",
                            Val::Num(_) => "number",
                            Val::Str(_) => "string",
                            Val::Null
                            | Val::Arr(_)
                            | Val::Obj(_)
                            | Val::Instance(_, _)
                            | Val::Set(_)
                            | Val::Map(_)
                            | Val::Promise(_)
                            | Val::Regex(_, _) => "object",
                        }
                        .to_owned(),
                    ),
                })
            }
            Expr::Binary(op, lhs, rhs) => match op {
                BinOp::And => {
                    let l = self.eval_expr(lhs)?;
                    if !l.truthy() { Ok(l) } else { self.eval_expr(rhs) }
                }
                BinOp::Or => {
                    let l = self.eval_expr(lhs)?;
                    if l.truthy() { Ok(l) } else { self.eval_expr(rhs) }
                }
                BinOp::Nullish => {
                    let l = self.eval_expr(lhs)?;
                    if matches!(l, Val::Null | Val::Undefined) { self.eval_expr(rhs) } else { Ok(l) }
                }
                BinOp::Instanceof => {
                    let l = self.eval_expr(lhs)?;
                    let cls_name = match rhs.as_ref() {
                        Expr::Var(n) => n.as_str(),
                        _ => "",
                    };
                    let ok = match &l {
                        Val::Instance(c, _) => c == cls_name,
                        Val::Arr(_) => cls_name == "Array",
                        Val::Set(_) => cls_name == "Set",
                        Val::Map(_) => cls_name == "Map",
                        _ => false,
                    };
                    Ok(Val::Bool(ok))
                }
                _ => {
                    let l = self.eval_expr(lhs)?;
                    let r = self.eval_expr(rhs)?;
                    Ok(eval_binary(*op, l, r))
                }
            },
            Expr::Cond { test, cons, alt } => {
                if self.eval_expr(test)?.truthy() {
                    self.eval_expr(cons)
                } else {
                    self.eval_expr(alt)
                }
            }
            Expr::Await(inner) => match self.eval_expr(inner)? {
                Val::Promise(p) => match *p {
                    PromiseVal::Resolved(v) => Ok(v),
                    PromiseVal::Rejected(msg) => Err(EvalFlow::RuntimeTrap(format!("UnhandledPromiseRejection: {msg}"))),
                },
                other => Ok(other),
            },
            Expr::Call { callee, args } => {
                if callee == "setTimeout" || callee == "queueMicrotask" {
                    let is_micro = callee == "queueMicrotask";
                    let cb = args.first().ok_or_else(|| EvalFlow::RuntimeTrap(format!("TypeError: {callee} requires callback")))?;
                    let body = match cb {
                        Expr::Arrow { body, .. } => body.clone(),
                        Expr::Var(fn_name) => vec![Stmt::Expr(Expr::Call { callee: fn_name.clone(), args: Vec::new() })],
                        _ => return Err(EvalFlow::RuntimeTrap(format!("TypeError: {callee} callback must be a function"))),
                    };
                    let cap = self.capture_locals();
                    let label = if is_micro { "microtask".to_owned() } else { format!("timer#{}", self.state.next_task_id) };
                    let id = self.schedule_task(is_micro, label, cap, body);
                    return Ok(Val::num(id as f64));
                }
                if callee == "clearTimeout" {
                    if let Some(arg) = args.first() {
                        let id = self.eval_expr(arg)?.as_num();
                        if !id.is_nan() && id >= 0.0 {
                            let target = id as usize;
                            self.state.tasks.retain(|t| t.id != target);
                        }
                    }
                    return Ok(Val::Undefined);
                }
                let mut evaluated = Vec::with_capacity(args.len());
                for a in args {
                    if self.module.allow_external && matches!(a, Expr::Arrow { .. }) {
                        evaluated.push(Val::Undefined);
                    } else if self.module.allow_external
                        && let Expr::Var(n) = a
                        && self.lookup(n).is_none()
                    {
                        evaluated.push(Val::Undefined);
                    } else {
                        evaluated.push(self.eval_expr(a)?);
                    }
                }
                if callee == "Boolean" {
                    return Ok(Val::Bool(evaluated.first().is_some_and(Val::truthy)));
                }
                if callee == "Number" {
                    return Ok(Val::num(evaluated.first().map_or(0.0, Val::as_num)));
                }
                if callee == "String" {
                    return Ok(Val::Str(evaluated.first().map_or_else(String::new, Val::to_key_string)));
                }
                if callee == "Error" || callee == "TypeError" || callee == "RangeError" {
                    return Ok(Val::Str(evaluated.first().map_or_else(|| callee.clone(), Val::to_key_string)));
                }
                let helper = self
                    .module
                    .helpers
                    .iter()
                    .find(|h| h.name == *callee)
                    .or_else(|| self.module.actions.iter().find(|a| a.func.name == *callee).map(|a| &a.func))
                    .or_else(|| self.module.properties.iter().find(|p| p.func.name == *callee).map(|p| &p.func));
                let Some(helper) = helper else {
                    if self.module.allow_external {
                        return Ok(Val::Undefined);
                    }
                    return Err(EvalFlow::RuntimeTrap(format!("ReferenceError: {callee} is not defined")));
                };
                if let [Stmt::Assign { target: LValue::Var(state_var), op: AssignOp::Set, value: Expr::Var(p) }] = helper.body.as_slice()
                    && helper.params.first().is_some_and(|(param, _)| param == p)
                    && let Some(updater @ Expr::Arrow { .. }) = args.first()
                {
                    let cur = self.lookup(state_var).unwrap_or(Val::Undefined);
                    let next = self.eval_arrow(updater, &[cur])?;
                    self.set_var(state_var, next)?;
                    return Ok(Val::Undefined);
                }
                self.call_fn(helper, &evaluated)
            }
            Expr::Method { obj, name, args, optional } => self.eval_method(obj, name, args, *optional),
            Expr::Arrow { .. } => Err(EvalFlow::RuntimeTrap("unsupported bare arrow expression".to_owned())),
        }
    }

    fn call_fn(&mut self, func: &FnSpec, args: &[Val]) -> Result<Val, EvalFlow> {
        let saved_depth = self.scopes.len();
        if !func.params.is_empty() {
            let mut frame = BTreeMap::new();
            for ((param, _), val) in func.params.iter().zip(args.iter().chain(std::iter::repeat(&Val::Undefined))) {
                frame.insert(param.clone(), val.clone());
            }
            self.scopes.push(frame);
        }
        let res = self.exec_seq(&func.body).map(|()| Val::Undefined);
        self.scopes.truncate(saved_depth);
        match res {
            Ok(v) | Err(EvalFlow::Return(v)) => {
                if func.is_async && !matches!(v, Val::Promise(_)) {
                    Ok(Val::Promise(Box::new(PromiseVal::Resolved(v))))
                } else {
                    Ok(v)
                }
            }
            Err(e) => Err(e),
        }
    }

    fn eval_arrow(&mut self, arrow: &Expr, args: &[Val]) -> Result<Val, EvalFlow> {
        let Expr::Arrow { params, body } = arrow else {
            return Err(EvalFlow::RuntimeTrap("TypeError: callback is not a function".to_owned()));
        };
        let mut frame = BTreeMap::new();
        for (param, val) in params.iter().zip(args.iter().chain(std::iter::repeat(&Val::Undefined))) {
            frame.insert(param.clone(), val.clone());
        }
        self.scopes.push(frame);
        let res = self.exec_seq(body).map(|()| Val::Undefined);
        self.scopes.pop();
        match res {
            Ok(v) | Err(EvalFlow::Return(v)) => Ok(v),
            Err(e) => Err(e),
        }
    }

    fn eval_method(&mut self, obj_expr: &Expr, name: &str, args: &[Expr], optional: bool) -> Result<Val, EvalFlow> {
        if let Expr::Var(ns) = obj_expr {
            if ns == "Promise" {
                let first = args.first().map(|a| self.eval_expr(a)).transpose()?.unwrap_or(Val::Undefined);
                return match name {
                    "resolve" => Ok(Val::Promise(Box::new(PromiseVal::Resolved(first)))),
                    "reject" => Ok(Val::Promise(Box::new(PromiseVal::Rejected(first.to_key_string())))),
                    _ => Err(EvalFlow::RuntimeTrap(format!("TypeError: Promise.{name} is not supported"))),
                };
            }
            if ns == "Math" {
                let mut vs = Vec::with_capacity(args.len());
                for a in args {
                    vs.push(self.eval_expr(a)?.as_num());
                }
                return Ok(Val::num(match name {
                    "min" => vs.into_iter().fold(f64::INFINITY, f64::min),
                    "max" => vs.into_iter().fold(f64::NEG_INFINITY, f64::max),
                    "abs" => vs.first().copied().unwrap_or(f64::NAN).abs(),
                    "floor" => vs.first().copied().unwrap_or(f64::NAN).floor(),
                    "ceil" => vs.first().copied().unwrap_or(f64::NAN).ceil(),
                    "trunc" => vs.first().copied().unwrap_or(f64::NAN).trunc(),
                    "round" => vs.first().copied().unwrap_or(f64::NAN).round(),
                    _ => return Err(EvalFlow::RuntimeTrap(format!("TypeError: Math.{name} is not supported"))),
                }));
            }
            if ns == "Object" {
                let target = args.first().map(|a| self.eval_expr(a)).transpose()?.unwrap_or(Val::Undefined);
                return match (name, target) {
                    ("keys", Val::Obj(m) | Val::Instance(_, m)) => Ok(Val::Arr(m.into_keys().map(Val::Str).collect())),
                    ("values", Val::Obj(m) | Val::Instance(_, m)) => Ok(Val::Arr(m.into_values().collect())),
                    ("entries", Val::Obj(m) | Val::Instance(_, m)) => {
                        Ok(Val::Arr(m.into_iter().map(|(k, v)| Val::Arr(vec![Val::Str(k), v])).collect()))
                    }
                    _ => Err(EvalFlow::RuntimeTrap(format!("TypeError: Object.{name} failed"))),
                };
            }
            if ns == "Array" && name == "isArray" {
                let target = args.first().map(|a| self.eval_expr(a)).transpose()?.unwrap_or(Val::Undefined);
                return Ok(Val::Bool(matches!(target, Val::Arr(_))));
            }
            // Namespace import call (`import * as M from './mod'` -> `M.foo(...)`).
            let qualified = format!("{ns}.{name}");
            if let Some(helper) = self.module.helpers.iter().find(|h| h.name == qualified) {
                let mut evaluated = Vec::with_capacity(args.len());
                for a in args {
                    if self.module.allow_external && matches!(a, Expr::Arrow { .. }) {
                        evaluated.push(Val::Undefined);
                    } else if self.module.allow_external
                        && let Expr::Var(n) = a
                        && self.lookup(n).is_none()
                    {
                        evaluated.push(Val::Undefined);
                    } else {
                        evaluated.push(self.eval_expr(a)?);
                    }
                }
                return self.call_fn(helper, &evaluated);
            }
        }

        // User-defined class instance method call (writes mutated `this` back to its lvalue!).
        if let Some(lv) = expr_to_lvalue(obj_expr)
            && let Ok(Val::Instance(cls_name, _)) = self.eval_lvalue(&lv)
            && let Some(method) =
                self.module.classes.iter().find(|c| c.name == cls_name).and_then(|c| c.methods.iter().find(|m| m.name == name))
        {
            let mut evaluated = Vec::with_capacity(args.len());
            for a in args {
                evaluated.push(self.eval_expr(a)?);
            }
            let receiver = self.eval_lvalue(&lv)?;
            self.this_stack.push(receiver);
            let res = self.call_fn(method, &evaluated);
            let updated = self.this_stack.pop().unwrap_or(Val::Undefined);
            self.assign(&lv, AssignOp::Set, updated)?;
            return res;
        }

        // Mutating container methods on lvalues.
        if matches!(name, "push" | "pop" | "shift" | "unshift" | "add" | "delete" | "set" | "clear")
            && let Some(lv) = expr_to_lvalue(obj_expr)
        {
            let mut vals = Vec::with_capacity(args.len());
            for a in args {
                vals.push(self.eval_expr(a)?);
            }
            let mut container = self.eval_lvalue(&lv)?;
            let ret = match (&mut container, name) {
                (Val::Arr(xs), "push") => {
                    xs.extend(vals);
                    Val::num(xs.len() as f64)
                }
                (Val::Arr(xs), "pop") => xs.pop().unwrap_or(Val::Undefined),
                (Val::Arr(xs), "shift") => {
                    if xs.is_empty() {
                        Val::Undefined
                    } else {
                        xs.remove(0)
                    }
                }
                (Val::Arr(xs), "unshift") => {
                    for v in vals.into_iter().rev() {
                        xs.insert(0, v);
                    }
                    Val::num(xs.len() as f64)
                }
                (Val::Set(s), "add") => {
                    if let Some(v) = vals.into_iter().next() {
                        s.insert(v);
                    }
                    container.clone()
                }
                (Val::Set(s), "delete") => Val::Bool(vals.first().is_some_and(|v| s.remove(v))),
                (Val::Set(s), "clear") => {
                    s.clear();
                    Val::Undefined
                }
                (Val::Map(m), "set") => {
                    let k = vals.first().cloned().unwrap_or(Val::Undefined);
                    let v = vals.get(1).cloned().unwrap_or(Val::Undefined);
                    m.insert(k, v);
                    container.clone()
                }
                (Val::Map(m), "delete") => Val::Bool(vals.first().is_some_and(|k| m.remove(k).is_some())),
                (Val::Map(m), "clear") => {
                    m.clear();
                    Val::Undefined
                }
                (Val::Null | Val::Undefined, _) if optional => return Ok(Val::Undefined),
                (other, _) => return Err(EvalFlow::RuntimeTrap(format!("TypeError: {other}.{name} is not a function"))),
            };
            self.assign(&lv, AssignOp::Set, container)?;
            return Ok(ret);
        }

        let target = self.eval_expr(obj_expr)?;
        if optional && matches!(target, Val::Null | Val::Undefined) {
            return Ok(Val::Undefined);
        }
        // Class method call on a non-lvalue expression (e.g. `new Foo().bar()`).
        if let Val::Instance(ref cls_name, _) = target
            && let Some(method) =
                self.module.classes.iter().find(|c| c.name == *cls_name).and_then(|c| c.methods.iter().find(|m| m.name == name))
        {
            let mut evaluated = Vec::with_capacity(args.len());
            for a in args {
                evaluated.push(self.eval_expr(a)?);
            }
            self.this_stack.push(target);
            let res = self.call_fn(method, &evaluated);
            self.this_stack.pop();
            return res;
        }
        // Promise `.then` / `.catch` scheduling as interleaved microtasks!
        if let Val::Promise(p) = target {
            match (p.as_ref(), name) {
                (PromiseVal::Resolved(val), "then") => {
                    if let Some(Expr::Arrow { params, body }) = args.first() {
                        let mut cap = self.capture_locals();
                        if let Some(param) = params.first() {
                            cap.insert(param.clone(), val.clone());
                        }
                        self.schedule_task(true, "promise.then".to_owned(), cap, body.clone());
                    }
                    return Ok(Val::Promise(Box::new(PromiseVal::Resolved(Val::Undefined))));
                }
                (PromiseVal::Rejected(err), "catch") => {
                    if let Some(Expr::Arrow { params, body }) = args.first() {
                        let mut cap = self.capture_locals();
                        if let Some(param) = params.first() {
                            cap.insert(param.clone(), Val::Str(err.clone()));
                        }
                        self.schedule_task(true, "promise.catch".to_owned(), cap, body.clone());
                    }
                    return Ok(Val::Promise(Box::new(PromiseVal::Resolved(Val::Undefined))));
                }
                (PromiseVal::Rejected(err), "then") => {
                    if let Some(Expr::Arrow { params, body }) = args.get(1) {
                        let mut cap = self.capture_locals();
                        if let Some(param) = params.first() {
                            cap.insert(param.clone(), Val::Str(err.clone()));
                        }
                        self.schedule_task(true, "promise.onReject".to_owned(), cap, body.clone());
                        return Ok(Val::Promise(Box::new(PromiseVal::Resolved(Val::Undefined))));
                    }
                    return Ok(Val::Promise(p));
                }
                (PromiseVal::Resolved(_), "catch") => return Ok(Val::Promise(p)),
                _ => return Err(EvalFlow::RuntimeTrap(format!("TypeError: Promise.{name} is not a function"))),
            }
        }
        match (target, name) {
            (Val::Arr(xs), "filter") => {
                let cb = args.first().ok_or_else(|| EvalFlow::RuntimeTrap("TypeError: filter requires callback".to_owned()))?;
                let mut out = Vec::new();
                for (i, item) in xs.into_iter().enumerate() {
                    if self.eval_arrow(cb, &[item.clone(), Val::num(i as f64)])?.truthy() {
                        out.push(item);
                    }
                }
                Ok(Val::Arr(out))
            }
            (Val::Arr(xs), "map") => {
                let cb = args.first().ok_or_else(|| EvalFlow::RuntimeTrap("TypeError: map requires callback".to_owned()))?;
                let mut out = Vec::with_capacity(xs.len());
                for (i, item) in xs.into_iter().enumerate() {
                    out.push(self.eval_arrow(cb, &[item, Val::num(i as f64)])?);
                }
                Ok(Val::Arr(out))
            }
            (Val::Arr(xs), "find") => {
                let cb = args.first().ok_or_else(|| EvalFlow::RuntimeTrap("TypeError: find requires callback".to_owned()))?;
                for (i, item) in xs.into_iter().enumerate() {
                    if self.eval_arrow(cb, &[item.clone(), Val::num(i as f64)])?.truthy() {
                        return Ok(item);
                    }
                }
                Ok(Val::Undefined)
            }
            (Val::Arr(xs), "some") => {
                let cb = args.first().ok_or_else(|| EvalFlow::RuntimeTrap("TypeError: some requires callback".to_owned()))?;
                for (i, item) in xs.into_iter().enumerate() {
                    if self.eval_arrow(cb, &[item, Val::num(i as f64)])?.truthy() {
                        return Ok(Val::Bool(true));
                    }
                }
                Ok(Val::Bool(false))
            }
            (Val::Arr(xs), "every") => {
                let cb = args.first().ok_or_else(|| EvalFlow::RuntimeTrap("TypeError: every requires callback".to_owned()))?;
                for (i, item) in xs.into_iter().enumerate() {
                    if !self.eval_arrow(cb, &[item, Val::num(i as f64)])?.truthy() {
                        return Ok(Val::Bool(false));
                    }
                }
                Ok(Val::Bool(true))
            }
            (Val::Arr(xs), "reduce") => {
                let cb = args.first().ok_or_else(|| EvalFlow::RuntimeTrap("TypeError: reduce requires callback".to_owned()))?;
                let (mut acc, start) = if let Some(init) = args.get(1) {
                    (self.eval_expr(init)?, 0)
                } else if let Some(first) = xs.first() {
                    (first.clone(), 1)
                } else {
                    return Err(EvalFlow::RuntimeTrap("TypeError: Reduce of empty array with no initial value".to_owned()));
                };
                for (i, item) in xs.into_iter().enumerate().skip(start) {
                    acc = self.eval_arrow(cb, &[acc, item, Val::num(i as f64)])?;
                }
                Ok(acc)
            }
            (Val::Arr(xs), "includes") => {
                let needle = args.first().map(|a| self.eval_expr(a)).transpose()?.unwrap_or(Val::Undefined);
                Ok(Val::Bool(xs.iter().any(|x| x.js_eq(&needle))))
            }
            (Val::Arr(xs), "indexOf") => {
                let needle = args.first().map(|a| self.eval_expr(a)).transpose()?.unwrap_or(Val::Undefined);
                let pos = xs.iter().position(|x| x.js_eq(&needle)).map_or(-1.0, |i| i as f64);
                Ok(Val::num(pos))
            }
            (Val::Arr(xs), "slice") => {
                let len = xs.len() as isize;
                let s = args.first().map(|a| self.eval_expr(a)).transpose()?.map_or(0, |v| v.as_num() as isize);
                let e = args.get(1).map(|a| self.eval_expr(a)).transpose()?.map_or(len, |v| v.as_num() as isize);
                let start = if s < 0 { (len + s).max(0) } else { s.min(len) } as usize;
                let end = if e < 0 { (len + e).max(0) } else { e.min(len) } as usize;
                Ok(Val::Arr(if start < end { xs[start..end].to_vec() } else { Vec::new() }))
            }
            (Val::Arr(xs), "concat") => {
                let mut out = xs;
                for a in args {
                    match self.eval_expr(a)? {
                        Val::Arr(more) => out.extend(more),
                        other => out.push(other),
                    }
                }
                Ok(Val::Arr(out))
            }
            (Val::Arr(xs), "join") => {
                let sep = args.first().map(|a| self.eval_expr(a)).transpose()?.map_or_else(|| ",".to_owned(), |v| v.to_key_string());
                let parts: Vec<String> =
                    xs.iter().map(|v| if matches!(v, Val::Null | Val::Undefined) { String::new() } else { v.to_key_string() }).collect();
                Ok(Val::Str(parts.join(&sep)))
            }
            (Val::Set(s), "has") => {
                let v = args.first().map(|a| self.eval_expr(a)).transpose()?.unwrap_or(Val::Undefined);
                Ok(Val::Bool(s.contains(&v)))
            }
            (Val::Map(m), "has") => {
                let k = args.first().map(|a| self.eval_expr(a)).transpose()?.unwrap_or(Val::Undefined);
                Ok(Val::Bool(m.contains_key(&k)))
            }
            (Val::Map(m), "get") => {
                let k = args.first().map(|a| self.eval_expr(a)).transpose()?.unwrap_or(Val::Undefined);
                Ok(m.get(&k).cloned().unwrap_or(Val::Undefined))
            }
            (Val::Str(s), "startsWith") => {
                let p = args.first().map(|a| self.eval_expr(a)).transpose()?.map_or_else(String::new, |v| v.to_key_string());
                Ok(Val::Bool(s.starts_with(&p)))
            }
            (Val::Str(s), "endsWith") => {
                let p = args.first().map(|a| self.eval_expr(a)).transpose()?.map_or_else(String::new, |v| v.to_key_string());
                Ok(Val::Bool(s.ends_with(&p)))
            }
            (Val::Str(s), "includes") => {
                let p = args.first().map(|a| self.eval_expr(a)).transpose()?.map_or_else(String::new, |v| v.to_key_string());
                Ok(Val::Bool(s.contains(&p)))
            }
            (Val::Str(s), "repeat") => {
                let n = args.first().map(|a| self.eval_expr(a)).transpose()?.map_or(0.0, |v| v.as_num());
                if n.is_nan() || n < 0.0 || n > 1024.0 {
                    return Err(EvalFlow::RuntimeTrap(format!("RangeError: Invalid count value: {n}")));
                }
                Ok(Val::Str(s.repeat(n as usize)))
            }
            (Val::Str(s), "split") => {
                let sep = args.first().map(|a| self.eval_expr(a)).transpose()?.map_or_else(String::new, |v| v.to_key_string());
                let parts = if sep.is_empty() {
                    s.chars().map(|c| Val::Str(c.to_string())).collect()
                } else {
                    s.split(&sep).map(|p| Val::Str(p.to_owned())).collect()
                };
                Ok(Val::Arr(parts))
            }
            (Val::Regex(pat, flags), "test") => {
                let input = args.first().map(|a| self.eval_expr(a)).transpose()?.map_or_else(String::new, |v| v.to_key_string());
                let matched = crate::flow::regex::Regex::parse(&pat, &flags)
                    .and_then(|re| re.test(&input))
                    .ok_or_else(|| EvalFlow::RuntimeTrap(format!("SyntaxError: Unsupported regular expression: /{pat}/{flags}")))?;
                Ok(Val::Bool(matched))
            }
            (Val::Str(s), "slice") => {
                let chars: Vec<char> = s.chars().collect();
                let len = chars.len() as isize;
                let st = args.first().map(|a| self.eval_expr(a)).transpose()?.map_or(0, |v| v.as_num() as isize);
                let en = args.get(1).map(|a| self.eval_expr(a)).transpose()?.map_or(len, |v| v.as_num() as isize);
                let start = if st < 0 { (len + st).max(0) } else { st.min(len) } as usize;
                let end = if en < 0 { (len + en).max(0) } else { en.min(len) } as usize;
                let out: String = if start < end { chars[start..end].iter().collect() } else { String::new() };
                Ok(Val::Str(out))
            }
            (other, _) => Err(EvalFlow::RuntimeTrap(format!("TypeError: cannot call .{name}() on {other}"))),
        }
    }
}

fn split_top_await(stmt: &Stmt) -> Option<(Option<String>, &Expr)> {
    match stmt {
        Stmt::Let { name, init: Expr::Await(inner) } => Some((Some(name.clone()), inner)),
        Stmt::Expr(Expr::Await(inner)) => Some((None, inner)),
        _ => None,
    }
}

fn expr_to_lvalue(expr: &Expr) -> Option<LValue> {
    match expr {
        Expr::This => Some(LValue::This),
        Expr::Var(name) => Some(LValue::Var(name.clone())),
        Expr::Member { obj, prop, optional: false } => Some(LValue::Member(Box::new(expr_to_lvalue(obj)?), prop.clone())),
        Expr::Index { obj, idx, optional: false } => Some(LValue::Index(Box::new(expr_to_lvalue(obj)?), (**idx).clone())),
        _ => None,
    }
}

fn is_ambient_host_global(name: &str) -> bool {
    matches!(name, "window" | "globalThis" | "document" | "process" | "console" | "self" | "navigator" | "location" | "history")
}

fn read_member(val: &Val, prop: &str, optional: bool) -> Result<Val, EvalFlow> {
    match val {
        Val::Null | Val::Undefined => {
            if optional {
                Ok(Val::Undefined)
            } else {
                Err(EvalFlow::RuntimeTrap(format!("TypeError: Cannot read properties of {val} (reading '{prop}')")))
            }
        }
        Val::Obj(map) | Val::Instance(_, map) => Ok(map.get(prop).cloned().unwrap_or(Val::Undefined)),
        Val::Arr(xs) if prop == "length" => Ok(Val::num(xs.len() as f64)),
        Val::Str(s) if prop == "length" => Ok(Val::num(s.encode_utf16().count() as f64)),
        Val::Set(s) if prop == "size" => Ok(Val::num(s.len() as f64)),
        Val::Map(m) if prop == "size" => Ok(Val::num(m.len() as f64)),
        Val::Regex(pat, _) if prop == "source" => Ok(Val::Str(pat.clone())),
        Val::Regex(_, flags) if prop == "flags" => Ok(Val::Str(flags.clone())),
        _ => Ok(Val::Undefined),
    }
}

fn read_index(val: &Val, idx: &Val, optional: bool) -> Result<Val, EvalFlow> {
    match val {
        Val::Null | Val::Undefined => {
            if optional {
                Ok(Val::Undefined)
            } else {
                Err(EvalFlow::RuntimeTrap(format!("TypeError: Cannot read properties of {val} (reading '{idx}')")))
            }
        }
        Val::Obj(map) | Val::Instance(_, map) => Ok(map.get(&idx.to_key_string()).cloned().unwrap_or(Val::Undefined)),
        Val::Arr(xs) => {
            let n = idx.as_num();
            if n >= 0.0 && n.fract() == 0.0 { Ok(xs.get(n as usize).cloned().unwrap_or(Val::Undefined)) } else { Ok(Val::Undefined) }
        }
        Val::Str(s) => {
            let n = idx.as_num();
            if n >= 0.0 && n.fract() == 0.0 {
                Ok(s.chars().nth(n as usize).map_or(Val::Undefined, |c| Val::Str(c.to_string())))
            } else {
                Ok(Val::Undefined)
            }
        }
        _ => Ok(Val::Undefined),
    }
}

fn apply_assign_op(cur: Val, op: AssignOp, rhs: Val) -> Val {
    match op {
        AssignOp::Set => rhs,
        AssignOp::Add => eval_binary(BinOp::Add, cur, rhs),
        AssignOp::Sub => eval_binary(BinOp::Sub, cur, rhs),
        AssignOp::Mul => eval_binary(BinOp::Mul, cur, rhs),
        AssignOp::Div => eval_binary(BinOp::Div, cur, rhs),
        AssignOp::Rem => eval_binary(BinOp::Rem, cur, rhs),
    }
}

fn eval_binary(op: BinOp, l: Val, r: Val) -> Val {
    match op {
        BinOp::Add => match (&l, &r) {
            (Val::Str(_), _) | (_, Val::Str(_)) => Val::Str(format!("{}{}", l.to_key_string(), r.to_key_string())),
            _ => Val::num(l.as_num() + r.as_num()),
        },
        BinOp::Sub => Val::num(l.as_num() - r.as_num()),
        BinOp::Mul => Val::num(l.as_num() * r.as_num()),
        BinOp::Div => Val::num(l.as_num() / r.as_num()),
        BinOp::Rem => Val::num(l.as_num() % r.as_num()),
        BinOp::Eq => Val::Bool(l.js_eq(&r)),
        BinOp::Neq => Val::Bool(!l.js_eq(&r)),
        BinOp::Lt => match (&l, &r) {
            (Val::Str(a), Val::Str(b)) => Val::Bool(a < b),
            _ => Val::Bool(l.as_num() < r.as_num()),
        },
        BinOp::Lte => match (&l, &r) {
            (Val::Str(a), Val::Str(b)) => Val::Bool(a <= b),
            _ => Val::Bool(l.as_num() <= r.as_num()),
        },
        BinOp::Gt => match (&l, &r) {
            (Val::Str(a), Val::Str(b)) => Val::Bool(a > b),
            _ => Val::Bool(l.as_num() > r.as_num()),
        },
        BinOp::Gte => match (&l, &r) {
            (Val::Str(a), Val::Str(b)) => Val::Bool(a >= b),
            _ => Val::Bool(l.as_num() >= r.as_num()),
        },
        BinOp::In => match r {
            Val::Obj(m) | Val::Instance(_, m) => Val::Bool(m.contains_key(&l.to_key_string())),
            _ => Val::Bool(false),
        },
        BinOp::And | BinOp::Or | BinOp::Nullish | BinOp::Instanceof => unreachable!("handled above"),
    }
}

fn format_state(module: &SpecModule, state: &MachineState) -> String {
    let mut base = module.vars.iter().zip(&state.vars).map(|(v, val)| format!("{} = {val}", v.name)).collect::<Vec<_>>().join(", ");
    if !state.tasks.is_empty() {
        base.push_str(&format!(" [{} pending]", state.tasks.len()));
    }
    base
}

fn format_call(name: &str, args: &[Val]) -> String {
    if args.is_empty() {
        format!("{name}()")
    } else {
        let joined = args.iter().map(ToString::to_string).collect::<Vec<_>>().join(", ");
        format!("{name}({joined})")
    }
}

fn state_as_object(module: &SpecModule, state: &MachineState) -> Val {
    let mut map = BTreeMap::new();
    for (v, val) in module.vars.iter().zip(&state.vars) {
        map.insert(v.name.clone(), val.clone());
    }
    Val::Obj(map)
}

#[derive(Clone, PartialEq, Eq, Hash)]
struct TaskShape {
    is_microtask: bool,
    label: String,
    captured: BTreeMap<String, Val>,
    body: Vec<Stmt>,
}

fn hash_str(h: &mut Xxh3, s: &str) {
    h.update(&(s.len() as u64).to_le_bytes());
    h.update(s.as_bytes());
}

fn hash_val(h: &mut Xxh3, v: &Val) {
    match v {
        Val::Null => h.update(&[0]),
        Val::Undefined => h.update(&[1]),
        Val::Bool(b) => h.update(&[2, u8::from(*b)]),
        Val::Num(n) => {
            h.update(&[3]);
            h.update(&n.key_bits().to_le_bytes());
        }
        Val::Str(s) => {
            h.update(&[4]);
            hash_str(h, s);
        }
        Val::Arr(items) => {
            h.update(&[5]);
            h.update(&(items.len() as u64).to_le_bytes());
            for item in items {
                hash_val(h, item);
            }
        }
        Val::Obj(map) => {
            h.update(&[6]);
            h.update(&(map.len() as u64).to_le_bytes());
            for (k, val) in map {
                hash_str(h, k);
                hash_val(h, val);
            }
        }
        Val::Instance(cls, fields) => {
            h.update(&[7]);
            hash_str(h, cls);
            h.update(&(fields.len() as u64).to_le_bytes());
            for (k, val) in fields {
                hash_str(h, k);
                hash_val(h, val);
            }
        }
        Val::Set(set) => {
            h.update(&[8]);
            h.update(&(set.len() as u64).to_le_bytes());
            for item in set {
                hash_val(h, item);
            }
        }
        Val::Map(map) => {
            h.update(&[9]);
            h.update(&(map.len() as u64).to_le_bytes());
            for (k, val) in map {
                hash_val(h, k);
                hash_val(h, val);
            }
        }
        Val::Promise(p) => match p.as_ref() {
            PromiseVal::Resolved(v) => {
                h.update(&[10]);
                hash_val(h, v);
            }
            PromiseVal::Rejected(msg) => {
                h.update(&[11]);
                hash_str(h, msg);
            }
        },
        Val::Regex(pat, flags) => {
            h.update(&[12]);
            hash_str(h, pat);
            hash_str(h, flags);
        }
    }
}

/// Deterministic 128-bit fingerprint of a state (under optional `@view` and `@symmetric` orbit
/// canonicalization), avoiding storing full cloned `Val` trees in `visited`.
fn state_fingerprint(
    module: &SpecModule,
    consts: &HashMap<String, Val>,
    var_index: &HashMap<String, usize>,
    state: &MachineState,
    view: Option<&FnSpec>,
) -> u128 {
    let mut h = Xxh3::new();
    let hash_vars = |h: &mut Xxh3, vars: &[Val]| {
        h.update(&(vars.len() as u64).to_le_bytes());
        if module.symmetric_groups.is_empty() {
            for v in vars {
                hash_val(h, v);
            }
        } else {
            let mut maps = vec![HashMap::new(); module.symmetric_groups.len()];
            for v in vars {
                let canon = v.canonicalize(&module.symmetric_groups, &mut maps);
                hash_val(h, &canon);
            }
        }
    };
    if let Some(view_fn) = view {
        let mut copy = state.clone();
        let mut env = Env::new(module, consts, var_index, &mut copy);
        match env.call_fn(view_fn, &[]) {
            Ok(v) => hash_vars(&mut h, std::slice::from_ref(&v)),
            Err(_) => hash_vars(&mut h, &state.vars),
        }
    } else {
        hash_vars(&mut h, &state.vars);
    }
    h.update(&(state.tasks.len() as u64).to_le_bytes());
    for t in &state.tasks {
        let shape = TaskShape { is_microtask: t.is_microtask, label: t.label.clone(), captured: t.captured.clone(), body: t.body.clone() };
        let mut hasher = std::collections::hash_map::DefaultHasher::new();
        shape.hash(&mut hasher);
        h.update(&hasher.finish().to_le_bytes());
    }
    h.digest128()
}

fn reconstruct_trace(module: &SpecModule, states: &[MachineState], parent: &[Option<(usize, String)>], mut idx: usize) -> Vec<TraceStep> {
    let mut rev = Vec::new();
    loop {
        let summary = format_state(module, &states[idx]);
        match &parent[idx] {
            Some((prev, act)) => {
                rev.push(TraceStep { action: act.clone(), state_summary: summary });
                idx = *prev;
            }
            None => {
                rev.push(TraceStep { action: "init".to_owned(), state_summary: summary });
                break;
            }
        }
    }
    rev.reverse();
    rev
}

fn enumerate_action_args(action: &ActionSpec) -> Vec<Vec<Val>> {
    let mut acc: Vec<Vec<Val>> = vec![Vec::new()];
    for (_, dom) in &action.func.params {
        let vals = match dom {
            Some(d) => d.enumerate(MAX_DOMAIN_VALUES),
            None => vec![Val::Undefined],
        };
        let mut next = Vec::new();
        for prefix in &acc {
            for v in &vals {
                if next.len() >= MAX_ACTION_ARGS {
                    break;
                }
                let mut ext = prefix.clone();
                ext.push(v.clone());
                next.push(ext);
            }
        }
        acc = next;
    }
    acc
}

struct AbstractGraph {
    inits: HashSet<Val>,
    transitions: HashSet<(Val, Val)>,
}

/// Explore the abstract target of `@refines` into `(inits, transitions)` keyed by state object.
fn explore_abstract_graph(abs: &SpecModule) -> AbstractGraph {
    let started = Instant::now();
    let deadline = Duration::from_millis(MAX_WALL_MS / 2);
    let var_index: HashMap<String, usize> = abs.vars.iter().enumerate().map(|(i, v)| (v.name.clone(), i)).collect();
    let consts = eval_consts(abs, &var_index);
    let init_states = build_init_states(abs, &consts, &var_index).unwrap_or_default();
    let action_args: Vec<Vec<Vec<Val>>> = abs.actions.iter().map(enumerate_action_args).collect();
    let mut states: Vec<MachineState> = Vec::new();
    let mut visited: HashMap<u128, usize> = HashMap::new();
    let mut queue = VecDeque::new();
    let mut inits = HashSet::new();
    let mut transitions = HashSet::new();
    for init in init_states {
        let key = state_fingerprint(abs, &consts, &var_index, &init, None);
        if visited.contains_key(&key) {
            continue;
        }
        let id = states.len();
        visited.insert(key, id);
        inits.insert(state_as_object(abs, &init));
        states.push(init);
        queue.push_back(id);
    }
    while let Some(cur) = queue.pop_front() {
        if started.elapsed() > deadline || states.len() >= MAX_STATES / 4 {
            break;
        }
        let prev = states[cur].clone();
        let prev_obj = state_as_object(abs, &prev);
        for (ai, action) in abs.actions.iter().enumerate() {
            for args in &action_args[ai] {
                let mut next = prev.clone();
                let mut env = Env::new(abs, &consts, &var_index, &mut next);
                if env.call_fn(&action.func, args).is_err() || next == prev {
                    continue;
                }
                transitions.insert((prev_obj.clone(), state_as_object(abs, &next)));
                let key = state_fingerprint(abs, &consts, &var_index, &next, None);
                if !visited.contains_key(&key) && states.len() < MAX_STATES / 4 {
                    let id = states.len();
                    visited.insert(key, id);
                    states.push(next);
                    queue.push_back(id);
                }
            }
        }
    }
    AbstractGraph { inits, transitions }
}

fn eval_consts(module: &SpecModule, var_index: &HashMap<String, usize>) -> HashMap<String, Val> {
    let mut consts = HashMap::new();
    let mut empty_state = MachineState { vars: vec![Val::Undefined; module.vars.len()], tasks: Vec::new(), next_task_id: 1 };
    for (name, expr) in &module.consts {
        let mut env = Env::new(module, &consts, var_index, &mut empty_state);
        if let Ok(val) = env.eval_expr(expr) {
            consts.insert(name.clone(), val);
        }
    }
    consts
}

fn build_init_states(module: &SpecModule, consts: &HashMap<String, Val>, var_index: &HashMap<String, usize>) -> Option<Vec<MachineState>> {
    let mut init_states: Vec<MachineState> =
        vec![MachineState { vars: vec![Val::Undefined; module.vars.len()], tasks: Vec::new(), next_task_id: 1 }];
    for (vi, var) in module.vars.iter().enumerate() {
        let mut next_inits = Vec::new();
        for base in &init_states {
            if let Some(init_expr) = &var.init {
                let mut st = base.clone();
                let mut env = Env::new(module, consts, var_index, &mut st);
                let val = env.eval_expr(init_expr).ok()?;
                st.vars[vi] = val;
                next_inits.push(st);
            } else if let Some(dom) = &var.domain {
                for val in dom.enumerate(MAX_DOMAIN_VALUES) {
                    if next_inits.len() >= MAX_INIT_STATES {
                        break;
                    }
                    let mut st = base.clone();
                    st.vars[vi] = val;
                    next_inits.push(st);
                }
            } else {
                next_inits.push(base.clone());
            }
        }
        init_states = next_inits;
    }
    Some(init_states)
}

/// Model-check a TypeScript specification module using native Rust BFS, async/timer interleaving,
/// `@refines` refinement checking, and Tarjan SCC temporal liveness.
pub fn check_spec(module: &SpecModule) -> CheckReport {
    let started = Instant::now();
    let deadline = Duration::from_millis(MAX_WALL_MS);
    let var_index: HashMap<String, usize> = module.vars.iter().enumerate().map(|(i, v)| (v.name.clone(), i)).collect();
    let consts = eval_consts(module, &var_index);
    let Some(init_states) = build_init_states(module, &consts, &var_index) else {
        return CheckReport { states_explored: 0, transitions: 0, exhaustive: false, violations: Vec::new() };
    };

    let view_fn = module.properties.iter().find(|p| p.kind == PropKind::View).map(|p| &p.func);
    let refines_prop = module.properties.iter().find(|p| p.kind == PropKind::Refines);
    let abstract_graph = module.refines_target.as_deref().map(explore_abstract_graph);
    let constraints: Vec<&FnSpec> = module.properties.iter().filter(|p| p.kind == PropKind::Constraint).map(|p| &p.func).collect();
    let action_constraints: Vec<&FnSpec> =
        module.properties.iter().filter(|p| p.kind == PropKind::ActionConstraint).map(|p| &p.func).collect();
    let invariants: Vec<&PropertySpec> =
        module.properties.iter().filter(|p| matches!(p.kind, PropKind::Invariant | PropKind::Check)).collect();
    let always_props: Vec<&PropertySpec> = module.properties.iter().filter(|p| p.kind == PropKind::Always).collect();
    let eventually_props: Vec<&PropertySpec> = module.properties.iter().filter(|p| p.kind == PropKind::Eventually).collect();

    let action_args: Vec<Vec<Vec<Val>>> = module.actions.iter().map(enumerate_action_args).collect();

    let needs_graph = module.check_deadlock || !eventually_props.is_empty();
    let mut states: Vec<MachineState> = Vec::new();
    let mut parent: Vec<Option<(usize, String)>> = Vec::new();
    let mut visited: FingerprintMap = FingerprintMap::default();
    let mut edges: Vec<Vec<(usize, Option<usize>, String)>> = Vec::new();
    let mut frontier: Vec<usize> = Vec::new();
    let mut violations: Vec<Violation> = Vec::new();
    let mut reported_props: BTreeSet<String> = BTreeSet::new();
    let mut exhaustive = true;
    let mut total_transitions = 0usize;

    let check_state_constraints = |state: &MachineState| -> bool {
        for c in &constraints {
            let mut copy = state.clone();
            let mut env = Env::new(module, &consts, &var_index, &mut copy);
            match env.call_fn(c, &[]) {
                Ok(v) if v.truthy() => {}
                _ => return false,
            }
        }
        true
    };

    let eval_refines = |state: &MachineState| -> Option<Val> {
        let prop = refines_prop?;
        let mut copy = state.clone();
        let mut env = Env::new(module, &consts, &var_index, &mut copy);
        env.call_fn(&prop.func, &[]).ok()
    };

    type InvariantHit = (usize, ViolationKind, String);
    let eval_invariants_for = |state: &MachineState, skip: &BTreeSet<String>| -> Vec<InvariantHit> {
        let mut broken = Vec::new();
        for (pi, prop) in invariants.iter().enumerate() {
            if skip.contains(&prop.func.name) {
                continue;
            }
            let mut copy = state.clone();
            let mut env = Env::new(module, &consts, &var_index, &mut copy);
            match env.call_fn(&prop.func, &[]) {
                Ok(v) if prop.kind == PropKind::Invariant && !v.truthy() => {
                    broken.push((pi, ViolationKind::Invariant, format!("invariant `{}` returned `false`", prop.func.name)));
                }
                Err(EvalFlow::RuntimeTrap(msg)) => {
                    broken.push((pi, ViolationKind::CheckRuntimeError, format!("`{}` threw {msg}", prop.func.name)));
                }
                Err(EvalFlow::UserThrow(msg)) if module.strict_throws => {
                    broken.push((pi, ViolationKind::CheckRuntimeError, format!("`{}` threw {msg}", prop.func.name)));
                }
                _ => {}
            }
        }
        broken
    };

    for init in init_states {
        if !check_state_constraints(&init) {
            continue;
        }
        let key = state_fingerprint(module, &consts, &var_index, &init, view_fn);
        if visited.contains_key(&key) {
            continue;
        }
        let idx = states.len();
        visited.insert(key, idx);
        states.push(init);
        parent.push(None);
        if needs_graph {
            edges.push(Vec::new());
        }
        frontier.push(idx);
        if let (Some(prop), Some(abs)) = (refines_prop, &abstract_graph)
            && !reported_props.contains(&prop.func.name)
            && let Some(mapped) = eval_refines(&states[idx])
            && !abs.inits.contains(&mapped)
        {
            reported_props.insert(prop.func.name.clone());
            violations.push(Violation {
                kind: ViolationKind::Refinement,
                property: prop.func.name.clone(),
                span: prop.func.span,
                detail: format!("`@refines` mapping `{}` produced non-initial abstract state {mapped}", prop.func.name),
                trace: reconstruct_trace(module, &states, &parent, idx),
                cycle_start: None,
            });
        }
        for (pi, kind, detail) in eval_invariants_for(&states[idx], &reported_props) {
            let prop = invariants[pi];
            if reported_props.insert(prop.func.name.clone()) {
                violations.push(Violation {
                    kind,
                    property: prop.func.name.clone(),
                    span: prop.func.span,
                    detail,
                    trace: reconstruct_trace(module, &states, &parent, idx),
                    cycle_start: None,
                });
            }
        }
    }

    let all_safety_reported = |reported: &BTreeSet<String>| -> bool {
        !needs_graph
            && (!invariants.is_empty() || !always_props.is_empty() || refines_prop.is_some())
            && invariants.iter().all(|p| reported.contains(&p.func.name))
            && always_props.iter().all(|p| reported.contains(&p.func.name))
            && refines_prop.is_none_or(|p| reported.contains(&p.func.name))
    };

    enum StepLabel {
        Action(usize, usize),
        Task(String),
    }
    impl StepLabel {
        fn resolve(&self, module: &SpecModule, action_args: &[Vec<Vec<Val>>]) -> String {
            match self {
                Self::Action(ai, arg_i) => format_call(&module.actions[*ai].func.name, &action_args[*ai][*arg_i]),
                Self::Task(s) => s.clone(),
            }
        }
    }

    enum ExpandedStep {
        Err { act_opt: Option<usize>, label: StepLabel, msg: String, err_state: MachineState },
        AlwaysBroken { prop_idx: usize, label: StepLabel, next_state: MachineState },
        RefineBroken { label: StepLabel, before_abs: Val, after_abs: Val, next_state: MachineState },
        Ok { act_opt: Option<usize>, label: StepLabel, key: u128, next_state: MachineState },
    }

    let expand_one = |cur_idx: usize, prev_state: &MachineState, seen: &FingerprintMap| -> (usize, bool, usize, Vec<ExpandedStep>) {
        if started.elapsed() > deadline {
            return (cur_idx, false, 0, Vec::new());
        }
        let prev_obj =
            if !always_props.is_empty() || !action_constraints.is_empty() { Some(state_as_object(module, prev_state)) } else { None };
        let prev_abs = if abstract_graph.is_some() { eval_refines(prev_state) } else { None };

        enum StepOutcome {
            Ok(MachineState),
            Err(String, MachineState),
        }
        let mut raw_steps: Vec<(Option<usize>, StepLabel, StepOutcome)> = Vec::new();
        let mut seen_transitions = 0usize;

        for (act_idx, action) in module.actions.iter().enumerate() {
            for (arg_idx, args) in action_args[act_idx].iter().enumerate() {
                let mut next_state = prev_state.clone();
                let mut env = Env::new(module, &consts, &var_index, &mut next_state);
                let call_res = env.call_fn(&action.func, args);
                let label = StepLabel::Action(act_idx, arg_idx);
                match call_res {
                    Err(EvalFlow::RuntimeTrap(msg)) => raw_steps.push((Some(act_idx), label, StepOutcome::Err(msg, next_state))),
                    Err(EvalFlow::UserThrow(msg)) if module.strict_throws => {
                        raw_steps.push((Some(act_idx), label, StepOutcome::Err(msg, next_state)))
                    }
                    Ok(Val::Promise(p)) if matches!(*p, PromiseVal::Rejected(_)) => {
                        if let PromiseVal::Rejected(msg) = *p {
                            raw_steps.push((
                                Some(act_idx),
                                label,
                                StepOutcome::Err(format!("UnhandledPromiseRejection: {msg}"), next_state),
                            ));
                        }
                    }
                    Err(_) => {}
                    Ok(_) if next_state != *prev_state => raw_steps.push((Some(act_idx), label, StepOutcome::Ok(next_state))),
                    Ok(_) => {}
                }
            }
        }

        let has_micro = prev_state.tasks.iter().any(|t| t.is_microtask);
        for ti in 0..prev_state.tasks.len() {
            let task = &prev_state.tasks[ti];
            if has_micro && !task.is_microtask {
                continue;
            }
            let mut next_state = prev_state.clone();
            let popped = next_state.tasks.remove(ti);
            let mut env = Env::new(module, &consts, &var_index, &mut next_state);
            env.scopes.push(popped.captured);
            let run_res = env.exec_seq(&popped.body);
            env.scopes.pop();
            let label = StepLabel::Task(format!("<{}>", popped.label));
            match run_res {
                Err(EvalFlow::RuntimeTrap(msg)) => raw_steps.push((None, label, StepOutcome::Err(msg, next_state))),
                Err(EvalFlow::UserThrow(msg)) if module.strict_throws => raw_steps.push((None, label, StepOutcome::Err(msg, next_state))),
                Ok(()) | Err(EvalFlow::Return(_)) => raw_steps.push((None, label, StepOutcome::Ok(next_state))),
                Err(_) => {}
            }
        }

        let mut out = Vec::with_capacity(raw_steps.len());
        for (act_opt, label, outcome) in raw_steps {
            match outcome {
                StepOutcome::Err(msg, err_state) => out.push(ExpandedStep::Err { act_opt, label, msg, err_state }),
                StepOutcome::Ok(next_state) => {
                    if !check_state_constraints(&next_state) {
                        continue;
                    }
                    if let Some(prev_val) = &prev_obj {
                        let mut pruned = false;
                        for ac in &action_constraints {
                            let mut copy = next_state.clone();
                            let mut env = Env::new(module, &consts, &var_index, &mut copy);
                            let call_args = if ac.params.is_empty() { &[][..] } else { std::slice::from_ref(prev_val) };
                            if !matches!(env.call_fn(ac, call_args), Ok(v) if v.truthy()) {
                                pruned = true;
                                break;
                            }
                        }
                        if pruned {
                            continue;
                        }
                        for (prop_idx, prop) in always_props.iter().enumerate() {
                            let mut copy = next_state.clone();
                            let mut env = Env::new(module, &consts, &var_index, &mut copy);
                            let call_args = if prop.func.params.is_empty() { &[][..] } else { std::slice::from_ref(prev_val) };
                            if matches!(env.call_fn(&prop.func, call_args), Ok(v) if !v.truthy()) {
                                let label_copy = match &label {
                                    StepLabel::Action(a, b) => StepLabel::Action(*a, *b),
                                    StepLabel::Task(s) => StepLabel::Task(s.clone()),
                                };
                                out.push(ExpandedStep::AlwaysBroken { prop_idx, label: label_copy, next_state: next_state.clone() });
                            }
                        }
                    }
                    if let (Some(abs), Some(before_abs)) = (&abstract_graph, &prev_abs)
                        && let Some(after_abs) = eval_refines(&next_state)
                        && after_abs != *before_abs
                        && !abs.transitions.contains(&(before_abs.clone(), after_abs.clone()))
                    {
                        let label_copy = match &label {
                            StepLabel::Action(a, b) => StepLabel::Action(*a, *b),
                            StepLabel::Task(s) => StepLabel::Task(s.clone()),
                        };
                        out.push(ExpandedStep::RefineBroken {
                            label: label_copy,
                            before_abs: before_abs.clone(),
                            after_abs,
                            next_state: next_state.clone(),
                        });
                    }
                    let key = state_fingerprint(module, &consts, &var_index, &next_state, view_fn);
                    if !needs_graph && seen.contains_key(&key) {
                        seen_transitions += 1;
                        continue;
                    }
                    out.push(ExpandedStep::Ok { act_opt, label, key, next_state });
                }
            }
        }
        (cur_idx, true, seen_transitions, out)
    };

    // Level-synchronous BFS: parallelizes frontier expansion and invariant checks across all cores
    // with `rayon` while committing states in deterministic frontier order for shortest traces.
    while !frontier.is_empty() {
        if all_safety_reported(&reported_props) {
            break;
        }
        if started.elapsed() > deadline || states.len() >= MAX_STATES {
            exhaustive = false;
            break;
        }
        let layer_results: Vec<(usize, bool, usize, Vec<ExpandedStep>)> = if frontier.len() >= PAR_FRONTIER_THRESHOLD {
            frontier.par_iter().map(|&cur_idx| expand_one(cur_idx, &states[cur_idx], &visited)).collect()
        } else {
            frontier.iter().map(|&cur_idx| expand_one(cur_idx, &states[cur_idx], &visited)).collect()
        };

        let mut next_frontier = Vec::new();
        for (cur_idx, completed, seen_count, steps) in layer_results {
            total_transitions += seen_count;
            if !completed {
                exhaustive = false;
            }
            for step in steps {
                match step {
                    ExpandedStep::Err { act_opt, label, msg, err_state } => {
                        let label_str = label.resolve(module, &action_args);
                        let prop_name = act_opt.map_or_else(|| label_str.clone(), |ai| module.actions[ai].func.name.clone());
                        let prop_span = act_opt
                            .map(|ai| module.actions[ai].func.span)
                            .or_else(|| module.vars.first().map(|v| v.span))
                            .unwrap_or_default();
                        let key = format!("action:{prop_name}");
                        if reported_props.insert(key) {
                            let mut trace = reconstruct_trace(module, &states, &parent, cur_idx);
                            trace.push(TraceStep { action: label_str, state_summary: format_state(module, &err_state) });
                            violations.push(Violation {
                                kind: ViolationKind::ActionRuntimeError,
                                property: prop_name.clone(),
                                span: prop_span,
                                detail: format!("`{prop_name}` threw {msg}"),
                                trace,
                                cycle_start: None,
                            });
                        }
                    }
                    ExpandedStep::AlwaysBroken { prop_idx, label, next_state } => {
                        let prop = always_props[prop_idx];
                        if reported_props.insert(prop.func.name.clone()) {
                            let label_str = label.resolve(module, &action_args);
                            let mut trace = reconstruct_trace(module, &states, &parent, cur_idx);
                            trace.push(TraceStep { action: label_str.clone(), state_summary: format_state(module, &next_state) });
                            violations.push(Violation {
                                kind: ViolationKind::ActionProperty,
                                property: prop.func.name.clone(),
                                span: prop.func.span,
                                detail: format!("`@always` property `{}` violated by {label_str}", prop.func.name),
                                trace,
                                cycle_start: None,
                            });
                        }
                    }
                    ExpandedStep::RefineBroken { label, before_abs, after_abs, next_state } => {
                        if let Some(prop) = refines_prop
                            && reported_props.insert(prop.func.name.clone())
                        {
                            let label_str = label.resolve(module, &action_args);
                            let mut trace = reconstruct_trace(module, &states, &parent, cur_idx);
                            trace.push(TraceStep { action: label_str, state_summary: format_state(module, &next_state) });
                            violations.push(Violation {
                                kind: ViolationKind::Refinement,
                                property: prop.func.name.clone(),
                                span: prop.func.span,
                                detail: format!(
                                    "`@refines` `{}` violated: abstract transition {before_abs} -> {after_abs} is not allowed",
                                    prop.func.name
                                ),
                                trace,
                                cycle_start: None,
                            });
                        }
                    }
                    ExpandedStep::Ok { act_opt, label, key, next_state } => {
                        total_transitions += 1;
                        let next_idx = if let Some(&existing) = visited.get(&key) {
                            existing
                        } else {
                            if states.len() >= MAX_STATES {
                                exhaustive = false;
                                continue;
                            }
                            let id = states.len();
                            visited.insert(key, id);
                            states.push(next_state);
                            parent.push(Some((cur_idx, label.resolve(module, &action_args))));
                            if needs_graph {
                                edges.push(Vec::new());
                            }
                            next_frontier.push(id);
                            id
                        };
                        if needs_graph {
                            edges[cur_idx].push((next_idx, act_opt, label.resolve(module, &action_args)));
                        }
                    }
                }
            }
        }

        if !invariants.is_empty() && !next_frontier.is_empty() {
            let inv_hits: Vec<(usize, Vec<InvariantHit>)> = if next_frontier.len() >= PAR_FRONTIER_THRESHOLD {
                next_frontier
                    .par_iter()
                    .filter_map(|&id| {
                        let broken = eval_invariants_for(&states[id], &reported_props);
                        (!broken.is_empty()).then_some((id, broken))
                    })
                    .collect()
            } else {
                next_frontier
                    .iter()
                    .filter_map(|&id| {
                        let broken = eval_invariants_for(&states[id], &reported_props);
                        (!broken.is_empty()).then_some((id, broken))
                    })
                    .collect()
            };
            for (id, broken) in inv_hits {
                for (pi, kind, detail) in broken {
                    let prop = invariants[pi];
                    if reported_props.insert(prop.func.name.clone()) {
                        violations.push(Violation {
                            kind,
                            property: prop.func.name.clone(),
                            span: prop.func.span,
                            detail,
                            trace: reconstruct_trace(module, &states, &parent, id),
                            cycle_start: None,
                        });
                    }
                }
            }
        }
        frontier = next_frontier;
    }

    // Deadlock check when `@noDeadlock` is requested and exploration finished cleanly.
    if module.check_deadlock
        && exhaustive
        && let Some(dead_idx) = edges.iter().position(Vec::is_empty)
    {
        violations.push(Violation {
            kind: ViolationKind::Deadlock,
            property: "deadlock".to_owned(),
            span: module.vars.first().map_or_else(Span::default, |v| v.span),
            detail: format!("deadlock reached with no enabled actions: {}", format_state(module, &states[dead_idx])),
            trace: reconstruct_trace(module, &states, &parent, dead_idx),
            cycle_start: None,
        });
    }

    // Temporal liveness (`@eventually` + weak fairness `@fair`) via Tarjan SCCs.
    if exhaustive && !eventually_props.is_empty() && !states.is_empty() {
        let fair_actions: Vec<usize> = module.actions.iter().enumerate().filter(|(_, a)| a.fair).map(|(i, _)| i).collect();
        for prop in &eventually_props {
            if reported_props.contains(&prop.func.name) {
                continue;
            }
            let holds: Vec<bool> = states
                .iter()
                .map(|st| {
                    let mut copy = st.clone();
                    let mut env = Env::new(module, &consts, &var_index, &mut copy);
                    matches!(env.call_fn(&prop.func, &[]), Ok(v) if v.truthy())
                })
                .collect();
            let adj: Vec<Vec<usize>> = (0..states.len())
                .map(|u| if holds[u] { Vec::new() } else { edges[u].iter().filter(|&&(v, _, _)| !holds[v]).map(|&(v, _, _)| v).collect() })
                .collect();
            let sccs = crate::graph::scc(&adj);
            for comp in sccs {
                if comp.iter().any(|&u| holds[u]) {
                    continue;
                }
                let in_comp: BTreeSet<usize> = comp.iter().copied().collect();
                let is_terminal = comp.len() == 1 && edges[comp[0]].is_empty();
                let has_internal_edge = comp.iter().any(|&u| adj[u].iter().any(|v| in_comp.contains(v)));
                if !is_terminal && !has_internal_edge {
                    continue;
                }
                let fair_ok = fair_actions.iter().all(|&fa| {
                    let always_enabled = comp.iter().all(|&u| edges[u].iter().any(|&(_, a, _)| a == Some(fa)));
                    if !always_enabled {
                        return true;
                    }
                    comp.iter().any(|&u| edges[u].iter().any(|&(v, a, _)| a == Some(fa) && in_comp.contains(&v)))
                });
                if !fair_ok {
                    continue;
                }
                let entry = comp[0];
                let mut trace = reconstruct_trace(module, &states, &parent, entry);
                let cycle_start = trace.len() - 1;
                if has_internal_edge && let Some(cycle_steps) = find_cycle_in_scc(module, &states, &edges, &in_comp, entry) {
                    trace.extend(cycle_steps);
                }
                reported_props.insert(prop.func.name.clone());
                violations.push(Violation {
                    kind: ViolationKind::Liveness,
                    property: prop.func.name.clone(),
                    span: prop.func.span,
                    detail: if is_terminal {
                        format!("`@eventually` property `{}` never holds (stutters forever at terminal state)", prop.func.name)
                    } else {
                        format!("`@eventually` property `{}` violated by reachable cycle", prop.func.name)
                    },
                    trace,
                    cycle_start: Some(cycle_start),
                });
                break;
            }
        }
    }

    CheckReport { states_explored: states.len(), transitions: total_transitions, exhaustive, violations }
}

fn find_cycle_in_scc(
    module: &SpecModule,
    states: &[MachineState],
    edges: &[Vec<(usize, Option<usize>, String)>],
    in_comp: &BTreeSet<usize>,
    start: usize,
) -> Option<Vec<TraceStep>> {
    let mut prev: HashMap<usize, (usize, String)> = HashMap::new();
    let mut q = VecDeque::new();
    for &(v, _, ref act) in &edges[start] {
        if !in_comp.contains(&v) {
            continue;
        }
        if v == start {
            return Some(vec![TraceStep { action: act.clone(), state_summary: format_state(module, &states[v]) }]);
        }
        if let std::collections::hash_map::Entry::Vacant(e) = prev.entry(v) {
            e.insert((start, act.clone()));
            q.push_back(v);
        }
    }
    while let Some(u) = q.pop_front() {
        for &(v, _, ref act) in &edges[u] {
            if !in_comp.contains(&v) {
                continue;
            }
            if v == start {
                let mut steps = vec![TraceStep { action: act.clone(), state_summary: format_state(module, &states[start]) }];
                let mut cur = u;
                while cur != start {
                    let (p, ref a) = prev[&cur];
                    steps.push(TraceStep { action: a.clone(), state_summary: format_state(module, &states[cur]) });
                    cur = p;
                }
                steps.reverse();
                return Some(steps);
            }
            if let std::collections::hash_map::Entry::Vacant(e) = prev.entry(v) {
                e.insert((u, act.clone()));
                q.push_back(v);
            }
        }
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;

    fn bank_module(guarded: bool, amount_domain: Domain) -> SpecModule {
        let mut body = Vec::new();
        if guarded {
            body.push(Stmt::If {
                test: Expr::Binary(
                    BinOp::Lt,
                    Box::new(Expr::Index {
                        obj: Box::new(Expr::Var("balances".into())),
                        idx: Box::new(Expr::Var("from".into())),
                        optional: false,
                    }),
                    Box::new(Expr::Var("amount".into())),
                ),
                cons: vec![Stmt::Return(None)],
                alt: Vec::new(),
            });
        }
        body.push(Stmt::Assign {
            target: LValue::Index(Box::new(LValue::Var("balances".into())), Expr::Var("from".into())),
            op: AssignOp::Sub,
            value: Expr::Var("amount".into()),
        });
        body.push(Stmt::Assign {
            target: LValue::Index(Box::new(LValue::Var("balances".into())), Expr::Var("to".into())),
            op: AssignOp::Add,
            value: Expr::Var("amount".into()),
        });
        let acct = Domain::Literals(vec![Val::Str("alice".into()), Val::Str("bob".into())]);
        SpecModule {
            vars: vec![StateVar {
                name: "balances".into(),
                span: Span::default(),
                init: Some(Expr::Object(vec![
                    ObjEntry::Prop("alice".into(), Expr::Lit(Val::num(2.0))),
                    ObjEntry::Prop("bob".into(), Expr::Lit(Val::num(2.0))),
                ])),
                domain: None,
            }],
            consts: Vec::new(),
            classes: Vec::new(),
            helpers: Vec::new(),
            actions: vec![ActionSpec {
                func: FnSpec {
                    name: "transfer".into(),
                    span: Span::default(),
                    params: vec![("from".into(), Some(acct.clone())), ("to".into(), Some(acct)), ("amount".into(), Some(amount_domain))],
                    body,
                    is_async: false,
                },
                fair: false,
            }],
            properties: vec![PropertySpec {
                kind: PropKind::Invariant,
                func: FnSpec {
                    name: "noOverdraft".into(),
                    span: Span::default(),
                    params: Vec::new(),
                    body: vec![Stmt::Return(Some(Expr::Binary(
                        BinOp::And,
                        Box::new(Expr::Binary(
                            BinOp::Gte,
                            Box::new(Expr::Member { obj: Box::new(Expr::Var("balances".into())), prop: "alice".into(), optional: false }),
                            Box::new(Expr::Lit(Val::num(0.0))),
                        )),
                        Box::new(Expr::Binary(
                            BinOp::Gte,
                            Box::new(Expr::Member { obj: Box::new(Expr::Var("balances".into())), prop: "bob".into(), optional: false }),
                            Box::new(Expr::Lit(Val::num(0.0))),
                        )),
                    )))],
                    is_async: false,
                },
                target: None,
            }],
            symmetric_groups: Vec::new(),
            check_deadlock: false,
            strict_throws: false,
            allow_external: false,
            refines_target: None,
        }
    }

    #[test]
    fn guarded_bank_passes_all_5_states_and_unguarded_or_negative_amount_fails_with_shortest_trace() {
        let small = Domain::Literals(vec![Val::num(1.0), Val::num(2.0)]);
        let safe = check_spec(&bank_module(true, small.clone()));
        assert!(safe.exhaustive);
        assert_eq!(safe.states_explored, 5);
        assert!(safe.violations.is_empty(), "{:?}", safe.violations);

        let unguarded = check_spec(&bank_module(false, small));
        assert_eq!(unguarded.violations.len(), 1);
        assert_eq!(unguarded.violations[0].kind, ViolationKind::Invariant);
        assert_eq!(unguarded.violations[0].trace.len(), 3);

        let wide = check_spec(&bank_module(true, Domain::Number));
        assert_eq!(wide.violations.len(), 1);
        assert_eq!(wide.violations[0].trace.len(), 2);
    }

    #[test]
    fn symmetric_groups_collapse_permutation_orbits_and_fair_liveness_proves_cycle() {
        let users = Domain::Literals(vec![Val::Str("u1".into()), Val::Str("u2".into()), Val::Str("u3".into())]);
        let module = SpecModule {
            vars: vec![StateVar { name: "active".into(), span: Span::default(), init: Some(Expr::NewSet(None)), domain: None }],
            consts: Vec::new(),
            classes: Vec::new(),
            helpers: Vec::new(),
            actions: vec![ActionSpec {
                func: FnSpec {
                    name: "activate".into(),
                    span: Span::default(),
                    params: vec![("u".into(), Some(users))],
                    body: vec![Stmt::Expr(Expr::Method {
                        obj: Box::new(Expr::Var("active".into())),
                        name: "add".into(),
                        args: vec![Expr::Var("u".into())],
                        optional: false,
                    })],
                    is_async: false,
                },
                fair: true,
            }],
            properties: vec![PropertySpec {
                kind: PropKind::Eventually,
                func: FnSpec {
                    name: "allActive".into(),
                    span: Span::default(),
                    params: Vec::new(),
                    body: vec![Stmt::Return(Some(Expr::Binary(
                        BinOp::Eq,
                        Box::new(Expr::Member { obj: Box::new(Expr::Var("active".into())), prop: "size".into(), optional: false }),
                        Box::new(Expr::Lit(Val::num(3.0))),
                    )))],
                    is_async: false,
                },
                target: None,
            }],
            symmetric_groups: vec![vec!["u1".into(), "u2".into(), "u3".into()]],
            check_deadlock: false,
            strict_throws: false,
            allow_external: false,
            refines_target: None,
        };
        let report = check_spec(&module);
        assert!(report.exhaustive);
        assert_eq!(report.states_explored, 4);
        assert!(report.violations.is_empty(), "fair activate reaches all 3 users: {:?}", report.violations);
    }
}
