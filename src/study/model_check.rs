//! Native Rust bounded model checker for TypeScript specifications (`*.tla.ts` and
//! `@invariant`/`@always`/`@eventually`/`@fair` annotated modules). Runs BFS state-space
//! exploration with `@view` projection, `@symmetric` orbit canonicalization, `@constraint` /
//! `@actionConstraint` pruning, runtime `TypeError`/`RangeError` detection, deadlock checks,
//! and Tarjan-SCC temporal liveness (`@eventually` / `@fair`) with shortest lasso witnesses.

use crate::finding::Span;
use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet, HashMap, VecDeque};
use std::fmt;
use std::hash::{Hash, Hasher};
use std::time::{Duration, Instant};

const MAX_STATES: usize = 50_000;
const MAX_INIT_STATES: usize = 4_096;
const MAX_DOMAIN_VALUES: usize = 128;
const MAX_ACTION_ARGS: usize = 512;
const MAX_EVAL_STEPS: usize = 2_000;
const MAX_WALL_MS: u64 = 2_000;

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
    Set(BTreeSet<Val>),
    Map(BTreeMap<Val, Val>),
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
            Self::Arr(_) | Self::Obj(_) | Self::Set(_) | Self::Map(_) => true,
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

    /// Canonicalize `@symmetric` string literals by first-appearance order in deterministic traversal.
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
            Self::Obj(fields) => {
                let mut out = BTreeMap::new();
                for (k, v) in fields {
                    let nk = match Self::Str(k.clone()).canonicalize(groups, maps) {
                        Self::Str(s) => s,
                        _ => k.clone(),
                    };
                    out.insert(nk, v.canonicalize(groups, maps));
                }
                Self::Obj(out)
            }
            Self::Set(items) => Self::Set(items.iter().map(|v| v.canonicalize(groups, maps)).collect()),
            Self::Map(entries) => {
                Self::Map(entries.iter().map(|(k, v)| (k.canonicalize(groups, maps), v.canonicalize(groups, maps))).collect())
            }
            other => other.clone(),
        }
    }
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
            Self::Obj(fields) => {
                f.write_str("{ ")?;
                for (i, (k, v)) in fields.iter().enumerate() {
                    if i > 0 {
                        f.write_str(", ")?;
                    }
                    write!(f, "{k}: {v}")?;
                }
                f.write_str(" }")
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
        }
    }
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

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum UnOp {
    Not,
    Neg,
    Pos,
    Typeof,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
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
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AssignOp {
    Set,
    Add,
    Sub,
    Mul,
    Div,
    Rem,
}

#[derive(Clone, Debug)]
pub enum LValue {
    Var(String),
    Member(Box<LValue>, String),
    Index(Box<LValue>, Expr),
}

#[derive(Clone, Debug)]
pub enum Expr {
    Lit(Val),
    Var(String),
    Array(Vec<ArrayItem>),
    Object(Vec<ObjEntry>),
    NewSet(Option<Box<Expr>>),
    NewMap(Option<Box<Expr>>),
    Member { obj: Box<Expr>, prop: String, optional: bool },
    Index { obj: Box<Expr>, idx: Box<Expr>, optional: bool },
    Unary(UnOp, Box<Expr>),
    Binary(BinOp, Box<Expr>, Box<Expr>),
    Cond { test: Box<Expr>, cons: Box<Expr>, alt: Box<Expr> },
    Call { callee: String, args: Vec<Expr> },
    Method { obj: Box<Expr>, name: String, args: Vec<Expr>, optional: bool },
    Arrow { params: Vec<String>, body: Vec<Stmt> },
}

#[derive(Clone, Debug)]
pub enum ArrayItem {
    Elem(Expr),
    Spread(Expr),
}

#[derive(Clone, Debug)]
pub enum ObjEntry {
    Prop(String, Expr),
    Computed(Expr, Expr),
    Spread(Expr),
}

#[derive(Clone, Debug)]
pub enum Stmt {
    Let { name: String, init: Expr },
    Assign { target: LValue, op: AssignOp, value: Expr },
    Expr(Expr),
    If { test: Expr, cons: Vec<Stmt>, alt: Vec<Stmt> },
    For { init: Option<Box<Stmt>>, test: Option<Expr>, update: Option<Box<Stmt>>, body: Vec<Stmt> },
    ForOf { var: String, iter: Expr, body: Vec<Stmt> },
    While { test: Expr, body: Vec<Stmt> },
    Return(Option<Expr>),
    Throw(Expr),
    Break,
    Continue,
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
}

#[derive(Clone, Debug)]
pub struct PropertySpec {
    pub kind: PropKind,
    pub func: FnSpec,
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
    pub helpers: Vec<FnSpec>,
    pub actions: Vec<ActionSpec>,
    pub properties: Vec<PropertySpec>,
    pub symmetric_groups: Vec<Vec<String>>,
    pub check_deadlock: bool,
    pub strict_throws: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ViolationKind {
    Invariant,
    CheckRuntimeError,
    ActionProperty,
    ActionRuntimeError,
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

type State = Vec<Val>;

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
    state: &'a mut State,
    scopes: Vec<HashMap<String, Val>>,
    steps: usize,
}

impl<'a> Env<'a> {
    fn new(module: &'a SpecModule, consts: &'a HashMap<String, Val>, var_index: &'a HashMap<String, usize>, state: &'a mut State) -> Self {
        Self { module, consts, var_index, state, scopes: vec![HashMap::new()], steps: 0 }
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
            return Some(self.state[idx].clone());
        }
        if let Some(v) = self.consts.get(name) {
            return Some(v.clone());
        }
        None
    }

    fn bind_local(&mut self, name: String, val: Val) {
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
            self.state[idx] = val;
            return Ok(());
        }
        Err(EvalFlow::RuntimeTrap(format!("ReferenceError: {name} is not defined")))
    }

    fn exec_block(&mut self, stmts: &[Stmt]) -> Result<(), EvalFlow> {
        self.scopes.push(HashMap::new());
        let res = (|| {
            for stmt in stmts {
                self.exec_stmt(stmt)?;
            }
            Ok(())
        })();
        self.scopes.pop();
        res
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
            Stmt::For { init, test, update, body } => {
                self.scopes.push(HashMap::new());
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
                    self.scopes.push(HashMap::from([(var.clone(), item)]));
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

    fn assign(&mut self, target: &LValue, op: AssignOp, rhs: Val) -> Result<(), EvalFlow> {
        match target {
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
                    Val::Obj(map) => {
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
                    Val::Obj(map) => {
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
            Expr::Var(name) => self.lookup(name).ok_or_else(|| EvalFlow::RuntimeTrap(format!("ReferenceError: {name} is not defined"))),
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
                        ObjEntry::Spread(e) => {
                            if let Val::Obj(map) = self.eval_expr(e)? {
                                out.extend(map);
                            }
                        }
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
                let v = self.eval_expr(inner)?;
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
                            Val::Null | Val::Arr(_) | Val::Obj(_) | Val::Set(_) | Val::Map(_) => "object",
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
            Expr::Call { callee, args } => {
                let mut evaluated = Vec::with_capacity(args.len());
                for a in args {
                    evaluated.push(self.eval_expr(a)?);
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
                    .or_else(|| self.module.properties.iter().find(|p| p.func.name == *callee).map(|p| &p.func))
                    .ok_or_else(|| EvalFlow::RuntimeTrap(format!("ReferenceError: {callee} is not defined")))?;
                self.call_fn(helper, &evaluated)
            }
            Expr::Method { obj, name, args, optional } => self.eval_method(obj, name, args, *optional),
            Expr::Arrow { .. } => Err(EvalFlow::RuntimeTrap("unsupported bare arrow expression".to_owned())),
        }
    }

    fn call_fn(&mut self, func: &FnSpec, args: &[Val]) -> Result<Val, EvalFlow> {
        let mut frame = HashMap::new();
        for ((param, _), val) in func.params.iter().zip(args.iter().chain(std::iter::repeat(&Val::Undefined))) {
            frame.insert(param.clone(), val.clone());
        }
        self.scopes.push(frame);
        let res = (|| {
            for stmt in &func.body {
                self.exec_stmt(stmt)?;
            }
            Ok(Val::Undefined)
        })();
        self.scopes.pop();
        match res {
            Ok(v) | Err(EvalFlow::Return(v)) => Ok(v),
            Err(e) => Err(e),
        }
    }

    fn eval_arrow(&mut self, arrow: &Expr, args: &[Val]) -> Result<Val, EvalFlow> {
        let Expr::Arrow { params, body } = arrow else {
            return Err(EvalFlow::RuntimeTrap("TypeError: callback is not a function".to_owned()));
        };
        let mut frame = HashMap::new();
        for (param, val) in params.iter().zip(args.iter().chain(std::iter::repeat(&Val::Undefined))) {
            frame.insert(param.clone(), val.clone());
        }
        self.scopes.push(frame);
        let res = (|| {
            for stmt in body {
                self.exec_stmt(stmt)?;
            }
            Ok(Val::Undefined)
        })();
        self.scopes.pop();
        match res {
            Ok(v) | Err(EvalFlow::Return(v)) => Ok(v),
            Err(e) => Err(e),
        }
    }

    fn eval_method(&mut self, obj_expr: &Expr, name: &str, args: &[Expr], optional: bool) -> Result<Val, EvalFlow> {
        // Static namespaces: `Math.*`, `Object.*`, `Array.isArray`, `Number.*`.
        if let Expr::Var(ns) = obj_expr {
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
                    ("keys", Val::Obj(m)) => Ok(Val::Arr(m.into_keys().map(Val::Str).collect())),
                    ("values", Val::Obj(m)) => Ok(Val::Arr(m.into_values().collect())),
                    ("entries", Val::Obj(m)) => Ok(Val::Arr(m.into_iter().map(|(k, v)| Val::Arr(vec![Val::Str(k), v])).collect())),
                    _ => Err(EvalFlow::RuntimeTrap(format!("TypeError: Object.{name} failed"))),
                };
            }
            if ns == "Array" && name == "isArray" {
                let target = args.first().map(|a| self.eval_expr(a)).transpose()?.unwrap_or(Val::Undefined);
                return Ok(Val::Bool(matches!(target, Val::Arr(_))));
            }
        }

        // Mutating methods on lvalues (`arr.push`, `arr.pop`, `arr.shift`, `set.add`, `set.delete`, `map.set`, `map.delete`).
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
                (Val::Set(s), "delete") => {
                    let removed = vals.first().is_some_and(|v| s.remove(v));
                    Val::Bool(removed)
                }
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

fn expr_to_lvalue(expr: &Expr) -> Option<LValue> {
    match expr {
        Expr::Var(name) => Some(LValue::Var(name.clone())),
        Expr::Member { obj, prop, optional: false } => Some(LValue::Member(Box::new(expr_to_lvalue(obj)?), prop.clone())),
        Expr::Index { obj, idx, optional: false } => Some(LValue::Index(Box::new(expr_to_lvalue(obj)?), (**idx).clone())),
        _ => None,
    }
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
        Val::Obj(map) => Ok(map.get(prop).cloned().unwrap_or(Val::Undefined)),
        Val::Arr(xs) if prop == "length" => Ok(Val::num(xs.len() as f64)),
        Val::Str(s) if prop == "length" => Ok(Val::num(s.encode_utf16().count() as f64)),
        Val::Set(s) if prop == "size" => Ok(Val::num(s.len() as f64)),
        Val::Map(m) if prop == "size" => Ok(Val::num(m.len() as f64)),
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
        Val::Obj(map) => Ok(map.get(&idx.to_key_string()).cloned().unwrap_or(Val::Undefined)),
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
            Val::Obj(m) => Val::Bool(m.contains_key(&l.to_key_string())),
            _ => Val::Bool(false),
        },
        BinOp::And | BinOp::Or | BinOp::Nullish => unreachable!("short-circuited"),
    }
}

fn format_state(module: &SpecModule, state: &State) -> String {
    module.vars.iter().zip(state).map(|(v, val)| format!("{} = {val}", v.name)).collect::<Vec<_>>().join(", ")
}

fn format_call(name: &str, args: &[Val]) -> String {
    if args.is_empty() {
        format!("{name}()")
    } else {
        let joined = args.iter().map(ToString::to_string).collect::<Vec<_>>().join(", ");
        format!("{name}({joined})")
    }
}

fn state_as_object(module: &SpecModule, state: &State) -> Val {
    let mut map = BTreeMap::new();
    for (v, val) in module.vars.iter().zip(state) {
        map.insert(v.name.clone(), val.clone());
    }
    Val::Obj(map)
}

fn state_key(
    module: &SpecModule,
    consts: &HashMap<String, Val>,
    var_index: &HashMap<String, usize>,
    state: &State,
    view: Option<&FnSpec>,
) -> State {
    let raw = if let Some(view_fn) = view {
        let mut copy = state.clone();
        let mut env = Env::new(module, consts, var_index, &mut copy);
        match env.call_fn(view_fn, &[]) {
            Ok(v) => vec![v],
            Err(_) => state.clone(),
        }
    } else {
        state.clone()
    };
    if module.symmetric_groups.is_empty() {
        return raw;
    }
    let mut maps = vec![HashMap::new(); module.symmetric_groups.len()];
    raw.iter().map(|v| v.canonicalize(&module.symmetric_groups, &mut maps)).collect()
}

fn reconstruct_trace(module: &SpecModule, states: &[State], parent: &[Option<(usize, String)>], mut idx: usize) -> Vec<TraceStep> {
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

/// Model-check a TypeScript specification module using native Rust BFS + Tarjan SCC liveness.
pub fn check_spec(module: &SpecModule) -> CheckReport {
    let started = Instant::now();
    let deadline = Duration::from_millis(MAX_WALL_MS);
    let var_index: HashMap<String, usize> = module.vars.iter().enumerate().map(|(i, v)| (v.name.clone(), i)).collect();

    // Evaluate module-level `const` bindings once in declaration order.
    let mut consts = HashMap::new();
    let mut empty_state = vec![Val::Undefined; module.vars.len()];
    for (name, expr) in &module.consts {
        let mut env = Env::new(module, &consts, &var_index, &mut empty_state);
        if let Ok(val) = env.eval_expr(expr) {
            consts.insert(name.clone(), val);
        }
    }

    // Build initial state(s): deterministic initializer or Cartesian product of uninitialized domains.
    let mut init_states: Vec<State> = vec![vec![Val::Undefined; module.vars.len()]];
    for (vi, var) in module.vars.iter().enumerate() {
        let mut next_inits = Vec::new();
        for base in &init_states {
            if let Some(init_expr) = &var.init {
                let mut st = base.clone();
                let mut env = Env::new(module, &consts, &var_index, &mut st);
                let Ok(val) = env.eval_expr(init_expr) else {
                    return CheckReport { states_explored: 0, transitions: 0, exhaustive: false, violations: Vec::new() };
                };
                st[vi] = val;
                next_inits.push(st);
            } else if let Some(dom) = &var.domain {
                for val in dom.enumerate(MAX_DOMAIN_VALUES) {
                    if next_inits.len() >= MAX_INIT_STATES {
                        break;
                    }
                    let mut st = base.clone();
                    st[vi] = val;
                    next_inits.push(st);
                }
            } else {
                next_inits.push(base.clone());
            }
        }
        init_states = next_inits;
    }

    let view_fn = module.properties.iter().find(|p| p.kind == PropKind::View).map(|p| &p.func);
    let constraints: Vec<&FnSpec> = module.properties.iter().filter(|p| p.kind == PropKind::Constraint).map(|p| &p.func).collect();
    let action_constraints: Vec<&FnSpec> =
        module.properties.iter().filter(|p| p.kind == PropKind::ActionConstraint).map(|p| &p.func).collect();
    let invariants: Vec<&PropertySpec> =
        module.properties.iter().filter(|p| matches!(p.kind, PropKind::Invariant | PropKind::Check)).collect();
    let always_props: Vec<&PropertySpec> = module.properties.iter().filter(|p| p.kind == PropKind::Always).collect();
    let eventually_props: Vec<&PropertySpec> = module.properties.iter().filter(|p| p.kind == PropKind::Eventually).collect();

    let action_args: Vec<Vec<Vec<Val>>> = module.actions.iter().map(enumerate_action_args).collect();

    let mut states: Vec<State> = Vec::new();
    let mut parent: Vec<Option<(usize, String)>> = Vec::new();
    let mut visited: HashMap<State, usize> = HashMap::new();
    let mut edges: Vec<Vec<(usize, usize, String)>> = Vec::new();
    let mut queue: VecDeque<usize> = VecDeque::new();
    let mut violations: Vec<Violation> = Vec::new();
    let mut reported_props: BTreeSet<String> = BTreeSet::new();
    let mut exhaustive = true;
    let mut total_transitions = 0usize;

    let check_state_constraints = |state: &State| -> bool {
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

    let check_state_invariants = |state: &State,
                                  idx: usize,
                                  states: &[State],
                                  parent: &[Option<(usize, String)>],
                                  reported_props: &mut BTreeSet<String>,
                                  violations: &mut Vec<Violation>| {
        for prop in &invariants {
            if reported_props.contains(&prop.func.name) {
                continue;
            }
            let mut copy = state.clone();
            let mut env = Env::new(module, &consts, &var_index, &mut copy);
            match env.call_fn(&prop.func, &[]) {
                Ok(v) if prop.kind == PropKind::Invariant && !v.truthy() => {
                    reported_props.insert(prop.func.name.clone());
                    violations.push(Violation {
                        kind: ViolationKind::Invariant,
                        property: prop.func.name.clone(),
                        span: prop.func.span,
                        detail: format!("invariant `{}` returned `false`", prop.func.name),
                        trace: reconstruct_trace(module, states, parent, idx),
                        cycle_start: None,
                    });
                }
                Err(EvalFlow::RuntimeTrap(msg)) => {
                    reported_props.insert(prop.func.name.clone());
                    violations.push(Violation {
                        kind: ViolationKind::CheckRuntimeError,
                        property: prop.func.name.clone(),
                        span: prop.func.span,
                        detail: format!("`{}` threw {msg}", prop.func.name),
                        trace: reconstruct_trace(module, states, parent, idx),
                        cycle_start: None,
                    });
                }
                Err(EvalFlow::UserThrow(msg)) if module.strict_throws => {
                    reported_props.insert(prop.func.name.clone());
                    violations.push(Violation {
                        kind: ViolationKind::CheckRuntimeError,
                        property: prop.func.name.clone(),
                        span: prop.func.span,
                        detail: format!("`{}` threw {msg}", prop.func.name),
                        trace: reconstruct_trace(module, states, parent, idx),
                        cycle_start: None,
                    });
                }
                _ => {}
            }
        }
    };

    for init in init_states {
        if !check_state_constraints(&init) {
            continue;
        }
        let key = state_key(module, &consts, &var_index, &init, view_fn);
        if visited.contains_key(&key) {
            continue;
        }
        let idx = states.len();
        visited.insert(key, idx);
        states.push(init);
        parent.push(None);
        edges.push(Vec::new());
        queue.push_back(idx);
        check_state_invariants(&states[idx], idx, &states, &parent, &mut reported_props, &mut violations);
    }

    let all_safety_reported = |reported: &BTreeSet<String>| -> bool {
        !module.check_deadlock
            && eventually_props.is_empty()
            && (!invariants.is_empty() || !always_props.is_empty())
            && invariants.iter().all(|p| reported.contains(&p.func.name))
            && always_props.iter().all(|p| reported.contains(&p.func.name))
    };

    while let Some(cur_idx) = queue.pop_front() {
        if all_safety_reported(&reported_props) {
            break;
        }
        if started.elapsed() > deadline || states.len() >= MAX_STATES {
            exhaustive = false;
            break;
        }
        let prev_state = states[cur_idx].clone();
        let prev_obj =
            if !always_props.is_empty() || !action_constraints.is_empty() { Some(state_as_object(module, &prev_state)) } else { None };

        for (act_idx, action) in module.actions.iter().enumerate() {
            for args in &action_args[act_idx] {
                if started.elapsed() > deadline {
                    exhaustive = false;
                    break;
                }
                let mut next_state = prev_state.clone();
                let mut env = Env::new(module, &consts, &var_index, &mut next_state);
                let call_res = env.call_fn(&action.func, args);
                let label = format_call(&action.func.name, args);
                match call_res {
                    Err(EvalFlow::RuntimeTrap(msg)) => {
                        let key = format!("action:{}", action.func.name);
                        if reported_props.insert(key) {
                            let mut trace = reconstruct_trace(module, &states, &parent, cur_idx);
                            trace.push(TraceStep { action: label, state_summary: format_state(module, &next_state) });
                            violations.push(Violation {
                                kind: ViolationKind::ActionRuntimeError,
                                property: action.func.name.clone(),
                                span: action.func.span,
                                detail: format!("action `{}` threw {msg}", action.func.name),
                                trace,
                                cycle_start: None,
                            });
                        }
                        continue;
                    }
                    Err(EvalFlow::UserThrow(msg)) if module.strict_throws => {
                        let key = format!("action:{}", action.func.name);
                        if reported_props.insert(key) {
                            let mut trace = reconstruct_trace(module, &states, &parent, cur_idx);
                            trace.push(TraceStep { action: label, state_summary: format_state(module, &next_state) });
                            violations.push(Violation {
                                kind: ViolationKind::ActionRuntimeError,
                                property: action.func.name.clone(),
                                span: action.func.span,
                                detail: format!("action `{}` threw {msg}", action.func.name),
                                trace,
                                cycle_start: None,
                            });
                        }
                        continue;
                    }
                    Err(_) => continue,
                    Ok(_) => {}
                }
                if next_state == prev_state {
                    continue;
                }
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
                    for prop in &always_props {
                        if reported_props.contains(&prop.func.name) {
                            continue;
                        }
                        let mut copy = next_state.clone();
                        let mut env = Env::new(module, &consts, &var_index, &mut copy);
                        let call_args = if prop.func.params.is_empty() { &[][..] } else { std::slice::from_ref(prev_val) };
                        if matches!(env.call_fn(&prop.func, call_args), Ok(v) if !v.truthy()) {
                            reported_props.insert(prop.func.name.clone());
                            let mut trace = reconstruct_trace(module, &states, &parent, cur_idx);
                            trace.push(TraceStep { action: label.clone(), state_summary: format_state(module, &next_state) });
                            violations.push(Violation {
                                kind: ViolationKind::ActionProperty,
                                property: prop.func.name.clone(),
                                span: prop.func.span,
                                detail: format!("`@always` property `{}` violated by {label}", prop.func.name),
                                trace,
                                cycle_start: None,
                            });
                        }
                    }
                }
                total_transitions += 1;
                let key = state_key(module, &consts, &var_index, &next_state, view_fn);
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
                    parent.push(Some((cur_idx, label.clone())));
                    edges.push(Vec::new());
                    queue.push_back(id);
                    check_state_invariants(&states[id], id, &states, &parent, &mut reported_props, &mut violations);
                    id
                };
                edges[cur_idx].push((next_idx, act_idx, label));
            }
        }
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
                // Under weak fairness (`@fair`), an infinite cycle is only a valid counterexample
                // if every fair action continuously enabled across the SCC is taken inside it.
                let fair_ok = fair_actions.iter().all(|&fa| {
                    let always_enabled = comp.iter().all(|&u| edges[u].iter().any(|&(_, a, _)| a == fa));
                    if !always_enabled {
                        return true;
                    }
                    comp.iter().any(|&u| edges[u].iter().any(|&(v, a, _)| a == fa && in_comp.contains(&v)))
                });
                if !fair_ok {
                    continue;
                }
                let entry = comp[0];
                let mut trace = reconstruct_trace(module, &states, &parent, entry);
                let cycle_start = trace.len() - 1;
                if has_internal_edge {
                    // Find a concrete closed cycle starting and ending at `entry` within `in_comp`.
                    if let Some(cycle_steps) = find_cycle_in_scc(module, &states, &edges, &in_comp, entry) {
                        trace.extend(cycle_steps);
                    }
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
    states: &[State],
    edges: &[Vec<(usize, usize, String)>],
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
            helpers: Vec::new(),
            actions: vec![ActionSpec {
                func: FnSpec {
                    name: "transfer".into(),
                    span: Span::default(),
                    params: vec![("from".into(), Some(acct.clone())), ("to".into(), Some(acct)), ("amount".into(), Some(amount_domain))],
                    body,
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
                },
            }],
            symmetric_groups: Vec::new(),
            check_deadlock: false,
            strict_throws: false,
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

        // Wide `number` domain (-3..3) catches negative transfer even with `balances[from] < amount` guard!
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
                },
            }],
            symmetric_groups: vec![vec!["u1".into(), "u2".into(), "u3".into()]],
            check_deadlock: false,
            strict_throws: false,
        };
        let report = check_spec(&module);
        assert!(report.exhaustive);
        // With 3 symmetric users, 2^3 = 8 concrete subsets collapse to 4 canonical orbit sizes (0, 1, 2, 3)!
        assert_eq!(report.states_explored, 4);
        assert!(report.violations.is_empty(), "fair activate reaches all 3 users: {:?}", report.violations);
    }
}
