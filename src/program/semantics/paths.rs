//! Recover concrete call paths only for observed violations. A safe sibling must reach
//! the very same operation with a known, non-nullish receiver.
use super::{Answer, Context, Observation, check, span};
use crate::finding::{Finding, MODULE_ANCHOR, RuleId, SafeCase, TraceStep};
use crate::flow::{interp::Cx, observe, query};
use crate::model::{BinOp, CalleeRef, Cmp, Const, FlowFinding, FlowKind, Key, Local, Op, Program, Slot, Term, Test, Trace, UnOp};
use crate::program::places::{Body, Place, Site, Value};
use std::collections::{BTreeMap, BTreeSet, VecDeque};

type Callers<'a> = BTreeMap<&'a Context, Vec<&'a Context>>;

/// Walk back through matched calls. A callee with shared facts can have multiple
/// real callers. Each distinct entry gets its shortest explanation.
fn entries<'a>(callers: &Callers<'a>, target: &'a Context) -> Vec<Vec<Site>> {
    if target.entry.is_none() {
        return vec![vec![]];
    }
    let mut routes = BTreeMap::new();
    let mut next = BTreeMap::new();
    let mut queue = VecDeque::from([target]);
    while let Some(c) = queue.pop_front() {
        for &parent in callers.get(c).into_iter().flatten() {
            if parent.entry.is_none() {
                let first = c.entry.expect("callee");
                routes.entry(first).or_insert_with(|| {
                    let mut path = vec![first];
                    let mut cursor = c;
                    while cursor != target {
                        cursor = next[cursor];
                        path.push(cursor.entry.expect("intermediate call"));
                    }
                    path
                });
            } else if parent != target && !next.contains_key(parent) {
                next.insert(parent, c);
                queue.push_back(parent);
            }
        }
    }
    routes.into_values().collect()
}

fn short_call_label(raw: &str) -> String {
    let collapsed: String = raw.split_whitespace().collect::<Vec<_>>().join(" ");
    const MAX: usize = 80;
    if collapsed.chars().count() <= MAX {
        return collapsed;
    }
    let mut out: String = collapsed.chars().take(MAX - 1).collect();
    out.push('…');
    out
}

fn describe(program: &Program, at: Site, sites: &[Site], receiver: &Value) -> Trace {
    let source = |site: Site| {
        let path = &program.files[site.body.file(program)].path;
        let s = span(program, site);
        let text = &program.snapshot.text(path).expect("analyzed source")[s.start as usize..s.end as usize];
        (path.clone(), s, text)
    };
    let input = sites.first().map(|&site| source(site).2.to_owned());
    let mut trace = Trace::new(Vec::new(), input);
    for &site in sites {
        let (path, span, text) = source(site);
        let note = if matches!(site.body.flow(program).expect("solved body").ops[site.op as usize], Op::Call { .. }) {
            format!("calls `{text}`")
        } else {
            format!("`{text}` supplies the receiver")
        };
        trace.steps.push(TraceStep { path, span, note });
    }
    let (path, span, text) = source(at);
    let value = match receiver {
        Value::Null => "null",
        Value::Absent | Value::Undefined => "undefined",
        Value::Bool(true) => "true",
        Value::Bool(false) => "false",
        Value::Object(_) => "object",
        Value::Function(..) => "function",
        Value::Number(_) => "number",
        Value::Text(_) => "string",
        Value::Unknown => unreachable!("an open observation is neither path"),
    };
    let note = if receiver.nullish() {
        trace.reason = Some(format!("The receiver is `{value}` when the property is read."));
        format!("`{text}` throws on `{value}`")
    } else {
        format!("`{text}` has a non-nullish receiver")
    };
    trace.changes.entry(trace.steps.len()).or_default().insert("receiver".into(), value.into());
    trace.steps.push(TraceStep { path, span, note });
    trace
}

fn cx(program: &Program, body: Body) -> Option<Cx<'_>> {
    let Body::Function(id) = body else { return None };
    Cx::new(program, &program.summaries, id)
}

fn returns_present(cx: &Cx, stat: bool) -> bool {
    cx.body.order.iter().all(|&(i, _)| match cx.body.blocks[i as usize].term {
        Term::Return(Some(local)) => {
            if stat
                && let Some(Op::Load { base: 0, key: Key::Static(key), .. }) = observe::def_op(cx, local)
                && matches!(cx.atom(*key), "mtimeMs" | "atimeMs" | "ctimeMs" | "birthtimeMs" | "size")
            {
                return true;
            }
            present(cx, local)
        }
        Term::Return(None) => false,
        _ => true,
    })
}

fn present(cx: &Cx, value: Local) -> bool {
    let root = observe::root(cx, value);
    let Some(at) = cx.defs[root as usize] else {
        // Spread mutates the allocated object without replacing its identity.
        let mut writes = cx.body.ops.iter().filter(|op| op.defines() == Some(root));
        return matches!(writes.next(), Some(Op::Alloc { .. })) && writes.all(|op| matches!(op, Op::Spread { .. }));
    };
    let span = cx.body.spans[at as usize];
    match &cx.body.ops[at as usize] {
        Op::Const { value, .. } => !matches!(value, Const::Undefined | Const::Null),
        Op::Alloc { .. } | Op::Unary { op: UnOp::Neg, .. } => true,
        Op::Await { of, .. }
            if let Some(call) = cx.defs[*of as usize]
                && observe::callee_name(cx, call) == Some("then")
                && let Op::Call { args, this: Some(receiver), .. } = &cx.body.ops[call as usize]
                && !args.is_empty() =>
        {
            let stat =
                cx.defs[*receiver as usize].is_some_and(|at| matches!(observe::builtin(cx, at), Some(("fs/promises", "stat" | "lstat"))));
            args.iter().take(2).enumerate().all(|(i, arg)| {
                let Some(id) = observe::closure_id(cx, arg.value) else { return false };
                let Some(callback) = Cx::new(cx.program, &cx.program.summaries, id) else { return false };
                returns_present(&callback, stat && i == 0)
            })
        }
        _ => cx.facts.oracle_types.get(&(span.start, span.end)).is_some_and(super::oracle_non_nullish),
    }
}

/// The short arm of an optional read produces undefined. It cannot reach
/// the equal arm against a defined value, including an awaited projection.
fn excludes_missing(cx: &Cx, at: u32, base: Local) -> bool {
    observe::guards(cx, at).iter().any(|g| {
        let Test::Eq { other, strict: true } = *g.test else { return false };
        g.holds
            && [(g.on, other), (other, g.on)].into_iter().any(|(result, rhs)| {
                if !present(cx, rhs) || cx.body.locals[result as usize].name.is_some() {
                    return false;
                }
                cx.body.blocks.iter().any(|branch| {
                    let Term::Branch { on, test: Test::Nullish, then, otherwise } = branch.term else { return false };
                    let same = on == base
                        || matches!((observe::def_op(cx, on), observe::def_op(cx, base)),
                    (Some(Op::LoadOuter { slot: a, .. }), Some(Op::LoadOuter { slot: b, .. })) if a == b);
                    same && cx.body.block_ops(then).any(|(_, op)| matches!(op, Op::Const { to, value: Const::Undefined } if *to == result))
                        && cx.body.block_ops(otherwise).any(|(_, op)| matches!(op, Op::Load { base, .. } if *base == on))
                        && !cx.body.ops.iter().enumerate().any(|(i, op)| {
                            let span = cx.body.spans[i];
                            span.start >= branch.span.end
                                && span.start < cx.body.spans[at as usize].start
                                && (op.defines() == Some(base) || matches!(op, Op::StoreOuter { .. } | Op::Call { .. } | Op::Await { .. }))
                        })
                })
            })
    })
}

fn length_bound(cx: &Cx, local: Local, array: Local) -> bool {
    let Some(at) = cx.defs[observe::root(cx, local) as usize] else { return false };
    match &cx.body.ops[at as usize] {
        Op::Load { base, key: Key::Static(key), .. } => *base == array && cx.atom(*key) == "length",
        Op::Call { this: Some(receiver), args, .. } if matches!(observe::def_op(cx, *receiver), Some(Op::LoadOuter { slot: Slot::Global(key), .. }) if cx.atom(*key) == "Math") => {
            match observe::callee_name(cx, at) {
                Some("min") => args.iter().any(|arg| length_bound(cx, arg.value, array)),
                Some("max") => {
                    !args.is_empty()
                        && args.iter().all(|arg| {
                            matches!(observe::def_op(cx, arg.value), Some(Op::Const { value: Const::Number(0.0), .. }))
                                || length_bound(cx, arg.value, array)
                        })
                }
                _ => false,
            }
        }
        _ => false,
    }
}

/// A missing element of an empty array is not a witness when the loop
/// cannot enter. An actual hole or an explicitly undefined item still is.
fn empty_prefix(program: &Program, context: &Context, callers: &Callers, base: Local) -> bool {
    let Some(site) = context.entry else { return false };
    let Some(cx) = cx(program, site.body) else { return false };
    let Op::Call { ref args, .. } = cx.body.ops[site.op as usize] else { return false };
    let Some(arg) = args.get(base as usize) else { return false };
    let Some(at) = cx.defs[observe::root(&cx, arg.value) as usize] else { return false };
    let Op::Load { base: array, key: Key::Dynamic(index), .. } = cx.body.ops[at as usize] else { return false };
    let Some(parents) = callers.get(context) else { return false };
    let mut initialized = false;
    for op in cx.body.ops.iter().filter(|op| op.defines() == Some(index)) {
        let Op::Copy { from, .. } = op else { return false };
        match observe::def_op(&cx, *from) {
            Some(Op::Const { value: Const::Number(0.0), .. }) => initialized = true,
            Some(Op::Binary { op: BinOp::Add, a, b, .. })
                if *a == index && matches!(observe::def_op(&cx, *b), Some(Op::Const { value: Const::Number(1.0), .. })) => {}
            _ => return false,
        }
    }
    if !initialized {
        return false;
    }
    parents.iter().all(|parent| {
        let Some(value) = parent.args.get(&array) else { return false };
        parent.heap.elements(value).is_some_and(|mut items| items.next().is_none())
    }) && observe::guards(&cx, at)
        .iter()
        .any(|g| g.holds && g.on == index && matches!(g.test, Test::Compare(Cmp::Lt, limit) if length_bound(&cx, *limit, array)))
}

/// Check the implementation of the operation returning the status. Every
/// success return must await the writer or a closure which invokes the writer.
/// Merely accepting a callback and returning `{ok:true}` proves nothing.
fn awaits_writer(wrapper: &Cx, at: u32, param: Local) -> bool {
    let observe::ResolvedTarget::Function(id) = observe::target(wrapper, at) else { return false };
    let p = wrapper.program;
    let Some(callee) = Cx::new(p, &p.summaries, id) else { return false };
    let owner = p.calls.functions[id].1;
    let mut success = false;
    for &(block, _) in &callee.body.order {
        let Term::Return(value) = callee.body.blocks[block as usize].term else { continue };
        let Some(value) = value else { return false };
        let Some(ok) = callee.body.block_ops(block).find_map(|(_, op)| {
            let Op::Store { base, key: Key::Static(key), from } = op else { return None };
            if *base != value || callee.atom(*key) != "ok" {
                return None;
            }
            let Op::Const { value: Const::Bool(ok), .. } = observe::def_op(&callee, *from)? else { return None };
            Some(*ok)
        }) else {
            return false;
        };
        if !ok {
            continue;
        }
        success = true;
        if !callee.body.block_ops(block).any(|(_, op)| {
            let Op::Await { of, .. } = op else { return false };
            let Some(Op::Call { callee: target, args, .. }) = observe::def_op(&callee, *of) else { return false };
            matches!(target, CalleeRef::Value(v) if *v == param)
                || args.iter().any(|a| {
                    if a.value == param {
                        return true;
                    }
                    let Some(child) = observe::closure_id(&callee, a.value) else { return false };
                    let Some(cb) = Cx::new(p, &p.summaries, child) else { return false };
                    cb.body.block_ops(0).any(|(_, op)| {
                        matches!(op, Op::Call { callee: CalleeRef::Value(f), .. }
                    if matches!(observe::def_op(&cb, *f), Some(Op::LoadOuter { slot: Slot::Captured { function, local }, .. })
                        if *function == owner && *local == param))
                    })
                })
        }) {
            return false;
        }
    }
    success
}

/// A generic wrapper can publish the operation's result through a captured
/// cell. The declaration's undefined initializer is not a normal return when
/// the awaited write succeeded and this particular callback returns an object.
fn callback_result(program: &Program, reason: Site, chain: &[Site]) -> bool {
    let Some(wrapper) = cx(program, reason.body) else { return false };
    let Some(return_type) = wrapper.function.returns.as_deref() else { return false };
    let Op::Const { to, value: Const::Undefined } = wrapper.body.ops[reason.op as usize] else { return false };
    let Some(Op::Copy { to: cell, from }) = wrapper.body.ops.get(reason.op as usize + 1) else { return false };
    if *from != to
        || !wrapper.body.locals[*cell as usize].captured
        || wrapper.body.order.iter().any(|&(block, _)| match wrapper.body.blocks[block as usize].term {
            Term::Return(Some(local)) => !matches!(observe::def_op(&wrapper, local), Some(Op::Const { value: Const::Undefined, .. })),
            Term::Return(None) => true,
            _ => false,
        })
    {
        return false;
    }
    let Some(call) = chain.last() else { return false };
    let Some(caller) = cx(program, call.body) else { return false };
    let Op::Call { ref args, .. } = caller.body.ops[call.op as usize] else { return false };
    let owner = program.calls.functions[wrapper.id].1;
    wrapper.body.ops.iter().enumerate().any(|(i, op)| {
        let Op::Call { to: promise, args: writers, .. } = op else { return false };
        let Some(Op::Await { to: result, of }) = wrapper.body.ops.get(i + 1) else { return false };
        if of != promise
            || !wrapper.body.blocks.iter().any(|b| {
                let Term::Branch { on, test: Test::Truthy, otherwise, .. } = b.term else { return false };
                matches!(observe::def_op(&wrapper, on), Some(Op::Load { base, key: Key::Static(key), .. })
                if observe::root(&wrapper, *base) == *result && wrapper.atom(*key) == "ok")
                    && matches!(wrapper.body.blocks[otherwise as usize].term, Term::Throw(_))
            })
        {
            return false;
        }
        writers.iter().enumerate().any(|(index, writer)| {
            let Some(id) = observe::closure_id(&wrapper, writer.value) else { return false };
            if !awaits_writer(&wrapper, i as u32, index as Local) {
                return false;
            }
            let Some(write) = Cx::new(program, &program.summaries, id) else { return false };
            write.body.block_ops(0).any(|(_, op)| {
                let Op::StoreOuter { slot: Slot::Captured { function, local }, from } = op else { return false };
                if *function != owner || local != cell {
                    return false;
                }
                let Some(Op::Await { of, .. }) = observe::def_op(&write, *from) else { return false };
                let Some(Op::Call { callee: CalleeRef::Value(f), .. }) = observe::def_op(&write, *of) else { return false };
                let Some(Op::LoadOuter { slot: Slot::Captured { function, local }, .. }) = observe::def_op(&write, *f) else {
                    return false;
                };
                let p = *local as usize;
                if *function != owner
                    || !wrapper
                        .function
                        .params
                        .get(p)
                        .and_then(|param| param.type_text.as_deref())
                        .is_some_and(|t| t.split_once("=>").is_some_and(|(_, ty)| ty == return_type))
                {
                    return false;
                }
                let Some(cb) = args.get(p).and_then(|arg| observe::closure_id(&caller, arg.value)) else { return false };
                Cx::new(program, &program.summaries, cb).is_some_and(|cb| returns_present(&cb, false))
            })
        })
    })
}

/// An opaque iterator schedules its first callback with the initial heap.
/// A later iteration cannot use that heap as evidence for an uninitialized
/// capture if a dominating assertion requires an earlier iteration's write.
fn requires_prior_iteration(cx: &Cx, context: &Context, at: u32, base: Local) -> bool {
    let Some(Op::LoadOuter { slot: slot @ Slot::Captured { function, .. }, .. }) = observe::def_op(cx, base) else { return false };
    let Some(site) = context.entry else { return false };
    let Some(parent) = self::cx(cx.program, site.body) else { return false };
    if observe::callee_name(&parent, site.op) != Some("forEach")
        || !cx.body.ops.iter().any(|op| matches!(op, Op::StoreOuter { slot: s, .. } if s == slot))
    {
        return false;
    }
    let assertion = |i: usize, op: &Op| {
        let Op::Call { args, .. } = op else { return None };
        if observe::callee_name(cx, i as u32) != Some("assert")
            || query::order(cx.body, cx.body.spans[i], cx.body.spans[at as usize]) != query::Order::Always
        {
            return None;
        }
        let Op::Binary { op: BinOp::StrictNotEq, a, b, .. } = observe::def_op(cx, args.first()?.value)? else { return None };
        Some((observe::def_op(cx, *a)?, observe::def_op(cx, *b)?))
    };
    let tests: Vec<_> = cx.body.ops.iter().enumerate().filter_map(|(i, op)| assertion(i, op)).collect();
    tests.iter().any(|(lhs, rhs)| {
        let (Op::LoadOuter { slot: flag @ Slot::Captured { function: owner, .. }, .. }, Op::Const { value: Const::Undefined, .. }) = (lhs, rhs) else { return false };
        if owner != function || flag == slot { return false }
        let Some(place) = Place::binding(cx.program, cx.file, flag, context.enclosing) else { return false };
        if context.heap.read(&place) != Value::Undefined { return false }
        let mut writes = cx.body.ops.iter().enumerate().filter(|(_, op)| matches!(op, Op::StoreOuter { slot, .. } if slot == flag)).peekable();
        writes.peek().is_some() && writes.all(|(i, _)| observe::guards(cx, i as u32).iter().any(|guard| {
            let Test::Eq { other, strict: true } = *guard.test else { return false };
            guard.holds && tests.iter().any(|(left, right)| matches!(
                (left, right, observe::def_op(cx, guard.on), observe::def_op(cx, other)),
                (Op::Load { base: 0, key: a, .. }, Op::Const { value: x, .. }, Some(Op::Load { base: 0, key: b, .. }), Some(Op::Const { value: y, .. })) if a == b && x == y
            ))
        }))
    })
}

pub fn findings(program: &Program, modules: &mut Vec<Finding>) -> Vec<FlowFinding> {
    let model = &program.calls.semantics;
    let mut failures = BTreeMap::<Site, Vec<_>>::new();
    for (context, case) in &model.cases {
        for (&at, reasons) in &case.reasons {
            if check(model, Observation { at, context }) == Answer::Violated {
                failures.entry(at).or_default().push((context.as_ref(), reasons, &case.accesses[&at].receiver));
            }
        }
    }
    if failures.is_empty() {
        return Vec::new();
    }
    let mut callers = Callers::new();
    let mut alternatives = BTreeMap::<_, Vec<_>>::new();
    for (context, case) in &model.cases {
        for (_, child) in &case.calls {
            callers.entry(child).or_default().push(context);
        }
        if context.entry.is_some() {
            for (&at, access) in &case.accesses {
                if failures.contains_key(&at) && check(model, Observation { at, context }) == Answer::Established {
                    alternatives.entry((at, context.phase)).or_default().push((context.as_ref(), &access.receiver));
                }
            }
        }
    }
    let mut findings = Vec::new();
    let mut seen = BTreeSet::new();
    for (at, mut observations) in failures {
        if program.files[at.body.file(program)].kind == crate::model::FileKind::Test {
            continue;
        }
        let operation = span(program, at);
        let owner = cx(program, at.body);
        let mut safe_cases = BTreeMap::new();
        // An externally callable body can also be reached by real callers. Prefer
        // their evidence to a root walk reproducing the very same failing read.
        observations.sort_by_key(|(context, _, _)| context.entry.is_none());
        let mut witnessed = BTreeSet::new();
        for (context, reasons, receiver) in observations {
            if let Some(cx) = &owner
                && let Op::Load { base, .. } = cx.body.ops[at.op as usize]
                && (excludes_missing(cx, at.op, base)
                    || (*receiver == Value::Absent && empty_prefix(program, context, &callers, base))
                    || requires_prior_iteration(cx, context, at.op, base))
            {
                continue;
            }
            let proof = (context.phase, reasons, receiver);
            if context.entry.is_none() && witnessed.contains(&proof) {
                continue;
            }
            let safe = safe_cases.entry(context.phase).or_insert_with(|| {
                alternatives.get(&(at, context.phase))?.iter().find_map(|(other, value)| {
                    let path = entries(&callers, other).into_iter().min_by_key(Vec::len)?;
                    let trace = describe(program, at, &path, value);
                    Some(Box::new(SafeCase { input: trace.input, steps: trace.steps, changes: trace.changes }))
                })
            });
            let mut chains: Vec<_> = entries(&callers, context)
                .into_iter()
                .filter(|chain| {
                    !(matches!(at.body, Body::Function(_)) && chain.is_empty() && reasons.iter().all(|r| r.body == at.body))
                        && chain.first().is_none_or(|site| program.files[site.body.file(program)].kind != crate::model::FileKind::Test)
                })
                .collect();
            chains.sort_by_key(Vec::len);
            for mut chain in chains {
                chain.extend(reasons);
                if let Some((reason, calls)) = chain.split_last()
                    && reason.body != at.body
                    && callback_result(program, *reason, calls)
                {
                    continue;
                }
                if !seen.insert((at.body, operation, context.phase, receiver)) {
                    continue;
                }
                witnessed.insert(proof);
                let mut trace = describe(program, at, &chain, receiver);
                trace.safe.clone_from(safe);
                let label = trace.input.as_deref().map(short_call_label).unwrap_or_else(|| "this call".to_string());
                let message =
                    format!("{label} reaches a property read on `{}`", if *receiver == Value::Null { "null" } else { "undefined" });
                match at.body {
                    Body::Module(file) => {
                        let rule = RuleId::parse("null-deref-on-feasible-path").expect("registered value rule").rule();
                        let path = &program.files[file].path;
                        let text = &program.snapshot.text(path).expect("source")[operation.start as usize..operation.end as usize];
                        let mut finding = Finding::new(rule, path, operation, MODULE_ANCHOR, text, message);
                        trace.attach(&mut finding);
                        modules.push(finding);
                    }
                    Body::Function(function) => {
                        findings.push(FlowFinding { kind: FlowKind::NullDerefOnFeasiblePath, function, span: operation, message, trace })
                    }
                }
            }
        }
    }
    findings
}
