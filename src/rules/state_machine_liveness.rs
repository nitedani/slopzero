//! Symbolic MDD liveness check on real TypeScript state machines: detects transient flags
//! (`loading`, `busy`, `inFlight`, `locked`, `connecting`, ...) that can enter a reachable state
//! from which no sequence of transitions can ever reset them (`AG(busy -> EF !busy)` violated).

use super::{Category, Lane, Priority, Rule, Run};
use crate::finding::{Finding, Witness};
use crate::model::{FileKind, Program, SlotDomain, StateMachine};

pub static RULE: Rule = Rule {
    id: "state-machine-liveness",
    summary: "A transient state flag can reach a state from which no transition sequence can ever reset it",
    help: "ensure every reachable state where the flag is active has a valid recovery transition that clears it",
    profile: None,
    priority: Priority::P2,
    category: Category::Contracts,
    lane: Lane::Shape,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Program(run),
    rewitness: None,
};

fn format_slot_val(domain: &SlotDomain, v: usize) -> String {
    match domain {
        SlotDomain::Bool => if v == 1 { "true" } else { "false" }.to_owned(),
        SlotDomain::Nullable => if v == 1 { "set" } else { "null" }.to_owned(),
        SlotDomain::Literals(lits) => lits.get(v).map_or_else(|| format!("{v}"), |s| format!("'{s}'")),
    }
}

fn format_state_vec(machine: &StateMachine, vals: &[usize]) -> String {
    machine
        .slots
        .iter()
        .zip(vals)
        .map(|(slot, &v)| format!("{}={}", slot.name, format_slot_val(&slot.domain, v)))
        .collect::<Vec<_>>()
        .join(", ")
}

fn run(program: &Program, out: &mut Vec<Finding>) {
    let index = &program.machines;
    for (file, facts) in program.files.iter().enumerate().filter(|(_, f)| f.kind == FileKind::Source) {
        for (m, machine) in facts.machines.iter().enumerate() {
            for stuck in index.stuck_slots(program, (file, m)) {
                let slot = &machine.slots[stuck.slot];
                let steps = stuck.trace.len().saturating_sub(1);
                let final_state = stuck.trace.last().map_or_else(String::new, |(s, _)| format_state_vec(machine, s));
                let message = format!(
                    "`{}` in `{}` can become permanently stuck at `true` after {steps} step(s) ({final_state}): no reachable transition resets it",
                    slot.name, machine.name
                );
                let subject = format!("{}:{}", machine.name, slot.name);
                let mut finding = Finding::new(&RULE, &facts.path, slot.span, &machine.anchor, &subject, message);
                finding.witness = stuck
                    .trace
                    .iter()
                    .enumerate()
                    .map(|(i, (state, cut))| {
                        let label = match cut {
                            None => "init".to_owned(),
                            Some(c) => format!("step {c}"),
                        };
                        Witness {
                            path: facts.path.clone(),
                            span: slot.span,
                            note: format!("State {} <{label}>: {}", i + 1, format_state_vec(machine, state)),
                        }
                    })
                    .collect();
                out.push(finding);
            }
        }
    }
}
