//! Refine accepted controls with changed native words, preserving the
//! independent row verdict and the original mutation audit.
use crate::air::{Chip, Message, MODULUS};
use crate::{
    mutation,
    replay::{Batch, Stats},
};
use std::collections::BTreeMap;

#[derive(Debug, PartialEq, Eq)]
pub enum Impact {
    // A conditional failure if all other messages are held fixed.
    BusDelta {
        kind: String,
        payload: Vec<u32>,
        delta: u32,
    },
    SameObservations,
    Unresolved,
}

#[derive(Debug)]
pub struct Case<'a> {
    pub stem: &'a str,
    pub ordinal: usize,
    pub source: &'a str,
    pub impact: Impact,
}

// The loader validates local scope, arity, canonical fields and offset
// continuity. Keep the two directions distinct even when they cancel.
fn classify(messages: &[Message], before: &[u32], after: &[u32], same_ports: bool) -> Impact {
    let mut counts = BTreeMap::new();
    for (index, row) in [before, after].into_iter().enumerate() {
        for message in messages {
            let at = message.offset;
            let mult = row[at];
            if mult == 0 {
                continue;
            }
            let key = (
                format!("{:?}", message.kind),
                &row[at + 1..at + 1 + message.arity],
            );
            let slots = counts.entry(key).or_insert([[0i64; 2]; 2]);
            slots[index][usize::from(!message.send)] += i64::from(mult);
        }
    }
    let mut same = same_ports;
    for ((kind, payload), [a, b]) in counts {
        let delta = ((b[0] - b[1]) - (a[0] - a[1])).rem_euclid(i64::from(MODULUS)) as u32;
        if delta != 0 {
            return Impact::BusDelta {
                kind,
                payload: payload.to_owned(),
                delta,
            };
        }
        same &= a == b;
    }
    if same {
        Impact::SameObservations
    } else {
        Impact::Unresolved
    }
}

/// Only report impacts for a fully matched, seed-bound replay. The source
/// and control positions come from the same audit that verified the draw.
pub fn review<'a>(
    batch: &'a Batch,
    seed: u64,
    cpu: &[u32],
    gpu: Option<&[u32]>,
) -> Result<(mutation::Report, Vec<Case<'a>>), String> {
    let review = inspect(batch, seed, cpu, gpu, |_| Ok(()))?;
    Ok((review.report, review.cases))
}

pub struct Inspection<'a> {
    pub report: mutation::Report,
    pub cases: Vec<Case<'a>>,
    pub stats: Stats,
    pub classify_time: std::time::Duration,
}

/// Keep diagnostics even when a backend disagrees. Only return context
/// classifications after the draw audit and all row comparisons have succeeded.
pub fn inspect<'a>(
    batch: &'a Batch,
    seed: u64,
    cpu: &[u32],
    gpu: Option<&[u32]>,
    report_diagnostics: impl FnOnce(&mutation::Report) -> Result<(), String>,
) -> Result<Inspection<'a>, String> {
    if batch.chip == Chip::Lookup {
        return Err("requires a local AIR".into());
    }
    let report = mutation::audit(batch, seed, cpu, gpu)?;
    report_diagnostics(&report)?;
    if !report.ok() {
        return Err("backend mismatch".into());
    }
    let stats = batch.check(cpu)?;
    if let Some(words) = gpu {
        batch.check(words)?;
    }
    let started = std::time::Instant::now();
    let mut cases = Vec::with_capacity(report.unknown);
    for &(base, index, ordinal) in &report.pending {
        let a = &batch.rows[base];
        let b = &batch.rows[index];
        let source = a.tag.strip_prefix("real ").ok_or("expected real source")?;
        if a.expected.last() != Some(&1) || b.expected.last() != Some(&1) {
            return Err(format!("{} draw {ordinal}: expected accepted pair", a.stem));
        }
        cases.push(Case {
            stem: &a.stem,
            ordinal,
            source,
            impact: classify(
                batch.chip.messages(),
                &a.expected,
                &b.expected,
                a.port_values == b.port_values,
            ),
        });
    }
    Ok(Inspection {
        report,
        cases,
        stats,
        classify_time: started.elapsed(),
    })
}

impl Case<'_> {
    pub fn line(&self) -> String {
        let result = match &self.impact {
            Impact::BusDelta {
                kind,
                payload,
                delta,
            } => format!(
                r#"{{"label":"bus_delta","key":["{kind}","local",{}],"delta":{delta}}}"#,
                payload
                    .iter()
                    .map(u32::to_string)
                    .collect::<Vec<_>>()
                    .join(",")
            ),
            Impact::SameObservations => r#"{"label":"same_observations"}"#.to_owned(),
            Impact::Unresolved => r#"{"label":"unresolved"}"#.to_owned(),
        };
        format!("{}\t{}\t{}\t{result}", self.stem, self.ordinal, self.source)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::air::Kind;

    const SEND: Message = Message {
        send: true,
        kind: Kind::State,
        offset: 0,
        arity: 1,
    };
    const RECV: Message = Message {
        send: false,
        offset: 2,
        ..SEND
    };

    #[test]
    fn inactive_payload_and_changed_port() {
        let pair = |same| classify(&[SEND], &[0, 9], &[0, 5], same);
        assert_eq!(pair(true), Impact::SameObservations);
        assert_eq!(pair(false), Impact::Unresolved);
    }

    #[test]
    fn cancellation_and_field_wrap_are_not_equivalence() {
        let result = classify(&[SEND, RECV], &[1, 5, 1, 5], &[2, 5, 2, 5], true);
        assert_eq!(result, Impact::Unresolved);
        let duplicate = Message { offset: 2, ..SEND };
        assert_eq!(
            classify(&[SEND, duplicate], &[0; 4], &[1, 5, MODULUS - 1, 5], true),
            Impact::Unresolved
        );
    }

    #[test]
    fn first_signed_delta_in_payload_order() {
        assert_eq!(
            classify(&[SEND, RECV], &[1, 9, 0, 0], &[1, 9, 1, 7], true),
            Impact::BusDelta {
                kind: "State".into(),
                payload: vec![7],
                delta: MODULUS - 1
            }
        );
    }
}
