//! Compile the original filters against the projected protobuf fields.
use std::collections::HashSet;

#[derive(Clone)]
struct PreemptionCandidate {
    id: String,
    namespace: String,
    priority: i32,
    node_ip: String,
    started_at: Option<f64>,
    preemptible: bool,
    min_runtime_s: u64,
}
struct Request {
    candidates: Vec<PreemptionCandidate>,
    namespace: String,
    priority: i32,
    now: f64,
}
include!("slice.rs");

fn repr(c: &PreemptionCandidate) -> String {
    let start = c.started_at.map_or("none".into(), |t| {
        format!("some (Float.ofBits {})", t.to_bits())
    });
    format!(
        "⟨{:?}, {:?}, {}, {:?}, {start}, {}, {}⟩",
        c.id, c.namespace, c.priority, c.node_ip, c.preemptible, c.min_runtime_s
    )
}

fn main() {
    let mut candidates = Vec::new();
    for (i, (ns, p, ip, t, allow, min)) in [
        ("gpu", -1, "n1", None, true, 99),
        ("gpu", 0, "n1", Some(8.), true, 2),
        ("gpu", 1, "n1", Some(8.5), true, 2),
        ("gpu", 2, "n1", Some(7.), true, 2),
        ("gpu", 0, "n2", Some(0.), true, 2),
        ("gpu", 0, "n1", Some(0.), false, 2),
        ("other", 0, "n1", None, true, 0),
        ("gpu", 0, "n1", Some(0.), true, u64::MAX),
    ]
    .into_iter()
    .enumerate()
    {
        candidates.push(PreemptionCandidate {
            id: format!("job{i}"),
            namespace: ns.into(),
            priority: p,
            node_ip: ip.into(),
            started_at: t,
            preemptible: allow,
            min_runtime_s: min,
        });
    }
    println!("import Projects.ZkmFleet.Policy.Generated\nopen Fleet.Policy");
    let rows = candidates.iter().map(repr).collect::<Vec<_>>().join(", ");
    println!("def rows : List Candidate := [{rows}]");
    for now in [9.5, 10., 12., u64::MAX as f64] {
        for priority in [-1, 0, 1, 2] {
            let request = Request {
                candidates: candidates.clone(),
                namespace: "gpu".into(),
                priority,
                now,
            };
            let ids: Vec<_> = global(&request).into_iter().map(|c| c.id).collect();
            let t = format!("(Float.ofBits {})", now.to_bits());
            println!(
                "#guard (eligible ⟨rows, \"gpu\", {priority}, {t}⟩).map Candidate.id == {ids:?}"
            );
            for ip in ["n1", "n2"] {
                let selected = HashSet::from(["job0".to_owned()]);
                let ids = node(
                    &candidates,
                    &ip.to_string(),
                    "gpu",
                    priority,
                    now,
                    &selected,
                );
                println!("#guard (pool rows {ip:?} \"gpu\" ({priority}) {t} [\"job0\"]).map Candidate.id == {ids:?}");
            }
        }
    }
}
