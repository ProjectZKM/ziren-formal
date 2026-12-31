//! Native fixtures for the extracted Rust quota slice. The map adapter exposes each
//! entry exactly once in the order passed to Lean and records whether insert ran.
use std::collections::BTreeMap;

#[derive(Default, Clone)]
struct Quota {
    gpus: Option<f64>,
    cpus: Option<f64>,
}
struct Namespace {
    quota: Quota,
    tag_quotas: BTreeMap<String, Quota>,
}
#[derive(Clone)]
struct Allocation {
    id: String,
    namespace: String,
    tag: Option<String>,
    gpus: f64,
    cpus: f64,
}
struct Entries {
    rows: Vec<Allocation>,
    wrote: bool,
}
impl Entries {
    fn values(&self) -> impl Iterator<Item = &Allocation> {
        self.rows.iter()
    }
    fn get(&self, key: &str) -> Option<&Allocation> {
        self.rows.iter().find(|v| v.id == key)
    }
    fn insert(&mut self, key: String, row: Allocation) {
        assert_eq!(key, row.id);
        self.wrote = true;
    }
}
fn refuse(code: u16, _: String) -> u16 {
    code
}

include!("slice.rs");

fn val(x: f64) -> String {
    format!("(Float.ofBits {})", x.to_bits())
}
fn cap(x: Option<f64>) -> String {
    x.map_or("none".into(), |c| format!("(some {})", val(c)))
}
fn quota(q: &Quota) -> String {
    format!("⟨{}, {}⟩", cap(q.gpus), cap(q.cpus))
}
fn row(a: &Allocation) -> String {
    let tag = a
        .tag
        .as_ref()
        .map_or("none".into(), |t| format!("(some {t:?})"));
    format!(
        "⟨{:?}, {:?}, {tag}, {}, {}⟩",
        a.id,
        a.namespace,
        val(a.gpus),
        val(a.cpus)
    )
}

fn run(n: &Namespace, mut entries: Entries, a: Allocation, restore: bool) {
    let expected = match reserve(n, &mut entries, a.clone(), restore) {
        Err(code) => format!(".denied {code}"),
        Ok(()) if entries.wrote => ".write".into(),
        Ok(()) => ".replay".into(),
    };
    let tags = match n.tag_quotas.first_key_value() {
        None => "fun _ => none".into(),
        Some((k, q)) => format!(
            "fun key => if key == {k:?} then some {} else none",
            quota(q)
        ),
    };
    let rows = entries.values().map(row).collect::<Vec<_>>().join(", ");
    println!(
        "#guard (allocate ⟨{}, {tags}⟩ [{rows}] {} {restore} == {expected})",
        quota(&n.quota),
        row(&a)
    );
}

fn main() {
    println!("import Projects.ZkmFleet.Quota.Generated\nopen Fleet.Quota");
    let a = Allocation {
        id: "job:1".into(),
        namespace: "alice".into(),
        tag: Some("scope=ai".into()),
        gpus: 0.5,
        cpus: 2.0,
    };
    for (gpu, cpu, tag) in [
        (None, None, None),
        (Some(0.0), None, None),
        (Some(1.0), Some(4.0), None),
        (None, Some(4.0), Some(0.5)),
        (Some(2.0), None, Some(1.0)),
    ] {
        let n = Namespace {
            quota: Quota {
                gpus: gpu,
                cpus: cpu,
            },
            tag_quotas: tag
                .into_iter()
                .map(|g| {
                    (
                        "scope=ai".into(),
                        Quota {
                            gpus: Some(g),
                            cpus: Some(3.0),
                        },
                    )
                })
                .collect(),
        };
        let other = Allocation {
            id: "job:2".into(),
            ..a.clone()
        };
        let foreign = Allocation {
            id: "job:3".into(),
            namespace: "bob".into(),
            gpus: 9.0,
            ..a.clone()
        };
        let second = Allocation {
            id: "job:4".into(),
            tag: None,
            ..a.clone()
        };
        for proposed in [
            a.clone(),
            Allocation {
                gpus: 1.0 + 0.5e-9,
                ..a.clone()
            },
            Allocation {
                gpus: 1.0 + 2e-9,
                ..a.clone()
            },
            Allocation {
                cpus: 5.0,
                ..a.clone()
            },
            Allocation {
                tag: None,
                ..a.clone()
            },
        ] {
            for snapshot in [
                vec![],
                vec![a.clone()],
                vec![Allocation {
                    namespace: "bob".into(),
                    ..a.clone()
                }],
                vec![foreign.clone(), other.clone()],
                vec![other.clone(), second.clone()],
            ] {
                for restore in [false, true] {
                    run(
                        &n,
                        Entries {
                            rows: snapshot.clone(),
                            wrote: false,
                        },
                        proposed.clone(),
                        restore,
                    );
                }
            }
        }
    }
}
