//! Episode 9: the search strategy of CDCL. VSIDS with phase saving, Luby
//! restarts, LBD deletion and minimisation; Schur S(4) n = 45 refuted in
//! seconds; an ablation table; ramsey-4-4-17 where the static order fails;
//! heavy-tailed runtimes on quasigroup completion with and without restarts.
//!
//! usage: ep09 [--sections full,ablation,ramsey,qcp] [--seeds N] [--limit SECONDS] [--configs a,b,...]
//!             [--qcp-order N] [--qcp-holes F] [--qcp-instances N] [--qcp-seeds N] [--qcp-conflicts N]
//!   --sections       which parts to run (default: all four)
//!   --seeds          solver seeds for the full configuration on schur-4-45 (default 1)
//!   --limit          time limit per ablation run (default 30)
//!   --configs        ablation configurations to run (default: all; names as printed)
//!   --qcp-*          the quasigroup-completion experiment (defaults: order 30, holes 0.42,
//!                    5 instances × 6 solver seeds, 50000 conflicts per run)
//! Set OXISAT=/path/to/oxisat to compare with oxisat on schur-4-45.

use episodes::{group, heading, print_table, timed};
use puzzles::latin_square;
use sat_core::{Cnf, check_model};
use solvers::instances::{ramsey, schur};
use solvers::{Limits, Outcome, Stats, cdcl};
use std::process::Command;

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let arg = |flag: &str| -> Option<String> {
        let i = args.iter().position(|a| a == flag)?;
        Some(args.get(i + 1).unwrap_or_else(|| panic!("{flag} needs a value")).clone())
    };
    let num = |flag: &str, default: f64| -> f64 { arg(flag).map_or(default, |v| v.parse().unwrap_or_else(|_| panic!("{flag}: not a number"))) };
    let sections = arg("--sections").unwrap_or("full,ablation,ramsey,qcp".into());
    let run = |name: &str| sections.split(',').any(|s| s == name);
    println!("# Episode 9: VSIDS, phase saving, restarts, deletion and minimisation");
    if run("full") {
        full_solver(num("--seeds", 1.0) as u64);
    }
    if run("ablation") {
        let only: Option<Vec<String>> = arg("--configs").map(|s| s.split(',').map(str::to_string).collect());
        ablation(num("--limit", 30.0), only.as_deref());
    }
    if run("ramsey") {
        ramsey_static_versus_vsids();
    }
    if run("qcp") {
        heavy_tails(&Qcp {
            order: num("--qcp-order", 30.0) as usize,
            holes: num("--qcp-holes", 0.42),
            instances: num("--qcp-instances", 5.0) as u64,
            seeds: num("--qcp-seeds", 6.0) as u64,
            conflicts: num("--qcp-conflicts", 50_000.0) as u64,
        });
    }
}

fn verdict(outcome: &Outcome, cnf: &Cnf) -> String {
    match outcome {
        Outcome::Sat(m) if check_model(cnf, m) => "SAT (model OK)".into(),
        Outcome::Sat(_) => "SAT (MODEL WRONG)".into(),
        Outcome::Unsat => "UNSAT".into(),
        Outcome::Unknown => "gave up".into(),
    }
}

fn stats_row(label: &str, outcome: &Outcome, cnf: &Cnf, stats: &Stats, secs: f64) -> Vec<String> {
    vec![
        label.to_string(),
        verdict(outcome, cnf),
        group(stats.conflicts as u128),
        group(stats.decisions as u128),
        group(stats.propagations as u128),
        group(stats.restarts as u128),
        group(stats.deleted as u128),
        format!("{secs:.2}"),
    ]
}

const STATS_HEADERS: [&str; 8] = [
    "run",
    "result",
    "conflicts",
    "decisions",
    "propagations",
    "restarts",
    "deleted",
    "time (s)",
];

fn full_solver(seeds: u64) {
    heading("The full CDCL solver on Schur S(4), n = 45");
    let cnf = schur(45, 4);
    let mut rows = Vec::new();
    for seed in 0..seeds {
        let opts = cdcl::Options {
            seed,
            ..cdcl::Options::default()
        };
        let ((outcome, stats), secs) = timed(|| cdcl::solve_limited(&cnf, &opts, None, &Limits::default()));
        rows.push(stats_row(&format!("seed {seed}"), &outcome, &cnf, &stats, secs));
    }
    if let Some(row) = oxisat_row(&cnf) {
        rows.push(row);
    }
    print_table(&STATS_HEADERS, &rows);
    println!("\nSeed 0 starts from all-zero activities (deterministic); other seeds add tiny random noise.");
}

/// Run oxisat (path in the OXISAT environment variable) and read its statistics.
fn oxisat_row(cnf: &Cnf) -> Option<Vec<String>> {
    let path = std::env::var("OXISAT").ok()?;
    let file = episodes::out_path("ep09-schur-4-45.cnf");
    sat_core::write_dimacs(cnf, &file).ok()?;
    let ((output, code), secs) = timed(|| {
        let out = Command::new(&path).arg(&file).output().expect("cannot run oxisat");
        (String::from_utf8_lossy(&out.stdout).into_owned(), out.status.code())
    });
    let stat = |name: &str| -> String {
        output
            .lines()
            .find_map(|l| l.strip_prefix(&format!("c {name}:")))
            .and_then(|v| v.split_whitespace().next()?.parse::<u128>().ok())
            .map_or("-".into(), group)
    };
    let result = match code {
        Some(10) => "SAT",
        Some(20) => "UNSAT",
        _ => "error",
    };
    Some(vec![
        "oxisat".into(),
        result.into(),
        stat("conflicts"),
        stat("decisions"),
        stat("propagations"),
        stat("restarts"),
        "-".into(),
        format!("{secs:.2}"),
    ])
}

/// The ablation configurations: (name, options).
fn configurations() -> Vec<(&'static str, cdcl::Options)> {
    let full = cdcl::Options::default();
    vec![
        ("full", full),
        ("no-restart", cdcl::Options { restarts: false, ..full }),
        ("no-delete", cdcl::Options { deletion: false, ..full }),
        ("no-minimize", cdcl::Options { minimize: false, ..full }),
        ("no-phase", cdcl::Options { phase_saving: false, ..full }),
        ("no-vsids (static order)", cdcl::Options { vsids: false, ..full }),
        (
            "no-vsids, no-phase",
            cdcl::Options {
                vsids: false,
                phase_saving: false,
                ..full
            },
        ),
        (
            "vsids only",
            cdcl::Options {
                phase_saving: false,
                restarts: false,
                deletion: false,
                minimize: false,
                ..full
            },
        ),
        (
            "static basic (all off)",
            cdcl::Options {
                vsids: false,
                phase_saving: false,
                restarts: false,
                deletion: false,
                minimize: false,
                ..full
            },
        ),
    ]
}

fn ablation(limit: f64, only: Option<&[String]>) {
    heading(&format!("Ablation on Schur S(4), n = 45 ({limit} s limit per run)"));
    let cnf = schur(45, 4);
    let mut rows = Vec::new();
    for (name, opts) in configurations() {
        if only.is_some_and(|names| !names.iter().any(|n| n == name)) {
            continue;
        }
        let ((outcome, stats), secs) = timed(|| cdcl::solve_limited(&cnf, &opts, None, &Limits::seconds(limit)));
        rows.push(stats_row(name, &outcome, &cnf, &stats, secs));
    }
    print_table(&STATS_HEADERS, &rows);
    println!("\nEach row switches techniques off from the full solver. \"gave up\" rows show the work done");
    println!("within the limit; raise it with --limit (the prototype needed up to about 550 s).");
}

fn ramsey_static_versus_vsids() {
    heading("ramsey-4-4-17: VSIDS versus the static order (20 s limit)");
    let cnf = ramsey(17, 4);
    let full = cdcl::Options::default();
    let configs = [
        ("full (VSIDS + phase saving)", full),
        ("static order", cdcl::Options { vsids: false, ..full }),
        (
            "static order, no phase saving",
            cdcl::Options {
                vsids: false,
                phase_saving: false,
                ..full
            },
        ),
    ];
    let mut rows = Vec::new();
    for (name, opts) in configs {
        let ((outcome, stats), secs) = timed(|| cdcl::solve_limited(&cnf, &opts, None, &Limits::seconds(20.0)));
        rows.push(stats_row(name, &outcome, &cnf, &stats, secs));
    }
    print_table(&STATS_HEADERS, &rows);
    println!("\nWith phase saving, the static order does not finish within the limit. Without phase");
    println!("saving it finishes, but needs hundreds of times more conflicts than VSIDS. On Schur the");
    println!("static order is fast because the variable numbering follows the numbers 1..n; nothing");
    println!("guarantees such luck, while VSIDS finds the structure by itself.");
}

struct Qcp {
    order: usize,
    holes: f64,
    instances: u64,
    seeds: u64,
    conflicts: u64,
}

/// Value at quantile `q` (0..=1) of sorted data, `None` meaning "did not finish".
fn quantile(sorted: &[Option<u64>], q: f64) -> String {
    let i = ((sorted.len() as f64 - 1.0) * q).round() as usize;
    sorted[i].map_or("> limit".into(), |c| group(c as u128))
}

fn heavy_tails(qcp: &Qcp) {
    heading(&format!(
        "Quasigroup completion: order {}, {:.0}% holes, {} instances × {} solver seeds, {} conflicts per run",
        qcp.order,
        qcp.holes * 100.0,
        qcp.instances,
        qcp.seeds,
        group(qcp.conflicts as u128)
    ));
    let limits = Limits {
        max_conflicts: qcp.conflicts,
        ..Limits::default()
    };
    let full = cdcl::Options::default();
    let configs = [("restarts on", full), ("restarts off", cdcl::Options { restarts: false, ..full })];
    let mut summary = Vec::new();
    let mut histograms = Vec::new();
    for (name, opts) in configs {
        let mut runs: Vec<Option<u64>> = Vec::new();
        let mut secs_total = 0.0;
        for instance in 1..=qcp.instances {
            let cnf = latin_square::qcp_cnf(qcp.order, qcp.holes, instance);
            for seed in 1..=qcp.seeds {
                let opts = cdcl::Options { seed, ..opts };
                let ((outcome, stats), secs) = timed(|| cdcl::solve_limited(&cnf, &opts, None, &limits));
                secs_total += secs;
                match outcome {
                    Outcome::Sat(m) => {
                        assert!(check_model(&cnf, &m), "wrong model");
                        runs.push(Some(stats.conflicts));
                    }
                    Outcome::Unsat => panic!("QCP instances are satisfiable by construction"),
                    Outcome::Unknown => runs.push(None),
                }
            }
        }
        runs.sort_by_key(|r| r.unwrap_or(u64::MAX));
        let solved: Vec<u64> = runs.iter().flatten().copied().collect();
        let mean = solved.iter().sum::<u64>() as f64 / solved.len().max(1) as f64;
        summary.push(vec![
            name.to_string(),
            runs.len().to_string(),
            (runs.len() - solved.len()).to_string(),
            quantile(&runs, 0.0),
            quantile(&runs, 0.5),
            quantile(&runs, 0.9),
            quantile(&runs, 0.99),
            quantile(&runs, 1.0),
            group(mean as u128),
            format!("{secs_total:.1}"),
        ]);
        histograms.push((name, histogram(&runs)));
    }
    print_table(
        &[
            "solver",
            "runs",
            "unfinished",
            "min",
            "median",
            "90%",
            "99%",
            "max",
            "mean of finished",
            "total time (s)",
        ],
        &summary,
    );
    println!("\nConflicts per run, in buckets of powers of 4 (\"> limit\" = unfinished):\n");
    let buckets: Vec<String> = histograms[0].1.iter().map(|(label, _)| label.clone()).collect();
    let mut headers = vec!["conflicts"];
    headers.extend(histograms.iter().map(|(name, _)| *name));
    let rows: Vec<Vec<String>> = buckets
        .iter()
        .enumerate()
        .filter(|&(i, _)| histograms.iter().any(|(_, h)| h[i].1 > 0))
        .map(|(i, label)| {
            let mut row = vec![label.clone()];
            row.extend(histograms.iter().map(|(_, h)| h[i].1.to_string()));
            row
        })
        .collect();
    print_table(&headers, &rows);
}

/// Counts per bucket `[4^k, 4^(k+1))`, up to the largest finished run, then the unfinished runs.
fn histogram(runs: &[Option<u64>]) -> Vec<(String, usize)> {
    let mut out = Vec::new();
    let (mut lo, hi) = (0u64, 1u64 << 40);
    let mut upper = 16u64;
    while lo < hi {
        let count = runs.iter().filter(|r| r.is_some_and(|c| c >= lo && c < upper)).count();
        out.push((format!("{}–{}", group(lo as u128), group((upper - 1) as u128)), count));
        lo = upper;
        upper *= 4;
        if lo > 4_000_000 {
            break;
        }
    }
    out.push(("> limit".into(), runs.iter().filter(|r| r.is_none()).count()));
    out
}
