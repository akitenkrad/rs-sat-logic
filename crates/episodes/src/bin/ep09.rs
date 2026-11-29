//! Episode 9: the search strategy of CDCL, measured by switching oxisat's
//! options and components: Schur S(4), n = 45 with each technique switched off
//! in turn; ramsey-4-4-17 with a self-made static order (`StaticOrder`, a
//! `BranchHeuristic` plugged in with `Solver::with_components`) with and
//! without phase saving; heavy-tailed runtimes on quasigroup completion with
//! and without restarts.
//!
//! usage: ep09 [--sections full,ablation,ramsey,qcp] [--seeds N] [--seconds S]
//!             [--ramsey-conflicts N] [--qcp-order N] [--qcp-holes F]
//!             [--qcp-instances N] [--qcp-seeds N] [--qcp-conflicts N]
//!   --sections          which parts to run (default: all four, comma-separated)
//!   --seeds             random seeds for the default solver on schur-4-45 (default 1)
//!   --seconds           time limit per ablation run (default 30)
//!   --ramsey-conflicts  conflict limit per ramsey-4-4-17 run (default 300000)
//!   --qcp-*             quasigroup completion (defaults: order 30, holes 0.42,
//!                       5 instances × 6 seeds, 50000 conflicts per run)

use encode::{ramsey, schur};
use episodes::limits::{Args, Budget, Outcome, Run, run_default, run_with};
use episodes::static_order::StaticOrder;
use episodes::{group, heading, print_table, secs};
use oxisat::{ActivityReduction, Cnf, Glucose, LbdReduction, Luby, SolverOptions, Vmtf, Vsids};
use puzzles::latin_square;

fn main() {
    let args = Args::parse();
    let wanted: Vec<String> = args_sections(&args).split(',').map(str::to_string).collect();
    let run = |name: &str| wanted.iter().any(|s| s == name);
    println!("# Episode 9: VSIDS, phase saving, restarts, deletion and minimisation");
    if run("full") {
        full_solver(args.u64("seeds", 1));
    }
    if run("ablation") {
        ablation(args.f64("seconds", 30.0));
    }
    if run("ramsey") {
        ramsey_static_versus_vsids(args.u64("ramsey-conflicts", 300_000));
    }
    if run("qcp") {
        heavy_tails(&Qcp {
            order: args.u64("qcp-order", 30) as usize,
            holes: args.f64("qcp-holes", 0.42),
            instances: args.u64("qcp-instances", 5),
            seeds: args.u64("qcp-seeds", 6),
            conflicts: args.u64("qcp-conflicts", 50_000),
        });
    }
}

fn args_sections(args: &Args) -> String {
    args.string("sections").unwrap_or_else(|| "full,ablation,ramsey,qcp".to_string())
}

const STATS_HEADERS: [&str; 9] = [
    "run",
    "result",
    "conflicts",
    "decisions",
    "propagations",
    "restarts",
    "reductions",
    "removed learnts",
    "time (s)",
];

fn stats_row(label: &str, run: &Run) -> Vec<String> {
    let s = &run.stats;
    vec![
        label.to_string(),
        run.outcome.label().to_string(),
        group(s.conflicts as u128),
        group(s.decisions as u128),
        group(s.propagations as u128),
        group(s.restarts as u128),
        group(s.reduce_dbs as u128),
        group(s.removed_learnts as u128),
        secs(run.secs),
    ]
}

/// Default options with VSIDS started from tiny random activities drawn with `seed`.
fn seeded(seed: u64) -> SolverOptions {
    SolverOptions {
        rnd_init_act: true,
        random_seed: 91_648_253.0 + seed as f64,
        ..SolverOptions::default()
    }
}

fn full_solver(seeds: u64) {
    heading("The default oxisat solver (MiniSat 2.2) on Schur S(4), n = 45");
    let cnf = schur::schur(45, 4);
    let mut rows = vec![stats_row("default", &run_default(&cnf, SolverOptions::default(), Budget::UNLIMITED))];
    for seed in 1..seeds {
        let run = run_default(&cnf, seeded(seed), Budget::UNLIMITED);
        rows.push(stats_row(&format!("random initial activities, seed {seed}"), &run));
    }
    for r in &rows {
        assert_eq!(r[1], "UNSAT");
    }
    print_table(&STATS_HEADERS, &rows);
}

/// The ablation configurations: name and how to run it within `budget`.
type Config = (&'static str, Box<dyn Fn(&Cnf, Budget) -> Run>);

fn configs() -> Vec<Config> {
    let d = SolverOptions::default();
    let no_restart = SolverOptions {
        luby_restart: false,
        restart_first: i32::MAX,
        ..d
    };
    let no_delete = SolverOptions {
        learntsize_factor: 1e12,
        ..d
    };
    vec![
        (
            "default (VSIDS, phase saving, Luby, activity reduction, deep minimisation)",
            Box::new(move |c, b| run_default(c, d, b)),
        ),
        ("no restarts", Box::new(move |c, b| run_default(c, no_restart, b))),
        (
            "geometric restarts",
            Box::new(move |c, b| run_default(c, SolverOptions { luby_restart: false, ..d }, b)),
        ),
        ("no learnt-clause deletion", Box::new(move |c, b| run_default(c, no_delete, b))),
        (
            "no minimisation (ccmin-mode 0)",
            Box::new(move |c, b| run_default(c, SolverOptions { ccmin_mode: 0, ..d }, b)),
        ),
        (
            "no phase saving",
            Box::new(move |c, b| run_default(c, SolverOptions { phase_saving: 0, ..d }, b)),
        ),
        (
            "static order",
            Box::new(move |c, b| run_with::<StaticOrder, Luby, ActivityReduction>(c, d, b)),
        ),
        (
            "static order, no phase saving",
            Box::new(move |c, b| run_with::<StaticOrder, Luby, ActivityReduction>(c, SolverOptions { phase_saving: 0, ..d }, b)),
        ),
        (
            "VMTF instead of VSIDS",
            Box::new(move |c, b| run_with::<Vmtf, Luby, ActivityReduction>(c, d, b)),
        ),
        (
            "Glucose restarts",
            Box::new(move |c, b| run_with::<Vsids, Glucose, ActivityReduction>(c, d, b)),
        ),
        ("LBD reduction", Box::new(move |c, b| run_with::<Vsids, Luby, LbdReduction>(c, d, b))),
        (
            "VMTF + Glucose + LBD",
            Box::new(move |c, b| run_with::<Vmtf, Glucose, LbdReduction>(c, d, b)),
        ),
        (
            "VSIDS only (no restarts, no deletion, no minimisation, no phase saving)",
            Box::new(move |c, b| {
                run_default(
                    c,
                    SolverOptions {
                        ccmin_mode: 0,
                        phase_saving: 0,
                        ..SolverOptions {
                            learntsize_factor: 1e12,
                            ..no_restart
                        }
                    },
                    b,
                )
            }),
        ),
    ]
}

fn ablation(seconds: f64) {
    heading(&format!("Ablation on Schur S(4), n = 45 ({seconds} s limit per run)"));
    let cnf = schur::schur(45, 4);
    let mut rows = Vec::new();
    for (name, run) in configs() {
        let r = run(&cnf, Budget::seconds(seconds));
        assert!(!r.outcome.is_sat(), "{name}: schur-4-45 is UNSAT");
        rows.push(stats_row(name, &r));
    }
    print_table(&STATS_HEADERS, &rows);
    println!("\nEach row changes one option or component of the default solver. \"aborted\" rows show the work");
    println!("done within the limit; raise it with --seconds.");
}

fn ramsey_static_versus_vsids(conflicts: u64) {
    heading(&format!(
        "ramsey-4-4-17: VSIDS versus the self-made static order ({} conflicts limit)",
        group(conflicts as u128)
    ));
    let cnf = ramsey::ramsey(17, 4);
    let d = SolverOptions::default();
    let p0 = SolverOptions { phase_saving: 0, ..d };
    let budget = Budget::conflicts(conflicts);
    let runs: Vec<(&str, Run)> = vec![
        ("VSIDS + phase saving (default)", run_default(&cnf, d, budget)),
        ("VSIDS, no phase saving", run_default(&cnf, p0, budget)),
        (
            "static order + phase saving",
            run_with::<StaticOrder, Luby, ActivityReduction>(&cnf, d, budget),
        ),
        (
            "static order, no phase saving",
            run_with::<StaticOrder, Luby, ActivityReduction>(&cnf, p0, budget),
        ),
        (
            "static order + phase saving, Glucose restarts",
            run_with::<StaticOrder, Glucose, ActivityReduction>(&cnf, d, budget),
        ),
    ];
    let mut rows = Vec::new();
    for (name, run) in &runs {
        if let Outcome::Sat(m) = &run.outcome {
            assert!(
                ramsey::monochromatic_clique(17, 4, m).is_none(),
                "{name}: the colouring has a monochromatic K4"
            );
        }
        assert_ne!(run.outcome, Outcome::Unsat, "{name}: ramsey-4-4-17 is SAT");
        rows.push(stats_row(name, run));
    }
    print_table(&STATS_HEADERS, &rows);
    println!("\nEvery SAT answer was checked on the colouring itself (no monochromatic K4 among 2,380 vertex sets).");
}

/// A change to the solver options.
type Adjust = fn(SolverOptions) -> SolverOptions;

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
        "Quasigroup completion: order {}, {:.0}% holes, {} instances × {} seeds, {} conflicts per run",
        qcp.order,
        qcp.holes * 100.0,
        qcp.instances,
        qcp.seeds,
        group(qcp.conflicts as u128)
    ));
    let no_restart = |o: SolverOptions| SolverOptions {
        luby_restart: false,
        restart_first: i32::MAX,
        ..o
    };
    let configs: [(&str, Adjust); 2] = [("restarts on", |o| o), ("restarts off", no_restart)];
    let mut summary = Vec::new();
    let mut histograms = Vec::new();
    for (name, adjust) in configs {
        let mut runs: Vec<Option<u64>> = Vec::new();
        let mut secs_total = 0.0;
        for instance in 1..=qcp.instances {
            let cnf = latin_square::qcp_cnf(qcp.order, qcp.holes, instance);
            for seed in 1..=qcp.seeds {
                let run = run_default(&cnf, adjust(seeded(seed)), Budget::conflicts(qcp.conflicts));
                secs_total += run.secs;
                match run.outcome {
                    Outcome::Sat(_) => runs.push(Some(run.stats.conflicts)),
                    Outcome::Unsat => panic!("QCP instances are satisfiable by construction"),
                    Outcome::Aborted => runs.push(None),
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
    println!("\nSeeds give VSIDS tiny random initial activities (rnd_init_act). Conflicts per run, in buckets of");
    println!("powers of 4 (\"> limit\" = unfinished):\n");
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
