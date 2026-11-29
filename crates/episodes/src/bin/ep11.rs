//! Episode 11: limits. The pigeonhole principle, whose resolution proofs must
//! be exponentially long (Haken 1985), measured as oxisat's conflicts with
//! several component combinations and compared with the naive DPLL of
//! `oxisat::reference`; Ramsey numbers R(3,3) = 6 (checked by brute force)
//! and R(4,4) = 18.
//!
//! usage: ep11 [--max-holes N] [--seconds S] [--r44-18-seconds S] [--reference-seconds S]
//!   --max-holes          largest n for PHP(n+1, n) (default 11)
//!   --seconds            time limit per oxisat run on PHP (default 20)
//!   --r44-18-seconds     time limit for R(4,4) with n = 18 (default 10)
//!   --reference-seconds  time limit per reference-DPLL run (default 10)

use encode::ramsey::{self, pigeonhole};
use episodes::limits::{Args, Budget, Outcome, Run, finish, run_default, run_with, run_with_timeout};
use episodes::{group, heading, print_table, secs, timed};
use oxisat::{Cnf, Glucose, LbdReduction, Luby, SolverOptions, Stats, Vmtf, Vsids, reference};

fn main() {
    let args = Args::parse();
    println!("# Episode 11: the pigeonhole principle and Ramsey numbers");
    let max_holes = args.u64("max-holes", 11) as usize;
    pigeonholes(max_holes, args.f64("seconds", 20.0));
    ramsey_3_3();
    ramsey_4_4(args.f64("r44-18-seconds", 10.0));
    // Last, because a reference run that times out keeps running in the background.
    reference_dpll(max_holes, args.f64("reference-seconds", 10.0));
    finish();
}

/// Solve a CNF within a time limit in seconds.
type Solve = fn(&Cnf, f64) -> Run;

fn ratio(previous: Option<u64>, run: &Run) -> String {
    match (previous, &run.outcome) {
        (Some(p), Outcome::Unsat) if p > 0 => format!("{:.1}", run.stats.conflicts as f64 / p as f64),
        _ => "-".into(),
    }
}

fn pigeonholes(max_holes: usize, seconds: f64) {
    heading(&format!("PHP(n+1, n): n + 1 pigeons, n holes ({seconds} s limit per run)"));
    let combos: [(&str, Solve); 3] = [
        ("VSIDS + Luby + activity (MiniSat)", |c, s| {
            run_default(c, SolverOptions::default(), Budget::seconds(s))
        }),
        ("VMTF + Glucose + LBD", |c, s| {
            run_with::<Vmtf, Glucose, LbdReduction>(c, SolverOptions::default(), Budget::seconds(s))
        }),
        ("VSIDS + Luby + LBD", |c, s| {
            run_with::<Vsids, Luby, LbdReduction>(c, SolverOptions::default(), Budget::seconds(s))
        }),
    ];
    let mut rows = Vec::new();
    let mut previous: Vec<Option<u64>> = vec![None; combos.len()];
    let mut alive = vec![true; combos.len()];
    for holes in 4..=max_holes {
        let cnf = pigeonhole(holes + 1, holes);
        let mut row = vec![holes.to_string(), cnf.num_vars.to_string(), group(cnf.clauses.len() as u128)];
        for (i, (_, solve)) in combos.iter().enumerate() {
            if !alive[i] {
                row.extend(["-".to_string(), "-".into(), "-".into()]);
                continue;
            }
            let run = solve(&cnf, seconds);
            assert!(!run.outcome.is_sat(), "PHP(n+1, n) is UNSAT");
            row.push(if run.outcome == Outcome::Aborted {
                format!("aborted ({})", group(run.stats.conflicts as u128))
            } else {
                group(run.stats.conflicts as u128)
            });
            row.push(ratio(previous[i], &run));
            row.push(secs(run.secs));
            previous[i] = (run.outcome == Outcome::Unsat).then_some(run.stats.conflicts);
            alive[i] = run.outcome == Outcome::Unsat;
        }
        rows.push(row);
        if alive.iter().all(|a| !a) {
            break;
        }
    }
    let mut headers = vec!["n", "vars", "clauses"];
    for (name, _) in &combos {
        headers.extend([*name, "× previous", "time (s)"]);
    }
    print_table(&headers, &rows);
    println!("\nEvery learnt clause is a resolvent, so no choice of components beats the exponential lower bound");
    println!("on the size of resolution refutations of PHP (Haken 1985): the conflicts grow by a factor each step.");
}

fn ramsey_3_3() {
    heading("R(3,3) = 6: oxisat versus brute force over all 2-colourings of the edges");
    let mut rows = Vec::new();
    for n in [5, 6] {
        let cnf = ramsey::ramsey(n, 3);
        let run = run_default(&cnf, SolverOptions::default(), Budget::UNLIMITED);
        if let Outcome::Sat(m) = &run.outcome {
            assert!(ramsey::monochromatic_clique(n, 3, m).is_none());
        }
        let edges = n * (n - 1) / 2;
        let (good, brute_secs) = timed(|| {
            (0..1u64 << edges)
                .filter(|&mask| {
                    let red: Vec<bool> = (0..edges).map(|e| mask >> e & 1 == 1).collect();
                    ramsey::monochromatic_clique(n, 3, &red).is_none()
                })
                .count()
        });
        assert_eq!(run.outcome.is_sat(), good > 0);
        rows.push(vec![
            n.to_string(),
            edges.to_string(),
            cnf.clauses.len().to_string(),
            run.outcome.label().to_string(),
            group(run.stats.conflicts as u128),
            secs(run.secs),
            group(1u128 << edges),
            group(good as u128),
            secs(brute_secs),
        ]);
    }
    print_table(
        &[
            "n",
            "edges",
            "clauses",
            "oxisat",
            "conflicts",
            "time (s)",
            "colourings",
            "without mono. triangle",
            "brute force (s)",
        ],
        &rows,
    );
    println!("\nThe brute force checks triangles directly on each colouring, not through the CNF.");
}

fn ramsey_4_4(limit_18: f64) {
    heading(&format!(
        "R(4,4) = 18: n = 17 is SAT; n = 18 is out of reach for a plain encoding ({limit_18} s limit)"
    ));
    let mut rows = Vec::new();
    let mut found = None;
    for (n, budget) in [(17, Budget::UNLIMITED), (18, Budget::seconds(limit_18))] {
        let cnf = ramsey::ramsey(n, 4);
        let run = run_default(&cnf, SolverOptions::default(), budget);
        if let Outcome::Sat(m) = &run.outcome {
            found = Some((n, m.clone()));
        }
        rows.push(vec![
            n.to_string(),
            (n * (n - 1) / 2).to_string(),
            group(cnf.clauses.len() as u128),
            run.outcome.label().to_string(),
            group(run.stats.conflicts as u128),
            secs(run.secs),
        ]);
    }
    print_table(&["n", "edges", "clauses", "oxisat", "conflicts", "time (s)"], &rows);
    if let Some((n, model)) = found {
        let clean = ramsey::monochromatic_clique(n, 4, &model).is_none();
        assert!(clean);
        println!(
            "\nIndependent check of the K_{n} colouring (all {} sets of 4 vertices): no monochromatic K_4",
            group(choose(n, 4) as u128)
        );
        let reds = model.iter().filter(|&&r| r).count();
        println!("Red edges: {reds} of {}.", model.len());
    }
}

fn reference_dpll(max_holes: usize, seconds: f64) {
    heading(&format!("The naive DPLL of oxisat::reference on PHP(n+1, n) ({seconds} s limit per run)"));
    let mut rows = Vec::new();
    for holes in 4..=max_holes {
        let cnf = pigeonhole(holes + 1, holes);
        let result = run_with_timeout(seconds, move || {
            let mut stats = Stats::default();
            let model = reference::solve_with_stats(&cnf, &mut stats);
            (model, stats)
        });
        match result {
            Some(((model, stats), t)) => {
                assert!(model.is_none(), "PHP(n+1, n) is UNSAT");
                rows.push(vec![
                    holes.to_string(),
                    "UNSAT".into(),
                    group(stats.decisions as u128),
                    group(stats.conflicts as u128),
                    secs(t),
                ]);
            }
            None => {
                rows.push(vec![holes.to_string(), "aborted".into(), "-".into(), "-".into(), format!("> {seconds}")]);
                break;
            }
        }
    }
    print_table(&["n", "reference DPLL", "decisions", "conflicts", "time (s)"], &rows);
    println!("\nThe naive DPLL learns nothing: its decisions also grow by a constant factor per hole. Learning lowers");
    println!("the count but cannot remove the exponential growth (each learnt clause is a resolvent).");
}

fn choose(n: usize, k: usize) -> usize {
    (0..k).fold(1, |acc, i| acc * (n - i) / (i + 1))
}
