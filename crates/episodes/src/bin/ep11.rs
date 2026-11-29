//! Episode 11: limits. The pigeonhole principle, whose resolution proofs
//! must be exponentially long (Haken 1985), measured as CDCL conflicts;
//! Ramsey numbers R(3,3) = 6 (checked by brute force) and R(4,4) = 18.
//!
//! usage: ep11 [--max-holes N] [--limit SECONDS] [--r44-18-limit SECONDS]
//!   --max-holes     largest n for PHP(n+1, n) (default 11)
//!   --limit         time limit per PHP run (default 60)
//!   --r44-18-limit  time limit for ramsey-4-4-18 (default 10)

use episodes::{group, heading, print_table, timed};
use sat_core::{Cnf, check_model};
use solvers::instances::{edge_var, pigeonhole, ramsey};
use solvers::{Limits, Outcome, cdcl, dpll2wl};

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let num = |flag: &str, default: f64| -> f64 {
        args.iter().position(|a| a == flag).map_or(default, |i| {
            args.get(i + 1)
                .and_then(|v| v.parse().ok())
                .unwrap_or_else(|| panic!("{flag} needs a number"))
        })
    };
    println!("# Episode 11: the pigeonhole principle and Ramsey numbers");
    pigeonholes(num("--max-holes", 11.0) as usize, num("--limit", 60.0));
    ramsey_3_3();
    ramsey_4_4(num("--r44-18-limit", 10.0));
}

fn verdict(outcome: &Outcome, cnf: &Cnf) -> String {
    match outcome {
        Outcome::Sat(m) if check_model(cnf, m) => "SAT (model OK)".into(),
        Outcome::Sat(_) => "SAT (MODEL WRONG)".into(),
        Outcome::Unsat => "UNSAT".into(),
        Outcome::Unknown => "gave up".into(),
    }
}

fn pigeonholes(max_holes: usize, limit: f64) {
    heading(&format!("PHP(n+1, n): n + 1 pigeons, n holes ({limit} s limit per run)"));
    let mut rows = Vec::new();
    let mut previous: Option<u64> = None;
    for holes in 4..=max_holes {
        let cnf = pigeonhole(holes + 1, holes);
        let ((outcome, stats), secs) = timed(|| cdcl::solve_limited(&cnf, &cdcl::Options::default(), None, &Limits::seconds(limit)));
        let ((dpll_outcome, dpll_stats), dpll_secs) = timed(|| dpll2wl::solve(&cnf, &Limits::seconds(limit)));
        let ratio = match (previous, &outcome) {
            (Some(p), Outcome::Unsat) if p > 0 => format!("{:.1}", stats.conflicts as f64 / p as f64),
            _ => "-".into(),
        };
        previous = (outcome == Outcome::Unsat).then_some(stats.conflicts);
        rows.push(vec![
            holes.to_string(),
            cnf.num_vars.to_string(),
            cnf.clauses.len().to_string(),
            verdict(&outcome, &cnf),
            group(stats.conflicts as u128),
            ratio,
            format!("{secs:.2}"),
            verdict(&dpll_outcome, &cnf),
            group(dpll_stats.decisions as u128),
            format!("{dpll_secs:.2}"),
        ]);
        if outcome == Outcome::Unknown && dpll_outcome == Outcome::Unknown {
            break;
        }
    }
    print_table(
        &[
            "n",
            "vars",
            "clauses",
            "CDCL",
            "conflicts",
            "× previous",
            "time (s)",
            "DPLL + 2WL",
            "decisions",
            "time (s)",
        ],
        &rows,
    );
    println!("\nEvery learnt clause is a resolvent, so CDCL cannot beat the exponential lower bound on the");
    println!("size of resolution refutations of PHP (Haken 1985): the conflicts grow by a factor each step.");
}

/// Does the edge colouring of K_n contain a monochromatic K_k? `red[e]` is
/// the colour of the edge with variable `e + 1` (see [`edge_var`]).
fn has_monochromatic_clique(n: usize, k: usize, red: &[bool]) -> bool {
    let red = |i: usize, j: usize| red[edge_var(n, i, j) as usize - 1];
    let mut set = Vec::with_capacity(k);
    fn search(n: usize, k: usize, start: usize, set: &mut Vec<usize>, red: &dyn Fn(usize, usize) -> bool) -> bool {
        if set.len() == k {
            let first = red(set[0], set[1]);
            return (0..k).all(|a| (a + 1..k).all(|b| red(set[a], set[b]) == first));
        }
        (start..n).any(|v| {
            set.push(v);
            let found = search(n, k, v + 1, set, red);
            set.pop();
            found
        })
    }
    search(n, k, 0, &mut set, &red)
}

fn ramsey_3_3() {
    heading("R(3,3) = 6: SAT solver versus brute force over all 2-colourings of the edges");
    let mut rows = Vec::new();
    for n in [5, 6] {
        let cnf = ramsey(n, 3);
        let ((model, stats), secs) = timed(|| cdcl::solve(&cnf, &cdcl::Options::default(), None));
        let edges = n * (n - 1) / 2;
        let (good, brute_secs) = timed(|| {
            (0..1u64 << edges)
                .filter(|&mask| {
                    let red: Vec<bool> = (0..edges).map(|e| mask >> e & 1 == 1).collect();
                    !has_monochromatic_clique(n, 3, &red)
                })
                .count()
        });
        rows.push(vec![
            n.to_string(),
            edges.to_string(),
            cnf.clauses.len().to_string(),
            verdict(&model.map_or(Outcome::Unsat, Outcome::Sat), &cnf),
            group(stats.conflicts as u128),
            format!("{secs:.3}"),
            group(1u128 << edges),
            group(good as u128),
            format!("{brute_secs:.3}"),
        ]);
    }
    print_table(
        &[
            "n",
            "edges",
            "clauses",
            "CDCL",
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
    heading("R(4,4) = 18: n = 17 is SAT; n = 18 is out of reach for a plain encoding");
    let mut rows = Vec::new();
    let mut found = None;
    for (n, limit) in [(17, f64::INFINITY), (18, limit_18)] {
        let cnf = ramsey(n, 4);
        let ((outcome, stats), secs) = timed(|| cdcl::solve_limited(&cnf, &cdcl::Options::default(), None, &Limits::seconds(limit)));
        if let Outcome::Sat(m) = &outcome {
            found = Some((n, m.clone()));
        }
        rows.push(vec![
            n.to_string(),
            (n * (n - 1) / 2).to_string(),
            group(cnf.clauses.len() as u128),
            verdict(&outcome, &cnf),
            group(stats.conflicts as u128),
            format!("{secs:.2}"),
        ]);
    }
    print_table(&["n", "edges", "clauses", "CDCL", "conflicts", "time (s)"], &rows);
    println!("\nramsey-4-4-18 was given {limit_18} s; oxisat was stopped after 25 minutes on it as well.");
    if let Some((n, model)) = found {
        let clean = !has_monochromatic_clique(n, 4, &model);
        println!(
            "Independent check of the K_{n} colouring (all {} sets of 4 vertices): {}",
            group(choose(n, 4) as u128),
            if clean { "no monochromatic K_4" } else { "MONOCHROMATIC K_4 FOUND" }
        );
        let reds = model.iter().filter(|&&r| r).count();
        println!("Red edges: {reds} of {}.", model.len());
    }
}

fn choose(n: usize, k: usize) -> usize {
    (0..k).fold(1, |acc, i| acc * (n - i) / (i + 1))
}
