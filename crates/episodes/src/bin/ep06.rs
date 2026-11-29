//! Episode 6: DPLL. Schur and van der Waerden instances, the wall at
//! Schur S(4) n = 45, Sudoku (unit propagation = "the only candidate",
//! decisions = "trying a digit"), and counting N-Queens solutions with
//! blocking clauses.
//!
//! usage: ep06 [--limit SECONDS]   (time limit for DPLL on schur-4-45, default 30)

use episodes::{group, heading, print_table, timed};
use puzzles::{nqueens, sudoku};
use sat_core::{Cnf, check_model};
use solvers::instances::{schur, vdw};
use solvers::{Limits, Outcome, dpll};

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let limit = flag_value(&args, "--limit").unwrap_or(30.0);
    println!("# Episode 6: DPLL");
    small_instances();
    schur_4_45(limit);
    sudoku_propagation_versus_decisions();
    nqueens_counts();
}

fn flag_value(args: &[String], flag: &str) -> Option<f64> {
    let i = args.iter().position(|a| a == flag)?;
    Some(
        args.get(i + 1)
            .and_then(|v| v.parse().ok())
            .unwrap_or_else(|| panic!("{flag} needs a number")),
    )
}

fn verdict(outcome: &Outcome, cnf: &Cnf) -> String {
    match outcome {
        Outcome::Sat(m) if check_model(cnf, m) => "SAT (model OK)".into(),
        Outcome::Sat(_) => "SAT (MODEL WRONG)".into(),
        Outcome::Unsat => "UNSAT".into(),
        Outcome::Unknown => "gave up".into(),
    }
}

fn small_instances() {
    heading("DPLL on Schur S(3) and van der Waerden W(2,4)");
    let cases = [
        ("schur-3-13", schur(13, 3)),
        ("schur-3-14", schur(14, 3)),
        ("vdw-2-4-34", vdw(34, 4)),
        ("vdw-2-4-35", vdw(35, 4)),
    ];
    let mut rows = Vec::new();
    for (name, cnf) in &cases {
        let ((outcome, stats), secs) = timed(|| dpll::solve(cnf, &Limits::default()));
        rows.push(vec![
            name.to_string(),
            cnf.num_vars.to_string(),
            cnf.clauses.len().to_string(),
            verdict(&outcome, cnf),
            group(stats.decisions as u128),
            group(stats.propagations as u128),
            group(stats.conflicts as u128),
            format!("{secs:.3}"),
        ]);
    }
    print_table(
        &[
            "instance",
            "vars",
            "clauses",
            "result",
            "decisions",
            "propagations",
            "conflicts",
            "time (s)",
        ],
        &rows,
    );
}

fn schur_4_45(limit: f64) {
    heading(&format!("DPLL on Schur S(4), n = 45, with a {limit} s limit"));
    let cnf = schur(45, 4);
    let limits = Limits {
        progress: true, // a line on stderr every 10 s
        ..Limits::seconds(limit)
    };
    let ((outcome, stats, explored), secs) = timed(|| dpll::solve_explored(&cnf, &limits));
    print_table(
        &["result", "decisions", "conflicts", "decisions/s", "tree refuted", "time (s)"],
        &[vec![
            verdict(&outcome, &cnf),
            group(stats.decisions as u128),
            group(stats.conflicts as u128),
            group((stats.decisions as f64 / secs) as u128),
            format!("{explored:.3e}"),
            format!("{secs:.1}"),
        ]],
    );
    if outcome == Outcome::Unknown {
        println!(
            "\nThe run stopped after {limit} s. \"Tree refuted\" sums 2^-(d+1) over the decisions at depth d\n\
             that are already on their second branch: a crude lower bound on the work done.\n\
             Episode 7 shows that the same search needs 123,077,362 decisions in total; at\n\
             {} decisions/s naive DPLL would need about {:.0} s.",
            group((stats.decisions as f64 / secs) as u128),
            123_077_362.0 / (stats.decisions as f64 / secs)
        );
    }
}

fn sudoku_propagation_versus_decisions() {
    heading("Sudoku with DPLL: propagations (\"the only candidate\") versus decisions (\"trying a digit\")");
    let mut rows = Vec::new();
    let mut shown = None;
    for (name, puzzle) in sudoku::instances().into_iter().filter(|(_, p)| p.box_size == 3) {
        let cnf = sudoku::encode(&puzzle);
        let ((outcome, stats), secs) = timed(|| dpll::solve(&cnf, &Limits::default()));
        let model = outcome.model().expect("bundled Sudoku are solvable");
        let grid = sudoku::decode(&puzzle, model);
        let check = sudoku::verify(&puzzle, &grid).map_or_else(|e| format!("FAILED: {e}"), |()| "OK".into());
        let solutions = sudoku::count_solutions(&puzzle, 2);
        rows.push(vec![
            name.to_string(),
            puzzle.num_givens().to_string(),
            group(stats.decisions as u128),
            group(stats.propagations as u128),
            group(stats.conflicts as u128),
            check,
            if solutions == 1 {
                "unique".into()
            } else {
                format!("{solutions}+ solutions")
            },
            format!("{secs:.3}"),
        ]);
        if shown.is_none() && stats.decisions > 0 {
            shown = Some((name, puzzle, grid));
        }
    }
    print_table(
        &[
            "puzzle",
            "givens",
            "decisions",
            "propagations",
            "conflicts",
            "rules check",
            "solutions",
            "time (s)",
        ],
        &rows,
    );
    println!("\nA puzzle with 0 decisions is solved by unit propagation alone. Uniqueness: a blocking");
    println!("clause excluding the first solution makes the CNF unsatisfiable.");
    if let Some((name, puzzle, grid)) = shown {
        println!("\n{name}, the puzzle and the solution found by DPLL:\n");
        println!("{}", sudoku::render_instance(&puzzle));
        println!("{}", sudoku::render(&puzzle, &grid));
    }
}

fn nqueens_counts() {
    heading("N-Queens: counting solutions with blocking clauses versus backtracking");
    let mut rows = Vec::new();
    for n in 1..=10 {
        let cnf = nqueens::encode_n(n);
        let (first, _) = dpll::solve(&cnf, &Limits::default());
        let (by_sat, sat_secs) = timed(|| nqueens::count_by_sat(n));
        let (by_backtracking, bt_secs) = timed(|| nqueens::count_by_backtracking(n));
        rows.push(vec![
            n.to_string(),
            cnf.num_vars.to_string(),
            cnf.clauses.len().to_string(),
            verdict(&first, &cnf),
            by_sat.to_string(),
            by_backtracking.to_string(),
            if by_sat == by_backtracking { "yes".into() } else { "NO".into() },
            format!("{sat_secs:.3}"),
            format!("{bt_secs:.4}"),
        ]);
    }
    print_table(
        &[
            "n",
            "vars",
            "clauses",
            "DPLL: first solution",
            "count (SAT + blocking)",
            "count (backtracking)",
            "agree",
            "SAT time (s)",
            "backtracking time (s)",
        ],
        &rows,
    );
    let mut rows = Vec::new();
    for (name, inst) in nqueens::instances() {
        let cnf = nqueens::encode(&inst);
        let ((outcome, stats), secs) = timed(|| dpll::solve(&cnf, &Limits::seconds(10.0)));
        let check = match outcome.model() {
            Some(m) => nqueens::verify(&inst, &nqueens::decode(&inst, m)).map_or_else(|e| format!("FAILED: {e}"), |()| "OK".into()),
            None => "-".into(),
        };
        rows.push(vec![
            name.to_string(),
            verdict(&outcome, &cnf),
            group(stats.decisions as u128),
            group(stats.propagations as u128),
            check,
            format!("{secs:.3}"),
        ]);
    }
    println!();
    print_table(&["instance", "DPLL", "decisions", "propagations", "rules check", "time (s)"], &rows);
}
