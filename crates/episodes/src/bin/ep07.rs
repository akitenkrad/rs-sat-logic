//! Episode 7: DPLL. oxisat's naive DPLL (`oxisat::reference`) next to its
//! CDCL `Solver` on Schur, van der Waerden, Sudoku (unit propagation = "the
//! only candidate", decisions = "trying a digit") and N-Queens; then the
//! wall: the naive DPLL does not finish Schur S(4), n = 45.
//!
//! usage: ep07 [--seconds S] [--wall-seconds S]
//!   --seconds       time limit per reference-DPLL run in the tables (default 20)
//!   --wall-seconds  time limit for the reference DPLL on schur-4-45 (default 30)

use encode::{schur, vdw};
use episodes::limits::{Args, Budget, Outcome, Run, finish, run_default, run_with_timeout};
use episodes::{group, heading, print_table, secs};
use oxisat::{Cnf, SolverOptions, Stats, check_model, reference};
use puzzles::{nqueens, sudoku};

fn main() {
    let args = Args::parse();
    let seconds = args.f64("seconds", 20.0);
    println!("# Episode 7: DPLL");
    small_instances(seconds);
    sudoku_propagation_versus_decisions(seconds);
    nqueens_search(seconds);
    // Last: the abandoned reference run keeps a core busy until the process exits.
    schur_4_45(args.f64("wall-seconds", 30.0));
    finish();
}

/// The naive DPLL, on another thread, stopped waiting for after `seconds`.
struct RefRun {
    model: Option<Option<Vec<bool>>>,
    stats: Stats,
    secs: f64,
}

fn reference_run(cnf: &Cnf, seconds: f64) -> RefRun {
    let owned = cnf.clone();
    match run_with_timeout(seconds, move || {
        let mut stats = Stats::default();
        let model = reference::solve_with_stats(&owned, &mut stats);
        (model, stats)
    }) {
        Some(((model, stats), t)) => {
            if let Some(m) = &model {
                assert!(check_model(cnf, m).is_ok(), "reference returned a non-model");
            }
            RefRun {
                model: Some(model),
                stats,
                secs: t,
            }
        }
        None => RefRun {
            model: None,
            stats: Stats::default(),
            secs: seconds,
        },
    }
}

fn ref_label(r: &RefRun) -> String {
    match &r.model {
        Some(Some(_)) => "SAT".into(),
        Some(None) => "UNSAT".into(),
        None => "aborted".into(),
    }
}

/// Reference and Solver side by side: result, decisions, propagations, conflicts, time.
fn compare_cells(r: &RefRun, s: &Run) -> Vec<String> {
    if let Some(m) = &r.model {
        assert_eq!(m.is_some(), s.outcome.is_sat(), "reference and Solver disagree");
    }
    let unfinished = r.model.is_none();
    let num = |x: u64| if unfinished { "-".to_string() } else { group(x as u128) };
    vec![
        ref_label(r),
        num(r.stats.decisions),
        num(r.stats.propagations),
        num(r.stats.conflicts),
        if unfinished { format!("> {}", r.secs) } else { secs(r.secs) },
        s.outcome.label().to_string(),
        group(s.stats.decisions as u128),
        group(s.stats.propagations as u128),
        group(s.stats.conflicts as u128),
        secs(s.secs),
    ]
}

const COMPARE_HEADERS: [&str; 10] = [
    "reference DPLL",
    "decisions",
    "propagations",
    "conflicts",
    "time (s)",
    "Solver (CDCL)",
    "decisions",
    "propagations",
    "conflicts",
    "time (s)",
];

fn headers<'a>(first: &[&'a str]) -> Vec<&'a str> {
    let mut h = first.to_vec();
    h.extend(COMPARE_HEADERS);
    h
}

fn small_instances(seconds: f64) {
    heading("The naive DPLL and the CDCL Solver on Schur and van der Waerden");
    let cases = [
        ("schur-3-13", schur::schur(13, 3)),
        ("schur-3-14", schur::schur(14, 3)),
        ("vdw-2-4-34", vdw::vdw(34, 4)),
        ("vdw-2-4-35", vdw::vdw(35, 4)),
        ("schur-4-44", schur::schur(44, 4)),
    ];
    let mut rows = Vec::new();
    for (name, cnf) in &cases {
        let s = run_default(cnf, SolverOptions::default(), Budget::UNLIMITED);
        let r = reference_run(cnf, seconds);
        let mut row = vec![name.to_string(), cnf.num_vars.to_string(), cnf.clauses.len().to_string()];
        row.extend(compare_cells(&r, &s));
        rows.push(row);
    }
    print_table(&headers(&["instance", "vars", "clauses"]), &rows);
    println!("\nThe two count propagations differently: the reference counts implied literals, the Solver counts");
    println!("literals dequeued from the trail (decisions included). A flipped branch is not a decision in the");
    println!("reference; the Solver never flips (it learns a clause and backjumps).");
}

fn sudoku_propagation_versus_decisions(seconds: f64) {
    heading("Sudoku: propagations (\"the only candidate\") versus decisions (\"trying a digit\")");
    let mut rows = Vec::new();
    let mut shown = None;
    for (name, puzzle) in sudoku::instances().into_iter().filter(|(_, p)| p.box_size == 3) {
        let cnf = sudoku::encode(&puzzle);
        let by_propagation = sudoku::solvable_by_propagation(&puzzle);
        let s = run_default(&cnf, SolverOptions::default(), Budget::UNLIMITED);
        let r = reference_run(&cnf, seconds);
        let model = match &s.outcome {
            Outcome::Sat(m) => m.clone(),
            _ => panic!("bundled Sudoku are solvable"),
        };
        let grid = sudoku::decode(&puzzle, &model);
        sudoku::verify(&puzzle, &grid).expect("the Solver's grid breaks a rule");
        if let Some(Some(m)) = &r.model {
            let g = sudoku::decode(&puzzle, m);
            sudoku::verify(&puzzle, &g).expect("the reference grid breaks a rule");
            assert_eq!(g, grid, "a unique puzzle has one grid");
        }
        let unique = sudoku::count_solutions(&puzzle, 2) == 1;
        assert!(unique, "{name} must have a unique solution");
        let mut row = vec![
            name.to_string(),
            puzzle.num_givens().to_string(),
            if by_propagation { "yes".into() } else { "no".into() },
        ];
        row.extend(compare_cells(&r, &s));
        rows.push(row);
        if shown.is_none() && !by_propagation {
            shown = Some((name, puzzle, grid));
        }
    }
    print_table(&headers(&["puzzle", "givens", "propagation alone"]), &rows);
    println!("\n\"propagation alone\": unit propagation without any decision fills the grid. Every grid passed the");
    println!("rules check, and every puzzle is unique (a blocking clause makes the CNF UNSAT).");
    if let Some((name, puzzle, grid)) = shown {
        println!("\n{name}, the puzzle and its solution:\n");
        episodes::code_block(&sudoku::render_instance(&puzzle));
        println!();
        episodes::code_block(&sudoku::render(&puzzle, &grid));
    }
}

fn nqueens_search(seconds: f64) {
    heading("N-Queens: the search of the naive DPLL and of the Solver");
    let mut rows = Vec::new();
    for n in [8, 12, 16, 20, 30, 50] {
        let inst = nqueens::NQueens { n };
        let cnf = nqueens::encode(&inst);
        let s = run_default(&cnf, SolverOptions::default(), Budget::UNLIMITED);
        let r = reference_run(&cnf, seconds);
        for m in [s.outcome_model(), r.model.clone().flatten()].into_iter().flatten() {
            nqueens::verify(&inst, &nqueens::decode(&inst, &m)).expect("queens attack each other");
        }
        let mut row = vec![n.to_string(), cnf.num_vars.to_string(), group(cnf.clauses.len() as u128)];
        row.extend(compare_cells(&r, &s));
        rows.push(row);
    }
    print_table(&headers(&["n", "vars", "clauses"]), &rows);
}

fn schur_4_45(seconds: f64) {
    heading(&format!("The wall: the naive DPLL on Schur S(4), n = 45 ({seconds} s limit)"));
    let cnf = schur::schur(45, 4);
    let s = run_default(&cnf, SolverOptions::default(), Budget::UNLIMITED);
    let r = reference_run(&cnf, seconds);
    print_table(&COMPARE_HEADERS, &[compare_cells(&r, &s)]);
    if r.model.is_none() {
        println!("\nThe naive DPLL was abandoned after {seconds} s (it cannot be interrupted, so it ran on its own");
        println!("thread); the CDCL Solver refutes the same CNF in the time shown.");
    }
}

trait OutcomeModel {
    fn outcome_model(&self) -> Option<Vec<bool>>;
}

impl OutcomeModel for Run {
    fn outcome_model(&self) -> Option<Vec<bool>> {
        match &self.outcome {
            Outcome::Sat(m) => Some(m.clone()),
            _ => None,
        }
    }
}
