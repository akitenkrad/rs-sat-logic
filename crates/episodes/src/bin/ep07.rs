//! Episode 7: two watched literals. The same DPLL search as episode 6 with a
//! faster unit propagation: identical decisions, measured speedup, Schur S(4)
//! n = 45 refuted, large Sudoku, and nonograms.
//!
//! usage: ep07 [--decisions N] [--skip-45] [--limit SECONDS]
//!   --decisions  decisions for the head-to-head run on schur-4-45 (default 1000000)
//!   --skip-45    skip the full dpll2wl run on schur-4-45 (about 45 s)
//!   --limit      time limit per solver run on the large Sudoku (default 30)

use episodes::{group, heading, print_table, timed};
use puzzles::{nonogram, sudoku};
use sat_core::{Cnf, check_model};
use solvers::instances::{schur, vdw};
use solvers::{Limits, Outcome, Stats, cdcl, dpll, dpll2wl};

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let decisions = flag_value(&args, "--decisions").unwrap_or(1_000_000.0) as u64;
    let limit = flag_value(&args, "--limit").unwrap_or(30.0);
    println!("# Episode 7: two watched literals");
    same_search(decisions);
    if !args.iter().any(|a| a == "--skip-45") {
        schur_4_45();
    }
    large_sudoku(limit);
    nonograms();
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

/// Run both solvers with decision traces; report whether the traces match and the speedup.
fn same_search(head_to_head: u64) {
    heading("Naive DPLL versus DPLL with two watched literals: the same decisions");
    let cases = [
        ("schur-3-13", schur(13, 3), u64::MAX),
        ("schur-3-14", schur(14, 3), u64::MAX),
        ("vdw-2-4-34", vdw(34, 4), u64::MAX),
        ("vdw-2-4-35", vdw(35, 4), u64::MAX),
        ("schur-4-45", schur(45, 4), head_to_head),
    ];
    let mut rows = Vec::new();
    for (name, cnf, max_decisions) in &cases {
        let limits = Limits {
            max_decisions: *max_decisions,
            ..Limits::default()
        };
        let ((naive, naive_stats, naive_trace), naive_secs) = timed(|| dpll::solve_traced(cnf, &limits));
        let ((wl, wl_stats, wl_trace), wl_secs) = timed(|| dpll2wl::solve_traced(cnf, &limits));
        let same = naive_trace == wl_trace && naive == wl && naive_stats.conflicts == wl_stats.conflicts;
        rows.push(vec![
            name.to_string(),
            verdict(&wl, cnf),
            group(wl_stats.decisions as u128),
            group(wl_stats.conflicts as u128),
            if same { "identical".into() } else { "DIFFERENT".into() },
            format!("{naive_secs:.3}"),
            format!("{wl_secs:.3}"),
            format!("{:.1}×", naive_secs / wl_secs.max(1e-9)),
        ]);
    }
    print_table(
        &[
            "instance",
            "result",
            "decisions",
            "conflicts",
            "decision sequence",
            "naive (s)",
            "2WL (s)",
            "speedup",
        ],
        &rows,
    );
    println!(
        "\nschur-4-45 is cut off after the same {} decisions in both solvers.",
        group(head_to_head as u128)
    );
    println!("Speedups on the tiny instances are dominated by timer noise.");
}

fn schur_4_45() {
    heading("DPLL with two watched literals on Schur S(4), n = 45");
    let cnf = schur(45, 4);
    let limits = Limits {
        progress: true,
        ..Limits::default()
    };
    let ((outcome, stats), secs) = timed(|| dpll2wl::solve(&cnf, &limits));
    print_table(
        &["result", "decisions", "conflicts", "propagations", "watch visits", "time (s)"],
        &[vec![
            verdict(&outcome, &cnf),
            group(stats.decisions as u128),
            group(stats.conflicts as u128),
            group(stats.propagations as u128),
            group(stats.watch_visits as u128),
            format!("{secs:.1}"),
        ]],
    );
    println!("\nThe answer is UNSAT, but nothing checkable backs it: we have to trust the solver.");
}

fn sudoku_row(name: &str, solver: &str, puzzle: &sudoku::Sudoku, cnf: &Cnf, run: (Outcome, Stats), secs: f64) -> Vec<String> {
    let (outcome, stats) = run;
    let check = match outcome.model() {
        Some(m) => sudoku::verify(puzzle, &sudoku::decode(puzzle, m)).map_or_else(|e| format!("FAILED: {e}"), |()| "OK".into()),
        None => "-".into(),
    };
    vec![
        name.to_string(),
        puzzle.num_givens().to_string(),
        format!("{} / {}", group(cnf.num_vars as u128), group(cnf.clauses.len() as u128)),
        solver.to_string(),
        verdict(&outcome, cnf),
        group(stats.decisions as u128),
        group(stats.propagations as u128),
        check,
        format!("{secs:.2}"),
    ]
}

fn large_sudoku(limit: f64) {
    heading(&format!("Large Sudoku ({limit} s limit per run)"));
    let mut rows = Vec::new();
    for (name, puzzle) in sudoku::instances().into_iter().filter(|(_, p)| p.box_size >= 4) {
        let cnf = sudoku::encode(&puzzle);
        let limits = Limits::seconds(limit);
        let (run, secs) = timed(|| dpll::solve(&cnf, &limits));
        rows.push(sudoku_row(name, "naive DPLL", &puzzle, &cnf, run, secs));
        let (run, secs) = timed(|| dpll2wl::solve(&cnf, &limits));
        rows.push(sudoku_row(name, "DPLL + 2WL", &puzzle, &cnf, run, secs));
        let (run, secs) = timed(|| cdcl::solve_limited(&cnf, &cdcl::Options::default(), None, &limits));
        rows.push(sudoku_row(name, "CDCL (ep. 9)", &puzzle, &cnf, run, secs));
    }
    print_table(
        &[
            "puzzle",
            "givens",
            "vars / clauses",
            "solver",
            "result",
            "decisions",
            "propagations",
            "rules check",
            "time (s)",
        ],
        &rows,
    );
    println!("\nThe bundled 16×16 and 25×25 puzzles have unique solutions (checked when they were generated).");
    println!("The CDCL row previews episodes 8–9: learning from conflicts is what the 25×25 needs.");
}

fn nonograms() {
    heading("Nonograms with DPLL + 2WL");
    let mut rows = Vec::new();
    let mut pictures = Vec::new();
    for (name, puzzle) in nonogram::instances() {
        let cnf = nonogram::encode(&puzzle);
        let ((outcome, stats), secs) = timed(|| dpll2wl::solve(&cnf, &Limits::default()));
        let model = outcome.model().expect("the pictures are solvable");
        let picture = nonogram::decode(&puzzle, model);
        let check = nonogram::verify(&puzzle, &picture).map_or_else(|e| format!("FAILED: {e}"), |()| "OK".into());
        let solutions = nonogram::count_solutions(&puzzle, 2);
        rows.push(vec![
            name.to_string(),
            format!("{}×{}", puzzle.width, puzzle.height),
            format!("{} / {}", group(cnf.num_vars as u128), group(cnf.clauses.len() as u128)),
            group(stats.decisions as u128),
            group(stats.propagations as u128),
            check,
            if solutions == 1 {
                "unique".into()
            } else {
                format!("{solutions}+ solutions")
            },
            format!("{secs:.3}"),
        ]);
        pictures.push((name, nonogram::render(&puzzle, &picture)));
    }
    print_table(
        &[
            "picture",
            "size",
            "vars / clauses",
            "decisions",
            "propagations",
            "clues check",
            "solutions",
            "time (s)",
        ],
        &rows,
    );
    for (name, picture) in pictures {
        println!("\n{name}:\n\n{picture}");
    }
}
