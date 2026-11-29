//! Episode 5: resolution. Refutations of small CNFs, clause explosion of
//! saturation and of Davis–Putnam elimination on Schur, minesweeper
//! deductions as refutations, and the Zebra puzzle.

use encode::schur;
use episodes::{group, heading, print_table, timed};
use puzzles::minesweeper::{self, Board, Status};
use puzzles::zebra;
use resolution::{Limits, Outcome, Saturation, VarOrder, davis_putnam, literal_name, saturate};
use sat_core::Cnf;

fn main() {
    println!("# Episode 5: resolution");
    small_examples();
    schur_saturation();
    schur_davis_putnam();
    minesweeper_deductions();
    zebra_puzzle();
}

fn cnf(num_vars: usize, clauses: &[&[i32]]) -> Cnf {
    Cnf {
        num_vars,
        clauses: clauses.iter().map(|c| c.to_vec()).collect(),
    }
}

fn print_rounds(run: &Saturation) {
    let rows: Vec<Vec<String>> = run
        .rounds
        .iter()
        .map(|r| {
            vec![
                r.round.to_string(),
                group(r.resolutions as u128),
                group(r.new_clauses as u128),
                group(r.total_clauses as u128),
            ]
        })
        .collect();
    print_table(&["round", "resolutions", "new clauses", "total clauses"], &rows);
}

fn small_examples() {
    heading("Refuting (x1 ∨ x2) ∧ (¬x1 ∨ x2) ∧ (x1 ∨ ¬x2) ∧ (¬x1 ∨ ¬x2)");
    let f = cnf(2, &[&[1, 2], &[-1, 2], &[1, -2], &[-1, -2]]);
    let run = saturate(&f, Limits::default());
    assert_eq!(run.outcome, Outcome::Refuted);
    let proof = run.proof().unwrap();
    print!("{}", proof.derivation(&literal_name));
    println!("\nAs a tree:\n{}", proof.tree_default());

    heading("Saturating a satisfiable CNF: (x1 ∨ x2) ∧ (¬x1 ∨ x3) ∧ (¬x2 ∨ ¬x3) ∧ (x2 ∨ x3)");
    let g = cnf(3, &[&[1, 2], &[-1, 3], &[-2, -3], &[2, 3]]);
    let run = saturate(&g, Limits::default());
    assert_eq!(run.outcome, Outcome::Saturated);
    print_rounds(&run);
    println!("\nClosed under resolution without ⊥, so the CNF is satisfiable.");

    heading("Refuting S(2) at n = 5 (2 colours, the canonical encoding)");
    let s25 = schur::schur(5, 2);
    let run = saturate(&s25, Limits::default());
    assert_eq!(run.outcome, Outcome::Refuted);
    print_rounds(&run);
    let proof = run.proof().unwrap();
    println!(
        "\nRefutation: {} input clauses (of {}), {} resolution steps.",
        proof.num_inputs(),
        s25.clauses.len(),
        proof.num_resolutions()
    );
    let name = |l: i32| schur_literal(l, 2);
    print!("{}", proof.derivation(&name));
}

/// `x(i,c)` for the Schur variable of number `i` and colour `c`.
fn schur_literal(lit: i32, k: usize) -> String {
    let v = lit.unsigned_abs() as usize - 1;
    let s = format!("{}:{}", v / k + 1, v % k + 1);
    if lit > 0 { s } else { format!("¬{s}") }
}

fn schur_saturation() {
    heading("Saturation on S(3) at n = 14 (3 colours) with a limit of 200,000 clauses");
    let f = schur::schur(14, 3);
    println!("input: {} variables, {} clauses", f.num_vars, f.clauses.len());
    let limits = Limits {
        max_clauses: 200_000,
        max_rounds: 50,
    };
    let (run, secs) = timed(|| saturate(&f, limits));
    print_rounds(&run);
    println!("\noutcome: {:?} after {secs:.1} s", run.outcome);
}

fn schur_davis_putnam() {
    heading("Davis–Putnam elimination: clauses after each eliminated variable");
    let limit = 100_000;
    println!("(stopping when more than {} clauses would be stored)", group(limit as u128));
    let cases = [
        ("S(2), n=5", schur::schur(5, 2), VarOrder::Natural),
        ("S(3), n=14", schur::schur(14, 3), VarOrder::Natural),
        ("S(3), n=14", schur::schur(14, 3), VarOrder::MinGrowth),
    ];
    for (name, f, order) in cases {
        let (run, secs) = timed(|| davis_putnam(&f, order, limit));
        println!(
            "\n{name}, order {order:?}: {:?} after {} eliminations ({secs:.1} s)",
            run.outcome,
            run.steps.len()
        );
        let mut counts = vec![run.initial_clauses.to_string()];
        counts.extend(run.steps.iter().map(|s| s.clauses_after.to_string()));
        println!("  clauses: {}", counts.join(" → "));
        let peak = run.steps.iter().map(|s| s.clauses_after).max().unwrap_or(0);
        println!("  peak: {}", group(peak.max(run.initial_clauses) as u128));
    }
}

fn read_board(name: &str) -> Board {
    let path = format!("{}/../../data/minesweeper/{name}", env!("CARGO_MANIFEST_DIR"));
    let text = std::fs::read_to_string(&path).expect("cannot read board");
    Board::parse(&text).expect("bad board")
}

fn minesweeper_deductions() {
    heading("Minesweeper: data/minesweeper/board1.txt");
    let board = read_board("board1.txt");
    let cnf = minesweeper::encode(&board);
    println!(
        "{} hidden squares, CNF with {} variables and {} clauses",
        board.hidden().len(),
        cnf.num_vars,
        cnf.clauses.len()
    );
    let (sat, sat_secs) = timed(|| minesweeper::deduce(&board));
    let (brute, brute_secs) = timed(|| minesweeper::deduce_brute_force(&board));
    assert_eq!(sat, brute);
    println!("\nDeductions (o = provably safe, * = provably mine, # = undecided):\n");
    print!("{}", minesweeper::render(&board, &sat));
    let count = |s| sat.iter().filter(|&&x| x == s).count();
    println!(
        "\nsafe {}, mine {}, undecided {}; SAT: {} solver calls in {sat_secs:.3} s; \
         brute force over 2^{} placements agrees ({brute_secs:.2} s)",
        count(Status::Safe),
        count(Status::Mine),
        count(Status::Unknown),
        2 * sat.len(),
        sat.len()
    );

    heading("A deduction as a resolution refutation: the 1-2-1 pattern");
    let board = read_board("one-two-one.txt");
    print!("{}", minesweeper::render(&board, &minesweeper::deduce(&board)));
    let hidden = board.hidden();
    let name = |l: i32| {
        let (r, c) = hidden[l.unsigned_abs() as usize - 1];
        let s = format!("m{}{}", r + 1, c + 1);
        if l > 0 { s } else { format!("¬{s}") }
    };
    let mut f = minesweeper::encode(&board);
    let middle = board.var(0, 1).unwrap();
    f.add_clause([middle]);
    let run = saturate(&f, Limits::default());
    assert_eq!(run.outcome, Outcome::Refuted);
    let proof = run.proof().unwrap();
    println!("\nAssume a mine at m12 and derive ⊥ (m_rc = mine at row r, column c):");
    print!("{}", proof.tree(&name));
}

fn zebra_puzzle() {
    heading("The Zebra puzzle");
    for (n, text, _) in zebra::clues() {
        println!("{n:>2}. {text}");
    }
    let cnf = zebra::encode();
    println!("\nCNF: {} variables, {} clauses", cnf.num_vars, cnf.clauses.len());
    let ((solution, unique), secs) = timed(|| zebra::solve_unique().expect("solvable"));
    assert!(zebra::verify(&solution));
    println!();
    print!("{}", zebra::render(&solution));
    println!(
        "\nThe {} drinks water; the {} owns the zebra.",
        solution.value_with(0, zebra::attr("water")),
        solution.value_with(0, zebra::attr("zebra"))
    );
    println!(
        "Independent check of all clues: OK. Unique (blocking clause makes it UNSAT): {}. \
         Time {secs:.3} s.",
        if unique { "yes" } else { "no" }
    );
}
