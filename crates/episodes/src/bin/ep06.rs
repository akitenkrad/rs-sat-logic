//! Episode 6: resolution. Refutations of small CNFs, clause explosion of
//! saturation and of Davis–Putnam elimination on Schur, and minesweeper:
//! "this square is safe" is the logical consequence Γ ⊨ ¬mine(c), decided by
//! oxisat as "Γ under the assumption mine(c) is UNSAT" (`solve_with`), checked
//! against brute force, and shown as a resolution refutation.

use encode::schur;
use encode::{CnfExt, cnf_from_dimacs};
use episodes::{data_path, group, heading, print_table, timed};
use oxisat::{Cnf, Lit};
use puzzles::minesweeper::{self, Board, Status};
use resolution::{Limits, Outcome, Saturation, VarOrder, davis_putnam, literal_name, saturate};

fn main() {
    println!("# Episode 6: resolution");
    small_examples();
    schur_saturation();
    schur_davis_putnam();
    minesweeper_deductions();
}

fn cnf(num_vars: usize, clauses: &[&[i32]]) -> Cnf {
    cnf_from_dimacs(num_vars, clauses)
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
    episodes::code_block(&proof.derivation(&literal_name));
    println!("\nAs a tree:\n");
    episodes::code_block(&proof.tree_default());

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
    let name = |l: Lit| schur_literal(l, 2);
    episodes::code_block(&proof.derivation(&name));
}

/// `i:c` for the Schur variable "number `i` has colour `c`".
fn schur_literal(l: Lit, k: usize) -> String {
    let v = l.var().index();
    let s = format!("{}:{}", v / k + 1, v % k + 1);
    if l.sign() { format!("¬{s}") } else { s }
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
    let text = std::fs::read_to_string(data_path(&format!("minesweeper/{name}"))).expect("cannot read board");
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
    let (deduction, sat_secs) = timed(|| minesweeper::deduce_counted(&board));
    let sat = deduction.statuses;
    let (brute, brute_secs) = timed(|| minesweeper::deduce_brute_force(&board));
    assert_eq!(sat, brute);
    println!("\nDeductions (o = provably safe, * = provably mine, # = undecided):\n");
    episodes::code_block(&minesweeper::render(&board, &sat));
    let count = |s| sat.iter().filter(|&&x| x == s).count();
    println!(
        "\nsafe {}, mine {}, undecided {}; oxisat: {} calls of solve_with ({} UNSAT) on one solver in {sat_secs:.3} s; \
         brute force over 2^{} placements agrees ({brute_secs:.2} s)",
        count(Status::Safe),
        count(Status::Mine),
        count(Status::Unknown),
        deduction.solve_calls,
        deduction.unsat_calls,
        sat.len()
    );

    heading("A deduction as a resolution refutation: the 1-2-1 pattern");
    let board = read_board("one-two-one.txt");
    episodes::code_block(&minesweeper::render(&board, &minesweeper::deduce(&board)));
    let hidden = board.hidden();
    let name = |l: Lit| {
        let (r, c) = hidden[l.var().index()];
        let s = format!("m{}{}", r + 1, c + 1);
        if l.sign() { format!("¬{s}") } else { s }
    };
    let mut f = minesweeper::encode(&board);
    let middle = board.var(0, 1).unwrap();
    f.add_unit(middle);
    let run = saturate(&f, Limits::default());
    assert_eq!(run.outcome, Outcome::Refuted);
    let proof = run.proof().unwrap();
    println!("\nAssume a mine at m12 and derive ⊥ (m_rc = mine at row r, column c):");
    episodes::code_block(&proof.tree(&name));
}
