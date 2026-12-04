//! Episode 2: the five library calls of oxisat on their own (`Solver::new`,
//! `new_var`, `add_clause`, `solve`, `model`), without the helpers of this
//! repository. Solves knights-and-knaves puzzle 1 from its hand-made CNF, blocks
//! the solution and solves again, then checks that the negation of the law of
//! excluded middle is unsatisfiable.

use oxisat::{SolveResult, Solver};

fn main() {
    // The CNF of knights-and-knaves puzzle 1, made by hand in episode 1.
    let mut s = Solver::new();
    let a = s.new_var(); // A is a knight
    let b = s.new_var(); // B is a knight
    s.add_clause(&[a.pos_lit(), b.pos_lit()]); //  A ∨  B
    s.add_clause(&[a.neg_lit(), b.neg_lit()]); // ¬A ∨ ¬B
    s.add_clause(&[a.pos_lit(), b.neg_lit()]); //  A ∨ ¬B

    assert_eq!(s.solve(), SolveResult::Sat);
    let m = s.model();
    println!("A = {:?}, B = {:?}", m[a.index()], m[b.index()]);

    // Block the solution found (A, ¬B) with the clause ¬A ∨ B and solve again.
    let ok = s.add_clause(&[a.neg_lit(), b.pos_lit()]);
    println!("add_clause: {ok}, solve: {:?}", s.solve());

    // The negation of excluded middle, ¬(P ∨ ¬P), is ¬P ∧ P: the clauses [¬P] and [P].
    let mut t = Solver::new();
    let p = t.new_var();
    t.add_clause(&[p.neg_lit()]);
    t.add_clause(&[p.pos_lit()]);
    println!("¬(P ∨ ¬P): {:?}", t.solve());
}
