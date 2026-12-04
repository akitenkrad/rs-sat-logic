//! Episode 2: logical consequence. Decide Γ ⊨ φ for nine small cases twice,
//! once with the truth table and once with oxisat as "Γ ∧ ¬φ is unsatisfiable",
//! and print both answers side by side.

use episodes::knights::puzzles;
use logic::{Formula, entails, entails_sat, implies, not, var};

fn main() {
    let puzzle1 = puzzles()[0].formula();
    let (p, q) = (var("P"), var("Q"));
    let cases: Vec<(&str, Vec<Formula>, Formula)> = vec![
        ("puzzle 1 ⊨ A", vec![puzzle1.clone()], var("A")),
        ("puzzle 1 ⊨ ¬B", vec![puzzle1.clone()], not(var("B"))),
        ("puzzle 1 ⊨ B", vec![puzzle1.clone()], var("B")),
        ("puzzle 5 ⊨ A", vec![puzzles()[4].formula()], var("A")),
        ("puzzle 5 ⊨ ¬A", vec![puzzles()[4].formula()], not(var("A"))),
        ("puzzle 6 ⊨ A", vec![puzzles()[5].formula()], var("A")),
        ("puzzle 6 ⊨ ¬A", vec![puzzles()[5].formula()], not(var("A"))),
        ("P, P → Q ⊨ Q", vec![p.clone(), implies(p.clone(), q.clone())], q.clone()),
        ("P → Q, Q ⊨ P", vec![implies(p.clone(), q.clone()), q.clone()], p.clone()),
    ];
    for (name, gamma, phi) in &cases {
        println!("{name:<16} truth table: {:<5}  oxisat: {}", entails(gamma, phi), entails_sat(gamma, phi));
    }
}
