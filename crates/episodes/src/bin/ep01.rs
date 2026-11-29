//! Episode 1: syntax. Knights-and-knaves puzzles written as `Formula` values,
//! functions defined by structural recursion on them, and one puzzle turned
//! into CNF by hand and written as DIMACS for the oxisat command line.

use encode::{to_dimacs_string, write_dimacs};
use episodes::knights::{hand_cnf_puzzle1, puzzles};
use episodes::{heading, out_path, print_table};
use logic::{Formula, iff, var};

fn main() {
    println!("# Episode 1: formulas and structural recursion");

    for (i, puzzle) in puzzles().iter().enumerate() {
        heading(&format!("Puzzle {}: {}", i + 1, puzzle.title));
        for s in &puzzle.statements {
            let f = iff(var(s.speaker), s.content.clone());
            println!("{} says \"{}\"\n    {f}", s.speaker, s.text);
        }
        println!("\nWhole puzzle: {}", puzzle.formula());
    }

    heading("Structural measures of each puzzle formula");
    let rows: Vec<Vec<String>> = puzzles()
        .iter()
        .enumerate()
        .map(|(i, p)| {
            let f = p.formula();
            vec![
                format!("{}. {}", i + 1, p.title),
                f.depth().to_string(),
                f.size().to_string(),
                f.binary_connectives().to_string(),
                f.subformulas().len().to_string(),
                f.variables().len().to_string(),
            ]
        })
        .collect();
    print_table(
        &["puzzle", "depth", "size", "binary connectives", "distinct subformulas", "variables"],
        &rows,
    );

    heading("Subformulas of puzzle 1, smallest first");
    let f = puzzles()[0].formula();
    let mut subs: Vec<&Formula> = f.subformulas().into_iter().collect();
    subs.sort_by_key(|g| (g.size(), g.to_string()));
    for g in subs {
        println!("  size {:>2}, depth {}: {g}", g.size(), g.depth());
    }

    heading("Puzzle 1 in CNF, by hand (A = x1, B = x2)");
    let cnf = hand_cnf_puzzle1();
    let path = out_path("knights-1.cnf");
    write_dimacs(&cnf, &path).expect("cannot write CNF");
    println!("out/knights-1.cnf:\n");
    println!("```\n{}```", to_dimacs_string(&cnf));
    println!("\n`oxisat out/knights-1.cnf` answers `s SATISFIABLE` with `v 1 -2 0` and exit code 10:");
    println!("A is a knight, B is a knave. Adding the clause `-1 0` (\"A is a knave\") makes it UNSATISFIABLE (exit code 20).");
    let model = encode::solve(&cnf).expect("puzzle 1 has a solution");
    assert_eq!(model, vec![true, false]);
}
