//! Episode 1: syntax. Knights-and-knaves puzzles written as `Formula` values,
//! and functions defined by structural recursion on them.

use episodes::knights::puzzles;
use episodes::{heading, print_table};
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
                f.subformulas().len().to_string(),
                f.variables().len().to_string(),
            ]
        })
        .collect();
    print_table(&["puzzle", "depth", "size", "distinct subformulas", "variables"], &rows);

    heading("Subformulas of puzzle 1, smallest first");
    let f = puzzles()[0].formula();
    let mut subs: Vec<&Formula> = f.subformulas().into_iter().collect();
    subs.sort_by_key(|g| (g.size(), g.to_string()));
    for g in subs {
        println!("  size {:>2}, depth {}: {g}", g.size(), g.depth());
    }
}
