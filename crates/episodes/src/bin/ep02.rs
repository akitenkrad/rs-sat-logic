//! Episode 2: semantics. Solve the knights-and-knaves puzzles by enumerating
//! valuations and with oxisat, check the duality "valid iff the negation is
//! unsatisfiable" both ways, and verify S(3) = 13 by trying all 3^n colourings.

use encode::schur;
use episodes::knights::puzzles;
use episodes::{group, heading, print_table, timed};
use logic::{
    Formula, all_valuations, iff, implies, is_satisfiable, is_satisfiable_sat, is_valid, is_valid_sat, models, not, or, parse, tseitin, var,
};
use oxisat::{SolveResult, Solver};

fn main() {
    println!("# Episode 2: valuations, satisfiability and validity");

    heading("Truth table of puzzle 1 (A ↔ ¬B) ∧ (B ↔ (A ↔ B))");
    let puzzle = &puzzles()[0];
    let names: Vec<String> = puzzle.people.iter().map(|p| p.to_string()).collect();
    let parts: Vec<Formula> = puzzle.statements.iter().map(|s| iff(var(s.speaker), s.content.clone())).collect();
    let mut rows = Vec::new();
    for v in all_valuations(&names) {
        let mut row: Vec<String> = names.iter().map(|x| tf(v[x])).collect();
        row.extend(parts.iter().map(|f| tf(f.eval(&v))));
        row.push(tf(puzzle.formula().eval(&v)));
        rows.push(row);
    }
    let headers = ["A", "B", "A ↔ ¬B", "B ↔ (A ↔ B)", "puzzle"];
    print_table(&headers, &rows);

    heading("Every puzzle solved by enumerating valuations, and by oxisat");
    let mut rows = Vec::new();
    for (i, p) in puzzles().iter().enumerate() {
        let f = p.formula();
        let ms = models(&f);
        let answer = match ms.len() {
            0 => "no solution".to_string(),
            1 => p
                .people
                .iter()
                .map(|x| format!("{x}: {}", if ms[0][*x] { "knight" } else { "knave" }))
                .collect::<Vec<_>>()
                .join(", "),
            n => format!("{n} solutions"),
        };
        let valuations = 1u64 << p.people.len();
        let sat_models = oxisat_models(&f);
        assert_eq!(sat_models, ms.len());
        rows.push(vec![
            format!("{}. {}", i + 1, p.title),
            valuations.to_string(),
            ms.len().to_string(),
            sat_models.to_string(),
            answer,
        ]);
    }
    print_table(&["puzzle", "valuations", "models (enumeration)", "models (oxisat)", "answer"], &rows);
    println!("\noxisat counts models by solving, adding a clause that forbids the model found, and solving again.");

    heading("Duality: φ is valid exactly when ¬φ is unsatisfiable");
    let examples: Vec<(&str, Formula)> = vec![
        ("excluded middle", or(var("P"), not(var("P")))),
        ("Peirce's law", parse("((P -> Q) -> P) -> P").unwrap()),
        ("contraposition", parse("(P -> Q) <-> (~Q -> ~P)").unwrap()),
        ("converse", parse("(P -> Q) -> (Q -> P)").unwrap()),
        ("liar (puzzle 5)", puzzles()[4].formula()),
        ("puzzle 1", puzzles()[0].formula()),
        ("self-implication", implies(var("P"), var("P"))),
    ];
    let mut rows = Vec::new();
    for (name, f) in &examples {
        let valid = is_valid(f);
        let neg_unsat = !is_satisfiable(&not(f.clone()));
        assert_eq!(valid, neg_unsat);
        let neg_unsat_sat = !is_satisfiable_sat(&not(f.clone()));
        assert_eq!(neg_unsat_sat, is_valid_sat(f));
        assert_eq!(neg_unsat_sat, valid);
        rows.push(vec![
            name.to_string(),
            f.to_string(),
            yes_no(is_satisfiable(f)),
            yes_no(valid),
            yes_no(neg_unsat),
            yes_no(neg_unsat_sat),
        ]);
    }
    print_table(
        &[
            "name",
            "φ",
            "φ satisfiable",
            "φ valid (truth table)",
            "¬φ unsatisfiable (truth table)",
            "¬φ UNSAT (oxisat)",
        ],
        &rows,
    );

    heading("S(3) by brute force: all 3^n colourings of 1..n, nothing pruned");
    let mut rows = Vec::new();
    let mut total_time = 0.0;
    for n in 1..=14 {
        let (result, secs) = timed(|| schur::brute_force(n, 3));
        total_time += secs;
        rows.push(vec![
            n.to_string(),
            group(result.examined as u128),
            group(result.valid as u128),
            format!("{secs:.3}"),
        ]);
        if n == 13 {
            let first = result.first.clone().expect("1..13 is 3-colourable");
            assert!(schur::is_schur_colouring(&first, 3));
            println!("First sum-free colouring of 1..13 in enumeration order:");
            for (c, class) in schur::colour_classes(&first, 3).iter().enumerate() {
                println!("  colour {}: {class:?}", c + 1);
            }
            println!();
        }
        if n == 14 {
            assert_eq!(result.valid, 0);
        }
    }
    print_table(&["n", "colourings tried", "sum-free colourings", "time (s)"], &rows);
    println!("\nTotal time: {total_time:.2} s. 1..13 can be 3-coloured, 1..14 cannot: S(3) = 13.");
    let four = 4f64.powi(45);
    println!(
        "The same brute force for S(4) would try 4^45 ≈ {four:.2e} colourings of 1..45; \
         at the rate above ({:.1e} colourings/s) that is about {:.1e} years.",
        rate(),
        four / rate() / (365.25 * 24.0 * 3600.0)
    );
}

/// The number of models of `f`, counted with one oxisat solver: solve, block the
/// model (on the original variables only), solve again.
fn oxisat_models(f: &Formula) -> usize {
    let t = tseitin(f);
    let mut s = Solver::new();
    encode::load(&mut s, &t.cnf);
    let originals = encode::first_vars(t.num_original);
    let mut count = 0;
    while s.solve() == SolveResult::Sat {
        count += 1;
        let block = encode::solve::blocking_clause(&encode::model_bools(&s), &originals);
        if block.is_empty() || !s.add_clause(&block) {
            break;
        }
    }
    count
}

/// Colourings per second of the brute force, measured on n = 14.
fn rate() -> f64 {
    let (result, secs) = timed(|| schur::brute_force(14, 3));
    result.examined as f64 / secs
}

fn tf(b: bool) -> String {
    if b { "T".into() } else { "F".into() }
}

fn yes_no(b: bool) -> String {
    if b { "yes".into() } else { "no".into() }
}
