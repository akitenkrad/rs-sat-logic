//! Episode 3: CNF. Distribution versus the Tseitin transformation, a check of
//! equisatisfiability on random formulas, and the first half of the goal:
//! solve the Schur CNF for 4 colours and n = 44, then verify the colouring
//! with a checker that never looks at the CNF.

use encode::schur;
use episodes::{heading, out_path, print_table, timed};
use logic::random::{Rng, random_formula};
use logic::{Formula, and, and_all, is_satisfiable, models, naive_cnf, or_all, tseitin, var};
use sat_core::{brute_force_sat, check_model, count_models, write_dimacs};

fn main() {
    println!("# Episode 3: CNF and the Tseitin transformation");

    heading("Distribution versus Tseitin on (x1 ∧ y1) ∨ … ∨ (xn ∧ yn)");
    let mut rows = Vec::new();
    for n in 1..=12 {
        let f = blowup(n);
        let naive = naive_cnf(&f);
        let t = tseitin(&f);
        rows.push(vec![
            n.to_string(),
            f.size().to_string(),
            naive.cnf.clauses.len().to_string(),
            naive.cnf.num_literals().to_string(),
            t.cnf.num_vars.to_string(),
            t.cnf.clauses.len().to_string(),
            t.cnf.num_literals().to_string(),
        ]);
    }
    print_table(
        &[
            "n",
            "formula size",
            "distribution: clauses",
            "literals",
            "Tseitin: variables",
            "clauses",
            "literals",
        ],
        &rows,
    );

    heading("Tseitin is equisatisfiable, not equivalent: P ∧ Q");
    let f = and(var("P"), var("Q"));
    let t = tseitin(&f);
    for (v, f) in &t.definitions {
        println!("  {} ↔ {f}", t.names[*v as usize - 1]);
    }
    println!("  clauses: {:?}", t.cnf.clauses);
    let witness = [true, true, false]; // P = T, Q = T, _t1 = F
    println!(
        "  P=T, Q=T, _t1=F: P ∧ Q is {}, the CNF is {} — so they are not equivalent.",
        f.eval(&t.valuation_from_model(&witness)),
        check_model(&t.cnf, &witness)
    );
    println!(
        "  Still, models of P ∧ Q: {}; models of the CNF: {} (each model extends uniquely).",
        models(&f).len(),
        count_models(&t.cnf).models
    );

    heading("Equisatisfiability on 250 random formulas (seed 20261129)");
    let mut rng = Rng::new(20261129);
    let (mut sat, mut unsat, mut extended) = (0, 0, 0);
    for i in 0..250 {
        let f = if i % 2 == 0 {
            random_formula(&mut rng, 4, 4)
        } else {
            and_all((0..4).map(|_| random_formula(&mut rng, 3, 3)))
        };
        let t = tseitin(&f);
        let truth_table = is_satisfiable(&f);
        let cnf_sat = count_models(&t.cnf).models > 0;
        assert_eq!(truth_table, cnf_sat, "{f}");
        if t.cnf.num_vars <= 16 {
            assert_eq!(brute_force_sat(&t.cnf).is_some(), truth_table);
        }
        for v in models(&f) {
            assert!(check_model(&t.cnf, &t.extend(&v)));
            extended += 1;
        }
        if truth_table { sat += 1 } else { unsat += 1 }
    }
    println!(
        "All 250 agree: {sat} satisfiable, {unsat} unsatisfiable; \
         {extended} models of φ extended to models of the CNF."
    );

    heading("Goal, part 1: 1..44 can be coloured with 4 colours");
    let (n, k) = (44, 4);
    let cnf = schur::schur(n, k);
    let path = out_path("schur-4-44.cnf");
    write_dimacs(&cnf, &path).expect("cannot write CNF");
    println!("wrote out/schur-4-44.cnf: {} variables, {} clauses", cnf.num_vars, cnf.clauses.len());
    let (model, secs) = timed(|| solvers::solve(&cnf));
    let model = model.expect("schur-4-44 must be satisfiable");
    println!("solvers::solve: SATISFIABLE in {secs:.2} s");
    let colouring = schur::decode(&model, n, k);
    let ok = schur::is_schur_colouring(&colouring, k);
    println!("independent check (no monochromatic a + b = c): {}", if ok { "OK" } else { "FAILED" });
    assert!(ok);
    for (c, class) in schur::colour_classes(&colouring, k).iter().enumerate() {
        println!("  colour {}: {class:?}", c + 1);
    }
}

/// (x1 ∧ y1) ∨ … ∨ (xn ∧ yn)
fn blowup(n: usize) -> Formula {
    or_all((1..=n).map(|i| and(var(&format!("x{i}")), var(&format!("y{i}")))))
}
