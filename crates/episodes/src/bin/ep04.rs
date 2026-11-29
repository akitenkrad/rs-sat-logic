//! Episode 4: encoding techniques. At-most-one encodings, map colouring,
//! van der Waerden numbers, and the effect of symmetry breaking on Schur.

use encode::cardinality::{amo_pairwise, amo_sequential};
use encode::colouring::{Graph, colouring_cnf, decode, is_proper_colouring};
use encode::schur::{self, SchurOptions, Symmetry};
use encode::{AmoEncoding, vdw};
use episodes::{group, heading, out_path, print_table, timed};
use sat_core::{Cnf, count_models, write_dimacs};

fn main() {
    println!("# Episode 4: encodings and symmetry breaking");
    at_most_one_sizes();
    map_colouring();
    van_der_waerden();
    symmetry_breaking();
}

fn at_most_one_sizes() {
    heading("At-most-one of m literals: pairwise versus sequential counter");
    let mut rows = Vec::new();
    for m in [2, 3, 4, 5, 8, 16, 32, 64, 128, 256] {
        let lits: Vec<i32> = (1..=m as i32).collect();
        let mut pw = Cnf::new(m);
        amo_pairwise(&mut pw, &lits);
        let mut seq = Cnf::new(m);
        amo_sequential(&mut seq, &lits);
        rows.push(vec![
            m.to_string(),
            pw.clauses.len().to_string(),
            (seq.num_vars - m).to_string(),
            seq.clauses.len().to_string(),
        ]);
    }
    print_table(&["m", "pairwise: clauses", "sequential: new variables", "clauses"], &rows);
}

fn map_colouring() {
    heading("Colouring the island map (data/maps/island.txt)");
    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/../../data/maps/island.txt");
    let text = std::fs::read_to_string(path).expect("cannot read the map");
    let graph = Graph::parse(&text).expect("bad map file");
    println!("{} regions, {} borders", graph.num_vertices(), graph.edges.len());
    let mut rows = Vec::new();
    for k in [3, 4] {
        for encoding in [AmoEncoding::Pairwise, AmoEncoding::Sequential] {
            let cnf = colouring_cnf(&graph, k, encoding);
            let result = solvers::solve(&cnf);
            let colourings = count_models(&cnf).models;
            rows.push(vec![
                k.to_string(),
                format!("{encoding:?}"),
                cnf.num_vars.to_string(),
                cnf.clauses.len().to_string(),
                if result.is_some() { "SAT".into() } else { "UNSAT".into() },
                group(colourings),
            ]);
        }
    }
    print_table(&["colours", "at-most-one", "variables", "clauses", "result", "colourings"], &rows);

    let cnf = colouring_cnf(&graph, 4, AmoEncoding::Pairwise);
    let model = solvers::solve(&cnf).expect("the map is 4-colourable");
    let colours = decode(&model, &graph, 4);
    let ok = is_proper_colouring(&graph, &colours, 4);
    assert!(ok);
    println!("\nA 4-colouring (independent check: {}):", if ok { "OK" } else { "FAILED" });
    let names = ["red", "green", "blue", "yellow"];
    for (v, name) in graph.names.iter().enumerate() {
        println!("  {name:<10} {}", names[colours[v] - 1]);
    }
}

fn van_der_waerden() {
    heading("W(2,3) by brute force: 2-colourings of 1..n without a monochromatic 3-term progression");
    let mut rows = Vec::new();
    for n in 1..=9 {
        let r = vdw::brute_force(n, 3);
        rows.push(vec![n.to_string(), r.examined.to_string(), r.valid.to_string()]);
    }
    print_table(&["n", "colourings tried (2^n)", "valid colourings"], &rows);
    let eight = vdw::brute_force(8, 3).first.unwrap();
    let word: String = eight.iter().map(|&red| if red { 'R' } else { 'B' }).collect();
    println!("\nFirst valid colouring of 1..8: {word}. None for 1..9, so W(2,3) = 9.");
    assert_eq!(vdw::brute_force(9, 3).valid, 0);

    heading("W(2,4) CNFs");
    let mut rows = Vec::new();
    for n in [34, 35] {
        let cnf = vdw::vdw(n, 4);
        let name = format!("vdw-2-4-{n}.cnf");
        write_dimacs(&cnf, out_path(&name)).expect("cannot write CNF");
        rows.push(vec![
            format!("out/{name}"),
            n.to_string(),
            vdw::progressions(n, 4).count().to_string(),
            cnf.num_vars.to_string(),
            cnf.clauses.len().to_string(),
        ]);
    }
    print_table(&["file", "n", "progressions", "variables", "clauses"], &rows);
    println!("\nW(2,4) = 35 means: vdw-2-4-34.cnf is satisfiable and vdw-2-4-35.cnf is not.");
}

fn symmetry_breaking() {
    heading("Symmetry breaking on Schur, 3 colours (exactly one colour per number)");
    println!("Counts from a #SAT search; 'decisions' is the size of its search tree.\n");
    let variants = [
        ("none", Symmetry::None),
        ("fix colour of 1", Symmetry::FixFirst),
        ("colour order", Symmetry::ColourOrder),
    ];
    let mut rows = Vec::new();
    for n in [5, 8, 10, 12, 13, 14] {
        let mut row = vec![n.to_string()];
        for (_, symmetry) in variants {
            let options = SchurOptions {
                at_most_one: Some(AmoEncoding::Pairwise),
                symmetry,
            };
            let count = count_models(&schur::schur_with(n, 3, options));
            row.push(group(count.models));
            row.push(group(count.decisions as u128));
        }
        rows.push(row);
    }
    print_table(
        &[
            "n",
            "none: models",
            "decisions",
            "fix 1: models",
            "decisions",
            "colour order: models",
            "decisions",
        ],
        &rows,
    );
    let brute = schur::brute_force(13, 3).valid;
    println!("\nBrute force (episode 2) found {brute} sum-free colourings of 1..13.");

    heading("Proving 1..14 has no 3-colouring with solvers::solve (machine-dependent time)");
    let mut rows = Vec::new();
    for (name, symmetry) in variants {
        let options = SchurOptions { at_most_one: None, symmetry };
        let cnf = schur::schur_with(14, 3, options);
        let (result, secs) = timed(|| solvers::solve(&cnf));
        assert!(result.is_none());
        rows.push(vec![
            name.to_string(),
            cnf.clauses.len().to_string(),
            "UNSAT".into(),
            format!("{:.4}", secs),
        ]);
    }
    print_table(&["symmetry breaking", "clauses", "result", "time (s)"], &rows);
}
