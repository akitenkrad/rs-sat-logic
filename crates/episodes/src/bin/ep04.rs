//! Episode 4: encoding techniques. At-most-one encodings, map colouring,
//! van der Waerden numbers, the Zebra puzzle, and the effect of symmetry
//! breaking on Schur — measured with oxisat's statistics (conflicts,
//! decisions, propagations).
//!
//! Options: `--seconds S` (default 30) limits each Schur n = 45 run.

use encode::brute::count_all_models as count_models;
use encode::cardinality::{amo_pairwise, amo_sequential};
use encode::colouring::{Graph, colouring_cnf, decode, is_proper_colouring};
use encode::schur::{self, SchurOptions, Symmetry};
use encode::{AmoEncoding, vdw};
use encode::{cnf_with_vars, write_dimacs};
use episodes::limits::{Args, Budget, Outcome, run_default};
use episodes::{data_path, group, heading, out_path, print_table, secs, stats_cells, timed};
use oxisat::{Lit, SolveResult, SolverOptions};
use puzzles::zebra;

fn main() {
    println!("# Episode 4: encodings and symmetry breaking");
    at_most_one_sizes();
    map_colouring();
    van_der_waerden();
    zebra_puzzle();
    let args = Args::parse();
    symmetry_breaking(args.f64("seconds", 30.0));
}

/// Solve with the default oxisat solver; the answer, statistics and time as table cells.
fn solve_cells(cnf: &oxisat::Cnf) -> (bool, Vec<String>) {
    let ((result, stats), t) = timed(|| {
        let mut s = encode::solver_for(cnf);
        let r = s.solve();
        (r, *s.stats())
    });
    let sat = result == SolveResult::Sat;
    let mut cells = vec![if sat { "SAT".to_string() } else { "UNSAT".to_string() }];
    cells.extend(stats_cells(&stats));
    cells.push(secs(t));
    (sat, cells)
}

fn at_most_one_sizes() {
    heading("At-most-one of m literals: pairwise versus sequential counter");
    let mut rows = Vec::new();
    for m in [2, 3, 4, 5, 8, 16, 32, 64, 128, 256] {
        let lits: Vec<Lit> = encode::first_vars(m).into_iter().map(|v| v.pos_lit()).collect();
        let mut pw = cnf_with_vars(m);
        amo_pairwise(&mut pw, &lits);
        let mut seq = cnf_with_vars(m);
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
    let text = std::fs::read_to_string(data_path("maps/island.txt")).expect("cannot read the map");
    let graph = Graph::parse(&text).expect("bad map file");
    println!("{} regions, {} borders", graph.num_vertices(), graph.edges.len());
    let mut rows = Vec::new();
    for k in [3, 4] {
        for encoding in [AmoEncoding::Pairwise, AmoEncoding::Sequential] {
            let cnf = colouring_cnf(&graph, k, encoding);
            let (_, cells) = solve_cells(&cnf);
            let colourings = count_models(&cnf).models;
            let mut row = vec![
                k.to_string(),
                format!("{encoding:?}"),
                cnf.num_vars.to_string(),
                cnf.clauses.len().to_string(),
            ];
            row.extend(cells);
            row.push(group(colourings));
            rows.push(row);
        }
    }
    print_table(
        &[
            "colours",
            "at-most-one",
            "variables",
            "clauses",
            "result",
            "conflicts",
            "decisions",
            "propagations",
            "time (s)",
            "colourings (#SAT)",
        ],
        &rows,
    );

    let cnf = colouring_cnf(&graph, 4, AmoEncoding::Pairwise);
    let model = encode::solve(&cnf).expect("the map is 4-colourable");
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

    heading("W(2,4) with oxisat: 2-colourings of 1..n without a monochromatic 4-term progression");
    let mut rows = Vec::new();
    for n in [30, 33, 34, 35, 36] {
        let cnf = vdw::vdw(n, 4);
        let name = format!("vdw-2-4-{n}.cnf");
        if n == 34 || n == 35 {
            write_dimacs(&cnf, out_path(&name)).expect("cannot write CNF");
        }
        let (sat, cells) = solve_cells(&cnf);
        assert_eq!(sat, n < 35, "W(2,4) = 35");
        if sat {
            let colouring = encode::solve(&cnf).unwrap();
            assert!(vdw::monochromatic_progression(&colouring, 4).is_none());
        }
        let mut row = vec![
            n.to_string(),
            vdw::progressions(n, 4).count().to_string(),
            cnf.num_vars.to_string(),
            cnf.clauses.len().to_string(),
        ];
        row.extend(cells);
        rows.push(row);
    }
    print_table(
        &[
            "n",
            "progressions",
            "variables",
            "clauses",
            "result",
            "conflicts",
            "decisions",
            "propagations",
            "time (s)",
        ],
        &rows,
    );
    let w34 = encode::solve(&vdw::vdw(34, 4)).unwrap();
    let word: String = w34.iter().map(|&red| if red { 'R' } else { 'B' }).collect();
    println!("\nA colouring of 1..34 (checked: no monochromatic 4-term progression): {word}");
    println!("1..34 can be coloured, 1..35 cannot: W(2,4) = 35 (out/vdw-2-4-34.cnf, out/vdw-2-4-35.cnf).");
}

fn zebra_puzzle() {
    heading("The Zebra puzzle (Life International, 1962)");
    let cnf = zebra::encode();
    println!("{} variables, {} clauses", cnf.num_vars, cnf.clauses.len());
    let (sol, unique) = zebra::solve_unique().expect("the Zebra puzzle has a solution");
    assert!(zebra::verify(&sol), "the solution violates a clue");
    println!("independent check of all clues: OK; unique: {}\n", if unique { "yes" } else { "no" });
    episodes::code_block(&zebra::render(&sol));
    let water = sol.value_with(0, zebra::attr("water"));
    let zebra_owner = sol.value_with(0, zebra::attr("zebra"));
    println!("The {water} drinks water; the {zebra_owner} owns the zebra.");
    assert_eq!((water, zebra_owner), ("Norwegian", "Japanese"));
    assert!(unique);
    let (_, cells) = solve_cells(&cnf);
    println!();
    print_table(&["result", "conflicts", "decisions", "propagations", "time (s)"], &[cells]);
}

fn symmetry_breaking(seconds: f64) {
    heading("Symmetry breaking on Schur, 3 colours (exactly one colour per number)");
    println!("Counts from a #SAT search (no oxisat); 'decisions' is the size of its search tree.\n");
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

    heading(&format!(
        "Symmetry breaking measured with oxisat: Schur 4 colours (n = 45 limited to {seconds} s per run)"
    ));
    let mut rows = Vec::new();
    for (k, n) in [(3, 14), (4, 44), (4, 45)] {
        for (name, symmetry) in variants {
            let options = SchurOptions { at_most_one: None, symmetry };
            let cnf = schur::schur_with(n, k, options);
            let run = run_default(&cnf, SolverOptions::default(), Budget::seconds(seconds));
            match &run.outcome {
                Outcome::Sat(m) => assert!(schur::is_schur_colouring(&schur::decode(m, n, k), k)),
                Outcome::Unsat => assert!(n == schur_bound(k) + 1),
                Outcome::Aborted => {}
            }
            let mut row = vec![
                k.to_string(),
                n.to_string(),
                name.to_string(),
                group(cnf.clauses.len() as u128),
                run.outcome.label().to_string(),
            ];
            row.extend(stats_cells(&run.stats));
            row.push(secs(run.secs));
            rows.push(row);
        }
    }
    print_table(
        &[
            "colours",
            "n",
            "symmetry breaking",
            "clauses",
            "result",
            "conflicts",
            "decisions",
            "propagations",
            "time (s)",
        ],
        &rows,
    );
}

/// S(3) = 13, S(4) = 44.
fn schur_bound(k: usize) -> usize {
    match k {
        3 => 13,
        4 => 44,
        _ => unreachable!(),
    }
}
