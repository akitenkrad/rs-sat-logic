//! Episode 0: the goal. Check S(2) = 4 by brute force and write the Schur
//! CNFs for 4 colours, n = 44 (to be shown colourable) and n = 45 (to be
//! shown not colourable).

use encode::schur;
use encode::write_dimacs;
use episodes::{heading, out_path, print_table};

fn main() {
    println!("# Episode 0: Schur numbers");

    heading("S(2) by brute force: 2-colourings of 1..n without a monochromatic a + b = c");
    let mut rows = Vec::new();
    for n in 1..=5 {
        let result = schur::brute_force(n, 2);
        rows.push(vec![n.to_string(), result.examined.to_string(), result.valid.to_string()]);
    }
    print_table(&["n", "colourings tried (2^n)", "sum-free colourings"], &rows);

    let four = schur::brute_force(4, 2).first.expect("1..4 is 2-colourable");
    let classes = schur::colour_classes(&four, 2);
    println!("\nA colouring of 1..4: colour 1 = {:?}, colour 2 = {:?}", classes[0], classes[1]);
    println!("1..5 has no sum-free 2-colouring, so S(2) = 4.");
    assert!(schur::is_schur_colouring(&four, 2));
    assert_eq!(schur::brute_force(5, 2).valid, 0);

    heading("The goal: Schur CNFs for 4 colours");
    let mut rows = Vec::new();
    for n in [44, 45] {
        let cnf = schur::schur(n, 4);
        let name = format!("schur-4-{n}.cnf");
        write_dimacs(&cnf, out_path(&name)).expect("cannot write CNF");
        rows.push(vec![
            format!("out/{name}"),
            n.to_string(),
            cnf.num_vars.to_string(),
            cnf.clauses.len().to_string(),
        ]);
    }
    print_table(&["file", "n", "variables", "clauses"], &rows);
    println!("\nS(4) = 44 means: schur-4-44.cnf is satisfiable and schur-4-45.cnf is not.");
    println!("With the oxisat CLI: `oxisat out/schur-4-44.cnf` prints `s SATISFIABLE` (exit code 10),");
    println!("and `oxisat --proof out/schur-4-45.drat out/schur-4-45.cnf` prints `s UNSATISFIABLE` (exit code 20).");
}
