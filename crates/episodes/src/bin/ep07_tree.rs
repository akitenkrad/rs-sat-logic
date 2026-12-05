//! Episode 7, Theorem 2 in executable form: construct the tree-like
//! resolution refutation that can be read from an UNSAT DPLL search tree.

use episodes::dpll_tree::write_run;
use oxisat::Lit;
use std::io::{self, Write};

fn main() {
    let mut out = io::stdout().lock();
    writeln!(
        out,
        "| instance | vars | clauses | result | decisions | propagations | conflicts | vs reference | resolution steps | input leaves | internal nodes with shortcut | longest chain at a leaf |"
    )
    .unwrap();
    writeln!(out, "|---|---|---|---|---|---|---|---|---|---|---|---|").unwrap();

    let schur_names = |colours: usize| {
        move |lit: Lit| {
            let variable = lit.var().index();
            let (number, colour) = (variable / colours + 1, variable % colours + 1);
            format!("{}x({number},{colour})", if lit.sign() { "¬" } else { "" })
        }
    };
    let queen_names = |size: usize| {
        move |lit: Lit| {
            let variable = lit.var().index();
            format!("{}q({},{})", if lit.sign() { "¬" } else { "" }, variable / size, variable % size)
        }
    };
    let args: Vec<String> = std::env::args().collect();
    let trace = args.iter().any(|arg| arg == "--trace");
    if args.iter().any(|arg| arg == "--sudoku-trace") {
        for (name, puzzle) in puzzles::sudoku::instances().into_iter().filter(|(_, puzzle)| puzzle.box_size == 3) {
            let names = |lit: Lit| {
                let variable = lit.var().index();
                let (cell, digit) = (variable / 9, variable % 9 + 1);
                format!("{}x({},{},{digit})", if lit.sign() { "¬" } else { "" }, cell / 9 + 1, cell % 9 + 1)
            };
            write_run(&mut out, name, &puzzles::sudoku::encode(&puzzle), true, &names);
        }
        return;
    }
    if args.iter().any(|arg| arg == "--queens4") {
        write_run(&mut out, "queens-4", &puzzles::nqueens::encode_n(4), true, &queen_names(4));
        return;
    }
    if args.iter().any(|arg| arg == "--sudoku") {
        sudoku_fill(&mut out);
        return;
    }
    write_run(&mut out, "schur-2-5", &encode::schur::schur(5, 2), trace, &schur_names(2));
    write_run(&mut out, "queens-2", &puzzles::nqueens::encode_n(2), trace, &queen_names(2));
    write_run(&mut out, "queens-3", &puzzles::nqueens::encode_n(3), trace, &queen_names(3));
    write_run(&mut out, "schur-3-14", &encode::schur::schur(14, 3), false, &schur_names(3));
    write_run(&mut out, "vdw-2-4-35", &encode::vdw::vdw(35, 4), false, &schur_names(1));
    write_run(&mut out, "schur-3-13", &encode::schur::schur(13, 3), false, &schur_names(3));
}

fn sudoku_fill(out: &mut dyn Write) {
    use puzzles::sudoku;
    for (name, puzzle) in sudoku::instances().into_iter().filter(|(_, puzzle)| puzzle.box_size == 3) {
        let cnf = sudoku::encode(&puzzle);
        let size = 9;
        match encode::brute::propagate_units(&cnf) {
            None => writeln!(out, "{name}: conflict").unwrap(),
            Some(value) => {
                let filled = (0..81)
                    .filter(|&cell| (1..=size).any(|digit| value[sudoku::var(size, cell / size, cell % size, digit).var().index()] == Some(true)))
                    .count();
                let assigned = value.iter().filter(|entry| entry.is_some()).count();
                writeln!(
                    out,
                    "{name}: givens {} filled by propagation {filled} / 81, assigned vars {assigned} / 729",
                    puzzle.num_givens()
                )
                .unwrap();
            }
        }
    }
}
