//! Shared helpers for every step: DIMACS parsing and model checking.
//!
//! Literals are DIMACS integers here (`3`, `-7`). Each solver converts them
//! to its own internal encoding.

use std::fs;

pub struct Cnf {
    pub num_vars: usize,
    pub clauses: Vec<Vec<i32>>,
}

/// Read a DIMACS CNF file. Comment lines start with `c`; the header is `p cnf V C`.
pub fn parse_dimacs(path: &str) -> Cnf {
    let text = fs::read_to_string(path).unwrap_or_else(|e| panic!("cannot read {path}: {e}"));
    let mut num_vars = 0;
    let mut clauses = Vec::new();
    let mut current = Vec::new();
    for line in text.lines() {
        let line = line.trim();
        if line.is_empty() || line.starts_with('c') {
            continue;
        }
        if line.starts_with('p') {
            num_vars = line.split_whitespace().nth(2).unwrap().parse().unwrap();
            continue;
        }
        for tok in line.split_whitespace() {
            let lit: i32 = tok.parse().unwrap();
            if lit == 0 {
                clauses.push(std::mem::take(&mut current));
            } else {
                num_vars = num_vars.max(lit.unsigned_abs() as usize);
                current.push(lit);
            }
        }
    }
    Cnf { num_vars, clauses }
}

/// `model[v]` is the value of DIMACS variable `v + 1`. True if every clause has a true literal.
pub fn check_model(cnf: &Cnf, model: &[bool]) -> bool {
    cnf.clauses.iter().all(|c| {
        c.iter().any(|&l| {
            let v = model[l.unsigned_abs() as usize - 1];
            if l > 0 { v } else { !v }
        })
    })
}

/// Print the result in the SAT-competition style and verify a model if there is one.
pub fn report(cnf: &Cnf, model: Option<Vec<bool>>, secs: f64, stats: &[(&str, u64)]) {
    for (name, value) in stats {
        println!("c {name}: {value}");
    }
    println!("c time: {secs:.3} s");
    match model {
        Some(m) => {
            let ok = check_model(cnf, &m);
            println!("c model check: {}", if ok { "OK" } else { "FAILED" });
            println!("s SATISFIABLE");
        }
        None => println!("s UNSATISFIABLE"),
    }
}
