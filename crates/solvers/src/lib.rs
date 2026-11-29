//! SAT solvers built step by step through the series.
//!
//! CONTRACT (used by other crates; keep this signature):
//! `solve(&Cnf) -> Option<Vec<bool>>` returns a model (`model[v]` is DIMACS
//! variable `v + 1`) or `None` for UNSAT. It must always use the strongest
//! solver available. The body below is a provisional naive DPLL.

use sat_core::Cnf;

pub fn solve(cnf: &Cnf) -> Option<Vec<bool>> {
    let mut assign = vec![0i8; cnf.num_vars];
    if dpll(cnf, &mut assign) {
        Some(assign.iter().map(|&a| a > 0).collect())
    } else {
        None
    }
}

fn dpll(cnf: &Cnf, assign: &mut Vec<i8>) -> bool {
    let saved = assign.clone();
    loop {
        let mut unit = None;
        for c in &cnf.clauses {
            let (mut sat, mut free, mut last) = (false, 0, 0);
            for &l in c {
                let a = assign[l.unsigned_abs() as usize - 1];
                if a == 0 {
                    free += 1;
                    last = l;
                } else if (a > 0) == (l > 0) {
                    sat = true;
                    break;
                }
            }
            if sat {
                continue;
            }
            if free == 0 {
                *assign = saved;
                return false;
            }
            if free == 1 {
                unit = Some(last);
                break;
            }
        }
        match unit {
            Some(l) => assign[l.unsigned_abs() as usize - 1] = if l > 0 { 1 } else { -1 },
            None => break,
        }
    }
    let Some(v) = assign.iter().position(|&a| a == 0) else { return true };
    for val in [-1, 1] {
        assign[v] = val;
        if dpll(cnf, assign) {
            return true;
        }
    }
    *assign = saved;
    false
}
