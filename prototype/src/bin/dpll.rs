//! Step 1: DPLL with naive unit propagation (scan every clause until nothing changes).
//! Branching: lowest unassigned variable, false first. Chronological backtracking.

use blog_proto::{parse_dimacs, report};
use std::time::Instant;

struct Solver {
    clauses: Vec<Vec<i32>>,
    value: Vec<i8>,  // value[v]: 1 = true, -1 = false, 0 = unassigned (v is 1-based)
    trail: Vec<i32>, // assigned literals in order
    decisions: u64,
    propagations: u64,
}

impl Solver {
    fn lit_value(&self, lit: i32) -> i8 {
        let v = self.value[lit.unsigned_abs() as usize];
        if lit > 0 { v } else { -v }
    }

    fn assign(&mut self, lit: i32) {
        self.value[lit.unsigned_abs() as usize] = if lit > 0 { 1 } else { -1 };
        self.trail.push(lit);
    }

    fn undo_until(&mut self, len: usize) {
        while self.trail.len() > len {
            let lit = self.trail.pop().unwrap();
            self.value[lit.unsigned_abs() as usize] = 0;
        }
    }

    /// Repeat: find a clause with all literals false (conflict) or exactly one
    /// unassigned literal and no true literal (unit), until nothing changes.
    fn propagate(&mut self) -> bool {
        loop {
            let mut changed = false;
            for i in 0..self.clauses.len() {
                let mut unassigned = 0;
                let mut last = 0;
                let mut satisfied = false;
                for &lit in &self.clauses[i] {
                    match self.lit_value(lit) {
                        1 => {
                            satisfied = true;
                            break;
                        }
                        0 => {
                            unassigned += 1;
                            last = lit;
                        }
                        _ => {}
                    }
                }
                if satisfied {
                    continue;
                }
                if unassigned == 0 {
                    return false; // conflict
                }
                if unassigned == 1 {
                    self.assign(last);
                    self.propagations += 1;
                    changed = true;
                }
            }
            if !changed {
                return true;
            }
        }
    }

    fn solve(&mut self) -> bool {
        // Each entry: (trail length before the decision, decision literal, already flipped?)
        let mut stack: Vec<(usize, i32, bool)> = Vec::new();
        loop {
            if !self.propagate() {
                // Chronological backtracking: flip the most recent unflipped decision.
                loop {
                    let Some((len, lit, flipped)) = stack.pop() else { return false };
                    self.undo_until(len);
                    if !flipped {
                        stack.push((len, -lit, true));
                        self.assign(-lit);
                        break;
                    }
                }
            } else {
                let n = self.value.len() - 1;
                let Some(v) = (1..=n).find(|&v| self.value[v] == 0) else { return true };
                self.decisions += 1;
                if self.decisions.is_multiple_of(4096) {
                    progress(&stack, self.decisions);
                }
                stack.push((self.trail.len(), -(v as i32), false));
                self.assign(-(v as i32));
            }
        }
    }
}

/// Fraction of the search tree already refuted: a flipped decision at depth d
/// means its first branch (2^-d of the tree) has been fully explored.
fn progress(stack: &[(usize, i32, bool)], decisions: u64) {
    use std::sync::atomic::{AtomicU64, Ordering};
    static LAST: AtomicU64 = AtomicU64::new(0);
    static START: std::sync::OnceLock<Instant> = std::sync::OnceLock::new();
    let secs = START.get_or_init(Instant::now).elapsed().as_secs();
    if secs < LAST.load(Ordering::Relaxed) + 10 {
        return;
    }
    LAST.store(secs, Ordering::Relaxed);
    let done: f64 = stack.iter().enumerate().filter(|(_, e)| e.2).map(|(d, _)| 0.5f64.powi(d as i32 + 1)).sum();
    eprintln!("c progress: {secs} s, decisions {decisions}, depth {}, explored {done:.3e}", stack.len());
}

fn main() {
    let path = std::env::args().nth(1).expect("usage: dpll FILE.cnf");
    let cnf = parse_dimacs(&path);
    let start = Instant::now();
    let mut s = Solver {
        clauses: cnf.clauses.clone(),
        value: vec![0; cnf.num_vars + 1],
        trail: Vec::new(),
        decisions: 0,
        propagations: 0,
    };
    let sat = s.solve();
    let model = sat.then(|| (1..=cnf.num_vars).map(|v| s.value[v] == 1).collect());
    let stats = [("decisions", s.decisions), ("propagations", s.propagations)];
    report(&cnf, model, start.elapsed().as_secs_f64(), &stats);
}
