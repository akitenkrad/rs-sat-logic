//! DPLL with naive unit propagation.
//!
//! The search is a depth-first walk of the tree of partial assignments:
//! branch on the lowest unassigned variable, trying *false* first; after each
//! decision apply unit propagation; on a conflict, flip the most recent
//! decision that has not been flipped yet (chronological backtracking).
//! Unit propagation rescans every clause until nothing changes, which is
//! simple and slow; [`crate::dpll2wl`] makes exactly the same decisions with
//! two watched literals.

use crate::{Limits, Outcome, Stats, explored_fraction};
use sat_core::Cnf;
use std::time::Instant;

/// Solve `cnf` within `limits`.
pub fn solve(cnf: &Cnf, limits: &Limits) -> (Outcome, Stats) {
    let (outcome, stats, _, _) = run(cnf, limits, false);
    (outcome, stats)
}

/// Like [`solve`], also returning every decision literal (DIMACS) in order.
pub fn solve_traced(cnf: &Cnf, limits: &Limits) -> (Outcome, Stats, Vec<i32>) {
    let (outcome, stats, trace, _) = run(cnf, limits, true);
    (outcome, stats, trace)
}

/// Like [`solve`], also returning the fraction of the search tree refuted
/// when the run stopped (see [`explored_fraction`]; 1 when decided).
pub fn solve_explored(cnf: &Cnf, limits: &Limits) -> (Outcome, Stats, f64) {
    let (outcome, stats, _, explored) = run(cnf, limits, false);
    (outcome, stats, explored)
}

fn run(cnf: &Cnf, limits: &Limits, trace: bool) -> (Outcome, Stats, Vec<i32>, f64) {
    let mut s = Solver {
        clauses: cnf.clauses.clone(),
        value: vec![0; cnf.num_vars + 1],
        trail: Vec::new(),
        stats: Stats::default(),
        trace: trace.then(Vec::new),
        start: Instant::now(),
        last_report: 0,
        explored: 1.0,
    };
    let outcome = match s.search(limits) {
        Some(true) => Outcome::Sat((1..=cnf.num_vars).map(|v| s.value[v] == 1).collect()),
        Some(false) => Outcome::Unsat,
        None => Outcome::Unknown,
    };
    (outcome, s.stats, s.trace.unwrap_or_default(), s.explored)
}

struct Solver {
    clauses: Vec<Vec<i32>>,
    value: Vec<i8>,  // value[v]: 1 = true, -1 = false, 0 = unassigned (v is 1-based)
    trail: Vec<i32>, // assigned literals in order
    stats: Stats,
    trace: Option<Vec<i32>>,
    start: Instant,
    last_report: u64,
    explored: f64, // set when a limit stops the search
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

    /// Repeat: find a clause with all literals false (conflict) or exactly
    /// one unassigned literal and no true literal (unit), until nothing
    /// changes. Returns false on a conflict.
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
                    return false;
                }
                if unassigned == 1 {
                    self.assign(last);
                    self.stats.propagations += 1;
                    changed = true;
                }
            }
            if !changed {
                return true;
            }
        }
    }

    /// `Some(sat)` when decided, `None` when a limit is reached.
    fn search(&mut self, limits: &Limits) -> Option<bool> {
        // Each entry: (trail length before the decision, decision literal, already flipped?)
        let mut stack: Vec<(usize, i32, bool)> = Vec::new();
        loop {
            if !self.propagate() {
                self.stats.conflicts += 1;
                loop {
                    let Some((len, lit, flipped)) = stack.pop() else { return Some(false) };
                    self.undo_until(len);
                    if !flipped {
                        stack.push((len, -lit, true));
                        self.assign(-lit);
                        break;
                    }
                }
            } else {
                let n = self.value.len() - 1;
                let Some(v) = (1..=n).find(|&v| self.value[v] == 0) else {
                    return Some(true);
                };
                let out_of_decisions = self.stats.decisions >= limits.max_decisions;
                if out_of_decisions || ((self.stats.decisions + 1).is_multiple_of(4096) && !self.check_time(limits, &stack)) {
                    self.explored = explored_fraction(stack.iter().map(|e| e.2));
                    return None;
                }
                self.stats.decisions += 1;
                if let Some(t) = &mut self.trace {
                    t.push(-(v as i32));
                }
                stack.push((self.trail.len(), -(v as i32), false));
                self.assign(-(v as i32));
            }
        }
    }

    /// Print progress if due; false if the time limit has passed.
    fn check_time(&mut self, limits: &Limits, stack: &[(usize, i32, bool)]) -> bool {
        let secs = self.start.elapsed().as_secs_f64();
        if limits.progress && secs as u64 >= self.last_report + 10 {
            self.last_report = secs as u64;
            let done = explored_fraction(stack.iter().map(|e| e.2));
            eprintln!(
                "c progress: {:.0} s, decisions {}, depth {}, explored {done:.3e}",
                secs,
                self.stats.decisions,
                stack.len()
            );
        }
        secs < limits.max_seconds
    }
}
