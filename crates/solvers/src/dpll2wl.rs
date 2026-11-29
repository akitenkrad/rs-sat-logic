//! DPLL with two watched literals.
//!
//! The search is exactly that of [`crate::dpll`] (lowest unassigned variable,
//! false first, chronological backtracking), so both make the same decisions;
//! only unit propagation changes. Instead of rescanning every clause, each
//! clause *watches* two of its literals, and a clause is visited only when
//! one of its watches becomes false.

use crate::lit::{Lit, from_dimacs, to_dimacs, val};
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
        clauses: Vec::new(),
        watches: vec![Vec::new(); 2 * cnf.num_vars],
        value: vec![0; cnf.num_vars],
        trail: Vec::new(),
        qhead: 0,
        stats: Stats::default(),
        trace: trace.then(Vec::new),
        start: Instant::now(),
        last_report: 0,
        explored: 1.0,
    };
    let mut ok = true;
    for c in &cnf.clauses {
        ok &= s.add_clause(c.iter().map(|&l| from_dimacs(l)).collect());
    }
    let result = if ok { s.search(limits) } else { Some(false) };
    let outcome = match result {
        Some(true) => Outcome::Sat(s.value.iter().map(|&v| v == 1).collect()),
        Some(false) => Outcome::Unsat,
        None => Outcome::Unknown,
    };
    (outcome, s.stats, s.trace.unwrap_or_default(), s.explored)
}

struct Solver {
    clauses: Vec<Vec<Lit>>,
    watches: Vec<Vec<usize>>, // watches[l]: clauses whose c[0] or c[1] is l
    value: Vec<i8>,           // per variable: 1 true, -1 false, 0 unassigned
    trail: Vec<Lit>,
    qhead: usize, // trail[qhead..] is not yet propagated
    stats: Stats,
    trace: Option<Vec<i32>>,
    start: Instant,
    last_report: u64,
    explored: f64, // set when a limit stops the search
}

impl Solver {
    fn assign(&mut self, l: Lit) {
        self.value[l >> 1] = if l & 1 == 0 { 1 } else { -1 };
        self.trail.push(l);
    }

    fn undo_until(&mut self, len: usize) {
        while self.trail.len() > len {
            let l = self.trail.pop().unwrap();
            self.value[l >> 1] = 0;
        }
        self.qhead = self.qhead.min(len);
    }

    /// Returns false if the formula is trivially UNSAT (empty clause or
    /// conflicting units).
    fn add_clause(&mut self, c: Vec<Lit>) -> bool {
        match c.len() {
            0 => false,
            1 => match val(&self.value, c[0]) {
                0 => {
                    self.assign(c[0]);
                    true
                }
                v => v == 1,
            },
            _ => {
                let i = self.clauses.len();
                self.watches[c[0]].push(i);
                self.watches[c[1]].push(i);
                self.clauses.push(c);
                true
            }
        }
    }

    /// Unit propagation with two watched literals. Returns false on a conflict.
    ///
    /// Invariant: each clause watches `c[0]` and `c[1]`; unless the clause is
    /// satisfied, a watch is false only if every unwatched literal is false
    /// too. A clause can become unit or conflicting only when a watch becomes
    /// false, so when literal `p` becomes true only the clauses watching `¬p`
    /// are visited. Each either finds a non-false replacement watch, or is
    /// unit (assign the other watch `c[0]`) or conflicting. Undoing
    /// assignments only makes literals unassigned, which cannot break the
    /// invariant: watch lists need no work on backtracking.
    fn propagate(&mut self) -> bool {
        while self.qhead < self.trail.len() {
            let p = self.trail[self.qhead];
            self.qhead += 1;
            let false_lit = p ^ 1;
            let mut ws = std::mem::take(&mut self.watches[false_lit]);
            let mut i = 0;
            let mut ok = true;
            while i < ws.len() {
                let ci = ws[i];
                self.stats.watch_visits += 1;
                let c = &mut self.clauses[ci];
                if c[0] == false_lit {
                    c.swap(0, 1); // keep the false watch in c[1]
                }
                let first = c[0];
                if val(&self.value, first) == 1 {
                    i += 1; // already satisfied by the other watch
                    continue;
                }
                // Look for a replacement watch among c[2..].
                let mut moved = false;
                for k in 2..c.len() {
                    if val(&self.value, c[k]) != -1 {
                        c.swap(1, k);
                        self.watches[c[1]].push(ci);
                        ws.swap_remove(i);
                        moved = true;
                        break;
                    }
                }
                if moved {
                    continue;
                }
                // No replacement: the clause is unit on c[0] or conflicting.
                if val(&self.value, first) == 0 {
                    self.assign(first);
                    self.stats.propagations += 1;
                    i += 1;
                } else {
                    ok = false;
                    break;
                }
            }
            self.watches[false_lit] = ws;
            if !ok {
                return false;
            }
        }
        true
    }

    /// `Some(sat)` when decided, `None` when a limit is reached.
    fn search(&mut self, limits: &Limits) -> Option<bool> {
        let mut stack: Vec<(usize, Lit, bool)> = Vec::new();
        loop {
            if !self.propagate() {
                self.stats.conflicts += 1;
                loop {
                    let Some((len, lit, flipped)) = stack.pop() else { return Some(false) };
                    self.undo_until(len);
                    if !flipped {
                        stack.push((len, lit ^ 1, true));
                        self.assign(lit ^ 1);
                        break;
                    }
                }
            } else {
                let Some(v) = (0..self.value.len()).find(|&v| self.value[v] == 0) else {
                    return Some(true);
                };
                let out_of_decisions = self.stats.decisions >= limits.max_decisions;
                if out_of_decisions || ((self.stats.decisions + 1).is_multiple_of(4096) && !self.check_time(limits, &stack)) {
                    self.explored = explored_fraction(stack.iter().map(|e| e.2));
                    return None;
                }
                self.stats.decisions += 1;
                if let Some(t) = &mut self.trace {
                    t.push(to_dimacs(2 * v + 1));
                }
                stack.push((self.trail.len(), 2 * v + 1, false));
                self.assign(2 * v + 1);
            }
        }
    }

    /// Print progress if due; false if the time limit has passed.
    fn check_time(&mut self, limits: &Limits, stack: &[(usize, Lit, bool)]) -> bool {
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
