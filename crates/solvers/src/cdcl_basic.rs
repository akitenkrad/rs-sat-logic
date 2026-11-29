//! Basic CDCL: two watched literals, 1UIP clause learning and
//! non-chronological backjumping. Still naive elsewhere: it branches on the
//! lowest unassigned variable (false first), never restarts, and keeps every
//! learnt clause forever.

use crate::drat::Drat;
use crate::lit::{Lit, from_dimacs, val};
use crate::{Limits, Outcome, Stats};
use sat_core::Cnf;
use std::time::Instant;

/// Solve `cnf`, writing a DRAT proof (additions only) to `proof` if given.
pub fn solve(cnf: &Cnf, proof: Option<&mut Drat>) -> (Option<Vec<bool>>, Stats) {
    let (outcome, stats) = solve_limited(cnf, proof, &Limits::default());
    (outcome.expect_decided(), stats)
}

/// Like [`solve`], but gives up ([`Outcome::Unknown`]) when a conflict or
/// time limit of `limits` is reached.
pub fn solve_limited(cnf: &Cnf, mut proof: Option<&mut Drat>, limits: &Limits) -> (Outcome, Stats) {
    let mut s = Solver::new(cnf.num_vars);
    let mut ok = true;
    for c in &cnf.clauses {
        ok &= s.add_clause(c.iter().map(|&l| from_dimacs(l)).collect());
    }
    let result = if ok {
        s.search(&mut proof, limits)
    } else {
        if let Some(p) = proof {
            p.add(&[]); // the empty clause: the input itself is contradictory
        }
        Some(false)
    };
    let outcome = match result {
        Some(true) => Outcome::Sat(s.value.iter().map(|&v| v == 1).collect()),
        Some(false) => Outcome::Unsat,
        None => Outcome::Unknown,
    };
    (outcome, s.stats)
}

struct Solver {
    clauses: Vec<Vec<Lit>>,
    watches: Vec<Vec<usize>>,
    value: Vec<i8>,
    level: Vec<usize>,          // decision level at which each variable was assigned
    reason: Vec<Option<usize>>, // clause that forced the variable (None for decisions)
    trail: Vec<Lit>,
    trail_lim: Vec<usize>, // trail_lim[d] = trail length when level d+1 started
    qhead: usize,
    seen: Vec<bool>,
    stats: Stats,
}

impl Solver {
    fn new(num_vars: usize) -> Solver {
        Solver {
            clauses: Vec::new(),
            watches: vec![Vec::new(); 2 * num_vars],
            value: vec![0; num_vars],
            level: vec![0; num_vars],
            reason: vec![None; num_vars],
            trail: Vec::new(),
            trail_lim: Vec::new(),
            qhead: 0,
            seen: vec![false; num_vars],
            stats: Stats::default(),
        }
    }

    fn decision_level(&self) -> usize {
        self.trail_lim.len()
    }

    fn assign(&mut self, l: Lit, reason: Option<usize>) {
        let v = l >> 1;
        self.value[v] = if l & 1 == 0 { 1 } else { -1 };
        self.level[v] = self.decision_level();
        self.reason[v] = reason;
        self.trail.push(l);
    }

    /// Undo every assignment above decision level `lvl`.
    fn cancel_until(&mut self, lvl: usize) {
        if self.decision_level() <= lvl {
            return;
        }
        let keep = self.trail_lim[lvl];
        for &l in &self.trail[keep..] {
            self.value[l >> 1] = 0;
        }
        self.trail.truncate(keep);
        self.trail_lim.truncate(lvl);
        self.qhead = keep;
    }

    /// Attach a clause of length >= 2, watching c[0] and c[1].
    fn attach(&mut self, c: Vec<Lit>) -> usize {
        let i = self.clauses.len();
        self.watches[c[0]].push(i);
        self.watches[c[1]].push(i);
        self.clauses.push(c);
        i
    }

    fn add_clause(&mut self, c: Vec<Lit>) -> bool {
        match c.len() {
            0 => false,
            1 => match val(&self.value, c[0]) {
                0 => {
                    self.assign(c[0], None);
                    true
                }
                v => v == 1,
            },
            _ => {
                self.attach(c);
                true
            }
        }
    }

    /// Unit propagation with two watched literals (see [`crate::dpll2wl`]).
    /// Returns the conflicting clause, if any. A propagated literal is moved
    /// to position 0 of its reason clause, which [`Solver::analyze`] relies on.
    fn propagate(&mut self) -> Option<usize> {
        while self.qhead < self.trail.len() {
            let p = self.trail[self.qhead];
            self.qhead += 1;
            let false_lit = p ^ 1;
            let mut ws = std::mem::take(&mut self.watches[false_lit]);
            let mut i = 0;
            let mut conflict = None;
            while i < ws.len() {
                let ci = ws[i];
                self.stats.watch_visits += 1;
                let c = &mut self.clauses[ci];
                if c[0] == false_lit {
                    c.swap(0, 1);
                }
                let first = c[0];
                if val(&self.value, first) == 1 {
                    i += 1;
                    continue;
                }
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
                if val(&self.value, first) == 0 {
                    self.assign(first, Some(ci));
                    self.stats.propagations += 1;
                    i += 1;
                } else {
                    conflict = Some(ci);
                    break;
                }
            }
            self.watches[false_lit] = ws;
            if conflict.is_some() {
                return conflict;
            }
        }
        None
    }

    /// 1UIP conflict analysis.
    ///
    /// Start from the conflicting clause and resolve it, walking the trail
    /// backwards, with the reason clauses of current-level literals, until
    /// exactly one current-level literal remains: the *first unique
    /// implication point*. Every step is a resolution step, so the learnt
    /// clause is implied by the formula (and is a RUP lemma). After
    /// backjumping it is unit on the negated UIP.
    ///
    /// Returns the learnt clause (negated UIP first, then the literal of the
    /// highest remaining level, which becomes the second watch) and the
    /// backjump level (that highest remaining level, or 0).
    fn analyze(&mut self, confl: usize) -> (Vec<Lit>, usize) {
        let mut learnt = vec![0]; // slot 0 is filled with the UIP at the end
        let mut counter = 0; // current-level literals not yet resolved away
        let mut clause = confl;
        let mut p: Option<Lit> = None;
        let mut idx = self.trail.len();
        loop {
            // For a reason clause, c[0] is p itself: skip it.
            let start = if p.is_some() { 1 } else { 0 };
            for k in start..self.clauses[clause].len() {
                let q = self.clauses[clause][k];
                let v = q >> 1;
                if !self.seen[v] && self.level[v] > 0 {
                    self.seen[v] = true;
                    if self.level[v] == self.decision_level() {
                        counter += 1;
                    } else {
                        learnt.push(q);
                    }
                }
            }
            // Next seen literal on the trail.
            loop {
                idx -= 1;
                if self.seen[self.trail[idx] >> 1] {
                    break;
                }
            }
            let lit = self.trail[idx];
            self.seen[lit >> 1] = false;
            counter -= 1;
            if counter == 0 {
                learnt[0] = lit ^ 1;
                break;
            }
            p = Some(lit);
            clause = self.reason[lit >> 1].expect("current-level literal without reason");
        }
        for &l in &learnt[1..] {
            self.seen[l >> 1] = false;
        }
        let mut bt = 0;
        if learnt.len() > 1 {
            let mut best = 1;
            for k in 2..learnt.len() {
                if self.level[learnt[k] >> 1] > self.level[learnt[best] >> 1] {
                    best = k;
                }
            }
            learnt.swap(1, best);
            bt = self.level[learnt[1] >> 1];
        }
        (learnt, bt)
    }

    /// `Some(sat)` when decided, `None` when a limit is reached.
    fn search(&mut self, proof: &mut Option<&mut Drat>, limits: &Limits) -> Option<bool> {
        let start = Instant::now();
        loop {
            if let Some(confl) = self.propagate() {
                self.stats.conflicts += 1;
                if self.decision_level() == 0 {
                    if let Some(p) = proof.as_deref_mut() {
                        p.add(&[]); // the empty clause
                    }
                    return Some(false);
                }
                if limits.conflicts_exhausted(self.stats.conflicts, &start) {
                    return None;
                }
                let (learnt, bt) = self.analyze(confl);
                if let Some(p) = proof.as_deref_mut() {
                    p.add(&learnt);
                }
                self.stats.learnt += 1;
                self.cancel_until(bt);
                if learnt.len() == 1 {
                    self.assign(learnt[0], None);
                } else {
                    let first = learnt[0];
                    let ci = self.attach(learnt);
                    self.assign(first, Some(ci));
                }
            } else {
                let Some(v) = (0..self.value.len()).find(|&v| self.value[v] == 0) else {
                    return Some(true);
                };
                self.stats.decisions += 1;
                self.trail_lim.push(self.trail.len());
                self.assign(2 * v + 1, None);
            }
        }
    }
}
