//! CDCL with the techniques that make it fast: VSIDS branching, phase saving,
//! Luby restarts, LBD-based deletion of learnt clauses, local minimisation of
//! learnt clauses, and DRAT proof output.
//!
//! The core is that of [`crate::cdcl_basic`] (two watched literals, 1UIP
//! learning, backjumping). Each technique can be switched off in [`Options`]
//! to measure its effect.

use crate::drat::Drat;
use crate::lit::{Lit, from_dimacs, val};
use crate::{Limits, Outcome, Stats};
use sat_core::Cnf;
use std::time::Instant;

/// Which techniques to use. The default turns everything on, with a Luby
/// unit of 100 conflicts and deterministic (all-zero) initial activities.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Options {
    /// VSIDS: branch on the variable with the highest activity. Off: the
    /// lowest unassigned variable.
    pub vsids: bool,
    /// Phase saving: give a decision variable its last value. Off: false first.
    pub phase_saving: bool,
    /// Restart after `luby_unit · luby(i)` conflicts.
    pub restarts: bool,
    pub luby_unit: u64,
    /// Periodically delete the worse half of the learnt clauses by LBD.
    pub deletion: bool,
    /// Drop learnt-clause literals implied by the rest of the clause.
    pub minimize: bool,
    /// 0: deterministic. Otherwise tiny pseudo-random initial activities,
    /// used to measure run-to-run variance.
    pub seed: u64,
}

impl Default for Options {
    fn default() -> Options {
        Options {
            vsids: true,
            phase_saving: true,
            restarts: true,
            luby_unit: 100,
            deletion: true,
            minimize: true,
            seed: 0,
        }
    }
}

/// Solve `cnf`, writing a DRAT proof to `proof` if given.
/// Returns a model (`model[v]` is DIMACS variable `v + 1`) or `None` for UNSAT.
pub fn solve(cnf: &Cnf, opts: &Options, proof: Option<&mut Drat>) -> (Option<Vec<bool>>, Stats) {
    let (outcome, stats) = solve_limited(cnf, opts, proof, &Limits::default());
    (outcome.expect_decided(), stats)
}

/// Like [`solve`], but gives up ([`Outcome::Unknown`]) when a conflict or
/// time limit of `limits` is reached. Within the limits the search is
/// identical to [`solve`].
pub fn solve_limited(cnf: &Cnf, opts: &Options, mut proof: Option<&mut Drat>, limits: &Limits) -> (Outcome, Stats) {
    let mut s = Solver::new(cnf.num_vars, *opts);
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

// ---------------------------------------------------------------- VSIDS heap

const NONE: usize = usize::MAX;

/// Binary max-heap of variables ordered by activity, with a position index
/// so a bumped variable can move up in O(log n).
struct VarHeap {
    heap: Vec<usize>,
    pos: Vec<usize>, // position in `heap`, or NONE
    activity: Vec<f64>,
}

impl VarHeap {
    fn new(activity: Vec<f64>) -> VarHeap {
        let n = activity.len();
        let mut h = VarHeap {
            heap: Vec::new(),
            pos: vec![NONE; n],
            activity,
        };
        for v in 0..n {
            h.insert(v);
        }
        h
    }

    fn higher(&self, a: usize, b: usize) -> bool {
        self.activity[self.heap[a]] > self.activity[self.heap[b]]
    }

    fn swap(&mut self, a: usize, b: usize) {
        self.heap.swap(a, b);
        self.pos[self.heap[a]] = a;
        self.pos[self.heap[b]] = b;
    }

    fn sift_up(&mut self, mut i: usize) {
        while i > 0 && self.higher(i, (i - 1) / 2) {
            self.swap(i, (i - 1) / 2);
            i = (i - 1) / 2;
        }
    }

    fn sift_down(&mut self, mut i: usize) {
        loop {
            let (l, r) = (2 * i + 1, 2 * i + 2);
            let mut best = i;
            if l < self.heap.len() && self.higher(l, best) {
                best = l;
            }
            if r < self.heap.len() && self.higher(r, best) {
                best = r;
            }
            if best == i {
                return;
            }
            self.swap(i, best);
            i = best;
        }
    }

    fn insert(&mut self, v: usize) {
        if self.pos[v] == NONE {
            self.pos[v] = self.heap.len();
            self.heap.push(v);
            self.sift_up(self.heap.len() - 1);
        }
    }

    fn pop(&mut self) -> Option<usize> {
        if self.heap.is_empty() {
            return None;
        }
        let top = self.heap[0];
        let last = self.heap.len() - 1;
        self.swap(0, last);
        self.heap.pop();
        self.pos[top] = NONE;
        if !self.heap.is_empty() {
            self.sift_down(0);
        }
        Some(top)
    }

    /// Add `inc` to the activity of `v`. Instead of decaying every activity
    /// after each conflict, the increment grows (`inc /= 0.95`); when numbers
    /// get large everything is rescaled, which keeps the order unchanged.
    fn bump(&mut self, v: usize, inc: &mut f64) {
        self.activity[v] += *inc;
        if self.activity[v] > 1e100 {
            for a in &mut self.activity {
                *a *= 1e-100;
            }
            *inc *= 1e-100;
        }
        if self.pos[v] != NONE {
            self.sift_up(self.pos[v]);
        }
    }
}

/// All zero, or tiny xorshift noise.
fn initial_activity(n: usize, seed: u64) -> Vec<f64> {
    let mut x = seed;
    (0..n)
        .map(|_| {
            if seed == 0 {
                return 0.0;
            }
            x ^= x << 13;
            x ^= x >> 7;
            x ^= x << 17;
            (x % 1000) as f64 * 1e-6
        })
        .collect()
}

/// The Luby sequence 1, 1, 2, 1, 1, 2, 4, 1, 1, 2, 1, 1, 2, 4, 8, … (`i` from 0).
pub fn luby(mut i: u64) -> u64 {
    let (mut size, mut seq) = (1, 0);
    while size < i + 1 {
        seq += 1;
        size = 2 * size + 1;
    }
    while size - 1 != i {
        size = (size - 1) / 2;
        seq -= 1;
        i %= size;
    }
    1 << seq
}

// ---------------------------------------------------------------- solver

struct Clause {
    lits: Vec<Lit>,
    learnt: bool,
    /// Literal block distance: the number of distinct decision levels among
    /// the literals when the clause was learnt. Clauses with small LBD
    /// ("glue") connect few levels and tend to be useful again.
    lbd: usize,
    deleted: bool,
}

struct Solver {
    opt: Options,
    clauses: Vec<Clause>,
    /// `watches[l]`: clauses whose `lits[0]` or `lits[1]` is `l`.
    watches: Vec<Vec<usize>>,
    value: Vec<i8>,
    level: Vec<usize>,
    reason: Vec<Option<usize>>,
    polarity: Vec<usize>, // saved phase: 0 = positive, 1 = negative
    trail: Vec<Lit>,
    trail_lim: Vec<usize>,
    qhead: usize,
    seen: Vec<bool>,
    heap: VarHeap,
    var_inc: f64,
    level_stamp: Vec<u64>, // for LBD computation
    stats: Stats,
}

impl Solver {
    fn new(num_vars: usize, opt: Options) -> Solver {
        Solver {
            clauses: Vec::new(),
            watches: vec![Vec::new(); 2 * num_vars],
            value: vec![0; num_vars],
            level: vec![0; num_vars],
            reason: vec![None; num_vars],
            polarity: vec![1; num_vars],
            trail: Vec::new(),
            trail_lim: Vec::new(),
            qhead: 0,
            seen: vec![false; num_vars],
            heap: VarHeap::new(initial_activity(num_vars, opt.seed)),
            var_inc: 1.0,
            level_stamp: vec![0; num_vars + 1],
            stats: Stats::default(),
            opt,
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

    /// Undo every assignment above level `lvl`, saving each variable's phase
    /// and returning it to the VSIDS heap.
    fn cancel_until(&mut self, lvl: usize) {
        if self.decision_level() <= lvl {
            return;
        }
        let keep = self.trail_lim[lvl];
        for i in keep..self.trail.len() {
            let l = self.trail[i];
            self.value[l >> 1] = 0;
            self.polarity[l >> 1] = l & 1;
            self.heap.insert(l >> 1);
        }
        self.trail.truncate(keep);
        self.trail_lim.truncate(lvl);
        self.qhead = keep;
    }

    fn attach(&mut self, lits: Vec<Lit>, learnt: bool, lbd: usize) -> usize {
        let i = self.clauses.len();
        self.watches[lits[0]].push(i);
        self.watches[lits[1]].push(i);
        self.clauses.push(Clause {
            lits,
            learnt,
            lbd,
            deleted: false,
        });
        i
    }

    /// Add an input clause. Returns false if it makes the formula trivially
    /// UNSAT (empty clause, or a unit contradicting an earlier unit).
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
                self.attach(c, false, 0);
                true
            }
        }
    }

    /// Unit propagation with two watched literals. Returns a conflicting
    /// clause, if any.
    ///
    /// Invariant: a clause watches `lits[0]` and `lits[1]`, and unless the
    /// clause is satisfied, neither watch is false while some unwatched
    /// literal is non-false. So a clause needs a look only when one of its
    /// two watches becomes false; it then finds a new watch, or is unit on
    /// the other watch (which becomes `lits[0]`, so a reason clause always
    /// has the propagated literal first), or is conflicting. Backtracking
    /// never breaks the invariant, so watch lists are not touched on undo.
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
                if c.deleted {
                    ws.swap_remove(i); // drop watches of deleted clauses lazily
                    continue;
                }
                let c = &mut c.lits;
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

    fn bump(&mut self, v: usize) {
        if self.opt.vsids {
            self.heap.bump(v, &mut self.var_inc);
        }
    }

    /// 1UIP conflict analysis (see [`crate::cdcl_basic`]), bumping every
    /// variable met, followed by local minimisation: a literal `q` is dropped
    /// when every other literal of its reason clause is already in the
    /// learnt clause or fixed at level 0, because then `q` follows from the
    /// rest by one more resolution step.
    fn analyze(&mut self, confl: usize) -> (Vec<Lit>, usize) {
        let mut learnt = vec![0];
        let mut counter = 0;
        let mut clause = confl;
        let mut p: Option<Lit> = None;
        let mut idx = self.trail.len();
        loop {
            let start = if p.is_some() { 1 } else { 0 };
            for k in start..self.clauses[clause].lits.len() {
                let q = self.clauses[clause].lits[k];
                let v = q >> 1;
                if !self.seen[v] && self.level[v] > 0 {
                    self.seen[v] = true;
                    self.bump(v);
                    if self.level[v] == self.decision_level() {
                        counter += 1;
                    } else {
                        learnt.push(q);
                    }
                }
            }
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
        let all = learnt.clone();
        if self.opt.minimize {
            learnt.truncate(1);
            for &q in &all[1..] {
                let keep = match self.reason[q >> 1] {
                    None => true, // decision literal: cannot be explained away
                    Some(r) => self.clauses[r].lits[1..].iter().any(|&x| !self.seen[x >> 1] && self.level[x >> 1] > 0),
                };
                if keep {
                    learnt.push(q);
                }
            }
        }
        for &l in &all[1..] {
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

    /// The LBD of a clause: distinct decision levels among its literals.
    fn lbd(&mut self, lits: &[Lit]) -> usize {
        let stamp = self.stats.conflicts;
        let mut n = 0;
        for &l in lits {
            let lv = self.level[l >> 1];
            if self.level_stamp[lv] != stamp {
                self.level_stamp[lv] = stamp;
                n += 1;
            }
        }
        n
    }

    /// A clause that is currently the reason of an assignment must stay.
    fn locked(&self, ci: usize) -> bool {
        let l = self.clauses[ci].lits[0];
        self.reason[l >> 1] == Some(ci) && val(&self.value, l) == 1
    }

    /// Delete the worse half of the learnt clauses (highest LBD, then longest,
    /// first). Glue clauses (LBD ≤ 2) and reason clauses are kept.
    fn reduce_db(&mut self, proof: &mut Option<&mut Drat>) {
        let mut cand: Vec<usize> = (0..self.clauses.len())
            .filter(|&i| {
                let c = &self.clauses[i];
                c.learnt && !c.deleted && c.lbd > 2 && !self.locked(i)
            })
            .collect();
        cand.sort_by_key(|&i| std::cmp::Reverse((self.clauses[i].lbd, self.clauses[i].lits.len())));
        for &i in &cand[..cand.len() / 2] {
            let lits = std::mem::take(&mut self.clauses[i].lits);
            if let Some(p) = proof.as_deref_mut() {
                p.delete(&lits);
            }
            self.clauses[i].deleted = true;
            self.stats.deleted += 1;
        }
    }

    fn pick_branch(&mut self) -> Option<Lit> {
        let v = if self.opt.vsids {
            loop {
                let v = self.heap.pop()?;
                if self.value[v] == 0 {
                    break v;
                }
            }
        } else {
            (0..self.value.len()).find(|&v| self.value[v] == 0)?
        };
        let phase = if self.opt.phase_saving { self.polarity[v] } else { 1 };
        Some(2 * v + phase)
    }

    /// `Some(sat)` when decided, `None` when a limit is reached.
    fn search(&mut self, proof: &mut Option<&mut Drat>, limits: &Limits) -> Option<bool> {
        let start = Instant::now();
        let mut next_reduce = 2000;
        let mut reduce_inc = 300;
        let mut restart_limit = self.opt.luby_unit * luby(0);
        let mut since_restart = 0;
        loop {
            if let Some(confl) = self.propagate() {
                self.stats.conflicts += 1;
                since_restart += 1;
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
                let lbd = self.lbd(&learnt);
                if let Some(p) = proof.as_deref_mut() {
                    p.add(&learnt);
                }
                self.stats.learnt += 1;
                self.cancel_until(bt);
                if learnt.len() == 1 {
                    self.assign(learnt[0], None);
                } else {
                    let first = learnt[0];
                    let ci = self.attach(learnt, true, lbd);
                    self.assign(first, Some(ci));
                }
                self.var_inc /= 0.95; // VSIDS decay
            } else {
                if self.opt.restarts && since_restart >= restart_limit {
                    self.stats.restarts += 1;
                    since_restart = 0;
                    restart_limit = self.opt.luby_unit * luby(self.stats.restarts);
                    self.cancel_until(0);
                    continue;
                }
                if self.opt.deletion && self.stats.conflicts >= next_reduce {
                    next_reduce = self.stats.conflicts + 2000 + reduce_inc;
                    reduce_inc += 300;
                    self.reduce_db(proof);
                }
                let Some(l) = self.pick_branch() else { return Some(true) };
                self.stats.decisions += 1;
                self.trail_lim.push(self.trail.len());
                self.assign(l, None);
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn luby_sequence() {
        let first: Vec<u64> = (0..15).map(luby).collect();
        assert_eq!(first, [1, 1, 2, 1, 1, 2, 4, 1, 1, 2, 1, 1, 2, 4, 8]);
    }
}
