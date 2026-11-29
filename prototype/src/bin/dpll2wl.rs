//! Step 2: DPLL with two watched literals.
//! Same search as step 1 (lowest unassigned variable, false first, chronological
//! backtracking); only unit propagation changes.
//!
//! Internal literal encoding: variable v (0-based) gives literals 2v (positive)
//! and 2v+1 (negative); `lit ^ 1` is the negation.

use blog_proto::{parse_dimacs, report};
use std::time::Instant;

type Lit = usize;

fn from_dimacs(l: i32) -> Lit {
    (l.unsigned_abs() as usize - 1) * 2 + (l < 0) as usize
}

/// Value of literal l under the per-variable assignment.
fn val(value: &[i8], l: Lit) -> i8 {
    let v = value[l >> 1];
    if l & 1 == 0 { v } else { -v }
}

struct Solver {
    clauses: Vec<Vec<Lit>>,
    watches: Vec<Vec<usize>>, // watches[l]: clauses whose c[0] or c[1] is l
    value: Vec<i8>,           // per variable: 1 true, -1 false, 0 unassigned
    trail: Vec<Lit>,
    qhead: usize, // trail[qhead..] is not yet propagated
    decisions: u64,
    propagations: u64,
}

impl Solver {
    fn new(num_vars: usize) -> Self {
        Solver {
            clauses: Vec::new(),
            watches: vec![Vec::new(); 2 * num_vars],
            value: vec![0; num_vars],
            trail: Vec::new(),
            qhead: 0,
            decisions: 0,
            propagations: 0,
        }
    }

    fn lit_value(&self, l: Lit) -> i8 {
        val(&self.value, l)
    }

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

    /// Returns false if the formula is trivially UNSAT (empty clause or conflicting units).
    fn add_clause(&mut self, c: Vec<Lit>) -> bool {
        match c.len() {
            0 => false,
            1 => match self.lit_value(c[0]) {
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

    /// Two watched literals: when literal p becomes true, only clauses watching
    /// !p need a look. Each such clause either finds another non-false literal
    /// to watch, or is unit (assign c[0]) or conflicting.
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
                // No replacement: clause is unit on c[0] or conflicting.
                match val(&self.value, first) {
                    0 => {
                        self.assign(first);
                        self.propagations += 1;
                        i += 1;
                    }
                    _ => {
                        ok = false; // c[0] is false (true was handled above)
                        break;
                    }
                }
            }
            self.watches[false_lit] = ws;
            if !ok {
                return false;
            }
        }
        true
    }

    fn solve(&mut self) -> bool {
        let mut stack: Vec<(usize, Lit, bool)> = Vec::new();
        loop {
            if !self.propagate() {
                loop {
                    let Some((len, lit, flipped)) = stack.pop() else { return false };
                    self.undo_until(len);
                    if !flipped {
                        stack.push((len, lit ^ 1, true));
                        self.assign(lit ^ 1);
                        break;
                    }
                }
            } else {
                let Some(v) = (0..self.value.len()).find(|&v| self.value[v] == 0) else { return true };
                self.decisions += 1;
                if self.decisions.is_multiple_of(4096) {
                    progress(&stack, self.decisions);
                }
                stack.push((self.trail.len(), 2 * v + 1, false));
                self.assign(2 * v + 1);
            }
        }
    }
}

/// Fraction of the search tree already refuted: a flipped decision at depth d
/// means its first branch (2^-d of the tree) has been fully explored.
fn progress(stack: &[(usize, Lit, bool)], decisions: u64) {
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
    let path = std::env::args().nth(1).expect("usage: dpll2wl FILE.cnf");
    let cnf = parse_dimacs(&path);
    let start = Instant::now();
    let mut s = Solver::new(cnf.num_vars);
    let mut ok = true;
    for c in &cnf.clauses {
        ok &= s.add_clause(c.iter().map(|&l| from_dimacs(l)).collect());
    }
    let sat = ok && s.solve();
    let model = sat.then(|| s.value.iter().map(|&v| v == 1).collect());
    let stats = [("decisions", s.decisions), ("propagations", s.propagations)];
    report(&cnf, model, start.elapsed().as_secs_f64(), &stats);
}
