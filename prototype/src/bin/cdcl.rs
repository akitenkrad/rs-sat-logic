//! Step 4/5: CDCL with VSIDS, phase saving, Luby restarts, LBD-based learnt
//! clause deletion, local learnt-clause minimisation, and DRAT proof output.
//!
//! usage: cdcl FILE.cnf [--proof OUT] [--binary]
//!             [--no-vsids] [--no-phase] [--no-restart] [--no-delete] [--no-minimize]
//!             [--luby-unit N] [--seed N]

use blog_proto::{parse_dimacs, report};
use std::fs::File;
use std::io::{BufWriter, Write};
use std::time::Instant;

type Lit = usize; // variable v -> 2v (positive), 2v+1 (negative)

fn from_dimacs(l: i32) -> Lit {
    (l.unsigned_abs() as usize - 1) * 2 + (l < 0) as usize
}

fn val(value: &[i8], l: Lit) -> i8 {
    let v = value[l >> 1];
    if l & 1 == 0 { v } else { -v }
}

// ---------------------------------------------------------------- options

struct Options {
    vsids: bool,
    phase_saving: bool,
    restarts: bool,
    deletion: bool,
    minimize: bool,
    luby_unit: u64,
    seed: u64, // 0 = deterministic; otherwise tiny random initial activities
}

// ---------------------------------------------------------------- DRAT proof

/// Writes every learnt clause ("a") and every deleted clause ("d").
/// Text: `1 -2 0` / `d 1 -2 0`. Binary: byte 'a' or 'd', then each literal as
/// a variable-length unsigned integer 2*var + sign (7 bits per byte, high
/// bit = "more bytes follow"), then a 0 byte.
struct Proof {
    out: BufWriter<File>,
    binary: bool,
}

impl Proof {
    fn write(&mut self, deletion: bool, lits: &[Lit]) {
        if self.binary {
            self.out.write_all(if deletion { b"d" } else { b"a" }).unwrap();
            for &l in lits {
                let mut u = l + 2; // internal 2v+s is DIMACS var v+1: 2(v+1)+s
                while u > 127 {
                    self.out.write_all(&[(u & 127) as u8 | 128]).unwrap();
                    u >>= 7;
                }
                self.out.write_all(&[u as u8]).unwrap();
            }
            self.out.write_all(&[0]).unwrap();
        } else {
            if deletion {
                write!(self.out, "d ").unwrap();
            }
            for &l in lits {
                let d = (l >> 1) as i64 + 1;
                write!(self.out, "{} ", if l & 1 == 0 { d } else { -d }).unwrap();
            }
            writeln!(self.out, "0").unwrap();
        }
    }
}

// ---------------------------------------------------------------- VSIDS heap

/// Binary max-heap of variables ordered by activity.
struct VarHeap {
    heap: Vec<usize>,
    pos: Vec<usize>, // position in `heap`, or NONE
    activity: Vec<f64>,
}

const NONE: usize = usize::MAX;

impl VarHeap {
    fn new(activity: Vec<f64>) -> Self {
        let n = activity.len();
        let mut h = VarHeap { heap: Vec::new(), pos: vec![NONE; n], activity };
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

    /// Increase v's activity; rescale everything when numbers get too large.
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

/// All zero, or tiny xorshift noise (to measure run-to-run variance).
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

/// Luby sequence 1,1,2,1,1,2,4,1,1,2,1,1,2,4,8,... (i starts at 0).
fn luby(mut i: u64) -> u64 {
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
    lbd: usize, // number of distinct decision levels when learnt
    deleted: bool,
}

struct Solver {
    opt: Options,
    clauses: Vec<Clause>,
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
    proof: Option<Proof>,
    conflicts: u64,
    decisions: u64,
    propagations: u64,
    restarts: u64,
    deleted: u64,
}

impl Solver {
    fn new(num_vars: usize, opt: Options, proof: Option<Proof>) -> Self {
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
            proof,
            conflicts: 0,
            decisions: 0,
            propagations: 0,
            restarts: 0,
            deleted: 0,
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

    fn cancel_until(&mut self, lvl: usize) {
        if self.decision_level() <= lvl {
            return;
        }
        let keep = self.trail_lim[lvl];
        for i in keep..self.trail.len() {
            let l = self.trail[i];
            self.value[l >> 1] = 0;
            self.polarity[l >> 1] = l & 1; // phase saving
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
        self.clauses.push(Clause { lits, learnt, lbd, deleted: false });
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
                self.attach(c, false, 0);
                true
            }
        }
    }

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
                    self.propagations += 1;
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

    /// 1UIP analysis + VSIDS bumping + local minimisation.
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
            clause = self.reason[lit >> 1].unwrap();
        }
        // Local minimisation: drop q if every other literal of reason(q) is
        // already in the clause (seen) or fixed at level 0.
        let all = learnt.clone();
        if self.opt.minimize {
            learnt.truncate(1);
            for &q in &all[1..] {
                let keep = match self.reason[q >> 1] {
                    None => true, // decision literal: cannot be explained away
                    Some(r) => self.clauses[r].lits[1..]
                        .iter()
                        .any(|&x| !self.seen[x >> 1] && self.level[x >> 1] > 0),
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

    fn lbd(&mut self, lits: &[Lit]) -> usize {
        let stamp = self.conflicts;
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

    fn locked(&self, ci: usize) -> bool {
        let l = self.clauses[ci].lits[0];
        self.reason[l >> 1] == Some(ci) && val(&self.value, l) == 1
    }

    /// Delete the worse half of the learnt clauses (highest LBD first).
    /// Clauses with LBD <= 2 ("glue clauses") and reason clauses are kept.
    fn reduce_db(&mut self) {
        let mut cand: Vec<usize> = (0..self.clauses.len())
            .filter(|&i| {
                let c = &self.clauses[i];
                c.learnt && !c.deleted && c.lbd > 2 && !self.locked(i)
            })
            .collect();
        cand.sort_by_key(|&i| std::cmp::Reverse((self.clauses[i].lbd, self.clauses[i].lits.len())));
        for &i in &cand[..cand.len() / 2] {
            let lits = std::mem::take(&mut self.clauses[i].lits);
            if let Some(p) = &mut self.proof {
                p.write(true, &lits);
            }
            self.clauses[i].deleted = true;
            self.deleted += 1;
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

    fn solve(&mut self) -> bool {
        let mut next_reduce = 2000;
        let mut reduce_inc = 300;
        let mut restart_limit = self.opt.luby_unit * luby(0);
        let mut since_restart = 0;
        loop {
            if let Some(confl) = self.propagate() {
                self.conflicts += 1;
                since_restart += 1;
                if self.decision_level() == 0 {
                    if let Some(p) = &mut self.proof {
                        p.write(false, &[]); // the empty clause
                    }
                    return false;
                }
                let (learnt, bt) = self.analyze(confl);
                let lbd = self.lbd(&learnt);
                if let Some(p) = &mut self.proof {
                    p.write(false, &learnt);
                }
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
                    self.restarts += 1;
                    since_restart = 0;
                    restart_limit = self.opt.luby_unit * luby(self.restarts);
                    self.cancel_until(0);
                    continue;
                }
                if self.opt.deletion && self.conflicts >= next_reduce {
                    next_reduce = self.conflicts + 2000 + reduce_inc;
                    reduce_inc += 300;
                    self.reduce_db();
                }
                let Some(l) = self.pick_branch() else { return true };
                self.decisions += 1;
                self.trail_lim.push(self.trail.len());
                self.assign(l, None);
            }
        }
    }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let path = args.get(1).expect("usage: cdcl FILE.cnf [options]");
    let has = |f: &str| args.iter().any(|a| a == f);
    let value_of = |f: &str| args.iter().position(|a| a == f).map(|i| args[i + 1].clone());
    let opt = Options {
        vsids: !has("--no-vsids"),
        phase_saving: !has("--no-phase"),
        restarts: !has("--no-restart"),
        deletion: !has("--no-delete"),
        minimize: !has("--no-minimize"),
        luby_unit: value_of("--luby-unit").map_or(100, |s| s.parse().unwrap()),
        seed: value_of("--seed").map_or(0, |s| s.parse().unwrap()),
    };
    let proof = value_of("--proof").map(|p| Proof {
        out: BufWriter::with_capacity(1 << 20, File::create(p).unwrap()),
        binary: has("--binary"),
    });
    let cnf = parse_dimacs(path);
    let start = Instant::now();
    let mut s = Solver::new(cnf.num_vars, opt, proof);
    let mut ok = true;
    for c in &cnf.clauses {
        ok &= s.add_clause(c.iter().map(|&l| from_dimacs(l)).collect());
    }
    let sat = if ok {
        s.solve()
    } else {
        if let Some(p) = &mut s.proof {
            p.write(false, &[]);
        }
        false
    };
    if let Some(p) = &mut s.proof {
        p.out.flush().unwrap();
    }
    let model = sat.then(|| s.value.iter().map(|&v| v == 1).collect());
    let stats = [
        ("conflicts", s.conflicts),
        ("decisions", s.decisions),
        ("propagations", s.propagations),
        ("restarts", s.restarts),
        ("deleted", s.deleted),
    ];
    report(&cnf, model, start.elapsed().as_secs_f64(), &stats);
}
