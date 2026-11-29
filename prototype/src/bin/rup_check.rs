//! Step 6: forward RUP checker for DRAT proofs (no RAT).
//!
//! usage: rup_check FILE.cnf PROOF [--ignore-deletions]
//!
//! For every lemma C in order: assign the negation of C on top of the
//! top-level assignment, unit propagate (two watched literals), and require a
//! conflict. Then add C. Deletions ("d ...") remove a clause, except a clause
//! that is the reason of a top-level assignment (as drat-trim does).
//! The proof is accepted once the empty clause has been checked (or the
//! top level becomes conflicting). Text and binary DRAT are both accepted.

use blog_proto::parse_dimacs;
use std::collections::HashMap;
use std::time::Instant;

type Lit = usize; // variable v -> 2v (positive), 2v+1 (negative)

fn from_dimacs(l: i64) -> Lit {
    (l.unsigned_abs() as usize - 1) * 2 + (l < 0) as usize
}

fn val(value: &[i8], l: Lit) -> i8 {
    let v = value[l >> 1];
    if l & 1 == 0 { v } else { -v }
}

/// One proof step: (is_deletion, literals).
fn parse_proof(bytes: &[u8]) -> Vec<(bool, Vec<Lit>)> {
    let binary = bytes.first() == Some(&b'a')
        || bytes.iter().take(64).any(|&b| !(b.is_ascii_graphic() || b.is_ascii_whitespace()));
    let mut steps = Vec::new();
    if binary {
        let mut i = 0;
        while i < bytes.len() {
            let deletion = bytes[i] == b'd';
            i += 1;
            let mut lits = Vec::new();
            loop {
                let (mut u, mut shift) = (0usize, 0);
                loop {
                    let b = bytes[i];
                    i += 1;
                    u |= ((b & 127) as usize) << shift;
                    shift += 7;
                    if b < 128 {
                        break;
                    }
                }
                if u == 0 {
                    break;
                }
                lits.push(u - 2); // 2*var + sign with 1-based var
            }
            steps.push((deletion, lits));
        }
    } else {
        let text = std::str::from_utf8(bytes).unwrap();
        for line in text.lines() {
            let line = line.trim();
            if line.is_empty() || line.starts_with('c') {
                continue;
            }
            let (deletion, rest) = match line.strip_prefix('d') {
                Some(r) => (true, r),
                None => (false, line),
            };
            let lits = rest
                .split_whitespace()
                .map(|t| t.parse::<i64>().unwrap())
                .take_while(|&l| l != 0)
                .map(from_dimacs)
                .collect();
            steps.push((deletion, lits));
        }
    }
    steps
}

struct Checker {
    clauses: Vec<Vec<Lit>>,
    deleted: Vec<bool>,
    watches: Vec<Vec<usize>>,
    value: Vec<i8>,
    reason: Vec<Option<usize>>,
    trail: Vec<Lit>,
    qhead: usize,
    index: HashMap<Vec<Lit>, Vec<usize>>, // sorted literals -> live clause ids
    inconsistent: bool,                   // top level already has a conflict
    propagations: u64,
}

impl Checker {
    fn new(num_vars: usize) -> Self {
        Checker {
            clauses: Vec::new(),
            deleted: Vec::new(),
            watches: vec![Vec::new(); 2 * num_vars],
            value: vec![0; num_vars],
            reason: vec![None; num_vars],
            trail: Vec::new(),
            qhead: 0,
            index: HashMap::new(),
            inconsistent: false,
            propagations: 0,
        }
    }

    fn assign(&mut self, l: Lit, reason: Option<usize>) {
        self.value[l >> 1] = if l & 1 == 0 { 1 } else { -1 };
        self.reason[l >> 1] = reason;
        self.trail.push(l);
    }

    fn undo_until(&mut self, len: usize) {
        for &l in &self.trail[len..] {
            self.value[l >> 1] = 0;
        }
        self.trail.truncate(len);
        self.qhead = len;
    }

    /// Same two-watched-literal propagation as the solver. Returns true on conflict.
    fn propagate(&mut self) -> bool {
        while self.qhead < self.trail.len() {
            let false_lit = self.trail[self.qhead] ^ 1;
            self.qhead += 1;
            let mut ws = std::mem::take(&mut self.watches[false_lit]);
            let mut i = 0;
            let mut conflict = false;
            while i < ws.len() {
                let ci = ws[i];
                if self.deleted[ci] {
                    ws.swap_remove(i);
                    continue;
                }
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
                    self.propagations += 1;
                    i += 1;
                } else {
                    conflict = true;
                    break;
                }
            }
            self.watches[false_lit] = ws;
            if conflict {
                return true;
            }
        }
        false
    }

    /// Add a clause permanently (original clause or verified lemma).
    fn add(&mut self, mut c: Vec<Lit>) {
        if self.inconsistent {
            return;
        }
        // Move non-false literals to the front so they become the watches.
        c.sort_by_key(|&l| val(&self.value, l) == -1);
        let non_false = c.iter().take_while(|&&l| val(&self.value, l) != -1).count();
        let ci = self.clauses.len();
        if c.len() >= 2 {
            self.watches[c[0]].push(ci);
            self.watches[c[1]].push(ci);
        }
        let mut key = c.clone();
        key.sort_unstable();
        self.index.entry(key).or_default().push(ci);
        self.clauses.push(c);
        self.deleted.push(false);
        match non_false {
            0 => self.inconsistent = true,
            1 if val(&self.value, self.clauses[ci][0]) == 0 => {
                self.assign(self.clauses[ci][0], Some(ci));
                if self.propagate() {
                    self.inconsistent = true;
                }
            }
            _ => {}
        }
    }

    /// Reverse unit propagation: does !C propagate to a conflict?
    fn is_rup(&mut self, c: &[Lit]) -> bool {
        if self.inconsistent {
            return true;
        }
        let base = self.trail.len();
        let mut conflict = false;
        for &l in c {
            match val(&self.value, l) {
                1 => {
                    conflict = true; // C is already satisfied at top level
                    break;
                }
                0 => self.assign(l ^ 1, None),
                _ => {}
            }
        }
        if !conflict {
            conflict = self.propagate();
        }
        self.undo_until(base);
        conflict
    }

    /// Returns false if the deletion was ignored (clause is a top-level reason).
    fn delete(&mut self, c: &[Lit]) -> bool {
        let mut key = c.to_vec();
        key.sort_unstable();
        let Some(ids) = self.index.get_mut(&key) else { return true };
        let Some(ci) = ids.pop() else { return true };
        let is_reason = self.clauses[ci]
            .iter()
            .any(|&l| val(&self.value, l) == 1 && self.reason[l >> 1] == Some(ci));
        if is_reason {
            ids.push(ci);
            return false;
        }
        self.deleted[ci] = true;
        true
    }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() < 3 {
        eprintln!("usage: rup_check FILE.cnf PROOF [--ignore-deletions]");
        std::process::exit(2);
    }
    let ignore_deletions = args.iter().any(|a| a == "--ignore-deletions");
    let start = Instant::now();
    let cnf = parse_dimacs(&args[1]);
    let steps = parse_proof(&std::fs::read(&args[2]).unwrap());
    println!("c parsed {} proof steps in {:.2} s", steps.len(), start.elapsed().as_secs_f64());

    let mut ck = Checker::new(cnf.num_vars);
    for c in &cnf.clauses {
        ck.add(c.iter().map(|&l| from_dimacs(l as i64)).collect());
    }
    if !ck.inconsistent && ck.propagate() {
        ck.inconsistent = true;
    }
    let (mut lemmas, mut deletions, mut ignored) = (0u64, 0u64, 0u64);
    let mut verified = false;
    for (i, (deletion, lits)) in steps.into_iter().enumerate() {
        if deletion {
            if !ignore_deletions {
                deletions += 1;
                if !ck.delete(&lits) {
                    ignored += 1;
                }
            }
            continue;
        }
        lemmas += 1;
        if !ck.is_rup(&lits) {
            let dimacs: Vec<i64> = lits.iter().map(|&l| ((l >> 1) as i64 + 1) * if l & 1 == 0 { 1 } else { -1 }).collect();
            println!("c lemma at step {i} is not RUP: {dimacs:?}");
            println!("s NOT VERIFIED");
            std::process::exit(1);
        }
        if lits.is_empty() || ck.inconsistent {
            verified = true;
            break;
        }
        ck.add(lits);
        if ck.inconsistent {
            verified = true;
            break;
        }
    }
    println!("c lemmas checked: {lemmas}");
    println!("c deletions applied: {} (ignored as top-level reasons: {ignored})", deletions - ignored);
    println!("c propagations: {}", ck.propagations);
    println!("c time: {:.3} s", start.elapsed().as_secs_f64());
    println!("{}", if verified { "s VERIFIED" } else { "s NOT VERIFIED (no empty clause)" });
    std::process::exit(if verified { 0 } else { 1 });
}
