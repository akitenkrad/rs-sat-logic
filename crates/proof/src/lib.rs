//! A forward RUP checker for DRAT proofs.
//!
//! A clause `C` is a *RUP* (reverse unit propagation) consequence of a clause
//! set `F` when assigning every literal of `C` false and unit propagating
//! over `F` yields a conflict. Unit propagation is sound, so then `F ⊨ C`.
//! The checker replays a proof step by step: each added lemma must be RUP
//! with respect to the original clauses plus the lemmas verified so far
//! (minus deleted clauses), and is then added itself. Once the empty clause
//! (or a top-level conflict) is reached, `F` is unsatisfiable — whatever
//! program produced the proof. Only RUP is checked, not the more general RAT,
//! which is enough for CDCL solvers whose learnt clauses come from
//! resolution.
//!
//! Like drat-trim, a deletion of a clause that is currently the reason for a
//! top-level assignment is ignored. Text and binary DRAT are detected
//! automatically. Malformed input never panics: it yields
//! [`Verdict::NotVerified`].

mod parse;

pub use parse::{Step, parse_proof};
mod sink;

use oxisat::{Cnf, Lit};
pub use sink::{MemoryProof, steps_to_binary, steps_to_text};
use std::collections::HashMap;

/// The value of `l` under `value` (1 true, -1 false, 0 unassigned), indexed by variable.
fn val(value: &[i8], l: Lit) -> i8 {
    let v = value[l.var().index()];
    if l.sign() { -v } else { v }
}

/// The checker's answer.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Verdict {
    Verified,
    /// `step` is the 0-based index of the offending proof step (the number of
    /// steps for "no empty clause"); `reason` says what went wrong.
    NotVerified {
        step: usize,
        reason: String,
    },
}

/// The verdict with counters describing the work done.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Report {
    pub verdict: Verdict,
    pub steps: usize,
    pub lemmas_checked: u64,
    pub deletions_applied: u64,
    /// Deletions skipped because the clause was a top-level reason.
    pub deletions_ignored: u64,
    pub propagations: u64,
}

/// Check `proof` (text or binary DRAT bytes) against `cnf`.
/// With `ignore_deletions`, deletion steps are skipped (slower, still sound).
pub fn check(cnf: &Cnf, proof: &[u8], ignore_deletions: bool) -> Verdict {
    check_report(cnf, proof, ignore_deletions).verdict
}

/// Like [`check`], with counters.
pub fn check_report(cnf: &Cnf, proof: &[u8], ignore_deletions: bool) -> Report {
    match parse_proof(proof, cnf.num_vars) {
        Ok(steps) => check_steps(cnf, &steps, ignore_deletions),
        Err((step, reason)) => Report {
            verdict: Verdict::NotVerified { step, reason },
            steps: 0,
            lemmas_checked: 0,
            deletions_applied: 0,
            deletions_ignored: 0,
            propagations: 0,
        },
    }
}

/// Check already parsed proof steps (e.g. collected in memory by [`MemoryProof`]) against `cnf`.
pub fn check_steps(cnf: &Cnf, steps: &[Step], ignore_deletions: bool) -> Report {
    let mut report = Report {
        verdict: Verdict::Verified,
        steps: 0,
        lemmas_checked: 0,
        deletions_applied: 0,
        deletions_ignored: 0,
        propagations: 0,
    };
    report.steps = steps.len();
    let mut ck = Checker::new(cnf.num_vars);
    for c in &cnf.clauses {
        if c.iter().any(|l| l.var().index() >= cnf.num_vars) {
            report.verdict = not_verified(0, "the CNF has a variable beyond num_vars");
            return report;
        }
        ck.add(c.clone());
    }
    if !ck.inconsistent && ck.propagate() {
        ck.inconsistent = true;
    }
    report.verdict = ck.run(steps, ignore_deletions, &mut report);
    report.propagations = ck.propagations;
    report
}

fn not_verified(step: usize, reason: &str) -> Verdict {
    Verdict::NotVerified {
        step,
        reason: reason.to_string(),
    }
}

struct Checker {
    clauses: Vec<Vec<Lit>>,
    deleted: Vec<bool>,
    watches: Vec<Vec<usize>>,
    value: Vec<i8>,
    reason: Vec<Option<usize>>,
    trail: Vec<Lit>,
    qhead: usize,
    /// Sorted literals → ids of live clauses with exactly those literals.
    index: HashMap<Vec<Lit>, Vec<usize>>,
    /// The top level already has a conflict: everything follows.
    inconsistent: bool,
    propagations: u64,
}

impl Checker {
    fn new(num_vars: usize) -> Checker {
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

    /// Replay the proof steps.
    fn run(&mut self, steps: &[Step], ignore_deletions: bool, report: &mut Report) -> Verdict {
        for (i, step) in steps.iter().enumerate() {
            if step.deletion {
                if !ignore_deletions {
                    if self.delete(&step.lits) {
                        report.deletions_applied += 1;
                    } else {
                        report.deletions_ignored += 1;
                    }
                }
                continue;
            }
            report.lemmas_checked += 1;
            if !self.is_rup(&step.lits) {
                let dimacs: Vec<i32> = step.lits.iter().map(|l| l.to_dimacs()).collect();
                return Verdict::NotVerified {
                    step: i,
                    reason: format!("lemma {dimacs:?} is not RUP"),
                };
            }
            if step.lits.is_empty() || self.inconsistent {
                return Verdict::Verified;
            }
            self.add(step.lits.clone());
            if self.inconsistent {
                return Verdict::Verified;
            }
        }
        if self.inconsistent {
            return Verdict::Verified; // the CNF is refuted by unit propagation alone
        }
        not_verified(steps.len(), "the proof ends without the empty clause")
    }

    fn assign(&mut self, l: Lit, reason: Option<usize>) {
        self.value[l.var().index()] = if l.sign() { -1 } else { 1 };
        self.reason[l.var().index()] = reason;
        self.trail.push(l);
    }

    fn undo_until(&mut self, len: usize) {
        for &l in &self.trail[len..] {
            self.value[l.var().index()] = 0;
        }
        self.trail.truncate(len);
        self.qhead = len;
    }

    /// Two-watched-literal propagation, as in oxisat (deleted clauses
    /// leave the watch lists lazily). Returns true on conflict.
    fn propagate(&mut self) -> bool {
        while self.qhead < self.trail.len() {
            let false_lit = !self.trail[self.qhead];
            self.qhead += 1;
            let mut ws = std::mem::take(&mut self.watches[false_lit.index()]);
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
                        self.watches[c[1].index()].push(ci);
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
            self.watches[false_lit.index()] = ws;
            if conflict {
                return true;
            }
        }
        false
    }

    /// Add a clause permanently (an original clause or a verified lemma).
    fn add(&mut self, mut c: Vec<Lit>) {
        if self.inconsistent {
            return;
        }
        // Duplicate literals are removed (oxisat and drat-trim do the same, and a
        // deletion names the clause without them; a repeated watch would also break
        // the two-watched-literal invariant). A tautology is always true: not stored.
        c.sort_unstable();
        c.dedup();
        if c.windows(2).any(|w| w[0] == !w[1]) {
            return;
        }
        // Non-false literals first, so they become the watches.
        c.sort_by_key(|&l| val(&self.value, l) == -1);
        let non_false = c.iter().take_while(|&&l| val(&self.value, l) != -1).count();
        let ci = self.clauses.len();
        if c.len() >= 2 {
            self.watches[c[0].index()].push(ci);
            self.watches[c[1].index()].push(ci);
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

    /// Reverse unit propagation: does assigning ¬C and propagating conflict?
    fn is_rup(&mut self, c: &[Lit]) -> bool {
        if self.inconsistent {
            return true;
        }
        let base = self.trail.len();
        let mut conflict = false;
        for &l in c {
            match val(&self.value, l) {
                1 => {
                    conflict = true; // C is already satisfied
                    break;
                }
                0 => self.assign(!l, None),
                _ => {}
            }
        }
        if !conflict {
            conflict = self.propagate();
        }
        self.undo_until(base);
        conflict
    }

    /// Delete one live copy of `c`. Returns false if the deletion was ignored
    /// because the clause is the reason of a top-level assignment. Deleting
    /// a clause that is not present is a no-op, as in drat-trim's default.
    fn delete(&mut self, c: &[Lit]) -> bool {
        let mut key = c.to_vec();
        key.sort_unstable();
        let Some(ids) = self.index.get_mut(&key) else { return true };
        let Some(ci) = ids.pop() else { return true };
        let is_reason = self.clauses[ci]
            .iter()
            .any(|&l| val(&self.value, l) == 1 && self.reason[l.var().index()] == Some(ci));
        if is_reason {
            ids.push(ci);
            return false;
        }
        self.deleted[ci] = true;
        true
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    use encode::cnf_from_dimacs as cnf;

    fn all_four() -> Cnf {
        cnf(2, &[&[1, 2], &[-1, 2], &[1, -2], &[-1, -2]])
    }

    #[test]
    fn accepts_a_valid_text_proof() {
        assert_eq!(check(&all_four(), b"2 0\n0\n", false), Verdict::Verified);
        // Comments and deletions are fine.
        assert_eq!(check(&all_four(), b"c hi\n2 0\nd 1 2 0\n0\n", false), Verdict::Verified);
    }

    #[test]
    fn accepts_a_valid_binary_proof() {
        // a [2] 0 ; a 0   (DIMACS 1 → 2·1 + 0 = 2, 2 → 4)
        assert_eq!(check(&all_four(), &[b'a', 4, 0, b'a', 0], false), Verdict::Verified);
    }

    #[test]
    fn rejects_bad_proofs() {
        let f = all_four();
        // A lemma that is not RUP.
        let f3 = cnf(3, &[&[1, 2], &[-1, 2], &[1, -2], &[-1, -2]]);
        assert!(matches!(check(&f3, b"3 0\n0\n", false), Verdict::NotVerified { step: 0, .. }));
        // No empty clause (adding the unit 2 would already make the top level
        // conflicting, which counts as a refutation; an existing clause does not).
        assert_eq!(check(&f, b"2 0\n", false), Verdict::Verified);
        assert!(matches!(check(&f, b"1 2 0\n", false), Verdict::NotVerified { step: 1, .. }));
        assert!(matches!(check(&f, b"", false), Verdict::NotVerified { .. }));
        // Satisfiable formula: the empty clause is not RUP.
        let sat = cnf(2, &[&[1, 2]]);
        assert!(matches!(check(&sat, b"0\n", false), Verdict::NotVerified { .. }));
    }

    #[test]
    fn malformed_input_never_panics() {
        let f = all_four();
        let bad: [&[u8]; 12] = [
            &[b'a', 4],             // truncated mid-record (no terminating 0)
            &[b'a', 0x84],          // truncated inside a multi-byte number
            &[b'a', 4, 0, b'x', 0], // unknown step marker
            &[b'a', 1, 0],          // number 1 is not a literal
            &[b'a', 200, 1, 0],     // variable beyond num_vars
            &[b'a', 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x7f, 0],
            b"1 2",              // text line without 0
            b"1 x 0\n",          // not a number
            b"5 0\n0\n",         // variable beyond num_vars
            b"d\n",              // deletion without terminating 0
            &[0xff, 0xfe, 0xfd], // garbage
            b"99999999999999999999999 0\n",
        ];
        for proof in bad {
            assert!(matches!(check(&f, proof, false), Verdict::NotVerified { .. }), "{proof:?}");
        }
    }

    #[test]
    fn top_level_conflict_in_the_formula() {
        let f = cnf(1, &[&[1], &[-1]]);
        assert_eq!(check(&f, b"", false), Verdict::Verified);
    }
}
