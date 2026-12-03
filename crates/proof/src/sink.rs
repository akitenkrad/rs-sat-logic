//! Collecting oxisat's proof in memory, and writing proof steps as DRAT.
//!
//! oxisat reports every learnt clause, every deletion, every clause shortened
//! at level 0 and the final empty clause to a [`ProofSink`]. Its own sink,
//! `DratWriter`, writes them to a file. [`MemoryProof`] keeps them as
//! [`Step`]s instead, so the RUP checker can read them without a file, and a
//! test can tamper with them.

use crate::parse::Step;
use oxisat::{Lit, ProofSink};
use std::fmt::Write as _;
use std::io;
use std::sync::{Arc, Mutex};

/// A [`ProofSink`] that stores the proof steps in memory.
///
/// `Solver::set_proof` takes ownership of the sink (as a boxed trait object),
/// so the steps live behind a shared handle: keep a clone of the
/// `MemoryProof` and read the steps from it after solving.
///
/// ```
/// use oxisat::{SolveResult, Solver};
/// use proof::MemoryProof;
///
/// let mut s = Solver::new();
/// let proof = MemoryProof::new();
/// s.set_proof(Box::new(proof.clone()));
/// let a = s.new_var();
/// s.add_clause(&[a.pos_lit()]);
/// s.add_clause(&[a.neg_lit()]);
/// assert!(!s.simplify());
/// assert_eq!(s.solve(), SolveResult::Unsat);
/// assert!(proof.steps().last().unwrap().lits.is_empty()); // the empty clause
/// ```
#[derive(Clone, Debug, Default)]
pub struct MemoryProof {
    steps: Arc<Mutex<Vec<Step>>>,
}

impl MemoryProof {
    pub fn new() -> Self {
        Self::default()
    }

    /// A copy of the steps received so far.
    pub fn steps(&self) -> Vec<Step> {
        self.steps.lock().expect("proof lock poisoned").clone()
    }

    /// The steps received so far, leaving the sink empty.
    pub fn take(&self) -> Vec<Step> {
        std::mem::take(&mut *self.steps.lock().expect("proof lock poisoned"))
    }

    /// Number of steps received so far.
    pub fn len(&self) -> usize {
        self.steps.lock().expect("proof lock poisoned").len()
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    fn push(&mut self, deletion: bool, lits: &[Lit]) {
        self.steps.lock().expect("proof lock poisoned").push(Step {
            deletion,
            lits: lits.to_vec(),
        });
    }
}

impl ProofSink for MemoryProof {
    fn add(&mut self, lits: &[Lit]) {
        self.push(false, lits);
    }

    fn delete(&mut self, lits: &[Lit]) {
        self.push(true, lits);
    }

    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }
}

/// The steps as binary DRAT (the format oxisat's `DratWriter` writes with
/// `DratFormat::Binary`): `a`/`d`, each literal as `2·var + sign` (1-based
/// variable) in a little-endian base-128 varint, then a 0 byte.
pub fn steps_to_binary(steps: &[Step]) -> Vec<u8> {
    let mut out = Vec::new();
    for s in steps {
        out.push(if s.deletion { b'd' } else { b'a' });
        for l in &s.lits {
            let mut u = l.0 + 2;
            while u > 0x7f {
                out.push((u & 0x7f) as u8 | 0x80);
                u >>= 7;
            }
            out.push(u as u8);
        }
        out.push(0);
    }
    out
}

/// The steps as text DRAT: `1 -2 3 0` or `d 1 -2 3 0`, one per line.
pub fn steps_to_text(steps: &[Step]) -> String {
    let mut out = String::new();
    for s in steps {
        if s.deletion {
            out.push_str("d ");
        }
        for l in &s.lits {
            write!(out, "{} ", l.to_dimacs()).unwrap();
        }
        out.push_str("0\n");
    }
    out
}
