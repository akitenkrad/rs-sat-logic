//! DRAT proof output.
//!
//! A DRAT proof lists, in order, every clause the solver learns ("add") and
//! every clause it deletes ("d"). For a CDCL solver each learnt clause is a
//! RUP lemma: assigning its negation and unit propagating over the clauses
//! present at that moment yields a conflict. A proof ends with the empty
//! clause. A checker replays the steps, so the solver need not be trusted.
//!
//! - Text: `1 -2 0` and `d 1 -2 0`, one step per line.
//! - Binary: the byte `a` or `d`, then each literal as the unsigned number
//!   `2·var + sign` (`var` 1-based, sign 1 for negative) in little-endian
//!   base-128 (7 bits per byte, high bit set on all but the last byte), then
//!   a `0` byte. About 2.5 times smaller than text.

use crate::lit::{Lit, to_dimacs};
use std::io::{self, Write};

/// A DRAT writer over any byte sink. Write errors are remembered and
/// reported by [`Drat::finish`], so the solver's inner loop stays simple.
pub struct Drat<'a> {
    out: &'a mut dyn Write,
    binary: bool,
    error: Option<io::Error>,
    /// Number of added and deleted clauses written so far.
    pub additions: u64,
    pub deletions: u64,
}

impl<'a> Drat<'a> {
    /// A writer producing binary (`binary = true`) or text DRAT.
    /// Wrap files in a `BufWriter`: the solver writes one small step at a time.
    pub fn new(out: &'a mut dyn Write, binary: bool) -> Drat<'a> {
        Drat {
            out,
            binary,
            error: None,
            additions: 0,
            deletions: 0,
        }
    }

    /// Record a learnt clause (internal literals).
    pub(crate) fn add(&mut self, lits: &[Lit]) {
        self.additions += 1;
        self.step(false, lits);
    }

    /// Record a deleted clause (internal literals).
    pub(crate) fn delete(&mut self, lits: &[Lit]) {
        self.deletions += 1;
        self.step(true, lits);
    }

    fn step(&mut self, deletion: bool, lits: &[Lit]) {
        if self.error.is_some() {
            return;
        }
        let result = if self.binary {
            write_binary(self.out, deletion, lits)
        } else {
            write_text(self.out, deletion, lits)
        };
        if let Err(e) = result {
            self.error = Some(e);
        }
    }

    /// Flush and report the first write error, if any.
    pub fn finish(mut self) -> io::Result<()> {
        if let Some(e) = self.error.take() {
            return Err(e);
        }
        self.out.flush()
    }
}

fn write_text(out: &mut dyn Write, deletion: bool, lits: &[Lit]) -> io::Result<()> {
    if deletion {
        out.write_all(b"d ")?;
    }
    for &l in lits {
        write!(out, "{} ", to_dimacs(l))?;
    }
    out.write_all(b"0\n")
}

fn write_binary(out: &mut dyn Write, deletion: bool, lits: &[Lit]) -> io::Result<()> {
    let mut buf = Vec::with_capacity(2 + 5 * lits.len());
    buf.push(if deletion { b'd' } else { b'a' });
    for &l in lits {
        // Internal 2v + s is DIMACS variable v + 1, so the number is 2(v + 1) + s.
        let mut u = l + 2;
        while u > 127 {
            buf.push((u & 127) as u8 | 128);
            u >>= 7;
        }
        buf.push(u as u8);
    }
    buf.push(0);
    out.write_all(&buf)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lit::from_dimacs;

    fn lits(ds: &[i32]) -> Vec<Lit> {
        ds.iter().map(|&d| from_dimacs(d)).collect()
    }

    #[test]
    fn text_format() {
        let mut out = Vec::new();
        let mut d = Drat::new(&mut out, false);
        d.add(&lits(&[1, -2]));
        d.delete(&lits(&[3]));
        d.add(&[]);
        d.finish().unwrap();
        assert_eq!(String::from_utf8(out).unwrap(), "1 -2 0\nd 3 0\n0\n");
    }

    #[test]
    fn binary_format() {
        let mut out = Vec::new();
        let mut d = Drat::new(&mut out, true);
        d.add(&lits(&[1, -2]));
        d.delete(&lits(&[-64]));
        d.finish().unwrap();
        // 1 → 2, -2 → 5, -64 → 129 = 0x81 → [0x81, 0x01].
        assert_eq!(out, [b'a', 2, 5, 0, b'd', 0x81, 0x01, 0]);
    }
}
