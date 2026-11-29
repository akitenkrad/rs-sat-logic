//! Parsing DRAT proofs, text or binary, without panicking on bad input.

use oxisat::Lit;

/// One proof step: an added lemma or a deletion.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Step {
    pub deletion: bool,
    pub lits: Vec<Lit>,
}

/// Parse a DRAT proof. Binary is assumed if the first byte is `a` or one of
/// the first 64 bytes is neither printable ASCII nor whitespace.
///
/// Variables must lie in `1..=num_vars` (oxisat never introduces new
/// variables in its proofs; a RUP-only checker gains nothing from them).
/// On error returns the 0-based index of the step being read and a reason.
pub fn parse_proof(bytes: &[u8], num_vars: usize) -> Result<Vec<Step>, (usize, String)> {
    let binary = bytes.first() == Some(&b'a') || bytes.iter().take(64).any(|&b| !(b.is_ascii_graphic() || b.is_ascii_whitespace()));
    if binary {
        parse_binary(bytes, num_vars)
    } else {
        parse_text(bytes, num_vars)
    }
}

fn parse_binary(bytes: &[u8], num_vars: usize) -> Result<Vec<Step>, (usize, String)> {
    let mut steps = Vec::new();
    let mut i = 0;
    while i < bytes.len() {
        let step = steps.len();
        let err = |reason: &str| Err((step, reason.to_string()));
        let deletion = match bytes[i] {
            b'a' => false,
            b'd' => true,
            other => return err(&format!("unknown step marker byte {other:#04x}")),
        };
        i += 1;
        let mut lits = Vec::new();
        loop {
            // One number: little-endian base 128, high bit = "more bytes follow".
            let (mut u, mut shift) = (0u64, 0);
            loop {
                let Some(&b) = bytes.get(i) else {
                    return err("binary proof truncated in the middle of a step");
                };
                i += 1;
                if shift > 56 {
                    return err("number too large");
                }
                u |= u64::from(b & 127) << shift;
                shift += 7;
                if b < 128 {
                    break;
                }
            }
            if u == 0 {
                break; // end of this step
            }
            // u = 2·var + sign with 1-based var.
            if u < 2 {
                return err("1 is not a literal");
            }
            let var = u / 2;
            if var > num_vars as u64 {
                return err(&format!("variable {var} exceeds the formula's {num_vars} variables"));
            }
            lits.push(Lit(u as u32 - 2));
        }
        steps.push(Step { deletion, lits });
    }
    Ok(steps)
}

fn parse_text(bytes: &[u8], num_vars: usize) -> Result<Vec<Step>, (usize, String)> {
    let Ok(text) = std::str::from_utf8(bytes) else {
        return Err((0, "text proof is not valid UTF-8".to_string()));
    };
    let mut steps = Vec::new();
    for line in text.lines() {
        let line = line.trim();
        if line.is_empty() || line.starts_with('c') {
            continue;
        }
        let step = steps.len();
        let err = |reason: String| Err((step, reason));
        let (deletion, rest) = match line.strip_prefix('d') {
            Some(r) => (true, r),
            None => (false, line),
        };
        let mut lits = Vec::new();
        let mut terminated = false;
        for token in rest.split_whitespace() {
            if terminated {
                return err(format!("text after the terminating 0: {token}"));
            }
            let Ok(l) = token.parse::<i64>() else {
                return err(format!("not a literal: {token}"));
            };
            if l == 0 {
                terminated = true;
                continue;
            }
            if l.unsigned_abs() > num_vars as u64 {
                return err(format!("variable {} exceeds the formula's {num_vars} variables", l.abs()));
            }
            lits.push(Lit::from_dimacs(l as i32).expect("non-zero and in range"));
        }
        if !terminated {
            return err("step without the terminating 0 (truncated?)".to_string());
        }
        steps.push(Step { deletion, lits });
    }
    Ok(steps)
}
