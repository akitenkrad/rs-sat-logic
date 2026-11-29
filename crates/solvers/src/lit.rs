//! The internal literal encoding shared by the watched-literal solvers.
//!
//! Variable `v` (0-based) has the literals `2v` (positive) and `2v + 1`
//! (negative), so `lit ^ 1` is the negation and `lit >> 1` the variable.
//! Literals index arrays directly, which is what makes watch lists cheap.

pub type Lit = usize;

/// DIMACS `3` → `4`, `-3` → `5`.
pub fn from_dimacs(l: i32) -> Lit {
    (l.unsigned_abs() as usize - 1) * 2 + (l < 0) as usize
}

/// Internal `4` → DIMACS `3`, `5` → `-3`.
pub fn to_dimacs(l: Lit) -> i32 {
    let v = (l >> 1) as i32 + 1;
    if l & 1 == 0 { v } else { -v }
}

/// Value of literal `l` given per-variable values (1 true, -1 false, 0 unassigned).
pub fn val(value: &[i8], l: Lit) -> i8 {
    let v = value[l >> 1];
    if l & 1 == 0 { v } else { -v }
}
