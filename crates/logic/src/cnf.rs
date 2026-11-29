//! Conjunctive normal form: by distribution and by the Tseitin transformation.
//!
//! *Distribution* rewrites a formula into a logically **equivalent** CNF, but
//! `(x1 ∧ y1) ∨ … ∨ (xn ∧ yn)` becomes `2^n` clauses. The *Tseitin
//! transformation* introduces one new variable per compound subformula and
//! states, clause by clause, that the variable is equivalent to that
//! subformula. The result is only **equisatisfiable** (it has extra
//! variables), but its size is linear in the size of the input.

use crate::formula::Formula::{self, *};
use crate::semantics::Valuation;
use encode::{CnfExt, cnf_with_vars};
use oxisat::{Cnf, Lit, Var};
use std::collections::{BTreeMap, BTreeSet};

/// A CNF obtained by distribution, with the names of its variables.
#[derive(Clone, Debug)]
pub struct NaiveCnf {
    pub cnf: Cnf,
    /// `names[v]` is the name of variable `Var(v)`.
    pub names: Vec<String>,
}

/// Convert `f` to an equivalent CNF by eliminating `→`/`↔`, pushing negations
/// inward (negation normal form) and distributing `∨` over `∧`.
///
/// Duplicate literals and tautological clauses (`x ∨ ¬x ∨ …`) are dropped,
/// which keeps the result equivalent.
pub fn naive_cnf(f: &Formula) -> NaiveCnf {
    let names: Vec<String> = f.variables().into_iter().collect();
    let index: BTreeMap<&str, Lit> = names.iter().enumerate().map(|(i, x)| (x.as_str(), Var(i as u32).pos_lit())).collect();
    let clauses = distribute(f, true, &index);
    let cnf = Cnf {
        num_vars: names.len(),
        clauses,
    };
    NaiveCnf { cnf, names }
}

/// Clauses of `f` (if `positive`) or of `¬f`, as sorted literal lists.
fn distribute(f: &Formula, positive: bool, index: &BTreeMap<&str, Lit>) -> Vec<Vec<Lit>> {
    let and_of = |a: &Formula, pa, b: &Formula, pb| {
        let mut cs = distribute(a, pa, index);
        cs.extend(distribute(b, pb, index));
        cs
    };
    let or_of = |a: &Formula, pa, b: &Formula, pb| cross_product(&distribute(a, pa, index), &distribute(b, pb, index));
    match (f, positive) {
        (True, true) | (False, false) => vec![],
        (True, false) | (False, true) => vec![vec![]],
        (Formula::Var(x), p) => vec![vec![if p { index[x.as_str()] } else { !index[x.as_str()] }]],
        (Not(a), p) => distribute(a, !p, index),
        (And(a, b), true) | (Or(a, b), false) => and_of(a, positive, b, positive),
        (Or(a, b), true) | (And(a, b), false) => or_of(a, positive, b, positive),
        (Implies(a, b), true) => or_of(a, false, b, true),
        (Implies(a, b), false) => and_of(a, true, b, false),
        // A ↔ B ≡ (¬A ∨ B) ∧ (A ∨ ¬B), and ¬(A ↔ B) ≡ (A ∨ B) ∧ (¬A ∨ ¬B).
        (Iff(a, b), true) => {
            let mut cs = or_of(a, false, b, true);
            cs.extend(or_of(a, true, b, false));
            cs
        }
        (Iff(a, b), false) => {
            let mut cs = or_of(a, true, b, true);
            cs.extend(or_of(a, false, b, false));
            cs
        }
    }
}

/// Distribute: `(C1 ∧ … ∧ Cm) ∨ (D1 ∧ … ∧ Dn)` is `⋀ (Ci ∨ Dj)` over all pairs.
fn cross_product(left: &[Vec<Lit>], right: &[Vec<Lit>]) -> Vec<Vec<Lit>> {
    let mut out = Vec::new();
    for c in left {
        for d in right {
            let merged: BTreeSet<Lit> = c.iter().chain(d).copied().collect();
            if !merged.iter().any(|&l| merged.contains(&!l)) {
                out.push(merged.into_iter().collect());
            }
        }
    }
    out
}

/// The result of the Tseitin transformation.
#[derive(Clone, Debug)]
pub struct Tseitin {
    pub cnf: Cnf,
    /// `names[v]` is the name of variable `Var(v)`; auxiliary variables are `_t1`, `_t2`, ….
    pub names: Vec<String>,
    /// The original variables are `Var(0)..Var(num_original)`, in sorted order of their names.
    pub num_original: usize,
    /// Each auxiliary variable together with the subformula it stands for.
    pub definitions: Vec<(Var, Formula)>,
}

/// Apply the Tseitin transformation to `f`.
///
/// For each distinct compound subformula `A ∘ B` with literals `a`, `b`, a new
/// variable `t` is introduced together with clauses equivalent to
/// `t ↔ (a ∘ b)`; negation needs no new variable (`¬A` is the literal `-a`).
/// Finally the unit clause `[root]` asserts the whole formula. Identical
/// subformulas share one variable.
pub fn tseitin(f: &Formula) -> Tseitin {
    let names: Vec<String> = f.variables().into_iter().collect();
    let mut builder = TseitinBuilder {
        cnf: cnf_with_vars(names.len()),
        index: names.iter().enumerate().map(|(i, x)| (x.clone(), Var(i as u32).pos_lit())).collect(),
        cache: BTreeMap::new(),
        definitions: Vec::new(),
        names: names.clone(),
    };
    let root = builder.literal(f);
    builder.cnf.add_unit(root);
    Tseitin {
        cnf: builder.cnf,
        names: builder.names,
        num_original: names.len(),
        definitions: builder.definitions,
    }
}

struct TseitinBuilder {
    cnf: Cnf,
    index: BTreeMap<String, Lit>,
    cache: BTreeMap<Formula, Lit>,
    definitions: Vec<(Var, Formula)>,
    names: Vec<String>,
}

impl TseitinBuilder {
    /// A literal equivalent to `f`, adding defining clauses as needed.
    fn literal(&mut self, f: &Formula) -> Lit {
        match f {
            Formula::Var(x) => return self.index[x],
            Not(a) => return !self.literal(a),
            _ => {}
        }
        if let Some(&t) = self.cache.get(f) {
            return t;
        }
        // Children first, so auxiliary variables are numbered in post-order and
        // `definitions[i]` describes variable `Var(num_original + i)`.
        let (a, b) = match f {
            And(a, b) | Or(a, b) | Implies(a, b) | Iff(a, b) => (self.literal(a), self.literal(b)),
            _ => (Lit(0), Lit(0)),
        };
        let tv = self.cnf.new_var();
        let t = tv.pos_lit();
        self.names.push(format!("_t{}", self.definitions.len() + 1));
        let gate: Vec<Vec<Lit>> = match f {
            True => vec![vec![t]],
            False => vec![vec![!t]],
            And(..) => vec![vec![!t, a], vec![!t, b], vec![t, !a, !b]],
            Or(..) => vec![vec![!t, a, b], vec![t, !a], vec![t, !b]],
            Implies(..) => vec![vec![!t, !a, b], vec![t, a], vec![t, !b]],
            Iff(..) => vec![vec![!t, !a, b], vec![!t, a, !b], vec![t, a, b], vec![t, !a, !b]],
            Formula::Var(_) | Not(_) => unreachable!(),
        };
        for clause in gate {
            self.cnf.add_clause(clause);
        }
        self.cache.insert(f.clone(), t);
        self.definitions.push((tv, f.clone()));
        t
    }
}

impl Tseitin {
    /// Read the original variables' values off a model of the CNF.
    pub fn valuation_from_model(&self, model: &[bool]) -> Valuation {
        (0..self.num_original).map(|i| (self.names[i].clone(), model[i])).collect()
    }

    /// Extend a valuation of the original variables to all CNF variables by
    /// giving each auxiliary variable the value of the subformula it defines.
    /// If `v` satisfies the formula, the result satisfies the CNF.
    pub fn extend(&self, v: &Valuation) -> Vec<bool> {
        let mut model: Vec<bool> = self.names[..self.num_original].iter().map(|x| v[x]).collect();
        model.extend(self.definitions.iter().map(|(_, f)| f.eval(v)));
        model
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::formula::*;
    use crate::random::{Rng, random_formula};
    use crate::semantics::*;
    use encode::brute::{brute_force_sat, count_all_models as count_models};
    use oxisat::check_model;

    /// (x1 ∧ y1) ∨ … ∨ (xn ∧ yn): distribution needs 2^n clauses.
    fn blowup(n: usize) -> Formula {
        or_all((1..=n).map(|i| and(var(&format!("x{i}")), var(&format!("y{i}")))))
    }

    #[test]
    fn distribution_is_equivalent() {
        let mut rng = Rng::new(7);
        for _ in 0..200 {
            let f = random_formula(&mut rng, 4, 4);
            let naive = naive_cnf(&f);
            for v in all_valuations(&naive.names) {
                let model: Vec<bool> = naive.names.iter().map(|x| v[x]).collect();
                assert_eq!(check_model(&naive.cnf, &model).is_ok(), f.eval(&v), "{f}");
            }
        }
    }

    #[test]
    fn tseitin_is_equisatisfiable_on_random_formulas() {
        let mut rng = Rng::new(20261129);
        let (mut sat, mut unsat) = (0, 0);
        for i in 0..250 {
            // Odd rounds conjoin several formulas, which makes unsatisfiable cases common.
            let f = if i % 2 == 0 {
                random_formula(&mut rng, 4, 4)
            } else {
                and_all((0..4).map(|_| random_formula(&mut rng, 3, 3)))
            };
            let t = tseitin(&f);
            // The CNF side is decided by a #SAT search (2^vars is too many to
            // enumerate here); the formula side by its truth table.
            let count = count_models(&t.cnf).models;
            assert_eq!(encode::solve(&t.cnf).is_some(), count > 0, "oxisat disagrees on {f}");
            let cnf_model = if t.cnf.num_vars <= 16 { brute_force_sat(&t.cnf) } else { None };
            assert_eq!(count > 0, is_satisfiable(&f), "{f}");
            if t.cnf.num_vars <= 16 {
                assert_eq!(cnf_model.is_some(), count > 0, "{f}");
            }
            // Soundness direction: a CNF model restricts to a model of f.
            if let Some(m) = cnf_model {
                assert!(f.eval(&t.valuation_from_model(&m)), "{f}");
            }
            if count > 0 {
                sat += 1
            } else {
                unsat += 1
            }
            // Completeness direction: every model of f extends to a CNF model,
            // and because the extension is unique the model counts agree.
            for v in models(&f) {
                assert!(check_model(&t.cnf, &t.extend(&v)).is_ok(), "{f}");
            }
            assert_eq!(count, models(&f).len() as u128, "{f}");
        }
        assert!(sat > 50 && unsat > 20, "test set too one-sided: {sat} sat, {unsat} unsat");
    }

    #[test]
    fn tseitin_is_linear_where_distribution_explodes() {
        for n in 1..=10 {
            let f = blowup(n);
            assert_eq!(naive_cnf(&f).cnf.clauses.len(), 1 << n);
            let t = tseitin(&f);
            // n ∧-gates and n-1 ∨-gates, three clauses each, plus the root unit.
            assert_eq!(t.cnf.clauses.len(), 3 * (2 * n - 1) + 1);
            assert_eq!(t.cnf.num_vars, 2 * n + (2 * n - 1));
        }
    }

    #[test]
    fn tseitin_shares_repeated_subformulas() {
        let a = and(var("P"), var("Q"));
        let f = or(a.clone(), not(a));
        assert_eq!(tseitin(&f).definitions.len(), 2);
    }
}
