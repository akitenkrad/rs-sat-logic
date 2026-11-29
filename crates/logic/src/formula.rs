//! The syntax of propositional logic.
//!
//! Formulas are defined inductively: constants and variables are formulas, and
//! if `A` and `B` are formulas then so are `¬A`, `A ∧ B`, `A ∨ B`, `A → B` and
//! `A ↔ B`. The `enum` below is exactly that definition, and every function
//! here is defined by *structural recursion*: one case per constructor, calling
//! itself only on immediate subformulas. Facts about such functions are proved
//! by structural induction along the same cases.

use std::collections::BTreeSet;
use std::fmt;

/// A propositional formula.
#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Formula {
    /// The constant ⊤ (true).
    True,
    /// The constant ⊥ (false).
    False,
    /// A propositional variable, identified by its name.
    Var(String),
    /// Negation ¬A.
    Not(Box<Formula>),
    /// Conjunction A ∧ B.
    And(Box<Formula>, Box<Formula>),
    /// Disjunction A ∨ B.
    Or(Box<Formula>, Box<Formula>),
    /// Implication A → B.
    Implies(Box<Formula>, Box<Formula>),
    /// Equivalence A ↔ B.
    Iff(Box<Formula>, Box<Formula>),
}

use Formula::*;

/// The variable named `name`.
pub fn var(name: &str) -> Formula {
    Var(name.to_string())
}

/// ¬a
pub fn not(a: Formula) -> Formula {
    Not(Box::new(a))
}

/// a ∧ b
pub fn and(a: Formula, b: Formula) -> Formula {
    And(Box::new(a), Box::new(b))
}

/// a ∨ b
pub fn or(a: Formula, b: Formula) -> Formula {
    Or(Box::new(a), Box::new(b))
}

/// a → b
pub fn implies(a: Formula, b: Formula) -> Formula {
    Implies(Box::new(a), Box::new(b))
}

/// a ↔ b
pub fn iff(a: Formula, b: Formula) -> Formula {
    Iff(Box::new(a), Box::new(b))
}

/// The conjunction of all formulas, associated to the left; ⊤ if there are none.
pub fn and_all(fs: impl IntoIterator<Item = Formula>) -> Formula {
    fs.into_iter().reduce(and).unwrap_or(True)
}

/// The disjunction of all formulas, associated to the left; ⊥ if there are none.
pub fn or_all(fs: impl IntoIterator<Item = Formula>) -> Formula {
    fs.into_iter().reduce(or).unwrap_or(False)
}

impl Formula {
    /// The immediate subformulas: none for atoms, one for ¬, two for binary connectives.
    pub fn children(&self) -> Vec<&Formula> {
        match self {
            True | False | Var(_) => vec![],
            Not(a) => vec![a],
            And(a, b) | Or(a, b) | Implies(a, b) | Iff(a, b) => vec![a, b],
        }
    }

    /// Height of the syntax tree: atoms have depth 0.
    pub fn depth(&self) -> usize {
        match self {
            True | False | Var(_) => 0,
            Not(a) => 1 + a.depth(),
            And(a, b) | Or(a, b) | Implies(a, b) | Iff(a, b) => 1 + a.depth().max(b.depth()),
        }
    }

    /// Number of nodes in the syntax tree (atoms and connectives).
    pub fn size(&self) -> usize {
        match self {
            True | False | Var(_) => 1,
            Not(a) => 1 + a.size(),
            And(a, b) | Or(a, b) | Implies(a, b) | Iff(a, b) => 1 + a.size() + b.size(),
        }
    }

    /// Number of binary connectives. By induction, `size = 2·binary + negations + 1`.
    pub fn binary_connectives(&self) -> usize {
        match self {
            True | False | Var(_) => 0,
            Not(a) => a.binary_connectives(),
            And(a, b) | Or(a, b) | Implies(a, b) | Iff(a, b) => 1 + a.binary_connectives() + b.binary_connectives(),
        }
    }

    /// The set of subformulas, including the formula itself.
    ///
    /// `sub(A) = {A}` for atoms, `sub(¬A) = {¬A} ∪ sub(A)`, and
    /// `sub(A ∘ B) = {A ∘ B} ∪ sub(A) ∪ sub(B)`. Its size is at most `size()`.
    pub fn subformulas(&self) -> BTreeSet<&Formula> {
        let mut set = BTreeSet::from([self]);
        for child in self.children() {
            set.extend(child.subformulas());
        }
        set
    }

    /// The set of variable names occurring in the formula.
    pub fn variables(&self) -> BTreeSet<String> {
        match self {
            True | False => BTreeSet::new(),
            Var(x) => BTreeSet::from([x.clone()]),
            _ => self.children().into_iter().flat_map(Formula::variables).collect(),
        }
    }

    fn is_binary(&self) -> bool {
        matches!(self, And(..) | Or(..) | Implies(..) | Iff(..))
    }

    /// Print a child, parenthesised if it is a binary formula. The only
    /// exception is a left-nested chain `A ∧ B ∧ C` (or `∨`), which reads
    /// unambiguously because the parser groups such chains to the left.
    fn fmt_child(&self, child: &Formula, is_left: bool, f: &mut fmt::Formatter) -> fmt::Result {
        let same_chain = is_left && matches!((self, child), (And(..), And(..)) | (Or(..), Or(..)));
        if child.is_binary() && !same_chain {
            write!(f, "({child})")
        } else {
            write!(f, "{child}")
        }
    }
}

impl fmt::Display for Formula {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        let (a, op, b) = match self {
            True => return write!(f, "⊤"),
            False => return write!(f, "⊥"),
            Var(x) => return write!(f, "{x}"),
            Not(a) => {
                write!(f, "¬")?;
                return if a.is_binary() { write!(f, "({a})") } else { write!(f, "{a}") };
            }
            And(a, b) => (a, "∧", b),
            Or(a, b) => (a, "∨", b),
            Implies(a, b) => (a, "→", b),
            Iff(a, b) => (a, "↔", b),
        };
        self.fmt_child(a, true, f)?;
        write!(f, " {op} ")?;
        self.fmt_child(b, false, f)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn structural_measures() {
        // (A ∧ ¬B) → A
        let f = implies(and(var("A"), not(var("B"))), var("A"));
        assert_eq!(f.depth(), 3);
        assert_eq!(f.size(), 6);
        assert_eq!(f.binary_connectives(), 2);
        // The two occurrences of A are one subformula.
        assert_eq!(f.subformulas().len(), 5);
        assert_eq!(f.variables(), BTreeSet::from(["A".into(), "B".into()]));
        assert_eq!(f.to_string(), "(A ∧ ¬B) → A");
    }

    #[test]
    fn size_identity_holds_by_induction() {
        let f = iff(not(not(var("P"))), or(var("Q"), not(and(var("P"), True))));
        let nots = count_nots(&f);
        assert_eq!(f.size(), 2 * f.binary_connectives() + nots + 1);
    }

    fn count_nots(f: &Formula) -> usize {
        let own = usize::from(matches!(f, Not(_)));
        own + f.children().into_iter().map(count_nots).sum::<usize>()
    }

    #[test]
    fn display_parenthesises_by_precedence() {
        let f = or(and(var("A"), var("B")), not(or(var("C"), False)));
        assert_eq!(f.to_string(), "(A ∧ B) ∨ ¬(C ∨ ⊥)");
        let chain = and(and(var("A"), var("B")), var("C"));
        assert_eq!(chain.to_string(), "A ∧ B ∧ C");
        let g = implies(implies(var("A"), var("B")), var("C"));
        assert_eq!(g.to_string(), "(A → B) → C");
    }
}
