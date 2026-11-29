//! A recursive-descent parser for a small formula syntax.
//!
//! ```text
//! iff     := implies ( ("<->" | "↔") implies )*        left-associative
//! implies := or ( ("->" | "→") implies )?              right-associative
//! or      := and ( ("|" | "∨") and )*
//! and     := unary ( ("&" | "∧") unary )*
//! unary   := ("~" | "!" | "¬") unary | atom
//! atom    := "true" | "⊤" | "false" | "⊥" | name | "(" iff ")"
//! ```
//!
//! Names are letters, digits and `_`, starting with a letter or `_`. The
//! output of `Display` parses back to the same formula.

use crate::formula::{self, Formula};
use std::fmt;

/// A syntax error with the character position where it was detected.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ParseError {
    pub position: usize,
    pub message: String,
}

impl fmt::Display for ParseError {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        write!(f, "parse error at {}: {}", self.position, self.message)
    }
}

impl std::error::Error for ParseError {}

/// Parse a formula, e.g. `parse("A -> (B & ~C)")`.
pub fn parse(text: &str) -> Result<Formula, ParseError> {
    let mut p = Parser {
        chars: text.chars().collect(),
        pos: 0,
    };
    let f = p.iff()?;
    p.skip_spaces();
    if p.pos < p.chars.len() {
        return Err(p.error("unexpected input after the formula"));
    }
    Ok(f)
}

struct Parser {
    chars: Vec<char>,
    pos: usize,
}

impl Parser {
    fn error(&self, message: &str) -> ParseError {
        ParseError {
            position: self.pos,
            message: message.to_string(),
        }
    }

    fn skip_spaces(&mut self) {
        while self.chars.get(self.pos).is_some_and(|c| c.is_whitespace()) {
            self.pos += 1;
        }
    }

    /// Consume the first of `tokens` that appears next, if any.
    fn eat(&mut self, tokens: &[&str]) -> bool {
        self.skip_spaces();
        for token in tokens {
            let t: Vec<char> = token.chars().collect();
            if self.chars[self.pos..].starts_with(&t) {
                self.pos += t.len();
                return true;
            }
        }
        false
    }

    fn iff(&mut self) -> Result<Formula, ParseError> {
        let mut f = self.implies()?;
        while self.eat(&["<->", "↔"]) {
            f = formula::iff(f, self.implies()?);
        }
        Ok(f)
    }

    fn implies(&mut self) -> Result<Formula, ParseError> {
        let f = self.or()?;
        // Check for "<->" first so its "->" suffix is not mistaken for implication.
        self.skip_spaces();
        if self.chars[self.pos..].starts_with(&['<']) {
            return Ok(f);
        }
        if self.eat(&["->", "→"]) {
            Ok(formula::implies(f, self.implies()?))
        } else {
            Ok(f)
        }
    }

    fn or(&mut self) -> Result<Formula, ParseError> {
        let mut f = self.and()?;
        while self.eat(&["|", "∨"]) {
            f = formula::or(f, self.and()?);
        }
        Ok(f)
    }

    fn and(&mut self) -> Result<Formula, ParseError> {
        let mut f = self.unary()?;
        while self.eat(&["&", "∧"]) {
            f = formula::and(f, self.unary()?);
        }
        Ok(f)
    }

    fn unary(&mut self) -> Result<Formula, ParseError> {
        if self.eat(&["~", "!", "¬"]) {
            return Ok(formula::not(self.unary()?));
        }
        self.atom()
    }

    fn atom(&mut self) -> Result<Formula, ParseError> {
        if self.eat(&["("]) {
            let f = self.iff()?;
            return if self.eat(&[")"]) { Ok(f) } else { Err(self.error("expected ')'")) };
        }
        if self.eat(&["⊤"]) {
            return Ok(Formula::True);
        }
        if self.eat(&["⊥"]) {
            return Ok(Formula::False);
        }
        self.skip_spaces();
        let start = self.pos;
        while self.chars.get(self.pos).is_some_and(|c| c.is_alphanumeric() || *c == '_') {
            self.pos += 1;
        }
        let name: String = self.chars[start..self.pos].iter().collect();
        match name.as_str() {
            "" => Err(self.error("expected a formula")),
            "true" => Ok(Formula::True),
            "false" => Ok(Formula::False),
            _ if name.starts_with(|c: char| c.is_ascii_digit()) => {
                self.pos = start;
                Err(self.error("a name must not start with a digit"))
            }
            _ => Ok(formula::var(&name)),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::formula::*;
    use crate::random::{Rng, random_formula};

    #[test]
    fn precedence_and_associativity() {
        let f = parse("A & B | ~C -> D <-> E").unwrap();
        let expected = iff(implies(or(and(var("A"), var("B")), not(var("C"))), var("D")), var("E"));
        assert_eq!(f, expected);
        assert_eq!(parse("A -> B -> C").unwrap(), implies(var("A"), implies(var("B"), var("C"))));
        assert_eq!(parse("¬(P ∧ ⊤)").unwrap(), not(and(var("P"), Formula::True)));
    }

    #[test]
    fn display_round_trips() {
        let mut rng = Rng::new(42);
        for _ in 0..300 {
            let f = random_formula(&mut rng, 5, 5);
            assert_eq!(parse(&f.to_string()).unwrap(), f, "{f}");
        }
    }

    #[test]
    fn errors_report_positions() {
        assert_eq!(parse("A &").unwrap_err().position, 3);
        assert!(parse("(A | B").is_err());
        assert!(parse("A B").is_err());
        assert!(parse("1x").is_err());
    }
}
