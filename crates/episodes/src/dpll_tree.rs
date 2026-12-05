//! Episode 7, Theorem 2 in executable form: construct the tree-like
//! resolution refutation that can be read from an UNSAT DPLL search tree.

use oxisat::solver::normalise_clause;
use oxisat::{Cnf, Lit, Stats, Var, reference};
use std::collections::BTreeSet;
use std::io::{self, Write};

type Clause = BTreeSet<Lit>;

/// Search and refutation statistics from one run.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Summary {
    pub satisfiable: bool,
    pub decisions: u64,
    pub propagations: u64,
    pub conflicts: u64,
    /// Resolution steps in the final tree-like refutation at the root.
    pub resolution_steps: u64,
    /// All resolution steps constructed during search, including discarded children.
    pub total_resolution_steps: u64,
    pub input_leaves: u64,
    pub shortcuts: u64,
    pub longest_leaf_chain: u64,
    pub matches_reference: bool,
}

#[derive(Default)]
struct Counts {
    decisions: u64,
    propagations: u64,
    conflicts: u64,
    resolutions: u64,
    input_leaves: u64,
    shortcut: u64,
    leaves_chain: Vec<u64>,
}

struct Dpll<'a> {
    clauses: Vec<Vec<Lit>>,
    value: Vec<Option<bool>>,
    reason: Vec<Option<usize>>,
    pos: Vec<usize>,
    trail: Vec<Lit>,
    counts: Counts,
    trace: bool,
    names: &'a dyn Fn(Lit) -> String,
    out: &'a mut dyn Write,
}

enum Propagation {
    Conflict(usize),
    AllSatisfied,
    Undecided,
}

enum SearchResult {
    Sat,
    Unsat(Clause, u64),
}

impl Dpll<'_> {
    fn value(&self, lit: Lit) -> Option<bool> {
        self.value[lit.var().index()].map(|value| value != lit.sign())
    }

    fn assign(&mut self, lit: Lit, reason: Option<usize>) {
        let variable = lit.var().index();
        self.value[variable] = Some(!lit.sign());
        self.reason[variable] = reason;
        self.pos[variable] = self.trail.len();
        self.trail.push(lit);
    }

    fn undo(&mut self, len: usize) {
        for lit in self.trail.drain(len..) {
            self.value[lit.var().index()] = None;
            self.reason[lit.var().index()] = None;
        }
    }

    fn propagate(&mut self) -> Propagation {
        loop {
            let mut changed = false;
            let mut all_satisfied = true;
            for clause_index in 0..self.clauses.len() {
                let mut satisfied = false;
                let mut unassigned = 0;
                let mut last_unassigned = None;
                for &lit in &self.clauses[clause_index] {
                    match self.value(lit) {
                        Some(true) => {
                            satisfied = true;
                            break;
                        }
                        None => {
                            unassigned += 1;
                            last_unassigned = Some(lit);
                        }
                        Some(false) => {}
                    }
                }
                if satisfied {
                    continue;
                }
                all_satisfied = false;
                match unassigned {
                    0 => {
                        self.counts.conflicts += 1;
                        return Propagation::Conflict(clause_index);
                    }
                    1 => {
                        self.assign(last_unassigned.expect("one unassigned literal"), Some(clause_index));
                        self.counts.propagations += 1;
                        changed = true;
                    }
                    _ => {}
                }
            }
            if all_satisfied {
                return Propagation::AllSatisfied;
            }
            if !changed {
                return Propagation::Undecided;
            }
        }
    }

    /// Resolve a conflict backwards through reason clauses until only branch
    /// literals (decisions or flipped decisions) remain.
    fn leaf_clause(&mut self, conflict: usize) -> (Clause, u64) {
        let mut clause: Clause = self.clauses[conflict].iter().copied().collect();
        self.counts.input_leaves += 1;
        let mut steps = 0;
        loop {
            debug_assert!(clause.iter().all(|&lit| self.value(lit) == Some(false)));
            let pick = clause
                .iter()
                .copied()
                .filter(|lit| self.reason[lit.var().index()].is_some())
                .max_by_key(|lit| self.pos[lit.var().index()]);
            let Some(negated_pivot) = pick else { break };
            let reason = self.reason[negated_pivot.var().index()].expect("reason exists");
            let pivot = !negated_pivot;
            let reason_clause: Clause = self.clauses[reason].iter().copied().collect();
            assert!(reason_clause.contains(&pivot) && clause.contains(&negated_pivot));
            clause.remove(&negated_pivot);
            for &lit in &reason_clause {
                if lit != pivot {
                    assert!(!clause.contains(&!lit), "tautology");
                    clause.insert(lit);
                }
            }
            steps += 1;
            if self.trace {
                let reason_text: Vec<String> = self.clauses[reason].iter().map(|&lit| (self.names)(lit)).collect();
                writeln!(
                    self.out,
                    "      step {steps}: on {} with [{}] -> {}",
                    (self.names)(pivot),
                    reason_text.join(" ∨ "),
                    self.show(&clause)
                )
                .expect("cannot write trace");
            }
            self.counts.resolutions += 1;
            self.counts.input_leaves += 1;
        }
        self.counts.leaves_chain.push(steps);
        (clause, steps)
    }

    fn show(&self, clause: &Clause) -> String {
        if clause.is_empty() {
            return "□ (empty)".into();
        }
        clause.iter().map(|&lit| (self.names)(lit)).collect::<Vec<_>>().join(" ∨ ")
    }

    fn node(&mut self, depth: usize) -> SearchResult {
        let indent = "  ".repeat(depth);
        match self.propagate() {
            Propagation::Conflict(conflict) => {
                let input: Vec<String> = self.clauses[conflict].iter().map(|&lit| (self.names)(lit)).collect();
                let (clause, steps) = self.leaf_clause(conflict);
                if self.trace {
                    writeln!(self.out, "{indent}conflict in [{}] -> {}", input.join(" ∨ "), self.show(&clause)).expect("cannot write trace");
                }
                SearchResult::Unsat(clause, steps)
            }
            Propagation::AllSatisfied => SearchResult::Sat,
            Propagation::Undecided => {
                let variable = self.value.iter().position(Option::is_none).expect("an unassigned variable");
                self.counts.decisions += 1;
                let negative = Var(variable as u32).neg_lit();
                let trail_len = self.trail.len();
                if self.trace {
                    writeln!(self.out, "{indent}branch {}", (self.names)(negative)).expect("cannot write trace");
                }
                self.assign(negative, None);
                let negative_result = self.node(depth + 1);
                self.undo(trail_len);
                let (negative_clause, negative_steps) = match negative_result {
                    SearchResult::Sat => return SearchResult::Sat,
                    SearchResult::Unsat(clause, steps) => (clause, steps),
                };

                let positive = !negative;
                if self.trace {
                    writeln!(self.out, "{indent}branch {}", (self.names)(positive)).expect("cannot write trace");
                }
                self.assign(positive, None);
                let positive_result = self.node(depth + 1);
                self.undo(trail_len);
                let (positive_clause, positive_steps) = match positive_result {
                    SearchResult::Sat => return SearchResult::Sat,
                    SearchResult::Unsat(clause, steps) => (clause, steps),
                };

                let (resolvent, steps) = if !negative_clause.contains(&positive) {
                    self.counts.shortcut += 1;
                    (negative_clause, negative_steps)
                } else if !positive_clause.contains(&negative) {
                    self.counts.shortcut += 1;
                    (positive_clause, positive_steps)
                } else {
                    assert!(negative_clause.contains(&positive) && positive_clause.contains(&negative));
                    let mut resolvent: Clause = negative_clause.iter().copied().filter(|&lit| lit != positive).collect();
                    for &lit in &positive_clause {
                        if lit != negative {
                            assert!(!resolvent.contains(&!lit), "tautology at internal node");
                            resolvent.insert(lit);
                        }
                    }
                    self.counts.resolutions += 1;
                    (resolvent, negative_steps + positive_steps + 1)
                };
                if self.trace {
                    writeln!(self.out, "{indent}=> {}", self.show(&resolvent)).expect("cannot write trace");
                }
                SearchResult::Unsat(resolvent, steps)
            }
        }
    }
}

/// Analyse a CNF without producing a trace.
pub fn analyse(cnf: &Cnf) -> Summary {
    let mut sink = io::sink();
    write_run(&mut sink, "", cnf, false, &|lit| lit.to_dimacs().to_string())
}

/// Run the reconstructed DPLL search, optionally write its trace, and always
/// write the final Markdown table row in the same format as the episode tool.
pub fn write_run(out: &mut dyn Write, name: &str, cnf: &Cnf, trace: bool, names: &dyn Fn(Lit) -> String) -> Summary {
    let clauses = cnf.clauses.iter().filter_map(|clause| normalise_clause(clause)).collect();
    let mut dpll = Dpll {
        clauses,
        value: vec![None; cnf.num_vars],
        reason: vec![None; cnf.num_vars],
        pos: vec![0; cnf.num_vars],
        trail: Vec::new(),
        counts: Counts::default(),
        trace,
        names,
        out,
    };
    if trace {
        writeln!(dpll.out, "### trace: {name}").expect("cannot write trace");
    }
    let result = dpll.node(0);
    let mut reference_stats = Stats::default();
    let reference_result = reference::solve_with_stats(cnf, &mut reference_stats);
    let matches_reference = reference_stats.decisions == dpll.counts.decisions
        && reference_stats.propagations == dpll.counts.propagations
        && reference_stats.conflicts == dpll.counts.conflicts;
    let (satisfiable, root_steps, result_text) = match &result {
        SearchResult::Sat => (true, 0, "SAT".to_string()),
        SearchResult::Unsat(clause, steps) => {
            assert!(clause.is_empty(), "root clause not empty");
            (false, *steps, format!("UNSAT (empty clause, {steps} resolution steps in the refutation)"))
        }
    };
    assert_eq!(reference_result.is_some(), satisfiable);
    let longest_leaf_chain = dpll.counts.leaves_chain.iter().max().copied().unwrap_or(0);
    writeln!(
        dpll.out,
        "| {name} | {} | {} | {result_text} | {} | {} | {} | {} | {} | {} | {} | {} |",
        cnf.num_vars,
        cnf.clauses.len(),
        dpll.counts.decisions,
        dpll.counts.propagations,
        dpll.counts.conflicts,
        if matches_reference { "same" } else { "DIFFERENT" },
        dpll.counts.resolutions,
        dpll.counts.input_leaves,
        dpll.counts.shortcut,
        longest_leaf_chain
    )
    .expect("cannot write result");
    Summary {
        satisfiable,
        decisions: dpll.counts.decisions,
        propagations: dpll.counts.propagations,
        conflicts: dpll.counts.conflicts,
        resolution_steps: root_steps,
        total_resolution_steps: dpll.counts.resolutions,
        input_leaves: dpll.counts.input_leaves,
        shortcuts: dpll.counts.shortcut,
        longest_leaf_chain,
        matches_reference,
    }
}
