//! Running oxisat under a limit, and a tiny command-line parser.
//!
//! oxisat's `Solver` has no conflict or time budget. The decision heuristic,
//! however, is a type parameter, and the solver asks it for the next decision
//! variable; answering "none left" ends the search with `Sat`. [`Budgeted`]
//! wraps any [`BranchHeuristic`], forwards every call to it unchanged (so the
//! search is exactly that of the wrapped heuristic), counts conflicts, and
//! once the budget is spent answers "none left". The caller then sees that the
//! budget was exhausted and reports the run as aborted instead of SAT.
//!
//! [`run_with_timeout`] covers computations that cannot be interrupted at all,
//! such as `oxisat::reference::solve`: it runs them on a separate thread and
//! stops waiting after the time limit. The thread is left running; binaries
//! end with [`finish`], which exits the process.

use oxisat::branch::PickContext;
use oxisat::{
    ActivityReduction, BranchHeuristic, Cnf, LBool, Luby, ReductionPolicy, RestartPolicy, SolveResult, Solver, SolverOptions, Stats, Var, Vsids,
    check_model,
};
use std::cell::Cell;
use std::sync::mpsc;
use std::time::{Duration, Instant};

/// A conflict and time budget for one solver. `None` means unlimited.
#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub struct Budget {
    pub conflicts: Option<u64>,
    pub seconds: Option<f64>,
}

impl Budget {
    pub const UNLIMITED: Budget = Budget {
        conflicts: None,
        seconds: None,
    };

    pub fn conflicts(n: u64) -> Budget {
        Budget {
            conflicts: Some(n),
            seconds: None,
        }
    }

    pub fn seconds(s: f64) -> Budget {
        Budget {
            conflicts: None,
            seconds: Some(s),
        }
    }
}

thread_local! {
    /// The budget handed to the next `Budgeted::from_options` on this thread.
    static NEXT_BUDGET: Cell<Budget> = const { Cell::new(Budget::UNLIMITED) };
}

/// A [`BranchHeuristic`] that behaves exactly like `B` until a budget is spent,
/// then reports that no decision variable is left.
#[derive(Clone, Debug)]
pub struct Budgeted<B> {
    inner: B,
    budget: Budget,
    start: Option<Instant>,
    conflicts: u64,
    exhausted: bool,
}

impl<B> Budgeted<B> {
    /// The wrapped heuristic.
    pub fn inner(&self) -> &B {
        &self.inner
    }

    /// Whether the budget ran out (the last `Sat` answer is then not a model).
    pub fn exhausted(&self) -> bool {
        self.exhausted
    }
}

impl<B: BranchHeuristic> BranchHeuristic for Budgeted<B> {
    fn from_options(opts: &SolverOptions) -> Self {
        Budgeted {
            inner: B::from_options(opts),
            budget: NEXT_BUDGET.get(),
            start: None,
            conflicts: 0,
            exhausted: false,
        }
    }

    fn new_var(&mut self, v: Var, decision: bool, seed: &mut f64) {
        self.inner.new_var(v, decision, seed);
    }

    fn bump(&mut self, v: Var) {
        self.inner.bump(v);
    }

    fn conflict_done(&mut self, assigns: &[LBool]) {
        self.inner.conflict_done(assigns);
        self.conflicts += 1;
        if self.budget.conflicts.is_some_and(|max| self.conflicts >= max) {
            self.exhausted = true;
        }
        if self.conflicts.is_multiple_of(256)
            && let (Some(max), Some(start)) = (self.budget.seconds, self.start)
            && start.elapsed().as_secs_f64() >= max
        {
            self.exhausted = true;
        }
    }

    fn unassign(&mut self, v: Var, decision: &[bool]) {
        self.inner.unassign(v, decision);
    }

    fn pick(&mut self, ctx: PickContext<'_>) -> Option<Var> {
        self.start.get_or_insert_with(Instant::now);
        if self.exhausted {
            return None;
        }
        self.inner.pick(ctx)
    }

    fn rebuild(&mut self, assigns: &[LBool], decision: &[bool]) {
        self.inner.rebuild(assigns, decision);
    }
}

/// A solver with the components `B`, `R`, `D` (the heuristic wrapped in
/// [`Budgeted`]) that stops after `budget`.
pub fn budgeted_solver<B: BranchHeuristic, R: RestartPolicy, D: ReductionPolicy>(opts: SolverOptions, budget: Budget) -> Solver<Budgeted<B>, R, D> {
    NEXT_BUDGET.set(budget);
    let s = Solver::<Budgeted<B>, R, D>::with_components(opts);
    NEXT_BUDGET.set(Budget::UNLIMITED);
    s
}

/// The answer of a limited run.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Outcome {
    /// A model, checked against the formula.
    Sat(Vec<bool>),
    Unsat,
    /// The budget ran out first.
    Aborted,
}

impl Outcome {
    pub fn label(&self) -> &'static str {
        match self {
            Outcome::Sat(_) => "SAT",
            Outcome::Unsat => "UNSAT",
            Outcome::Aborted => "aborted",
        }
    }

    pub fn is_sat(&self) -> bool {
        matches!(self, Outcome::Sat(_))
    }
}

/// One limited run: the answer, oxisat's statistics and the wall-clock time.
#[derive(Clone, Debug)]
pub struct Run {
    pub outcome: Outcome,
    pub stats: Stats,
    pub secs: f64,
}

/// Solve the solver's current clauses (already loaded) and classify the answer.
pub fn finish_run<B: BranchHeuristic, R: RestartPolicy, D: ReductionPolicy>(s: &mut Solver<Budgeted<B>, R, D>, cnf: &Cnf, start: Instant) -> Run {
    let result = s.solve();
    let secs = start.elapsed().as_secs_f64();
    let outcome = match result {
        _ if s.branch_heuristic().exhausted() => Outcome::Aborted,
        SolveResult::Unsat => Outcome::Unsat,
        SolveResult::Sat => {
            let m = encode::model_bools(s);
            assert!(check_model(cnf, &m).is_ok(), "oxisat returned a non-model");
            Outcome::Sat(m)
        }
    };
    Run {
        outcome,
        stats: *s.stats(),
        secs,
    }
}

/// Solve `cnf` with the components `B`, `R`, `D` and `opts`, within `budget`.
/// The time includes loading the clauses.
pub fn run_with<B: BranchHeuristic, R: RestartPolicy, D: ReductionPolicy>(cnf: &Cnf, opts: SolverOptions, budget: Budget) -> Run {
    let start = Instant::now();
    let mut s = budgeted_solver::<B, R, D>(opts, budget);
    encode::load(&mut s, cnf);
    finish_run(&mut s, cnf, start)
}

/// [`run_with`] with MiniSat's components (VSIDS, Luby restarts, activity-based reduction).
pub fn run_default(cnf: &Cnf, opts: SolverOptions, budget: Budget) -> Run {
    run_with::<Vsids, Luby, ActivityReduction>(cnf, opts, budget)
}

/// Run `f` on another thread and wait at most `seconds` for it. Returns its
/// result with the elapsed seconds, or `None` if the time ran out (the thread
/// keeps running in the background; [`finish`] ends the process).
pub fn run_with_timeout<T: Send + 'static>(seconds: f64, f: impl FnOnce() -> T + Send + 'static) -> Option<(T, f64)> {
    let (tx, rx) = mpsc::channel();
    let start = Instant::now();
    std::thread::spawn(move || {
        let value = f();
        let _ = tx.send(value);
    });
    rx.recv_timeout(Duration::from_secs_f64(seconds))
        .ok()
        .map(|v| (v, start.elapsed().as_secs_f64()))
}

/// Flush stdout and exit, abandoning any computation left running by [`run_with_timeout`].
pub fn finish() -> ! {
    use std::io::Write as _;
    let _ = std::io::stdout().flush();
    std::process::exit(0)
}

/// Command-line arguments: positional words and `--name value` options.
#[derive(Clone, Debug, Default)]
pub struct Args {
    pub positional: Vec<String>,
    options: Vec<(String, String)>,
}

impl Args {
    /// Parse `std::env::args()` (skipping the program name).
    pub fn parse() -> Args {
        Args::from_words(std::env::args().skip(1))
    }

    pub fn from_words(args: impl IntoIterator<Item = String>) -> Args {
        let mut out = Args::default();
        let mut it = args.into_iter();
        while let Some(a) = it.next() {
            if let Some(name) = a.strip_prefix("--") {
                let value = it.next().unwrap_or_else(|| panic!("--{name} needs a value"));
                out.options.push((name.to_string(), value));
            } else {
                out.positional.push(a);
            }
        }
        out
    }

    fn get(&self, name: &str) -> Option<&str> {
        self.options.iter().rev().find(|(n, _)| n == name).map(|(_, v)| v.as_str())
    }

    /// `--name <text>`, if given.
    pub fn string(&self, name: &str) -> Option<String> {
        self.get(name).map(str::to_string)
    }

    /// `--name <f64>`, or `default`.
    pub fn f64(&self, name: &str, default: f64) -> f64 {
        self.get(name)
            .map_or(default, |v| v.parse().unwrap_or_else(|_| panic!("--{name}: not a number: {v}")))
    }

    /// `--name <u64>`, or `default`.
    pub fn u64(&self, name: &str, default: u64) -> u64 {
        self.get(name)
            .map_or(default, |v| v.parse().unwrap_or_else(|_| panic!("--{name}: not an integer: {v}")))
    }

    /// Whether the positional word `word` was given.
    pub fn has(&self, word: &str) -> bool {
        self.positional.iter().any(|p| p == word)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use encode::{ramsey, schur};

    #[test]
    fn budget_stops_the_search_and_is_reported() {
        // Schur 4 colours, n = 45 needs millions of conflicts: 500 are not enough.
        let cnf = schur::schur(45, 4);
        let run = run_default(&cnf, SolverOptions::default(), Budget::conflicts(500));
        assert_eq!(run.outcome, Outcome::Aborted);
        assert_eq!(run.stats.conflicts, 500);
    }

    #[test]
    fn the_wrapper_does_not_change_the_search() {
        let cnf = schur::schur(14, 3);
        let wrapped = run_default(&cnf, SolverOptions::default(), Budget::UNLIMITED);
        let mut plain = encode::solver_for(&cnf);
        assert_eq!(plain.solve(), SolveResult::Unsat);
        assert_eq!(wrapped.outcome, Outcome::Unsat);
        assert_eq!(wrapped.stats.conflicts, plain.stats().conflicts);
        assert_eq!(wrapped.stats.decisions, plain.stats().decisions);
        let r = ramsey::ramsey(5, 3);
        assert!(run_default(&r, SolverOptions::default(), Budget::conflicts(10_000)).outcome.is_sat());
    }

    #[test]
    fn timeout_returns_none_for_slow_work() {
        assert!(run_with_timeout(0.05, || std::thread::sleep(Duration::from_secs(5))).is_none());
        assert_eq!(run_with_timeout(5.0, || 7).map(|(v, _)| v), Some(7));
    }

    #[test]
    fn args() {
        let a = Args::from_words(["trace".to_string(), "--seconds".into(), "2.5".into()]);
        assert!(a.has("trace"));
        assert_eq!(a.f64("seconds", 1.0), 2.5);
        assert_eq!(a.u64("conflicts", 9), 9);
    }
}
