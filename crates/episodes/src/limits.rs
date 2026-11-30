//! Running oxisat under a limit, and a tiny command-line parser.
//!
//! oxisat's [`Solver::solve_limited`] is `solve_with` under a conflict budget
//! ([`Solver::set_conflict_budget`]) and an interrupt flag that another thread
//! can raise ([`Solver::interrupt_handle`]); it returns `None` when a limit
//! stopped the search. [`solve_within`] sets the conflict budget, and for a
//! time limit starts a timer thread that raises the flag when the time is up.
//! Without a budget the search is exactly that of `solve`. As in MiniSat, the
//! limits are checked before each decision and after each restart, so a run
//! stopped by the conflict budget may have made a few conflicts more than the
//! budget.
//!
//! [`run_with_timeout`] covers computations that cannot be interrupted at all,
//! such as `oxisat::reference::solve`: it runs them on a separate thread and
//! stops waiting after the time limit. The thread is left running; binaries
//! end with [`finish`], which exits the process.

use oxisat::{
    ActivityReduction, BranchHeuristic, Cnf, Luby, ReductionPolicy, RestartPolicy, SolveResult, Solver, SolverOptions, Stats, Vsids, check_model,
};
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

/// Solve the solver's clauses within `budget`: `Some(result)`, or `None` if
/// the budget ran out first. The conflict budget counts from the start of this
/// call; the time limit is a timer thread that raises the solver's interrupt
/// flag. The solver is left without a budget and with the flag lowered.
pub fn solve_within<B: BranchHeuristic, R: RestartPolicy, D: ReductionPolicy>(s: &mut Solver<B, R, D>, budget: Budget) -> Option<SolveResult> {
    s.set_conflict_budget(budget.conflicts);
    let result = match budget.seconds {
        None => s.solve_limited(&[]),
        Some(seconds) => {
            let handle = s.interrupt_handle();
            let (done, stop) = mpsc::channel::<()>();
            let timer = std::thread::spawn(move || {
                if stop.recv_timeout(Duration::from_secs_f64(seconds)) == Err(mpsc::RecvTimeoutError::Timeout) {
                    handle.interrupt();
                }
            });
            let result = s.solve_limited(&[]);
            let _ = done.send(());
            timer.join().expect("the timer thread panicked");
            s.clear_interrupt();
            result
        }
    };
    s.budget_off();
    result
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

/// Solve `cnf` with the components `B`, `R`, `D` and `opts`, within `budget`.
/// The time includes loading the clauses; the time limit counts from the start
/// of the search.
pub fn run_with<B: BranchHeuristic, R: RestartPolicy, D: ReductionPolicy>(cnf: &Cnf, opts: SolverOptions, budget: Budget) -> Run {
    let start = Instant::now();
    let mut s = Solver::<B, R, D>::with_components(opts);
    encode::load(&mut s, cnf);
    let result = solve_within(&mut s, budget);
    let secs = start.elapsed().as_secs_f64();
    let outcome = match result {
        None => Outcome::Aborted,
        Some(SolveResult::Unsat) => Outcome::Unsat,
        Some(SolveResult::Sat) => {
            let m = encode::model_bools(&s);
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
        // Checked before decisions and at restarts: a few conflicts over the budget at most.
        assert!((500..520).contains(&run.stats.conflicts), "{}", run.stats.conflicts);
    }

    #[test]
    fn time_limit_stops_the_search_and_the_solver_goes_on() {
        let cnf = schur::schur(45, 4);
        let start = Instant::now();
        let run = run_default(&cnf, SolverOptions::default(), Budget::seconds(0.2));
        assert_eq!(run.outcome, Outcome::Aborted);
        assert!(start.elapsed().as_secs_f64() < 2.0);
        assert!(run.stats.conflicts > 0);
        // The solver is left with no budget and the interrupt flag lowered.
        let mut s = encode::solver_for(&cnf);
        let budget = Budget {
            conflicts: Some(1_000_000_000),
            seconds: Some(0.1),
        };
        assert_eq!(solve_within(&mut s, budget), None);
        assert_eq!(s.conflict_budget(), None);
        assert!(!s.interrupt_handle().is_interrupted());
        assert!(s.okay());
    }

    #[test]
    fn no_budget_does_not_change_the_search() {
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
