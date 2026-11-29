//! Command-line front end for every solver in the crate.
//!
//! usage: solve FILE.cnf [--algo dpll|dpll2wl|cdcl-basic|cdcl]
//!              [--no-vsids] [--no-phase] [--no-restart] [--no-delete] [--no-minimize]
//!              [--luby-unit N] [--seed N] [--proof FILE] [--binary]
//!              [--max-decisions N] [--max-conflicts N] [--max-seconds S] [--progress]
//!
//! The CDCL flags apply to `cdcl`; `--proof` to `cdcl` and `cdcl-basic`;
//! `--max-decisions` and `--progress` to `dpll` and `dpll2wl`; `--max-conflicts`
//! to the CDCL solvers; `--max-seconds` to all. Output follows the SAT competition style
//! (`s SATISFIABLE` / `s UNSATISFIABLE` / `s UNKNOWN`), with statistics as
//! `c` lines; a found model is checked against the CNF.

use sat_core::{parse_dimacs, report};
use solvers::{Drat, Limits, Outcome, Stats, cdcl, cdcl_basic, dpll, dpll2wl};
use std::fs::File;
use std::io::BufWriter;
use std::process::exit;
use std::time::Instant;

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let Some(path) = args.get(1).filter(|a| !a.starts_with("--")) else {
        eprintln!("usage: solve FILE.cnf [--algo dpll|dpll2wl|cdcl-basic|cdcl] [options]");
        exit(2);
    };
    let has = |flag: &str| args.iter().any(|a| a == flag);
    let value_of = |flag: &str| -> Option<String> {
        let i = args.iter().position(|a| a == flag)?;
        match args.get(i + 1) {
            Some(v) => Some(v.clone()),
            None => {
                eprintln!("{flag} needs a value");
                exit(2);
            }
        }
    };
    let number = |flag: &str, default: u64| -> u64 {
        value_of(flag).map_or(default, |s| {
            s.parse().unwrap_or_else(|_| {
                eprintln!("{flag}: not a number: {s}");
                exit(2)
            })
        })
    };

    let algo = value_of("--algo").unwrap_or_else(|| "cdcl".into());
    let options = cdcl::Options {
        vsids: !has("--no-vsids"),
        phase_saving: !has("--no-phase"),
        restarts: !has("--no-restart"),
        deletion: !has("--no-delete"),
        minimize: !has("--no-minimize"),
        luby_unit: number("--luby-unit", 100),
        seed: number("--seed", 0),
    };
    let limits = Limits {
        max_decisions: number("--max-decisions", u64::MAX),
        max_conflicts: number("--max-conflicts", u64::MAX),
        max_seconds: value_of("--max-seconds").map_or(f64::INFINITY, |s| s.parse().unwrap_or(f64::INFINITY)),
        progress: has("--progress"),
    };

    let cnf = parse_dimacs(path);
    let mut proof_file = value_of("--proof").map(|p| {
        let file = File::create(&p).unwrap_or_else(|e| {
            eprintln!("cannot create {p}: {e}");
            exit(2)
        });
        BufWriter::with_capacity(1 << 20, file)
    });
    let mut drat = proof_file.as_mut().map(|f| Drat::new(f, has("--binary")));

    let start = Instant::now();
    let (outcome, stats): (Outcome, Stats) = match algo.as_str() {
        "dpll" => dpll::solve(&cnf, &limits),
        "dpll2wl" => dpll2wl::solve(&cnf, &limits),
        "cdcl-basic" => cdcl_basic::solve_limited(&cnf, drat.as_mut(), &limits),
        "cdcl" => cdcl::solve_limited(&cnf, &options, drat.as_mut(), &limits),
        other => {
            eprintln!("unknown --algo {other}");
            exit(2);
        }
    };
    let secs = start.elapsed().as_secs_f64();
    if let Some(d) = drat
        && let Err(e) = d.finish()
    {
        eprintln!("error writing the proof: {e}");
        exit(1);
    }
    let named = stats.named();
    match outcome {
        Outcome::Sat(model) => report(&cnf, Some(model), secs, &named),
        Outcome::Unsat => report(&cnf, None, secs, &named),
        Outcome::Unknown => {
            for (name, value) in &named {
                println!("c {name}: {value}");
            }
            println!("c time: {secs:.3} s");
            println!("s UNKNOWN");
        }
    }
}
