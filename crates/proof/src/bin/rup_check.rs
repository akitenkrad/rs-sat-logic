//! usage: rup_check FILE.cnf PROOF [--ignore-deletions]
//!
//! Prints `s VERIFIED` (exit 0) or `s NOT VERIFIED` with the reason (exit 1).

use oxisat::dimacs;
use std::process::exit;
use std::time::Instant;

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() < 3 {
        eprintln!("usage: rup_check FILE.cnf PROOF [--ignore-deletions]");
        exit(2);
    }
    let ignore_deletions = args.iter().any(|a| a == "--ignore-deletions");
    let start = Instant::now();
    let text = std::fs::read_to_string(&args[1]).unwrap_or_else(|e| {
        eprintln!("cannot read {}: {e}", args[1]);
        exit(2)
    });
    let cnf = dimacs::parse_str(&text).unwrap_or_else(|e| {
        eprintln!("cannot parse {}: {e}", args[1]);
        exit(2)
    });
    let bytes = std::fs::read(&args[2]).unwrap_or_else(|e| {
        eprintln!("cannot read {}: {e}", args[2]);
        exit(2)
    });
    let r = proof::check_report(&cnf, &bytes, ignore_deletions);
    println!("c proof steps: {}", r.steps);
    println!("c lemmas checked: {}", r.lemmas_checked);
    println!(
        "c deletions applied: {} (ignored as top-level reasons: {})",
        r.deletions_applied, r.deletions_ignored
    );
    println!("c propagations: {}", r.propagations);
    println!("c time: {:.3} s", start.elapsed().as_secs_f64());
    match r.verdict {
        proof::Verdict::Verified => println!("s VERIFIED"),
        proof::Verdict::NotVerified { step, reason } => {
            println!("c step {step}: {reason}");
            println!("s NOT VERIFIED");
            exit(1);
        }
    }
}
