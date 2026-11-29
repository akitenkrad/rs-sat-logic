//! DRAT proofs from the CDCL solvers, checked by `proof::check` and, when it
//! is installed, by drat-trim; tampered proofs must be rejected.
//!
//! These tests live here because `episodes` is the only crate that depends
//! on both `solvers` and `proof`.

use encode::{schur, vdw};
use proof::{Verdict, check};
use sat_core::{Cnf, write_dimacs};
use solvers::{Drat, cdcl, cdcl_basic};
use std::path::Path;
use std::process::Command;

const DRAT_TRIM: &str = "/Users/akitenkrad/Documents/workspace/rust/rs-oxisat/bench/drat-trim/drat-trim";

#[derive(Clone, Copy, Debug)]
enum Solver {
    Basic,
    Cdcl,
}

/// Solve an UNSAT instance and return its proof.
fn proof_of(cnf: &Cnf, solver: Solver, binary: bool) -> Vec<u8> {
    let mut out = Vec::new();
    let mut drat = Drat::new(&mut out, binary);
    let model = match solver {
        Solver::Basic => cdcl_basic::solve(cnf, Some(&mut drat)).0,
        Solver::Cdcl => cdcl::solve(cnf, &cdcl::Options::default(), Some(&mut drat)).0,
    };
    assert!(model.is_none(), "instance must be UNSAT");
    drat.finish().unwrap();
    out
}

/// Random 3-SAT; seeds are scanned until an UNSAT instance appears.
fn random_unsat(n: usize, seed: u64) -> Cnf {
    let mut state = seed;
    loop {
        let mut next = |bound: usize| {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            (state % bound as u64) as usize
        };
        let m = (n as f64 * 4.4) as usize;
        let clauses: Vec<Vec<i32>> = (0..m)
            .map(|_| {
                let mut vs: Vec<usize> = Vec::new();
                while vs.len() < 3 {
                    let v = next(n) + 1;
                    if !vs.contains(&v) {
                        vs.push(v);
                    }
                }
                vs.iter().map(|&v| if next(2) == 0 { v as i32 } else { -(v as i32) }).collect()
            })
            .collect();
        let cnf = Cnf { num_vars: n, clauses };
        if solvers::solve(&cnf).is_none() {
            return cnf;
        }
    }
}

fn instances() -> Vec<(&'static str, Cnf)> {
    vec![
        ("schur-2-5", schur::schur(5, 2)),
        ("schur-3-14", schur::schur(14, 3)),
        ("vdw-2-4-35", vdw::vdw(35, 4)),
        ("php-7-6", solvers::instances::pigeonhole(7, 6)),
        ("ramsey-3-3-6", solvers::instances::ramsey(6, 3)),
        ("random-60", random_unsat(60, 1)),
        // Large enough for the CDCL solver to delete learnt clauses.
        ("random-130", random_unsat(130, 7)),
    ]
}

/// Run drat-trim if it is installed. Returns `None` when it is not.
fn drat_trim(name: &str, cnf: &Cnf, proof: &[u8]) -> Option<bool> {
    if !Path::new(DRAT_TRIM).exists() {
        return None;
    }
    let dir = std::env::temp_dir().join(format!("rs-sat-logic-drat-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let (cnf_path, proof_path) = (dir.join(format!("{name}.cnf")), dir.join(format!("{name}.drat")));
    write_dimacs(cnf, &cnf_path).unwrap();
    std::fs::write(&proof_path, proof).unwrap();
    let output = Command::new(DRAT_TRIM).arg(&cnf_path).arg(&proof_path).output().unwrap();
    std::fs::remove_file(&cnf_path).unwrap();
    std::fs::remove_file(&proof_path).unwrap();
    let text = String::from_utf8_lossy(&output.stdout);
    Some(text.lines().any(|l| l.trim() == "s VERIFIED"))
}

#[test]
fn proofs_are_verified() {
    let mut deletions_seen = false;
    for (name, cnf) in instances() {
        for solver in [Solver::Basic, Solver::Cdcl] {
            for binary in [false, true] {
                let proof = proof_of(&cnf, solver, binary);
                let label = format!("{name} {solver:?} binary={binary}");
                assert_eq!(check(&cnf, &proof, false), Verdict::Verified, "{label}");
                assert_eq!(check(&cnf, &proof, true), Verdict::Verified, "{label} ignoring deletions");
                if let Some(ok) = drat_trim(name, &cnf, &proof) {
                    assert!(ok, "drat-trim rejected {label}");
                }
                if !binary && proof.windows(2).any(|w| w == b"d ") {
                    deletions_seen = true;
                }
            }
        }
    }
    assert!(deletions_seen, "no proof exercised deletions");
}

/// Text proof → lines.
fn lines(proof: &[u8]) -> Vec<String> {
    String::from_utf8(proof.to_vec()).unwrap().lines().map(String::from).collect()
}

fn join(lines: &[String]) -> Vec<u8> {
    lines.iter().flat_map(|l| format!("{l}\n").into_bytes()).collect()
}

fn rejected(cnf: &Cnf, proof: &[u8]) -> bool {
    matches!(check(cnf, proof, false), Verdict::NotVerified { .. })
}

#[test]
fn tampered_proofs_are_rejected() {
    // Both instances contain the unit clause [1], so the lemma "-1" is false.
    for (name, cnf) in [("schur-3-14", schur::schur(14, 3)), ("vdw-2-4-35", vdw::vdw(35, 4))] {
        let text = proof_of(&cnf, Solver::Cdcl, false);
        let mut false_first = b"-1 0\n".to_vec();
        false_first.extend(&text);
        assert!(
            matches!(check(&cnf, &false_first, false), Verdict::NotVerified { step: 0, .. }),
            "{name}: prepended false lemma"
        );
        let binary = proof_of(&cnf, Solver::Cdcl, true);
        let mut false_first = vec![b'a', 3, 0]; // 3 = 2·1 + 1: the literal -1
        false_first.extend(&binary);
        assert!(rejected(&cnf, &false_first), "{name}: prepended false lemma (binary)");
        if let Some(ok) = drat_trim(name, &cnf, &false_first) {
            assert!(!ok, "{name}: drat-trim accepted a false lemma");
        }
    }

    let cnf = random_unsat(130, 7);
    let text = lines(&proof_of(&cnf, Solver::Cdcl, false));
    let binary = proof_of(&cnf, Solver::Cdcl, true);
    assert!(text.len() > 100);

    // Truncated end: only the first half of the steps.
    assert!(rejected(&cnf, &join(&text[..text.len() / 2])), "truncated text proof");
    // A text line cut in the middle (no terminating 0).
    let mut cut = join(&text[..text.len() / 2]);
    cut.extend(b"12 -7");
    assert!(rejected(&cnf, &cut), "text proof cut mid-line");

    // Binary truncated in the middle of a record. A 0 byte only ever ends a
    // record (literal numbers are at least 2 and their last byte is non-zero),
    // so the record boundaries are the positions just after each 0 byte.
    let boundaries: Vec<usize> = std::iter::once(0)
        .chain((0..binary.len()).filter(|&i| binary[i] == 0).map(|i| i + 1))
        .collect();
    let mid_record = |len: usize| boundaries.binary_search(&len).is_err();
    let mut cuts: Vec<usize> = (binary.len() - 64..binary.len()).filter(|&l| mid_record(l)).collect();
    cuts.extend(boundaries.iter().take(50).map(|&start| start + 2)); // marker + one byte
    for len in cuts {
        let verdict = check(&cnf, &binary[..len], false);
        assert!(
            matches!(&verdict, Verdict::NotVerified { reason, .. } if reason.contains("truncated")),
            "binary cut at {len}: {verdict:?}"
        );
    }

    // Removed prefix: the first half of the lemmas is gone.
    let added: Vec<usize> = (0..text.len()).filter(|&i| !text[i].starts_with('d')).collect();
    let rest = &text[added[added.len() / 2]..];
    assert!(rejected(&cnf, &join(rest)), "proof with its prefix removed");
}
