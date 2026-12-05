//! Shared helpers for the episode binaries (`src/bin/epNN.rs`): output paths,
//! timing, Markdown tables, the knights-and-knaves puzzles of episodes 1–2,
//! running oxisat under a conflict or time limit ([`limits`]), and the
//! self-made decision heuristic of episode 9 ([`static_order`]).

pub mod core;
pub mod dpll_tree;
pub mod knights;
pub mod limits;
pub mod static_order;

use std::path::PathBuf;
use std::time::Instant;

/// The workspace's `out/` directory (git-ignored), created if missing.
pub fn out_dir() -> PathBuf {
    let dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../out");
    std::fs::create_dir_all(&dir).expect("cannot create out/");
    dir.canonicalize().expect("cannot resolve out/")
}

/// The path of `name` inside [`out_dir`].
pub fn out_path(name: &str) -> PathBuf {
    out_dir().join(name)
}

/// Run `f` and return its result with the elapsed wall-clock seconds.
pub fn timed<T>(f: impl FnOnce() -> T) -> (T, f64) {
    let start = Instant::now();
    let value = f();
    (value, start.elapsed().as_secs_f64())
}

/// Print pre-formatted text (a board, a tree) as a Markdown code block.
pub fn code_block(text: &str) {
    println!("```\n{}\n```", text.trim_end());
}

/// Print a section heading.
pub fn heading(title: &str) {
    println!("\n## {title}\n");
}

/// Print a Markdown table; numeric-looking columns are right-aligned.
pub fn print_table(headers: &[&str], rows: &[Vec<String>]) {
    let widths: Vec<usize> = (0..headers.len())
        .map(|i| {
            rows.iter()
                .map(|r| r[i].chars().count())
                .chain([headers[i].chars().count(), 3])
                .max()
                .unwrap()
        })
        .collect();
    let numeric: Vec<bool> = (0..headers.len())
        .map(|i| rows.iter().any(|r| looks_numeric(&r[i])) && rows.iter().all(|r| looks_numeric(&r[i]) || r[i] == "-" || r[i].starts_with("> ")))
        .collect();
    let line = |cells: Vec<String>| {
        let padded: Vec<String> = cells
            .iter()
            .enumerate()
            .map(|(i, c)| {
                let pad = widths[i] - c.chars().count();
                if numeric[i] {
                    format!("{}{c}", " ".repeat(pad))
                } else {
                    format!("{c}{}", " ".repeat(pad))
                }
            })
            .collect();
        println!("| {} |", padded.join(" | "));
    };
    line(headers.iter().map(|h| h.to_string()).collect());
    let rule: Vec<String> = (0..headers.len())
        .map(|i| {
            let dashes = "-".repeat(widths[i]);
            if numeric[i] { format!("{}:", &dashes[1..]) } else { dashes }
        })
        .collect();
    println!("| {} |", rule.join(" | "));
    for r in rows {
        line(r.clone());
    }
}

/// Conflicts, decisions and propagations of an oxisat run, grouped for a table.
pub fn stats_cells(s: &oxisat::Stats) -> Vec<String> {
    vec![group(s.conflicts as u128), group(s.decisions as u128), group(s.propagations as u128)]
}

/// Seconds with three decimals.
pub fn secs(t: f64) -> String {
    format!("{t:.3}")
}

/// The path of a file under the workspace's `data/` directory.
pub fn data_path(rel: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../data").join(rel)
}

fn looks_numeric(s: &str) -> bool {
    !s.is_empty() && s.chars().all(|c| c.is_ascii_digit() || ",.-+e×^ s".contains(c)) && s.chars().any(|c| c.is_ascii_digit())
}

/// `1234567` → `1,234,567`.
pub fn group(n: u128) -> String {
    let digits = n.to_string();
    let mut out = String::new();
    for (i, ch) in digits.chars().enumerate() {
        if i > 0 && (digits.len() - i).is_multiple_of(3) {
            out.push(',');
        }
        out.push(ch);
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn grouping() {
        assert_eq!(group(0), "0");
        assert_eq!(group(999), "999");
        assert_eq!(group(4_782_969), "4,782,969");
    }
}
