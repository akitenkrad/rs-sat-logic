#!/bin/bash
# Sequential (isolated) measurements after the parallel exploratory runs.
cd "$(dirname "$0")"
G=../goal/cnf; D=/Users/akitenkrad/Documents/workspace/rust/rs-oxisat/bench/drat-trim/drat-trim
python3 bench.py runs/step4.tsv cdcl 'cdcl-static=cdcl::--no-vsids' > /dev/null
printf 'full 0\nfull 1\nfull 2\nfull 3\nfull 4\nstatic 0 --no-vsids\nstatic-nophase 0 --no-vsids --no-phase\n' > runs/iso.cfg
PAR=1 ./ablate2.sh runs/iso-445.tsv runs/iso.cfg
ONLY=schur-4-45 python3 bench.py runs/iso-steps-445.tsv dpll2wl cdcl_basic > /dev/null
for f in schur-3-14 vdw-2-4-35 schur-4-45 ramsey-4-4-18; do
  for cfg in "default:" "static:--no-vsids"; do
    name=${cfg%%:*}; args=${cfg#*:}
    out=$(perl -e 'alarm 600; exec @ARGV' target/release/cdcl $G/$f.cnf $args --proof proofs/$f.$name.bdrat --binary | grep -E "^s|time")
    echo "$f $name solver: $(echo $out)"
    echo "$out" | grep -q UNSAT || continue
    echo "  size: $(stat -f %z proofs/$f.$name.bdrat) bytes (binary)"
    echo "  rup_check: $(target/release/rup_check $G/$f.cnf proofs/$f.$name.bdrat | grep -E '^s|time' | tr '\n' ' ')"
    s=$(perl -MTime::HiRes=time -e 'print time'); r=$($D $G/$f.cnf proofs/$f.$name.bdrat | tr -d '\r' | grep -E '^s |lemmas in core'| tr '\n' ' '); e=$(perl -MTime::HiRes=time -e 'print time')
    echo "  drat-trim: $r wall $(perl -e "printf '%.1f', $e-$s") s"
  done
done > runs/proofs-all.txt 2>&1
