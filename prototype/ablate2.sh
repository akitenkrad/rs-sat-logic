#!/bin/bash
# usage: ablate.sh OUT.tsv [CONFIG_LIST] -- runs cdcl ablations on schur-4-45 (600 s limit), 4 in parallel
cd "$(dirname "$0")"
OUT=$1
one() {
  label=$1; seed=$2; shift 2
  out=$(perl -MTime::HiRes=time -e '$t=time; $p=fork; if(!$p){alarm 600; exec @ARGV} waitpid($p,0); printf STDERR "WALL %.2f\n", time-$t' \
        target/release/cdcl ../goal/cnf/schur-4-45.cnf --seed $seed "$@" 2>&1)
  res=$(echo "$out" | grep -oE "^s [A-Z]+" | cut -c3-); [ -z "$res" ] && res=TIMEOUT
  printf "%s\t%s\t%s\t%s\t%s\t%s\t%s\n" "$label" "$seed" "$res" \
    "$(echo "$out" | awk '/^WALL/{print $2}')" "$(echo "$out" | awk '/^c conflicts/{print $3}')" \
    "$(echo "$out" | awk '/^c restarts/{print $3}')" "$(echo "$out" | awk '/^c deleted/{print $3}')"
}
export -f one
if [ -n "$2" ]; then cat "$2"; else
for s in 0 1 2 3 4; do echo "full $s"; done
for s in 0 1 2; do echo "no-restart $s --no-restart"; echo "no-delete $s --no-delete"; echo "no-phase $s --no-phase"; echo "no-minimize $s --no-minimize"; echo "no-restart+no-delete $s --no-restart --no-delete"; done
echo "no-vsids 0 --no-vsids"
echo "no-vsids+no-phase 0 --no-vsids --no-phase"
echo "only-vsids(no-restart,no-delete,no-phase,no-min) 0 --no-restart --no-delete --no-phase --no-minimize"
fi | xargs -P ${PAR:-4} -L 1 bash -c 'one "$@"' _ > "$OUT"
