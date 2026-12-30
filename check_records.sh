#!/bin/bash
# Re-check every record object from its file alone. Needs g++, python3 and gcc. About 5 minutes on 4 cores.
# usage: ./check_records.sh [graphs|designs|codes]   (default: all three)
cd "$(dirname "$0")" || exit 1
W=$(mktemp -d); trap 'rm -rf "$W"' EXIT
J=$(nproc 2>/dev/null || sysctl -n hw.ncpu); what=${1:-all}; bad=0
if [[ $what == all || $what == graphs ]]; then
  echo "Graphs: size, no triangle, no 4-cycle"
  for f in records/girth-five-graphs/graphs/n*_e*.txt; do
    b=$(basename "$f" .txt); n=${b%%_*}; n=${n#n}; e=${b##*_e}; echo "$f $n $e"
  done > "$W/g"; echo "records/girth-five-graphs/graphs/k12_n202.txt 202 1212" >> "$W/g"
  python3 scripts/check_graphs.py < "$W/g" || bad=1
fi
if [[ $what == all || $what == designs ]]; then
  echo "Lottery and covering designs: every possible draw"
  g++ -O2 -o "$W/fverify" records/covering-designs/code/fverify.cpp || exit 1
  for f in records/covering-designs/designs/L_*.txt; do IFS=_ read -r _ v k t m s < <(basename "$f" .txt); echo "$v $k $t $m $f $s"; done > "$W/d"
  for f in records/covering-designs/designs/C_*.txt; do IFS=_ read -r _ v k t s < <(basename "$f" .txt); echo "$v $k $t $t $f $s"; done >> "$W/d"
  xargs -P "$J" -L1 bash -c 'r=$('"$W"'/fverify $0 $1 $2 $3 $4); [[ $r == "blocks $5 "*" unmet 0 VALID" ]] && echo "ok   $4" || echo "FAIL $4: $r"' < "$W/d" > "$W/r"
  grep FAIL "$W/r" && bad=1; echo "$(grep -c '^ok' "$W/r") of $(wc -l < "$W/d" | tr -d ' ') designs valid"
fi
if [[ $what == all || $what == codes ]]; then
  echo "Ternary codes: every codeword"
  gcc -O3 -march=native -o "$W/md" records/ternary-codes/check/ternary_72_15_34/mindist3.c || exit 1
  for f in records/ternary-codes/generators/ternary_*.txt; do
    want=$(basename "$f" .txt); want=${want##*_}; got=$("$W/md" "$f" | sed -n "s/^min distance=\([0-9]*\).*/\1/p")
    [[ $got == "$want" ]] && echo "ok   $f d=$got" || { echo "FAIL $f got '$got'"; bad=1; }
  done
fi
[[ $bad == 0 ]] && echo "All checks passed." || echo "Some checks failed."; exit $bad
