#!/bin/bash
# sloop secs "n r" ...  seeded F2 searches round robin
secs=$1; shift; s=1
while true; do for tgt in "$@"; do read n r <<< "$tgt"; f=ts_out/f3p${n}_r${r}.json; [ -f $f ] && continue
  SEED=ts_out/seed_f3p$n.pts ./ts2s 3 $n $r $RANDOM$s $f $secs >> runs/seed_f3p${n}_r${r}.log 2>&1 && { echo FOUND >> runs/seed_f3p${n}_r${r}.log; cp $f schemes/; }
  s=$((s+1)); done; done
