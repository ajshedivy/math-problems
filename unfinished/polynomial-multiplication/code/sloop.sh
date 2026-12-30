#!/bin/bash
# sloop secs "n r" ...  seeded F2 searches round robin
secs=$1; shift; s=1
while true; do for tgt in "$@"; do read n r <<< "$tgt"; f=ts_out/f2p${n}_r${r}.json; [ -f $f ] && continue
  B=./ts2s; [ $n -ge 12 ] && B=./ts2s3; [ $n -ge 14 ] && B=./ts2s4; SEED=ts_out/seed_f2p$n.pts $B 2 $n $r $RANDOM$s $f $secs >> runs/seed_f2p${n}_r${r}.log 2>&1 && { echo FOUND >> runs/seed_f2p${n}_r${r}.log; cp $f schemes/; }
  s=$((s+1)); done; done
