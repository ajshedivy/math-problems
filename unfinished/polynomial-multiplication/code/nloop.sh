#!/bin/bash
# nloop p n r secs : nonsymmetric search seeded from symmetric record
p=$1; n=$2; r=$3; secs=$4; s=1; f=ts_out/ns_f${p}p${n}_r${r}.json
while [ ! -f $f ]; do
  NONSYM=1 SEED=ts_out/seed_f${p}p$n.pts ./ts2n $p $n $r $RANDOM$s $f $secs >> runs/ns_f${p}p${n}_r${r}.log 2>&1 && { echo FOUND >> runs/ns_f${p}p${n}_r${r}.log; cp $f schemes/; }
  s=$((s+1))
done
