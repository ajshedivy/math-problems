#!/bin/bash
# rr.sh secs "p n r" "p n r" ...   round-robin over targets, stop a target once found
secs=$1; shift; s=1
while true; do
  for tgt in "$@"; do
    set -- $tgt; p=$1; n=$2; r=$3; f=ts_out/f${p}p${n}_r${r}.json
    [ -f $f ] && continue
    ./ts2 $p $n $r $RANDOM$s $f $secs >> runs/ts_f${p}p${n}_r${r}.log 2>&1 && { echo FOUND >> runs/ts_f${p}p${n}_r${r}.log; cp $f schemes/; }
    s=$((s+1))
  done
done
