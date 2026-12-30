#!/bin/bash
# runloop p n r secs_per_run
p=$1; n=$2; r=$3; secs=$4; s=1
while true; do
  ./ts $p $n $r $RANDOM$s ts_out/f${p}p${n}_r${r}.json $secs >> runs/ts_f${p}p${n}_r${r}.log 2>&1 && { echo FOUND >> runs/ts_f${p}p${n}_r${r}.log; cp ts_out/f${p}p${n}_r${r}.json schemes/; break; }
  s=$((s+1))
done
