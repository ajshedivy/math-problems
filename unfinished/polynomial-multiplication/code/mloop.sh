#!/bin/bash
# mloop MOD p n r secs tag
mod=$1; p=$2; n=$3; r=$4; secs=$5; tag=$6; s=1
while [ ! -f ts_out/$tag.json ]; do
  MOD=$mod ./ts2m $p $n $r $RANDOM$s ts_out/$tag.json $secs >> runs/$tag.log 2>&1 && { echo FOUND >> runs/$tag.log; cp ts_out/$tag.json schemes/; }
  s=$((s+1))
done
