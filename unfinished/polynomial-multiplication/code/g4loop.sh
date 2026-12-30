#!/bin/bash
# g4loop target r secs tag
t=$1; r=$2; secs=$3; tag=$4; s=1
while [ ! -f ts_out/$tag.json ]; do TARGET=$t ./ts4 $r $RANDOM$s ts_out/$tag.json $secs >> runs/$tag.log 2>&1 && { echo FOUND >> runs/$tag.log; cp ts_out/$tag.json schemes/; }; s=$((s+1)); done
