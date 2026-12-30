#!/bin/bash
s=1; while [ ! -f ts_out/q2_r23.json ]; do MOD=101000001 ./ts2m 2 8 23 $RANDOM$s ts_out/q2_r23.json 1800 >> runs/q2_r23.log 2>&1 && cp ts_out/q2_r23.json schemes/; s=$((s+1)); done
