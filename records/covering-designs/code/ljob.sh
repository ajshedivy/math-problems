#!/bin/sh
# v k t m rec lo hi
cd ~/work/lsweep; o=$1_$2_$3_$4_s$SEED; MM=$4 timeout $((SECS+90)) ../lot $1 $2 $3 $5 $SECS $SEED 2.5 6 $o $6 $7 200000 > $o.log 2>&1
