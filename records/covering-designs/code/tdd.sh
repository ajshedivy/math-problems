#!/bin/sh
# tdd.sh v k t m rec gseed secs : subgroup descent from a TD group
cd ~/work/td; o=$1_$2_$3_$4.$6; export MM=$4
WS=20 timeout $7 ../lotref7 $1 $2 $3 $5 120 5 12 50 $o 2 20000 2000000000 $6 60000 > $o.log 2>&1
echo "$1 $2 $3 $4 $5 $6 $(tail -c 300 $o.log | tail -1 | cut -c1-120)" >> done.txt
