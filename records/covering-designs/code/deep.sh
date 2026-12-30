#!/bin/sh
# deep.sh v k t m rec lo hi seed racesecs : race, second round of 25 s on the best 8, then subgroup descent on the best one
cd ~/work/deep; o=$1_$2_$3_$4_$8; export MM=$4; [ -e $o.done ] && exit 0
timeout $(($9+90)) ../lot $1 $2 $3 $5 $9 $8 0.9 2.4 $o.a $6 $7 40000 > $o.log 2>&1
for g in $(grep gseed $o.log | sort -n | head -8 | sed 's/.*gseed \([0-9]*\).*/\1/'); do
 GSEED=$g timeout 80 ../lot $1 $2 $3 $5 24 1 6 23 $o.b$g $6 $7 40000 | grep gseed >> $o.log2 2>&1; done
n=0; for g in $(sort -n $o.log2 | sed 's/.*gseed \([0-9]*\).*/\1/' | awk '!s[$1]++' | head -2); do
 WS=20 timeout 500 ../lotrefb $1 $2 $3 $5 210 5 20 80 $o.c$g 2 20000 2000000000 $g 60000 > $o.c$g.log 2>&1; done
rm -f $o.a.txt $o.b*.txt; touch $o.done
