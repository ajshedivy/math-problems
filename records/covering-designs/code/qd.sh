#!/bin/sh
# qd.sh v k t m rec q lo hi seed : TD race with fixed field, then descent on best 2 groups
cd ~/work/td; o=q$1_$2_$3_$4_x$6_$9; export MM=$4 QQ=$6
timeout 80 ../lot7q $1 $2 $3 $5 45 $9 0.9 2.4 $o $7 $8 40000 > $o.log 2>&1
for g in $(grep gseed $o.log | sort -n | head -2 | sed 's/.*gseed \([0-9]*\).*/\1/'); do WS=20 timeout 170 ../lotref7q $1 $2 $3 $5 130 5 12 40 s$1_$2_$3_$4.x$g 2 20000 2000000000 $g 45000 > s$1_$2_$3_$4.x$g.log 2>&1; done
