#!/bin/bash
# $1 = t ; generate planar multigraph kernels with m=k+t, mindeg>=3 (multi), mult<=2
t=$1; kmax=$((2*t))
for k in $(seq 2 $kmax); do m=$((k+t)); emax=$(( m < 3*k-6 ? m : 3*k-6 )); [ $k -le 2 ] && emax=1
 for e in $(seq $((k-1)) $emax); do
  nauty-geng -Cq -d2 $k $e:$e 2>/dev/null | nauty-planarg -q 2>/dev/null | nauty-multig -q -T -m2 -e$m 2>/dev/null
 done; done
