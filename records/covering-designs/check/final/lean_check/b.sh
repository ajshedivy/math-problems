#!/bin/bash
export PATH=$HOME/lean4/lean-4.38.0-rc2-linux/bin:$PATH LEAN_PATH=$HOME/lean4/src/k49
cd $HOME/lean4/src/k49
one(){ s=$(date +%s); /usr/bin/env lean -j1 -o $1.olean ${2:-$1.lean} > $1.log 2>&1; echo "exit $? in $(($(date +%s)-s)) s" >> $1.log; echo "$1 $(tail -1 $1.log)" >> ~/lean4/progress.txt; }
export -f one
one Lotto; one Sym; one K49_Data; one K49_Reps
(one C21_6_5 ../C21_6_5.lean; one C36_5_3 ../C36_5_3.lean) &
printf '%s\n' K49_S{0..3} K49_T{0..3} K49_R{0..7} | xargs -P3 -I{} bash -c 'one {}'
wait
one K49_Closed0; one K49_Closed1; one K49
echo ALLDONE >> ~/lean4/progress.txt
