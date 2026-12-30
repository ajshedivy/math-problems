# n k seed secs T0 T1 c0 c1
./desr 11 $1 $3 ${9:-4000000} bd/r$1_$3 5 0 11 11 $2 1 > bd/r$1_$3.log; cat bd/r$1_$3 bd/r$1_$3.in > bd/r$1_$3.all
echo "p$(grep -o 'proxy [0-9.]*' bd/r$1_$3.log) $5 $(./ex bd/r$1_$3.all $1 $2 $3 $4 rg $5 $6 $7 $8)"; rm bd/r$1_$3*
