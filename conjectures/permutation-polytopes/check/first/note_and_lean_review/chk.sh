cd /tmp/lean/ml; export PATH=/tmp/lean/lean-4.38.0-rc2-linux/bin:$PATH
for f in /tmp/w/clean/Poly.lean /tmp/w/PolyFaithful.lean; do echo "== $f"; time timeout 280 lake env lean $f; echo "exit $?"; done
