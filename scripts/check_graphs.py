"""Reads lines 'file n edges' and checks each graph with records/girth-five-graphs/check/checker.py (two methods that must agree)."""
import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'records', 'girth-five-graphs', 'check'))
sys.argv = ['checker.py', '--selftest']
import checker
fail = total = 0
for line in sys.stdin:
    f, n, e = line.split(); total += 1
    E = checker.parse(f); bad = checker.check(int(n), int(e), E)
    bad = bad[0] if isinstance(bad, tuple) else bad
    if 'k12' in f:
        d = [0] * int(n)
        for a, b in E: d[a] += 1; d[b] += 1
        if set(d) != {12}: bad = list(bad) + ['not 12-regular']
    if bad: fail += 1; print('FAIL', f, bad)
print(f'{total - fail} of {total} graphs valid'); sys.exit(fail > 0)
