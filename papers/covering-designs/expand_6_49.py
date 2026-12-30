"""Rebuild the 111,100-ticket 6/49 design from its 134 base tickets and test every draw.

Usage: python3 expand_6_49.py [output file]      (Python 3, no packages, about a minute)

A number is a pair ay with a in 2..7 and y in 0..7, both read as elements of F_8 = F_2[x]/(x^3+x+1),
or oo. The 1,344 symmetries send (a,y) to (s(a), s(c*(y+u+a*w))) for u, w in F_8, c in F_8 without 0,
and s a power of the squaring map; oo is fixed.
"""
import os, sys
from itertools import combinations
from math import comb

def mul(a, b):
    r = 0
    for i in range(3):
        if b >> i & 1: r ^= a << i
    for i in (4, 3):
        if r >> i & 1: r ^= 0b1011 << (i - 3)
    return r

def symmetry(u, w, c, e):
    g = [0] * 48 + [48]                      # (a,y) is number 8(a-2)+y, oo is number 48
    for a in range(2, 8):
        for y in range(8):
            b, z = a, mul(c, y ^ u ^ mul(a, w))
            for _ in range(e): b, z = mul(b, b), mul(z, z)
            g[8 * (a - 2) + y] = 8 * (b - 2) + z
    return g

G = [symmetry(u, w, c, e) for u in range(8) for w in range(8) for c in range(1, 8) for e in range(3)]
assert len({tuple(g) for g in G}) == 1344 and all(sorted(g) == list(range(49)) for g in G)

here = os.path.dirname(os.path.abspath(__file__))
base = [[48 if p == 'oo' else 8 * (int(p[0]) - 2) + int(p[1]) for p in line.split()]
        for line in open(os.path.join(here, 'base_tickets_6_49.txt'))]
tickets = {tuple(sorted(g[p] for p in b)) for b in base for g in G}
assert all(len(set(t)) == 6 for t in tickets)
print(len(base), 'base tickets,', len(tickets), 'tickets')

C = [[comb(n, r) for n in range(49)] for r in range(7)]
C1, C2, C3, C4, C5, C6 = C[1:]
hit = bytearray(comb(49, 6))                 # one byte per draw
for t in tickets:
    for five in combinations(t, 5):
        for x in range(49):
            if x not in five:
                a, b, c, d, e, f = sorted(five + (x,))
                hit[C1[a] + C2[b] + C3[c] + C4[d] + C5[e] + C6[f]] = 1
print(len(hit), 'draws,', hit.count(0), 'without a ticket sharing 5 numbers')
if len(sys.argv) > 1:
    with open(sys.argv[1], 'w') as out:
        for t in sorted(tickets): out.write(' '.join(str(p + 1) for p in t) + '\n')
sys.exit(0 if hit.count(0) == 0 else 1)
