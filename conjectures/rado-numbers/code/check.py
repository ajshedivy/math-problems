#!/usr/bin/env python3
"""Exact checker for PROOF.md (standard library only; no SAT solver).
Equation p*x + r*y = s*z, repeated values allowed (as in the source paper)."""
import sys
from itertools import product
sys.setrecursionlimit(10000)

def triples(p, r, s, N):
    for x in range(1, N+1):
        for y in range(1, N+1):
            t = p*x + r*y
            if t > s*N: break
            if t % s == 0: yield x, y, t//s

def mono_free(eq, red, N):
    "red: predicate on 1..N; True iff no monochromatic solution"
    col = [None]+[bool(red(v)) for v in range(1, N+1)]
    return not any(col[x] == col[y] == col[z] for x, y, z in triples(*eq, N))

def colouring(eq, N):
    "complete backtracking search with unit propagation; colouring of [1,N] or None"
    occ = [[] for _ in range(N+1)]
    for t in triples(*eq, N):
        c = tuple(set(t))
        if len(c) == 1: return None
        for v in c: occ[v].append(c)
    col = [0]*(N+1)
    def assign(v, k, trail):
        stack = [(v, k)]
        while stack:
            v, k = stack.pop()
            if col[v]:
                if col[v] != k: return False
                continue
            col[v] = k; trail.append(v)
            for c in occ[v]:
                free = [w for w in c if not col[w]]
                if any(col[w] == -k for w in c): continue
                if not free: return False
                if len(free) == 1: stack.append((free[0], -k))
        return True
    order = sorted(range(1, N+1), key=lambda v: -len(occ[v]))
    def go(first):
        v = next((w for w in order if not col[w]), None)
        if v is None: return True
        # choose the free number with most half-decided triples
        v = max((w for w in order if not col[w]),
                key=lambda w: sum(1 for c in occ[w] if any(col[u] for u in c)))
        for k in ((1,) if first else (1, -1)):   # colour symmetry at the root
            tr = []
            if assign(v, k, tr) and go(False): return True
            for w in tr: col[w] = 0
        return False
    return col[1:] if go(True) else None

def rado_is(eq, R):
    return colouring(eq, R-1) is not None and colouring(eq, R) is None

def forced(named, eq, trip, N):
    "every named triple solves eq inside [1,N]; no 2-colouring of the names avoids all"
    p, r, s = eq
    assert all(isinstance(v, int) and 1 <= v <= N for v in named.values()), named
    for x, y, z in trip: assert p*named[x]+r*named[y] == s*named[z], (x, y, z, named)
    keys = sorted({k for t in trip for k in t})
    for c in product((0, 1), repeat=len(keys)):
        d = dict(zip(keys, c))
        if not any(d[x] == d[y] == d[z] for x, y, z in trip): return False
    return True

print("Theorem C: x+13y=78z, least counterexample to Conj 3.7")
eq = (1, 13, 78)
c = colouring(eq, 181)
assert c and mono_free(eq, lambda v: c[v-1] == 1, 181)
print("  colouring of [1,181], red =", [i+1 for i, k in enumerate(c) if k == 1])
assert colouring(eq, 182) is None
print("  none on [1,182]  => R = 182, conjectured 169")

print("Theorem C family: b odd, a=1 mod b, a>b: explicit colouring of [1, ab*ceil(b/4)-1]")
for b in range(1, 22, 2):
    for a in range(b+1, 5*b+2, b):
        N = a*b*((b+3)//4)-1
        r = b//2
        def red(v):
            if v % a == 0: return 1 <= (v//a) % b <= r
            return not (1 <= (-v) % b <= r)
        assert mono_free((1, a, a*b), red, N), (a, b)
print("  ok for odd b<=21, a<=5b+1")

print("Theorem B: x+qy=q^2z")
for q in range(2, 41):
    N = q**3//2 if q % 2 == 0 else (q**3+q)//2
    m = q//2; eq = (1, q, q*q)
    J = m-1 if q % 2 == 0 else m
    def red(v):
        if v % q == 0: return v % (q*q) == 0
        return not (1 <= v//q <= J and 1 <= v % q <= J)
    if q <= 24: assert mono_free(eq, red, N-1), q
    if q in (2, 3): assert rado_is(eq, N); continue
    if q % 2 == 0:
        n = dict(q=q, B=q*m-1, C=m, D=q*m, E=q*m+m, F=m+1, G=q*q*(m-1), H=q*(q-1)*m, N=N)
        t = "q B C,D E F,G q C,G H B,H C C,H E q,N D q,N q F,N N E"
    else:
        n = dict(P=q*(m+1), S=(q-1)*m-1, C=m, T=(q-1)*(m+1), F=m+1, G=q*q*(m-1), q=q, K=q*q*m, N=N)
        t = "P S C,P T F,G q C,K K T,K q F,K P q,K G S,N C F,K N P,N T q"
    assert forced(n, eq, [u.split() for u in t.split(",")], N), q
print("  forcing triples ok q=4..40; colourings ok q=2..24; q=2,3 exhaustive")

print("Theorem A: (a+1)x+ay=2aw")
for a in range(3, 30):
    eq = (a+1, a, 2*a)
    if a <= 14: assert mono_free(eq, lambda v: v % a == 0, a*a-1)
    if a <= 14: assert colouring(eq, a*a) is None, a
print("  exhaustive for a=3..14")
for a in (1, 2):
    R = next(R for R in range(1, 50) if colouring((a+1, a, 2*a), R) is None)
    print("  exceptional a=%d: R=%d (conjecture says %d)" % (a, R, a*a))
print("Conj 6.1 at q=1: R =", next(R for R in range(1, 50) if colouring((1, 1, 1), R) is None), "(conjecture says 1)")

print("Corollary A': 4-variable reading x+a(y+z)=2aw")
def four_free(a, col, N):
    for w in range(1, N+1):
        for y in range(1, N+1):
            for z in range(1, N+1):
                x = 2*a*w - a*(y+z)
                if 1 <= x <= N and col[x] == col[y] == col[z] == col[w]: return False
    return True
for a in range(1, 4):
    R = None
    for N in range(1, 30):
        if not any(four_free(a, [None]+[(m >> i) & 1 for i in range(N)], N) for m in range(2**(N-1))):
            R = N; break
    print("  a=%d: R=%d (a^2=%d), exhaustive" % (a, R, a*a))
for a in range(2, 15):
    assert four_free(a, [None]+[int(v % a == 0) for v in range(1, a*a)], a*a-1)
print("  lower-bound colouring ok a=2..14; upper bound for a>=3 follows from Theorem A with z=x")
print("ALL OK")
