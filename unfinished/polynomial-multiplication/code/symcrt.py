#!/usr/bin/env python3
"""Symmetric CRT schemes: pieces found by ts2m (symmetric tabu), composed with crt.build.
Writes ts_out/seed_f{p}p{n}.pts (points of the composite, one per line) and checker JSON."""
import sys, os, json, subprocess, itertools
sys.path.insert(0, '.')
from crt import pmod, pmul, build, write
import crt
p = int(sys.argv[1]); ns = [int(x) for x in sys.argv[2].split(',')]
def slices(m):
    d = len(m)-1
    pw = [pmod([0]*e+[1], m, p) for e in range(2*d-1)]
    return d, [[[pw[i+j][k] for j in range(d)] for i in range(d)] for k in range(d)]
def solve_w(U, T, d):
    # T_k = sum_t W[k][t] u_t u_t^T
    r = len(U); rows = [[(U[t][i]*U[t][j]) % p for t in range(r)] for i in range(d) for j in range(d)]
    W = []
    for k in range(d):
        h = [T[k][i][j] for i in range(d) for j in range(d)]
        A = [rows[e][:] + [h[e]] for e in range(d*d)]; piv = []; rr = 0
        for c in range(r):
            pr = next((x for x in range(rr, len(A)) if A[x][c] % p), None)
            if pr is None: continue
            A[rr], A[pr] = A[pr], A[rr]; iv = pow(A[rr][c], p-2, p); A[rr] = [x*iv % p for x in A[rr]]
            for x in range(len(A)):
                if x != rr and A[x][c]: f = A[x][c]; A[x] = [(a-f*b) % p for a, b in zip(A[x], A[rr])]
            piv.append(c); rr += 1
        assert all(A[x][r] == 0 for x in range(rr, len(A)))
        sol = [0]*r
        for i, c in enumerate(piv): sol[c] = A[i][r]
        W.append(sol)
    return W
cache = {}
def sym_piece(mod, target):
    if mod[0] == 'inf': m = [0]*mod[1] + [1]
    else: m = mod[1]
    key = (tuple(m), target)
    if key in cache: return cache[key]
    d = len(m)-1
    if d == 1:
        terms = [[[1], [1], [pmod([0, 0, 1], m, p)[0] if False else 1]]]
        # 1-dim algebra F_p: product a0*b0
        cache[key] = terms; return terms
    fn = f"pieces/sym_p{p}_{''.join(map(str,m))}_r{target}.json"
    if not os.path.exists(fn):
        for s in range(1, 6):
            rc = subprocess.run(["./ts2m", str(p), str(d), str(target), str(s), fn, "60"], env=dict(os.environ, MOD="".join(map(str, m))), stderr=subprocess.DEVNULL).returncode
            if rc == 0: break
    if not os.path.exists(fn): return None
    U = json.load(open(fn))["points"]; dd, T = slices(m); W = solve_w(U, T, d)
    terms = [[U[t], U[t], [W[k][t] for k in range(d)]] for t in range(len(U))]
    cache[key] = terms; return terms
# patch crt.get_piece to use symmetric pieces; for 'inf' the piece is truncated mult mod x^k (reversed inputs handled in build)
crt.get_piece = lambda mod, pp, tg: sym_piece(mod, tg)
# choose moduli: reuse mk_crt-like DP with costs supplied
def irreducibles(d):
    out = []
    for c in itertools.product(range(p), repeat=d):
        m = list(c)+[1]
        if m[0] and all(pmod(m, list(q)+[1], p) != [0]*e for e in range(1, d//2+1) for q in itertools.product(range(p), repeat=e)): out.append(m)
    return out
def power(m, e):
    r = [1]
    for _ in range(e): r = pmul(r, m, p)
    return r
Tk = {2: {1: 1, 2: 3, 3: 5, 4: 8, 5: 11}, 3: {1: 1, 2: 3, 3: 5, 4: 8}}[p]
places = [('inf', None)] + [('lin', [(-a) % p, 1]) for a in range(p)] + [('irr', q) for d in (2, 3, 4) for q in irreducibles(d)]
mu = {2: 3, 3: 6, 4: 9}
opts_all = []
for kind, q in places:
    opts = []
    if kind in ('inf', 'lin'):
        for e, c in Tk.items():
            opts.append((e, c, ('inf', e) if kind == 'inf' else ('poly', power(q, e))))
    else:
        d = len(q)-1; opts.append((d, mu[d] if p == 2 else {2: 3, 3: 6, 4: 9}[d], ('poly', q)))
        if d == 2: opts.append((4, 9 if p == 2 else 8, ('poly', power(q, 2))))
    opts_all.append(opts)
for n in ns:
    N2 = 2*n-1; dp = {0: (0, [])}
    for opts in opts_all:
        nd = dict(dp)
        for deg0, (c0, ch) in dp.items():
            for deg, cost, mod in opts:
                D = deg0+deg
                if D <= N2 and (D not in nd or nd[D][0] > c0+cost): nd[D] = (c0+cost, ch+[(mod, cost)])
        dp = nd
    cost, ch = dp[N2]
    print("n", n, "CRT cost", cost, [(m[0], m[1], c) for m, c in ch], flush=True)
    terms = build(p, n, [m for m, c in ch], [c for m, c in ch])
    write(p, n, terms, f"ts_out/symcrt_f{p}p{n}")
    sym = all(t[0] == t[1] for t in terms)
    with open(f"ts_out/seed_f{p}p{n}.pts", "w") as f:
        f.write(f"{len(terms)}\n" + "\n".join(" ".join(map(str, t[0])) for t in terms) + "\n")
    print("rank", len(terms), "symmetric", sym, flush=True)
