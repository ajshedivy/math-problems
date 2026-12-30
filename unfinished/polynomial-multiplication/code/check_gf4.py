#!/usr/bin/env python3
"""Independent GF(4) checker for symmetric/nonsymmetric product sets {(u_t, v_t)}: solves for output
weights and checks the polynomial-product (or field) identity on 3000 random input pairs.
GF(4) elements 0,1,2=w,3=w^2."""
import json, sys, random
def gmul(a, b):
    if a == 0 or b == 0: return 0
    lg = {1: 0, 2: 1, 3: 2}; ex = [1, 2, 3]
    return ex[(lg[a]+lg[b]) % 3]
def ginv(a): return {1: 1, 2: 3, 3: 2}[a]
d = json.load(open(sys.argv[1])); U, V, n = d["u"], d["v"], d["n"]; r = len(U)
mode = sys.argv[2] if len(sys.argv) > 2 else "full"
K = 2*n-1
# solve W: for each k, sum_t W[k][t] u_t[i] v_t[j] = [i+j==k]
rows = [[gmul(U[t][i], V[t][j]) for t in range(r)] for i in range(n) for j in range(n)]
W = []
for k in range(K):
    A = [rows[e][:] + [1 if (e//n + e % n) == k else 0] for e in range(n*n)]; piv = []; rr = 0
    for c in range(r):
        pr = next((x for x in range(rr, len(A)) if A[x][c]), None)
        if pr is None: continue
        A[rr], A[pr] = A[pr], A[rr]; iv = ginv(A[rr][c]); A[rr] = [gmul(x, iv) for x in A[rr]]
        for x in range(len(A)):
            if x != rr and A[x][c]: f = A[x][c]; A[x] = [a ^ gmul(f, b) for a, b in zip(A[x], A[rr])]
        piv.append(c); rr += 1
    if any(A[x][r] for x in range(rr, len(A))): print("INVALID: inconsistent for k", k); sys.exit(1)
    sol = [0]*r
    for i, c in enumerate(piv): sol[c] = A[i][r]
    W.append(sol)
rnd = random.Random(7); bad = 0
for _ in range(3000):
    a = [rnd.randrange(4) for _ in range(n)]; b = [rnd.randrange(4) for _ in range(n)]
    c = [0]*K
    for i in range(n):
        for j in range(n): c[i+j] ^= gmul(a[i], b[j])
    m = []
    for t in range(r):
        x = 0; y = 0
        for i in range(n): x ^= gmul(U[t][i], a[i]); y ^= gmul(V[t][i], b[i])
        m.append(gmul(x, y))
    c2 = [0]*K
    for k in range(K):
        for t in range(r): c2[k] ^= gmul(W[k][t], m[t])
    bad += c != c2
print(f"GF(4) full product n={n}, {r} products: random-eval failures {bad}/3000 ->", "VALID" if bad == 0 else "INVALID")
