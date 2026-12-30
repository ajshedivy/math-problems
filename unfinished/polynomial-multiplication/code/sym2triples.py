#!/usr/bin/env python3
"""Turn a symmetric point set {u_t} into a full bilinear scheme (u_t, u_t, w_t) by solving
H_k = sum_t w_t[k] u_t u_t^T over GF(p) (Gaussian elimination). Output: checker JSON."""
import json, sys
d = json.load(open(sys.argv[1])); p, n, U = d["p"], d["n"], d["points"]; V = d.get("second", U); r = len(U)
cols = [[(u[i]*v[j]) % p for i in range(n) for j in range(n)] for u, v in zip(U, V)]  # n*n x r matrix columns
rows = [[cols[t][e] for t in range(r)] for e in range(n*n)]
W = []
for k in range(2*n-1):
    h = [1 if i+j == k else 0 for i in range(n) for j in range(n)]
    A = [rows[e][:] + [h[e]] for e in range(n*n)]
    piv = []; rr = 0
    for c in range(r):
        pr = next((x for x in range(rr, len(A)) if A[x][c] % p), None)
        if pr is None: continue
        A[rr], A[pr] = A[pr], A[rr]; iv = pow(A[rr][c], p-2, p); A[rr] = [x*iv % p for x in A[rr]]
        for x in range(len(A)):
            if x != rr and A[x][c]:
                f = A[x][c]; A[x] = [(a-f*b) % p for a, b in zip(A[x], A[rr])]
        piv.append(c); rr += 1
    assert all(A[x][r] == 0 for x in range(rr, len(A))), "inconsistent"
    sol = [0]*r
    for i, c in enumerate(piv): sol[c] = A[i][r]
    W.append(sol)
terms = [[U[t], V[t], [W[k][t] for k in range(2*n-1)]] for t in range(r)]
out = sys.argv[2]
json.dump({"p": p, "n": n, "rank": r, "terms": terms}, open(out, "w"))
print("wrote", out)
