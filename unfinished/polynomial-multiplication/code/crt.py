#!/usr/bin/env python3
"""Build CRT bilinear schemes for the full product of two n-term polynomials over GF(p).
moduli: list of ('poly', coeffs low->high, monic) or ('inf', k). Pieces found by flip2."""
import json, subprocess, os, sys, itertools, glob
def pmod(a, m, p):  # a mod m, m monic
    a = [x % p for x in a]; d = len(m)-1
    for i in range(len(a)-1, d-1, -1):
        c = a[i]
        if c:
            for j in range(d+1): a[i-d+j] = (a[i-d+j] - c*m[j]) % p
    return (a + [0]*d)[:d]
def pmul(a, b, p):
    c = [0]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b): c[i+j] = (c[i+j]+x*y) % p
    return c
def xpow(i): return [0]*i+[1]
def mat_inv(M, p):
    n = len(M); A = [row[:] + [1 if i == j else 0 for j in range(n)] for i, row in enumerate(M)]
    for c in range(n):
        r = next(r for r in range(c, n) if A[r][c] % p)
        A[c], A[r] = A[r], A[c]; iv = pow(A[c][c], p-2, p)
        A[c] = [x*iv % p for x in A[c]]
        for r in range(n):
            if r != c and A[r][c]:
                f = A[r][c]; A[r] = [(x - f*y) % p for x, y in zip(A[r], A[c])]
    return [row[n:] for row in A]
def piece_tensor(mod, p):
    if mod[0] == 'inf':
        k = mod[1]; return k, [[[1 if i+j == l else 0 for l in range(k)] for j in range(k)] for i in range(k)]
    m = mod[1]; d = len(m)-1
    return d, [[pmod(xpow(i+j), m, p) for j in range(d)] for i in range(d)]
CACHE = 'pieces'
def get_piece(mod, p, target, secs=20, seeds=(1, 2, 3)):
    os.makedirs(CACHE, exist_ok=True)
    key = f"{CACHE}/p{p}_" + (f"inf{mod[1]}" if mod[0] == 'inf' else "m" + "".join(map(str, mod[1])))
    best = sorted(glob.glob(key + "_r*.json"), key=lambda f: int(f.split('_r')[-1][:-5]))
    if best and (os.environ.get('CACHEOK') or int(best[0].split('_r')[-1][:-5]) <= target): return json.load(open(best[0]))['terms']
    d, T = piece_tensor(mod, p)
    with open(key + ".tensor", "w") as f:
        f.write(f"{d} {d} {d}\n" + " ".join(str(T[i][j][l]) for i in range(d) for j in range(d) for l in range(d)) + "\n")
    procs = [subprocess.Popen(env=dict(os.environ, SAVEALL="1"), args=["timeout", str(secs), "./flip2", str(p), key + ".tensor", str(target), str(s), key, "100000000000", "20000"], stderr=subprocess.DEVNULL) for s in seeds]
    for pr in procs: pr.wait()
    best = sorted(glob.glob(key + "_r*.json"), key=lambda f: int(f.split('_r')[-1][:-5]))
    if not best:  # schoolbook
        return [[[1 if t == i else 0 for t in range(d)], [1 if t == j else 0 for t in range(d)], T[i][j]] for i in range(d) for j in range(d) if any(T[i][j])]
    return json.load(open(best[0]))['terms']
def build(p, n, moduli, targets):
    N2 = 2*n-1; rows = []; Rs = []; blocks = []
    for mod in moduli:
        if mod[0] == 'inf':
            k = mod[1]
            R = [[1 if j == n-1-i else 0 for j in range(n)] for i in range(k)]
            L = [[1 if c == N2-1-i else 0 for c in range(N2)] for i in range(k)]
        else:
            m = mod[1]; d = len(m)-1
            R = [[pmod(xpow(j), m, p)[i] for j in range(n)] for i in range(d)]
            L = [[pmod(xpow(c), m, p)[i] for c in range(N2)] for i in range(d)]
        blocks.append((len(rows), len(R))); rows += L; Rs.append(R)
    assert len(rows) == N2, (len(rows), N2)
    Li = mat_inv(rows, p)
    terms = []
    for mod, R, (off, d), tg in zip(moduli, Rs, blocks, targets):
        for u, v, w in get_piece(mod, p, tg):
            U = [sum(u[l]*R[l][j] for l in range(d)) % p for j in range(n)]
            V = [sum(v[l]*R[l][j] for l in range(d)) % p for j in range(n)]
            Wv = [sum(Li[c][off+l]*w[l] for l in range(d)) % p for c in range(N2)]
            terms.append([U, V, Wv])
    return terms
def write(p, n, terms, path):
    json.dump({"p": p, "n": n, "rank": len(terms), "terms": terms}, open(path + ".json", "w"))
    with open(path + ".init", "w") as f:
        f.write(f"{len(terms)}\n" + "\n".join(" ".join(map(str, t[0]+t[1]+t[2])) for t in terms) + "\n")
