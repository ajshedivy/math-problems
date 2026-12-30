#!/usr/bin/env python3
"""Independent checker (shares no code with the search).
Checks that a list of rank-one terms (u, v, w) over GF(p) computes the full product of two
n-term polynomials: for all inputs a, b, sum_t (u_t . a)(v_t . b) w_t == coefficients of a*b.
Two checks: (1) exact tensor identity, all n*n*(2n-1) coefficients; (2) evaluation on all
input pairs if p^(2n) <= 2^20, else 20000 random pairs."""
import json, sys, itertools, random

def main(path):
    d = json.load(open(path))
    p, n, terms = d["p"], d["n"], d["terms"]
    assert all(len(t[0]) == n and len(t[1]) == n and len(t[2]) == 2*n-1 for t in terms)
    assert all(0 <= x < p for t in terms for vec in t for x in vec)
    # (1) tensor identity
    bad = 0
    for i in range(n):
        for j in range(n):
            for k in range(2*n-1):
                s = sum(t[0][i]*t[1][j]*t[2][k] for t in terms) % p
                if s != (1 if i+j == k else 0):
                    bad += 1
    # (2) evaluation
    def prod(a, b):
        c = [0]*(2*n-1)
        for i in range(n):
            for j in range(n):
                c[i+j] = (c[i+j] + a[i]*b[j]) % p
        return c
    def alg(a, b):
        c = [0]*(2*n-1)
        for u, v, w in terms:
            m = (sum(x*y for x, y in zip(u, a)) * sum(x*y for x, y in zip(v, b))) % p
            if m:
                for k in range(2*n-1):
                    c[k] = (c[k] + m*w[k]) % p
        return c
    if p**(2*n) <= 2**20:
        pairs = ((a, b) for a in itertools.product(range(p), repeat=n) for b in itertools.product(range(p), repeat=n))
        mode = "exhaustive"
    else:
        rnd = random.Random(1)
        pairs = (([rnd.randrange(p) for _ in range(n)], [rnd.randrange(p) for _ in range(n)]) for _ in range(20000))
        mode = "random 20000"
    ebad = sum(1 for a, b in pairs if alg(list(a), list(b)) != prod(list(a), list(b)))
    nz = sum(1 for t in terms if any(t[0]) and any(t[1]) and any(t[2]))
    print(f"{path}: GF({p}) n={n} terms={len(terms)} (nonzero {nz}) tensor_mismatches={bad} eval_{mode}_failures={ebad} -> {'VALID' if bad == 0 and ebad == 0 else 'INVALID'}")
    return bad == 0 and ebad == 0

if __name__ == "__main__":
    ok = all([main(f) for f in sys.argv[1:]])
    sys.exit(0 if ok else 1)
