#!/usr/bin/env python3
"""Rebuild both posets of the paper from its text (reading of 30 December 2026)
and test what the text says.  Standard library only, integers only.
Usage: python3 rebuild.py      Every line printed is a check that passed."""
from itertools import combinations
from collections import Counter, defaultdict

def step(ranks, cov, r, blocks):
    """Lemma 2.2.  cov[x] = frozenset of lower covers.  blocks: dict z -> list of sets."""
    top, low = ranks[-1], ranks[-2]
    T = {z: [x for x in top if z in cov[x]] for z in low}
    for a, b in combinations(top, 2):
        assert len(cov[a] & cov[b]) <= 1
    new, b = [], Counter()
    for z in low:
        seen = Counter()
        for i, B in enumerate(blocks(z, T[z])):
            assert len(B) == len(set(B)) >= 2 and set(B) <= set(T[z])
            for p in combinations(sorted(B, key=repr), 2): seen[p] += 1
            for x in B: b[x] += 1
            y = ('B', z, i); cov[y] = frozenset(B); new.append(y)
        assert dict(seen) == {p: 1 for p in combinations(sorted(T[z], key=repr), 2)}
    added = {}
    for x in top:
        k = len(cov[x]) + r - b[x]
        assert k >= 0
        added[x] = k
        for i in range(k):
            y = ('S', x, i); cov[y] = frozenset([x]); new.append(y)
    ranks.append(new)
    return added

def wagner(ranks, cov, r):
    top, low = ranks[-1], ranks[-2]
    new = []
    for w in low:
        y = ('W', w); cov[y] = frozenset(x for x in top if w in cov[x]); new.append(y)
    for x in top:
        for i in range(r):
            y = ('S', x, i); cov[y] = frozenset([x]); new.append(y)
    ranks.append(new)

def differential(ranks, cov, r):
    """(D1), (D2) counted on covers, all pairs, in every rank but the last."""
    for n in range(len(ranks) - 1):
        up, common = Counter(), Counter()
        for y in ranks[n + 1]:
            assert cov[y] and cov[y] <= set(ranks[n])
            for x in cov[y]: up[x] += 1
            for x in cov[y]:
                for x2 in cov[y]:
                    if x != x2: common[x, x2] += 1
        for x in ranks[n]:
            assert up[x] == len(cov[x]) + r
            for x2 in ranks[n]:
                if x != x2: assert common[x, x2] == len(cov[x] & cov[x2])

def up_matrix(ranks, cov, n):
    pos = {x: i for i, x in enumerate(ranks[n])}
    M = []
    for y in ranks[n + 1]:
        row = [0] * len(pos)
        for x in cov[y]: row[pos[x]] = 1
        M.append(row)
    return M                                   # rows: rank n+1, columns: rank n

def gram(M, r):                                # U U^T + r I
    S = [{j for j, a in enumerate(R) if a} for R in M]
    return [[len(a & b) + (r if i == j else 0) for j, b in enumerate(S)] for i, a in enumerate(S)]

def rank_mod(M, p):
    M = [[a % p for a in R] for R in M]; rk = 0
    for c in range(len(M[0])):
        q = next((i for i in range(rk, len(M)) if M[i][c]), None)
        if q is None: continue
        M[rk], M[q] = M[q], M[rk]
        inv = pow(M[rk][c], -1, p); P = [a * inv % p for a in M[rk]]; M[rk] = P
        for i in range(rk + 1, len(M)):
            f = M[i][c]
            if f: M[i] = [(a - f * b) % p for a, b in zip(M[i], P)]
        rk += 1
    return rk

def smith(M):
    """Diagonal of the integer Smith form, by row and column operations."""
    M = [R[:] for R in M]; d = []
    while M and M[0]:
        ent = [(abs(a), i, j) for i, R in enumerate(M) for j, a in enumerate(R) if a]
        if not ent: break
        _, i, j = min(ent)
        M[0], M[i] = M[i], M[0]
        for R in M: R[0], R[j] = R[j], R[0]
        while True:
            p = M[0][0]
            for R in M[1:]:
                f = R[0] // p
                if f:
                    for k, a in enumerate(M[0]): R[k] -= f * a
            for k in range(1, len(M[0])):
                f = M[0][k] // p
                if f:
                    for R in M: R[k] -= f * R[0]
            i = next((i for i in range(1, len(M)) if M[i][0]), None)
            j = next((j for j in range(1, len(M[0])) if M[0][j]), None)
            if i is not None: M[0], M[i] = M[i], M[0]; continue
            if j is not None:
                for R in M: R[0], R[j] = R[j], R[0]
                continue
            bad = next((R for R in M[1:] if any(a % p for a in R)), None)
            if bad is None: break
            M[0] = [a + b for a, b in zip(M[0], bad)]
        d.append(abs(M[0][0])); M = [R[1:] for R in M[1:]]
    return d

def report(name, ranks, cov, r, H, n):
    differential(ranks, cov, r)
    print(name, 'rank sizes', [len(R) for R in ranks], '; (D1),(D2) hold in ranks 0 to', len(ranks) - 2)
    assert H <= set(ranks[n])
    print('  |H| =', len(H), '; numbers of elements of H covered:', sorted({len(cov[y] & H) for y in ranks[n + 1]}))
    U = up_matrix(ranks, cov, n); A = gram(U, r); p = len(ranks[n])
    s = [len(R) for R in ranks[:n + 2]]; diff = [s[0]] + [s[k] - s[k - 1] for k in range(1, n + 2)]
    assert max(diff) == diff[-1]
    print('  differences', diff)
    print(f'  rank U_{n}: mod 2 =', rank_mod(U, 2), ', mod 10007 =', rank_mod(U, 10007), f'(p_{n} = {p})')
    print(f'  rank DU_{n+1} mod 2 =', rank_mod(A, 2), ', a Smith form over Z[t] needs at least', p)
    print(f'  Smith form of U_{n} over Z:', dict(Counter(smith(U))))
    for k in range(n): print(f'  Smith form of U_{k}:', dict(Counter(smith(up_matrix(ranks, cov, k)))))

# ---------- r = 4 ----------
def four():
    cov = {'0hat': frozenset()}
    for i in range(4): cov[i] = frozenset(['0hat'])
    ranks = [['0hat'], list(range(4))]
    pairs = lambda z, T: [set(p) for p in combinations(T, 2)]
    a2 = step(ranks, cov, 4, pairs)
    assert set(a2.values()) == {2}
    T0 = [x for x in ranks[2] if 0 in cov[x]]; assert len(T0) == 5
    a3 = step(ranks, cov, 4, lambda z, T: pairs(z, T) if z == 0 else [set(T)])
    for x in ranks[2]: assert a3[x] == (1 if x in T0 else 4)            # first table
    H = {y for y in ranks[3] if y[0] == 'B' and y[1] == 0}; assert len(H) == 10
    def blocks(z, T):
        if z not in T0:
            assert not set(T) & H; return [set(T)]
        a, b, c, d = [x for x in T if x in H]
        E = [x for x in T if x not in H]
        assert len(E) == (2 if len(cov[z]) == 2 else 1)
        out = [set(E)] if len(E) == 2 else []
        for t, M in enumerate([((a, b), (c, d)), ((a, c), (b, d)), ((a, d), (b, c))]):
            out += [set(m) | set(E[t:t + 1]) for m in M]
        return out
    a4 = step(ranks, cov, 4, blocks)
    for x, k in a4.items():                                              # second table
        if x in H: assert k == 0
        elif x[0] == 'B': assert k == 2 and len(cov[x]) == 5
        elif x[1] in T0: assert k == (2 if len(cov[x[1]]) == 2 else 3)
        else: assert k == 4
    print('blocks in rank 4:', sum(y[0] == 'B' for y in ranks[4]), '; single:', sum(y[0] == 'S' for y in ranks[4]))
    report('r=4:', ranks, cov, 4, H, 3)
    wagner(ranks, cov, 4); differential(ranks, cov, 4)
    print('  one step of Wagner: rank size', len(ranks[-1]), ', (D1),(D2) hold in rank 4')

# ---------- r = 8 ----------
def eight():
    cov = {'0hat': frozenset()}
    for i in range(8): cov[i] = frozenset(['0hat'])
    ranks = [['0hat'], list(range(8))]
    step(ranks, cov, 8, lambda z, T: [set(p) for p in combinations(T, 2)])
    edge = {cov[x]: x for x in ranks[2] if len(cov[x]) == 2}
    def blocks(i, T):
        V = [j for j in range(8) if j not in (i, i ^ 1)]                 # V[5] is infinity
        o = [x for x in T if cov[x] == {i}] + [edge[frozenset((i, i ^ 1))]]
        assert len(o) == 3
        out = [set(o)]
        for t in range(5):
            F = [(V[5], V[t]), (V[(t - 1) % 5], V[(t + 1) % 5]), (V[(t - 2) % 5], V[(t + 2) % 5])]
            out += [{edge[frozenset((i, j))], edge[frozenset((i, k))]} | set(o[t:t + 1]) for j, k in F]
        assert len(out) == 16
        return out
    step(ranks, cov, 8, blocks)
    H = {x for e, x in edge.items() if min(e) ^ 1 != max(e)}; assert len(H) == 24
    report('r=8:', ranks, cov, 8, H, 2)

four(); eight()
