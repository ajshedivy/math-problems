"""SAT checks for the paper "Linear Turan numbers for a triangle together with a short path"
(papers/linear-turan).  Needs python-sat (pip install python-sat).

Variables: the symmetric relation "x meets y" on three lines a1, a2, a3 through a point p and on
the lines of the parts N1, N2, N3 (N_i = lines not through p that meet a_i), for given part sizes.
Constraints, all true for lines in a linear r-graph without C3 and P5:
  base  a1, a2, a3 meet pairwise; a line of N_i meets a_i and no other a_j   (Lemma 5.2(a))
  (P)   there is no induced path of five lines
  (D')  two different lines that both meet each of two meeting lines meet each other
        (a consequence of (D): pairwise meeting lines pass through one point)
  (I)   no line meets r+1 pairwise disjoint lines

Check 1 (Proposition 6.1, without the case excluded by Lemma 5.5):
  base, (P), (D'), (I) and "some two lines of different parts meet".
Check 2 (Lemma 5.4):
  base, (P), (D') and "some three lines, one from each part, meet pairwise".

The constraints are inherited by subsets of the parts, so UNSAT for some sizes covers larger parts.
UNSAT confirms the claim; the SAT cases are controls: the constraints alone are not contradictory.
"""
from itertools import combinations, permutations
from pysat.solvers import Cadical153


def solve(sizes, r=None, triangle=False):
    """True if a relation exists. r=None leaves out (I)."""
    n = 3 + sum(sizes)
    part = [None] * 3 + [i for i in range(3) for _ in range(sizes[i])]
    var = {}
    for k, (i, j) in enumerate(combinations(range(n), 2), 1):
        var[i, j] = var[j, i] = k
    with Cadical153() as s:
        for i, j in combinations(range(3), 2):
            s.add_clause([var[i, j]])
        for x in range(3, n):
            for i in range(3):
                s.add_clause([var[x, i] if part[x] == i else -var[x, i]])
        for a, b, c, d, e in permutations(range(n), 5):  # (P)
            if a < e:
                s.add_clause([-var[a, b], -var[b, c], -var[c, d], -var[d, e],
                              var[a, c], var[a, d], var[a, e], var[b, d], var[b, e], var[c, e]])
        for a, b in combinations(range(n), 2):  # (D')
            for c, d in combinations([x for x in range(n) if x not in (a, b)], 2):
                s.add_clause([-var[a, b], -var[a, c], -var[b, c], -var[a, d], -var[b, d], var[c, d]])
        if r is not None:  # (I)
            for h in range(n):
                for Y in combinations([x for x in range(n) if x != h], r + 1):
                    s.add_clause([-var[h, y] for y in Y] + [var[y, z] for y, z in combinations(Y, 2)])
        if triangle:  # by symmetry inside the parts: the first lines of the three parts
            e, f, g = 3, 3 + sizes[0], 3 + sizes[0] + sizes[1]
            for x, y in ((e, f), (e, g), (f, g)):
                s.add_clause([var[x, y]])
        else:
            s.add_clause([var[x, y] for x, y in combinations(range(3, n), 2) if part[x] != part[y]])
        return s.solve()


if __name__ == "__main__":
    ok = True
    print("Check 1: Proposition 6.1 (parts r-1, r-1, r-2)")
    for r, sizes, expected in [(4, (3, 3, 2), False), (5, (4, 4, 3), False), (6, (5, 5, 4), False),
                               (4, (3, 3, 1), True), (3, (2, 2, 1), True), (3, (2, 2, 2), True)]:
        got = solve(sizes, r=r)
        ok &= got == expected
        print(f"  r={r} sizes={sizes}: {'SAT' if got else 'UNSAT'} (expected {'SAT' if expected else 'UNSAT'})")
    print("Check 2: Lemma 5.4 (all parts >= 2, one part >= 3)")
    for sizes, expected in [((3, 2, 2), False), ((2, 2, 2), True)]:
        got = solve(sizes, triangle=True)
        ok &= got == expected
        print(f"  sizes={sizes}: {'SAT' if got else 'UNSAT'} (expected {'SAT' if expected else 'UNSAT'})")
    print("all as expected" if ok else "MISMATCH")
    raise SystemExit(not ok)
