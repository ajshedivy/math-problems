"""Build the 242-vertex, 1683-edge graph from the lists in the paper and check it. Usage: python3 build242.py [output file]
Vertices: point (x,y) is 11x+y, line [m,b] is 121+11m+b."""
import sys
q = 11
S = {s * s % q for s in range(q)}
F = set(range(q))
W = {1: {0, 1}, 2: F, 3: F, 4: set(), 5: set()}
V = {1: {7, 8}, 2: set(), 3: set(), 4: F, 5: F}
G = "01 02 09 13 1a 24 25 35 36 46 57 68 69 79 7a 8a"
H = "04 05 07 16 18 26 27 29 37 38 3a 48 59 5a 6a 89"
G, H = ([(int(e[0], 11), int(e[1], 11)) for e in s.split()] for s in (G, H))

for d in W:                                   # condition (1)
    assert not V[d] & {(w + s) % q for w in W[d] for s in S}
for edges, allowed in ((G, W), (H, V)):       # only allowed pairs are used
    assert len(set(edges)) == 16
    for a, b in edges:
        d = (b - a) % q
        assert (a in allowed[d]) if d <= 5 else (b in allowed[q - d])

quarter = pow(4, -1, q)
E = {(q * x + (m * x + b) % q, 121 + q * m + b) for x in F for m in F for b in F}
for x in F:
    for a, b in G:
        E.add(tuple(sorted(q * x + (t + x * x) % q for t in (a, b))))
for m in F:
    for a, b in H:
        E.add(tuple(sorted(121 + q * m + (t - m * m * quarter) % q for t in (a, b))))

N = [set() for _ in range(242)]
for a, b in E:
    N[a].add(b)
    N[b].add(a)
assert len(E) == 1683
for a in range(242):
    for b in range(a):
        assert len(N[a] & N[b]) <= (0 if b in N[a] else 1), "triangle or 4-cycle"
print("242 vertices, 1683 edges, no triangle, no 4-cycle")
if len(sys.argv) > 1:
    with open(sys.argv[1], "w") as f:
        f.writelines(f"{a} {b}\n" for a, b in sorted(E))
