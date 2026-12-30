# Conjectures 7.3 and 7.4 on plane graphs with large faces are true

30 December 2026. Found, written and checked by AI. No human mathematician has reviewed it, and it is not proved in Lean.

Source: B. Du Preez, *Plane graphs with large faces and small diameter*, Australas. J. Combin. 80(3) (2021) 401-418, https://ajc.maths.uq.edu.au/pdf/80/ajc_v80_p401.pdf

G is a finite simple 2-edge-connected plane graph with minimum face-degree μ (mu below), girth g and diameter D.

| Statement in the paper | Answer |
|---|---|
| Conjecture 7.3: for an integer k ≥ 0, if μ ≥ 2D − k then μ − g ≤ k (k = 0 is the paper's Corollary 5.6) | True |
| Conjecture 7.4: D ≥ (2μ − g − 1)/2 | True |

Both follow from one theorem, so this is one result, not two: **if μ > g then D ≥ μ − ⌊g/2⌋**, and this is best possible for every g ≥ 3.

**Please compare with the PDF.** The paper was read through a tool that returns short quotes. The displayed formula of 7.4 came out garbled and was rebuilt. It agrees with a remark in the paper and with Conjecture 4.36 of the author's 2020 thesis.

In the proof, u is union, n is intersection, and h = floor(g/2).

## Theorem. If mu > g then D >= mu - floor(g/2). This is sharp for every g >= 3 and infinitely many mu.

Both conjectures follow. Always mu >= g. If mu = g, 7.3 is trivial (k >= 0), and 7.4 reads D >= (mu-1)/2, which is
the standard bound girth <= 2D + 1 for a graph with a cycle. If mu > g, then D >= mu - g/2, which is stronger than 7.4; and
mu - g <= 2D - mu <= k whenever mu >= 2D - k, which is 7.3.

## Proof
h = floor(g/2) >= 1. No bridges, so every edge lies on exactly two faces and the boundary edge set E(f) of a face
is an element of the cycle space (all degrees even).

**Setting.** C is a shortest cycle. No face has boundary C (its degree would be g < mu), so each side of C contains
edges of G, and at least two faces. Let S be one closed side (a closed disc bounded by C), G_S = G n S. The depth
d(x) of x in S is dist_G(x, C); a foot of x is a vertex of C at distance d(x). A shortest path from x to C stays in
S and meets C only at its end. Along it the depth drops by one at each step, and every foot of a vertex on it that
can be reached is a foot of x. Let r_S be the largest depth in S.

**Fact 0 (leaf faces).** Let H be a plane graph and T a spanning tree of H. The duals of the edges outside T form a
spanning tree of the dual graph. If f is a leaf of that dual tree, with single non-tree edge e, and f borders each of its
edges once, then E(f) is the fundamental cycle of e in T (E(f) is a cycle-space element whose only non-tree edge is e).

**Step 1. mu <= 2 r_S + 1 + h.** Let F be a BFS forest in S rooted at V(C) (each vertex off C is joined to a
neighbour of smaller depth), and K = C u F. G_S has no bridge, since a bridge of G_S inside S would be a bridge of G. Take c in E(C); K - c is a spanning tree of G_S. The outer face of G_S
has only the non-tree edge c, so it is a leaf of the dual tree; deleting it leaves a tree on the faces inside S (at least 2),
whose edges are the duals of the edges outside K. Take two leaves of it. For such a leaf f there is exactly one edge
uv of E(f) outside K, and E(f) lies in the span of C and of {uv} + (F-paths P_u, P_v of u, v to C) + (an arc between their roots). So
   |E(f)| <= 1 + d(u) + d(v) + |A_f|,   A_f = E(f) n E(C),
where A_f is an arc of C joining the roots p of u and q of v, or, if p = q, is empty or C. Each edge of C is on one face inside
S, so the sets A_f are disjoint and one of the two leaves has |A_f| <= h. For it mu <= |E(f)| <= 2 r_S + 1 + h.

**Step 2. Reduction.** Let r1, r2 be the largest depths on the two sides. Every path from one side to the other meets
C, so D >= r1 + r2 >= mu - 1 - h. Suppose the Theorem fails: D <= mu - 1 - h. Then all are equalities:
r1 = r2 = r, D = 2r, mu = 2r + 1 + h. Here r >= 1, since r = 0 gives mu = 1 + h < g.
(*) If x, y are of depth r on different sides, then d(x,y) <= 2r, so x and y have a common foot.

**Step 3. Every vertex y of depth r (either side) has two feet at C-distance h.** Let S be the side not containing y
and Y the set of feet of y. By (*) every depth-r vertex of S has a foot in Y. Choose F so that a vertex with a foot in Y
gets a parent with a foot in Y; then such vertices have roots in Y. The leaf f of Step 1 with |A_f| <= h now
has 2r+1+h <= |E(f)| <= 1 + d(u) + d(v) + |A_f|, so d(u) = d(v) = r and |A_f| = h. As 1 <= h < g, A_f is an arc with h edges
between p != q, and p, q are roots of depth-r vertices, so p, q in Y. (h <= g/2, so their C-distance is h.)

**Step 4. The region R.** Fix one side S. Among all vertices of S with two feet at C-distance h let w have the smallest depth, t; so
1 <= t <= r. Let p, q be two such feet, P1, P2 shortest paths from w to p, q, and A an arc of C from p to q with h edges.
P1 and P2 meet only in w (a common vertex would have the feet p and q and smaller depth). So
Z = P1 u P2 u A is a cycle of length 2t + h < mu. Let R be the closed disc in S bounded by Z; faces of G n R inside R
are faces of G. R n C = A: C is the boundary of S, so no point of C is in the interior of R, and Z n C = A because P1 and P2 meet C only at p and q. As |Z| < mu, R contains at least two faces.
Each vertex x of R has a shortest path to C inside R ending on A: follow any one to its first vertex on Z and continue along P1
or P2 (or stop on A). So there is a BFS forest in R rooted at V(A), with true depths, containing P1 and P2 - e*, where
e* is the edge of P2 at w. With A it forms a spanning tree T of G n R. The outer face of G n R has the single non-tree edge
e*, so it is a leaf of the dual tree; let f be another leaf, with non-tree edge xy. By Fact 0
  mu <= |E(f)| <= 1 + d(x) + d(y) + |E(f) n A| <= 1 + 2r + h,
so equality holds: d(x) = d(y) = r, and E(f) contains all of A. E(f) is thus a cycle consisting of xy, the tree path of x to
one end of A, the tree path P_y of y to the other end, and A. Name x, y so that x has root p and y has root q.

**Step 5. x has a shortest path Q to q inside R.** If x is on P1 then r = d(x) <= t, so x = w and Q = P2. If x is on P2 it is
clear. Otherwise x is not on Z (d(x) >= 1). Suppose there is no such Q. By Step 3 x has feet s, s' at C-distance h, with
shortest paths Q_s, Q_s'. Let z be the first vertex of Q_s on Z.
 - z is not on P2 (else go x to z in R, then along P2 to q). In particular z is not w or q.
 - z is not an inner vertex of A: both edges of A at z belong to the cycle E(f), and f lies inside R, so near z the part of R
   between these two edges belongs to f and G has no other edge there.
 So z is on P1 - w (possibly z = p). The same holds for the first vertex z' of Q_s' on Z. Say d(z) >= d(z'). Going from z along P1 to z' and
 on along Q_s' is a shortest path to C, so z has both feet s and s', and d(z) < t (and d(z) >= 1 as s != s').
 This contradicts the choice of w.

**Step 6. Contradiction.** Q and P_y are shortest paths to C from x and from y, both to q, and y is not on Q (y != x has
depth r). Let m be the first vertex of Q after x that lies on P_y. Then Z' = xy u P_y[y,m] u Q[x,m] is a cycle in R of length
1 + 2(r - d(m)). Let R' be the closed disc in R bounded by Z', and x' the neighbour of x on Q. Vertices inside R' are not on C.
No vertex other than x has a shortest path to C through x, because d(x) = r is maximal. Hence there is a tree T'
on the vertices of R' other than x, rooted at m, in which z is joined to m by a path of length d(z) - d(m), containing
P_y[y,m] and Q[x',m]: an inner vertex of R' takes as parent any neighbour of smaller depth (it is in R' and is not x), a vertex
of Z' other than x, m takes the next vertex of Z' towards m. T' + xx' is a spanning tree of G n R', and the outer face of
G n R' has the single non-tree edge xy. Let f' be another leaf of the dual tree; it is a face of G, and E(f') is
the fundamental cycle of its non-tree edge ab. If x is not a or b, |E(f')| <= 1 + 2r. If a = x, the tree path is
x, x', ..., b, so |E(f')| <= 1 + 1 + (r-1) + r = 2r + 1. Either way |E(f')| <= 2r + 1 < 2r + 1 + h = mu, a contradiction. QED

**Sharpness.** Take the cycle C_g, two vertices p, q at distance h on it, and join them by a path with l edges inside and another
outside, l >= g, l odd (and large). The faces have degrees l + h and l + g - h, the girth is g, and the diameter is l, so mu = l + h and
D = mu - h. Diameter: for c on C, with distances a, b to p, q (a+b <= g-h), and x on a new path at distance i from p,
d(c,x) <= min(a+i, b+l-i) <= (g-h+l)/2 <= l; the two new paths form a 2l-cycle, so all other distances are <= l; and the inside vertex at
distance (l-1)/2 from p and the outside vertex at distance (l+1)/2 from p are at distance min(l, l-1+h, l+1+h) = l. (Checked by computer for g = 3..8 and six values of l each.)

## What was checked

- A separate AI session read every step and found no gap. The two clarifications it asked for are included above.
- Its own programs tested the theorem on every plane graph with at most 11 vertices, and on those with 12 or 13 vertices and at most 16 edges. 54,410 labelled embeddings had μ > g, 13,108 of them with equality, and none failed. 34,414 random larger graphs with μ > g, up to 128 vertices, did not fail either.
- `check_plane.py` in this folder is our own earlier test.
- We found no earlier proof. Google Scholar, MathSciNet, zbMATH and the author's 2022 slides could not be read, so an earlier proof is possible.
