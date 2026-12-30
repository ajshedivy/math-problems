# The Moshkovitz-Shapira conjecture on K_{s,t}-saturated bipartite graphs is true

Sources (read through a fetch tool, compare with the PDFs):
- G. Moshkovitz, A. Shapira, Exact bounds for some hypergraph saturation problems, JCTB 111 (2015), arXiv 1209.3598, Conjecture 1:
  "For every p, q there is an integer n_0 such that for every n >= n_0 we have S_n(p,q) = S_n(p,q)[ordered] - floor((q-p)^2/4)", where the ordered number is
  n^2-(n-p+1)(n-q+1) (Bollobas, Wessel). S_n(p,q) is the minimum number of edges of an n x n bipartite graph in which
  "any addition of a new edge between its two classes creates a copy of K_{p,q}" (in either orientation).
- W. Gan, D. Korandi, B. Sudakov, K_{s,t}-saturated bipartite graphs, European J. Combin. 45 (2015) 12-20, arXiv 1402.2471, Conjecture 1.1:
  every such graph "contains at least (s+t-2)n - floor(((s+t-2)/2)^2) edges" for n >= n_0. They prove (s+t-2)n - (s+t-2)^2.
- D. Chakraborti, D. Chen, M. Hasabnis, SIAM J. Discrete Math. 35 (2021), arXiv 2009.07651, Conjecture 1.1 (graph also required to be K_{s,t}-free);
  proved there for s = t-1 and for K_{2,4}.
The introduction of 1402.2471 and the third paper require the graph to be K_{s,t}-free; the wording we read in 1209.3598 does not. The theorem below covers both definitions.

Definition. G is a bipartite graph with sides U, U'. G is *saturated* if for every non-adjacent u in U, v in U', the graph G + uv
contains a K_{s,t} using the edge uv, with the s-side in U or in U'. (G itself may contain K_{s,t}.)

## Theorem. Let 1 <= s <= t, n >= s-1, |U| = |U'| = n, and let G be saturated. Then e(G) >= (s+t-2)n - floor((s+t-2)^2/4).

Notation. N(v) = neighbourhood; N(Q) = common neighbourhood of a set Q on one side. Put
T  = { Q subset of U  : |Q| = s, |N(Q)| >= t-1 },   T' = { Q' subset of U' : |Q'| = s, |N(Q')| >= t-1 }   ("tight" sets).
R^U has basis e_u; R^A (A subset of U) is the set of vectors supported in A.

**Step 1 (two quotient spaces).** Choose g_u in R^(s-1), u in U, such that any s-1 of them are linearly independent
(moment curve). For Q in T the s vectors g_u, u in Q, satisfy a linear relation sum_{u in Q} z_Q(u) g_u = 0, z_Q != 0, and all
s coefficients are nonzero (a zero coefficient would give a relation among s-1 of the g_u). View z_Q as a vector of R^U with
support exactly Q. Let Z = span{ z_Q : Q in T }, V = R^U / Z, r = dim V, and a_u = image of e_u in V. Then
 (i)  if Q in T and u in Q then a_u is in span{ a_w : w in Q, w != u };
 (ii) any s-1 of the a_u are linearly independent, and r >= s-1: Z lies in the kernel of the map e_u -> g_u, so that map
      (onto R^(s-1), as n >= s-1) factors through V.
Define Z', V', r', b_v (v in U') in the same way for U' and T'.

**Step 2.** For v in U' let A(v) = span{ a_u : u in N(v) }. Claim: e(G) >= (t-1)(n-r) + sum_v dim A(v).
A(v) is the image of R^N(v), so dim A(v) = |N(v)| - dim(Z cap R^N(v)). Since dim Z = n-r, pick Q_1,...,Q_(n-r) in T with
z_(Q_i) a basis of Z. Those with Q_i inside N(v) give independent vectors of Z cap R^N(v). Hence
 sum_v (|N(v)| - dim A(v)) >= sum_v #{ i : Q_i inside N(v) } = sum_i |N(Q_i)| >= (t-1)(n-r).

**Step 3.** Claim: sum_v dim A(v) >= r r' + (s-1)(n-r').
Let Phi : direct sum over v in U' of A(v) -> V tensor V', Phi((x_v)_v) = sum_v x_v tensor b_v.
*Phi is onto.* Its image M is the span of all a_u tensor b_v with uv an edge. The a_u span V and the b_v span V', so it is enough that
a_u tensor b_v is in M for each non-edge uv. Adding uv creates a K_{s,t} containing uv. If its s-side Q lies in U, then u in Q,
Q\{u} is inside N(v), and N(Q) (in G) contains the t-1 vertices other than v of the t-side, so Q in T.
By (i) a_u is in span{ a_w : w in Q\{u} }, and wv is an edge for these w, so a_u tensor b_v is in M. If the s-side lies in U', the same
argument with b_v works (v in Q' in T', Q'\{v} inside N(u)).
*Kernel of Phi.* dim Z' = n-r'; pick Q'_1,...,Q'_(n-r') in T' with z'_i := z'_(Q'_i) a basis of Z'. Let X_i = span{ a_u : u in N(Q'_i) }.
|N(Q'_i)| >= t-1 >= s-1, so dim X_i >= s-1 by (ii). For x in X_i the vector (z'_i(v) x)_(v in U') lies in the direct sum: for v in Q'_i,
N(Q'_i) is inside N(v), so x is in A(v); for other v the entry is 0. Phi maps it to x tensor (sum_v z'_i(v) b_v) = 0. In V tensor R^U' these vectors form the
subspaces X_i tensor z'_i, whose sum is direct because the z'_i are independent. So dim ker Phi >= (s-1)(n-r').
Rank-nullity gives the claim.

**Step 4.** Steps 2, 3: e(G) >= (t-1)(n-r) + (s-1)(n-r') + r r'. Exchanging U and U': e(G) >= (t-1)(n-r') + (s-1)(n-r) + r r'.
By symmetry assume r >= r'. Put m = s+t-2. The second bound equals
 m n + r (r' - (s-1)) - (t-1) r'  >=  m n + r'(r' - (s-1)) - (t-1) r'  =  m n + r'(r' - m)  >=  m n - floor(m^2/4),
using r' >= s-1 and r >= r', and that r' is an integer. QED

## Upper bound (known construction, with proof; Moshkovitz-Shapira, in the form given by Gan-Korandi-Sudakov, one part)
Let v = floor(m/2), m = s+t-2; then s-1 <= v < t. Assume n - v >= t-s, i.e. n >= floor((3t-s)/2) - 1 (this is >= t-1).
U = V u W, U' = V' u W', |V| = |V'| = v. Join V to V' completely; put a (t-s)-regular bipartite graph between W and W';
fix S in V, S' in V' with |S| = |S'| = s-1; join S to all of W' and S' to all of W. Edges: v^2 + (n-v)(t-s+2(s-1)) = mn - v(m-v) = mn - floor(m^2/4).
*No K_{s,t} (so both definitions are met):* vertices of an s-side have degree >= t; those of W, W' have degree t-1. So an s-side lies in V (or V'); its t-side has t > v
vertices, so it contains some w' in W', which has only s-1 neighbours in V. *Saturated:* a non-edge has an end in W or W', say w in W, and
other end y in U'\N(w). S u {w} (s vertices) and N(w) u {y} (t vertices; N(w) = S' u (t-s vertices of W')) are complete to each other
after adding wy, since S is joined to all of U'. The case w' in W' is symmetric.

**Corollary.** sat(K_{n,n}, K_{s,t}) = (s+t-2)n - floor((s+t-2)^2/4) for all 1 <= s <= t and all n >= floor((3t-s)/2)-1
(= floor((s+t-2)/2) + t-s), under either definition. This is the conjecture, with an explicit n_0.

## Unequal sides (asked in the concluding remarks of Gan-Korandi-Sudakov)

**Theorem 2.** Let 1 <= s <= t, sides |U| = p <= q = |U'|, D = q - p, m = s+t-2, p large (p >= s-1 for the lower bound). The minimum number of edges is
   m p - floor((m-D)^2/4)            if D <= t-s,
   (t-1)(p-s+1) + (s-1) q            if D >= t-s.      (the two agree at D = t-s)

Lower bound. Steps 1-3 never use |U| = |U'|: with k = s-1, l = t-1 and the same r, r' >= k they give
 e >= F1 := l(p-r) + k(q-r') + r r'   and   e >= F2 := k(p-r) + l(q-r') + r r'.
Let f(r) = m p + r^2 + (D-m) r; this is F1 = F2 at r' = r + D. If r' >= r+D then F1 - f(r) = (r-k)(r'-r-D) >= 0. If r' <= r+D put x = r'-D <= r;
if x >= k then F2 - f(x) = (r'-k)(r-x) >= 0; if x < k then F2 >= (r = k is smallest, as r' >= k) kp + lq - k^2 - (l-k) r' >= the same at r' = k+D, which is f(k).
So e >= min over integers r >= k of f(r). The vertex of f is (m-D)/2, which is >= k iff D <= t-s; this gives the two cases (f(k) = l(p-k)+kq).
Constructions. D <= t-s: as before with |V| = v = floor((m-D)/2), |V'| = v+D, |W| = |W'| = p-v; here s-1 <= v and v+D <= t-1, so the
argument for equal sides applies word for word. D >= t-s: V = S, V' = S' of size s-1 joined to everything on the other side; each w in W gets exactly t-s neighbours in W',
spread so that every w' in W' gets at most t-s (possible since |W'| >= |W|). No vertex outside V, V' has degree >= t and |V|, |V'| < s, so there is no
K_{s,t}; a non-edge ww' is handled by S u {w}, N(w) u {w'}. QED

**Checks.** check_ms.py (exact arithmetic mod 1000003; every inequality and the ontoness of Phi, on random saturated graphs, K_{s,t}-free or not, and on the
construction); exhaust_ms.cpp (all n x n graphs with n <= 5: the minimum equals the formula whenever n is in range)
and exhaust_pq.cpp (all p x q graphs, p < q, pq <= 28: same); MS.lean: `MS.moshkovitz_shapira`
(lower bound, no freeness needed) and `MS.sat_eq`, `MS.sat_eq'` (exact value under each definition), `MS.unequal_small`, `MS.unequal_large`
(lower bounds of Theorem 2; its constructions are not in Lean), standard axioms only.
