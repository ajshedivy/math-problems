# The two conjectures of "Permutation Polytopes of Cyclic Groups" (Baumeister, Haase, Nill, Paffenholz, arXiv:1109.0191, FPSAC 2012)

G = <g>, g with t disjoint cycles of lengths l_1..l_t, d = lcm = |G|, d_I = lcm(l_i : i in I).

**Conjecture 2.9.** "Let l >= 1. If d_I = d for all I in [t] with |I| >= ceil(t/(l+1)), then P(G) is (l+1)-neighborly", i.e. every set of at most l+1 vertices is the vertex set of a face. (Known to the authors for l = 1.) **True.**
Proof. Let S be a set of at most l+1 elements of G. The set {h in G : for every point p, h(p) in {s(p) : s in S}} is the vertex set of a face (it is given by the vanishing of matrix entries). Let h = g^m be in it. For each cycle i pick a point; there is s = g^k in S with m = k mod l_i. By pigeonhole one s serves a set I of at least ceil(t/(l+1)) cycles. So d_I = d divides m - k and h = s. The face has vertex set S. []

**Conjecture 3.7.** For odd coprime b, c >= 3 the number of facets of P(2,b,c) (cycle lengths 2b, 2c, bc) is (2^b-2)(2^c-2) + 2b + 2c + bc. **True, but not new:** P(2,b,c) is the marginal polytope of 2 x b x c tables with all two-way margins, and this same facet count is stated in Eriksson, Fienberg, Rinaldo, Sullivant (2006), arXiv:math/0405044, after Proposition 11. (That paper read only through a page reader.) A short proof:
Vertices are triples (i,j,k) in Z_2 x Z_b x Z_c. Affine functions on P are f = u(i,j) + v(i,k) + w(j,k). Write P_{jk} = f(0,j,k), Q_{jk} = f(1,j,k). As w is arbitrary, the functions are exactly the pairs (P,Q) with P - Q in R = {r_j + s_k}. Facets correspond to nonnegative nonzero functions of minimal support.
Either P, Q are both positive at some (j,k); then minimality forces the function that is 1 on (0,j,k),(1,j,k) and 0 elsewhere: bc facets. Or (P,Q) = (h+, h-) with h in R nonzero, minimal iff h has minimal support in R (if supp h' is strictly inside supp h, a combination of h and h' conforms to the signs of h with smaller support).
Replacing s by -s, R is the space of potential differences (tensions) of the complete bipartite graph K_{b,c}; its minimal-support vectors are, up to scalars, the bonds, each with two signs. Bonds are partitions of the vertices into two connected parts: b + c with a single-vertex part, and (2^b-2)(2^c-2)/2 where both parts meet both sides. Total bc + 2(b+c) + (2^b-2)(2^c-2). []

check.py: the count matches the authors' Table 1 (211, 797, 3839, 15373); Conjecture 2.9 tested exhaustively on 446 small instances.
