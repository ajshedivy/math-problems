**NOT FIRST.** The abstract of D. Day, "On the Neighbourhood Polynomial", MSc thesis, Dalhousie 2017 (dalspace.library.dal.ca/items/f269c674-8823-46ac-aa96-518c932175a8), says it answers this question: the closure of the complex roots is C. We could not open the thesis itself. The proof below was found independently.

# Roots of neighbourhood polynomials are dense in C

Source: J. I. Brown, R. J. Nowakowski, "The neighbourhood polynomial of a graph", Australas. J. Combin. 42 (2008)
55-68, https://ajc.maths.uq.edu.au/pdf/42/ajc_v42_p055.pdf . Quoted: "we conjecture that the roots are dense in
the complex plane"; Problem 1: "Is the closure of the roots of neighbourhood polynomials the entire complex
plane C?" Their Theorem 8: the closure contains C except possibly the open unit disc centred at -1.

Definition. N_G(x) = sum of x^|U| over all U in V(G) (U empty included) whose members have a common neighbour.
Disjoint unions (paper, Lemma 3; graphs may be disconnected): N_{G+H} = N_G + N_H - 1.
Put e_G(x) = (N_G(x) - 1)/x, a polynomial with e_G(0) = number of non-isolated vertices. Then e is additive over
disjoint unions. Write y = 1 + x. "Vectors positively span C" = every complex number is a non-negative combination.

## Lemma 1. If finitely many graphs G_1..G_s (each with an edge) have e_{G_i}(x0) positively spanning C, then x0 is a
limit of roots of N of disjoint unions of copies of the G_i.
Proof. Positive spanning gives strictly positive reals a_i with sum a_i e_{G_i}(x0) = 0 (write -sum e_{G_i}(x0)
as a non-negative combination and add). F = sum a_i e_{G_i} is not the zero polynomial, as F(0) > 0. Take integers
q -> oo and m_i >= 1 with m_i/q -> a_i, and G = union of m_i copies of G_i. Then
N_G(x)/q = 1/q + x sum (m_i/q) e_{G_i}(x) -> x F(x) uniformly on compact sets, x F is a nonzero polynomial with
F(x0) = 0, so by Hurwitz's theorem N_G has a root tending to x0. QED

Positive spanning by finitely many vectors is stable under small changes of the vectors and under scaling each by a
positive number. Roots come in conjugate pairs, and a closed set containing {Im x > 0, |x+1| != 1} and its
conjugate is C. So fix x0 with Im x0 > 0 and |y0| != 1, y0 = 1 + x0.

## Case |y0| > 1: stars.
K_{1,d}: N = y^d + x, so e = (y^d - 1)/x + 1 (d >= 1). Let t = arg y0, 0 < t < pi. The multiples of t mod 2 pi
are either dense in the circle or, infinitely often each, the vertices of a regular n-gon with n >= 3. So the unit
vectors (y0/|y0|)^d (|x0|/x0) for suitable three or more arbitrarily large d positively span C with a fixed margin, and
|x0| e(x0)/|y0|^d differs from them by O(|y0|^-d). Lemma 1 applies.

## Case |y0| < 1 (the open part). Then Re x0 < 0.
Four kinds of graph:
 (1) K_2: e = 2.
 (2) P_3: N = 1 + 3x + x^2, e = 3 + x.
 (3) H_p, incidence graph of the projective plane of prime order p: d-regular with d = p+1, h = 2(p^2+p+1) vertices, no
     4-cycle. Two vertices have at most one common neighbour, so N = 1 + hx + h(y^d - 1 - dx) and
     e/h = 1 - d + (y^d - 1)/x. At x0 the last term is bounded, so e/(hd) -> -1 as p -> oo.
 (4) G_k: bipartite, one side the 3k symbols (i,a), i in {1,2,3}, a in [k]; other side the k^3 words w in [k]^3;
     (i,a) ~ w iff w_i = a. Sets of symbols with a common neighbour: at most one symbol per coordinate, giving
     (1+kx)^3. Nonempty sets of words with a common neighbour: inclusion-exclusion over the sets T of symbols
     (T with two symbols in one coordinate contributes 0; otherwise |T| = j fixes k^(3-j) words):
       3k (y^{k^2} - 1) - 3k^2 (y^k - 1) + k^3 x.
     So x e = (1+kx)^3 - 1 + 3k(y^{k^2} - 1) - 3k^2(y^k - 1) + k^3 x, and as |y0| < 1,
     e(x0)/k^3 -> (x0^3 + x0)/x0 = 1 + x0^2 as k -> oo.
The limit vectors are 2, 3 + x0, -1, 1 + x0^2. Here Im(3 + x0) = Im x0 > 0 and
Im(1 + x0^2) = 2 Re x0 Im x0 < 0. A positive real, a negative real, a vector above and one below the real axis
positively span C. By stability, so do the actual vectors for p and k large. Lemma 1 applies. QED

Theorem. The roots of neighbourhood polynomials are dense in C.

Check: check_neigh.py computes N by brute force from the definition for K_2, P_3, K_{1,d}, G_2 and H_2 (Heawood
graph) and compares with the formulas, then builds explicit unions with exact integer coefficients and finds roots
near sample points inside the disc |x+1| < 1.
