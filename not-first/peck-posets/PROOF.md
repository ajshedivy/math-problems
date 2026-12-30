**NOT FIRST: arXiv:2609.28983 (24 Sep 2026), Section 5, already disproves this with the same family (example 2 below is theirs exactly). Dropped 12:25 UTC.**

# Antichain polynomials of Peck posets need not be log-concave or unimodal

Source: J. Ding, C.-P. Dong, "Antichain generating polynomials of posets", arXiv:1905.06692v1 (2019).
Conjecture C (as returned by WebFetch): "Let Q be a connected finite Peck poset. The polynomial N_Q(x) is log-concave (hence unimodal)."
N_Q(x) = sum over antichains A of x^|A|. Peck = strongly Sperner + rank symmetric + rank unimodal. Posets there are finite, graded, connected.

**Answer: false**, already for a 10-element poset, and for distributive lattices; unimodality fails too.

Construction. Let P be a connected finite Peck poset with a minimum and a maximum, rank n, admitting a symmetric chain
decomposition; let P[t] be P with a t-element chain put below and another put above (ordinal sum).
New elements are comparable to everything, so they occur only in one-element antichains:
  N_{P[t]}(x) = N_P(x) + 2t x.

P[t] is Peck. It is graded, connected, with rank numbers 1^t, (rank numbers of P), 1^t: symmetric and unimodal.
Let C_1,...,C_m be the chains of P, C_1 the one through ranks 0..n. Lengthen C_1 by the 2t new elements. Any union of k
antichains meets a chain C in at most min(k,|C|) elements, so has size <= sum_i min(k,|C_i|).
In a symmetric chain decomposition of P the k largest ranks of P have total size exactly sum_i min(k,|C_i|) (k <= n+1).
Lengthening C_1 changes nothing for k <= n+1. For k > n+1 the bound is |P| + (k-n-1), and all ranks of P plus k-n-1 of
the new one-element ranks attain it. So the k largest ranks form a maximum k-family for every k: strongly Sperner.

Examples.
1. P = 4-antichain with a bottom and a top added, t = 2: ranks 1,1,1,4,1,1,1, ten elements (the modular lattice M_4 with tails).
   N = 1 + 10x + 6x^2 + 4x^3 + x^4, and 6^2 = 36 < 40 = 10*4. Not log-concave.
2. P = 6-antichain with bottom and top, t = 4: 16 elements, N = 1 + 16x + 15x^2 + 20x^3 + 15x^4 + 6x^5 + x^6. Not unimodal.
3. P = Boolean lattice B_3, t = 17: distributive lattice, 42 elements, N = 1 + 42x + 9x^2 + 2x^3, 81 < 84. Not log-concave.
4. P = Boolean lattice B_4, t = 20: distributive lattice, 56 elements,
   N = 1 + 56x + 55x^2 + 64x^3 + 25x^4 + 6x^5 + x^6. Not unimodal (56 > 55 < 64).

General: if N_P has a nonzero x^3 coefficient, P[t] violates a_2^2 >= a_1 a_3 for all large t. If also a_2 < a_3, P[t] is not unimodal for large t.

Limits: this says nothing on the products [k] x P with P minuscule for which the authors collected evidence, nor on Conjectures B, 4.2, 4.3, 4.5.
