# Six open items of "On permutation polytopes"

30 December 2026.

**Everything here was found, written and checked by AI (Claude). No human mathematician has reviewed it.** "A separate AI session" below means another session of the same AI, so it is not an independent reviewer in the usual sense.

## Summary

The paper is B. Baumeister, C. Haase, B. Nill, A. Paffenholz, *On permutation polytopes*, Adv. Math. 222 (2009) 431–452, [arXiv:0709.1615](https://arxiv.org/abs/0709.1615). The strongest results come first.

| Item | Answer | Lean 4 proof | Read by a separate AI session |
|---|---|---|---|
| Conjecture 5.1: every d-dimensional permutation polytope comes, up to combinatorial equivalence, from a group on at most 2d points | **False.** One of dimension 29 needs 60 points | Yes, `Poly.lean` | Yes, both the short proof below and the Lean file |
| Conjecture 5.2: every permutation representation has a stably equivalent one of degree at most 2d | **False**, same example | Yes, `Poly.lean` | Yes, including the Lean file |
| Conjecture 5.6: the free sum of two centrally symmetric faces is again a face of a permutation polytope | **True**, even up to affine equivalence | Yes, `FreeSum56.lean` | Yes, both the written proof and the Lean file |
| Conjecture 5.7: the wedge over a face F′ of F is a face of a permutation polytope if, or only if, the vertices outside F′ form a face | **"Only if" is true. "If" is false**, provided wedges over faces that are not facets are allowed | Yes, `OnlyIf57.lean` and `Wedge57.lean` | Yes, both the written proof and the Lean file |
| Conjecture 4.4: the types Q₁ and Q₂ do not occur as 4-dimensional faces | **True** | Yes, `Q12.lean`, for the facet lists as we read them in Table 2 | Yes, both the written proof and the Lean file |
| Question 5.5: is there a centrally symmetric face that is not built from smaller ones by products and free sums? | **Yes**, the 6-dimensional demicube | Yes, `Q55.lean` | Yes, both the written proof and the Lean file |

We found no earlier answer to any of them. One of the authors listed 4.4 and 5.2 as open in [2017 slides](https://www.math.uni-bielefeld.de/~baumeist/wop2017/slides/Nill_talk.pdf).

# Part 1. Conjectures 5.1 and 5.2 are false

## The conjectures

> **Conjecture 5.1.** Let P be a d-dimensional permutation polytope. Then there exists a permutation group G ≤ S_{2d} such that P(G) is combinatorially equivalent (or stronger, lattice equivalent) to P.
>
> **Conjecture 5.2.** Let ρ be a permutation representation of a finite group G with d := dim P(ρ). Then there exists a stably equivalent permutation representation ρ′: G → S_n such that n ≤ 2d.

In the paper a permutation representation is a *faithful* homomorphism G → S_n. P(G) is the convex hull of the permutation matrices of G. Combinatorially equivalent means isomorphic face lattices. Stably equivalent means having the same non-trivial irreducible constituents over ℂ (their Theorem 2.4). The dimension d is the sum of the squared degrees of those constituents (their Theorem 2.5). The authors call 5.1 "daring".

## The example

Let G = Z₂⁵ × Z₃², of order 288, with elements (x, y). For each of the 10 pairs (i, j), 1 ≤ i ≤ 5, 1 ≤ j ≤ 2, take an orbit of 6 points on which G acts through (x_i, y_j) ∈ Z₂ × Z₃ by translation. This is a faithful action on 60 points.

Write u_i for the character (−1)^{x_i} and v_j for ω^{y_j}, and write the dual group additively. The non-trivial constituents are

- u_i (5 of them), ±v_j (4), and u_i ± v_j (20).

So **d = 29 and 2d = 58**.

**Theorem.**
- (A) Every permutation representation of G stably equivalent to this one has degree at least 60. So Conjecture 5.2 is false.
- (B) Every permutation group G′ with P(G′) combinatorially equivalent to P = P(G) has degree at least 60. So Conjecture 5.1 is false, even in its weaker form.

With s and t in place of 5 and 2, the dimension is s + 2t + 2st and both parts give degree at least 6st: (A) for all s, t, and (B) for t ≥ 2 and s ≥ t + 2. This exceeds 2d exactly when (s−2)(t−1) > 2. The ratio of degree to dimension tends to 3 as s and t grow.

## Proof of (A)

Let I₀ = {0} ∪ {u_i} ∪ {±v_j} ∪ {u_i ± v_j}. Since G is abelian, an orbit G/K contributes exactly the characters trivial on K. These form a subgroup W of the dual group with |W| = |G/K|. For a stably equivalent representation, each W lies inside I₀, and the W's together cover I₀.

Suppose W contains u_i + v_j. Then W is the product of its 2-part and its 3-part. The 2-part lies in {0, u₁, …, u₅} and contains u_i, so it is {0, u_i}, because u_i + u_k is not in I₀. In the same way the 3-part is {0, ±v_j}. So |W| = 6, and W contains no u_k + v_l other than u_i + v_j. The 10 pairs therefore need 10 different orbits of size 6. ∎

## Proof of (B)

For g, h in a permutation group G′ let S(g, h) = {k ∈ G′ : for every point p, k(p) is g(p) or h(p)}.

**Fact (Corollary 3.4 of the paper).** S(g, h) is the vertex set of the smallest face containing g and h. *Reason.* It is a face, cut out by setting matrix entries to 0. If k is in S(g, h) then so is k* = g k⁻¹ h, and k + k* = g + h as matrices, so every face containing g and h contains k. Call k* the opposite of k in S(g, h).

So a bijection that preserves faces also preserves the sets S(g, h). Moreover S(ag, ah) = a·S(g, h) and S(ga, ha) = S(g, h)·a.

**The sets S for P.** Write vertices as (x, y). If x ≠ x′ and y ≠ y′, then S((x,y),(x′,y′)) has only these two elements, so they form an edge. If y = y′, then S is a cube whose dimension is the number of coordinates where x and x′ differ (at most 5). If x = x′, it is a cube whose dimension is the number of coordinates where y and y′ differ (at most 2).

Now let P(G′) be combinatorially equivalent to P. Label the elements of G′ by the pairs (x, y); after multiplying by a fixed element we may take (0, 0) to be the identity 1.

**1. Two normal subgroups.** Two vertices have the same y exactly when they are joined by a chain of pairs whose S is a cube of dimension at least 3. Two vertices have the same x exactly when they are joined by a chain of pairs that are not an edge and do not have the same y. Both descriptions use only the sets S, so left and right multiplication preserve "same y" and "same x". Hence Q = {(x, 0)} and N = {(0, y)} are normal subgroups of G′, with |Q| = 32, |N| = 9 and Q ∩ N = 1. So elements of Q commute with elements of N.

**2. Disjoint supports.** Let q_i ∈ Q be the element with x = the i-th unit vector, and ν_a ∈ N the element with y = the a-th unit vector. Let q₀ = (1…1, 0). Then Q = S(1, q₀), and the opposite of q_i in it is the vertex r with x = 1…1 − (unit vector i), because this is the only r with S(r, q_i) = Q. For k ≠ i, q_k lies in S(1, r). If q_i moves a point p, then q_i(p) = q₀(p), so r(p) = p, so q_k(p) = p. So no point is moved by both q_i and q_k. In the same way, using S(1, (0, 11)), no point is moved by both ν₁ and ν₂.

**3. Orders.** q_i² = 1: it lies in Q = S(1, q₀), so if q_i moves p, then q_i²(p) is p or q₀(p) = q_i(p), and the second is impossible. The order of ν_a divides 9.

**4. Counting points.** Let M(i, a) be the set of points moved by both q_i and ν_a. By 2, these 10 sets are pairwise disjoint.
- *M(i, a) is not empty.* Otherwise q_i and ν_a have disjoint supports, and both lie in S(1, q_i ν_a). But no set S(1, z) of P contains both a vertex (x, 0) with x ≠ 0 and a vertex (0, y) with y ≠ 0.
- *|M(i, a)| is divisible by 6.* q_i and ν_a commute, so both map M(i, a) to itself, and neither fixes a point of it. So |M(i, a)| is divisible by 2, and by 3 because all cycles of ν_a on it have length 3 or 9.

So each of the 10 sets has at least 6 points, and n ≥ 60 > 58. ∎

The same proof works for Z₂^s × Z₃^t when t ≥ 2 and s ≥ t + 2, with "dimension at least t + 1" in step 1. In step 3 the order of ν_a is then a power of 3. It gives n ≥ 6st. Lean covers s = 5, t = 2 only.

# Part 2. The other four items

Full proofs are in `PROOF_4.4_5.5_5.6_5.7.md`. The ideas are these.

**Conjecture 5.6.** Let F₁ and F₂ be centrally symmetric faces, not single points. If e and e′ are opposite vertices of F₁, every vertex of F₁ is e·z_I, where z_I is the product of a set I of cycles of e⁻¹e′. So F₁ is described by 0/1 vectors that are exactly the 0/1 vectors in a lattice L₁, and likewise F₂. For each pair (c, d) of cycles take two new long cycles, and let vertices x of F₁ and y of F₂ act on them with exponents (x_c, x_c) and (y_d, 1−y_d). The group these generate has a face whose vertices are exactly these elements, because a parity argument shows that no other 0/1 vector can appear. That face is the free sum, up to an affine map.

**Conjecture 5.7, "only if".** In a wedge that is a face of P(H), write u₀ and u₁ for the bottom and top copy of a vertex u outside F′. The smallest face containing u₀ and u′₁ has a central symmetry, and it forces u₁ − u₀ to be the same matrix δ for all u. So all u₀ agree in the rows J where δ is not zero. If a vertex v of F′ also agreed with them there, then v + δ would be the matrix of an element of H on the face, at the top but not at the bottom, so v + δ = w₁ for some w, and v = w₀, a contradiction. So the bottom vertices that agree with the u₀ in the rows J are exactly the u₀, and they form a face. This holds for any polytope F.

**Conjecture 5.7, "if".** Let F be the Birkhoff polytope B₃, with even permutations a₁, a₂, a₃ and odd ones b₁, b₂, b₃, and let F′ = {a₁, a₂, b₃}. Its complement is a face. In a wedge over F′ the vertical edges would all be parallel, by the argument above. This fixes the one affine relation between the six top vertices: the coefficient of b₃ equals the sum of those of a₁ and a₂. A matrix entry that separates b₃ from the edge a₁a₃ then gives a contradiction. Here F′ is not a facet of F. The paper itself forms wedges over faces that are not facets (its Theorem 4.3).

**Conjecture 4.4.** If yz is an edge of a face and x another vertex, some matrix entry separates x from y and z, so the vertices split into two complementary faces with x on one side and y, z on the other. For Q₁ take the edge 1–6 and the vertex 3, for Q₂ the edge 0–6 and the vertex 1. None of the ten splittings of Q₁, or of the five of Q₂, does this. The facet lists come from the authors' TeX file and give the f-vectors printed in the paper.

**Question 5.5.** The even 0/1 words of length 6 form the demicube, a face of the polytope of Z₂⁵ acting on 12 points. It has a simplex facet, which excludes products. In a free sum every vertex of one part is joined to every vertex of the other, so the graph of non-edges is disconnected. In the demicube this graph is connected. The Lean proof excludes products differently: in a product each edge changes only one coordinate, and the triangles at a vertex of the demicube force all its edges to change the same one.

# Part 3. Checks and limits

## What was checked, and how

| Check | Outcome |
|---|---|
| Lean 4 files | All compile with no `sorry` and use only the axioms `propext`, `Classical.choice`, `Quot.sound`. Versions: Lean 4.38.0-rc2, Mathlib commit 0d82bbd2. |
| Conjecture 5.1, earlier proof | A longer proof classifies all pairs of complementary faces. `splits.py`, `reg1.g` (GAP) and `stab.py` confirm it by computer: 4,522 such faces, and among all groups that could have this polytope only Z₂⁵ × Z₃² reaches dimension 29, with ten 6-point orbits needed. A separate AI session checked it and found one gap, since repaired. The proof is in `conjectures/permutation-polytopes/NOTE_long_proof_of_5_1.md` in the project folder. |
| `check_faces.py`, `check_freesum.py`, `check_wedge_onlyif.py` | Exact computer tests of 4.4, 5.5, 5.6 and 5.7 on small cases. |
| Separate AI session on 4.4, 5.5, 5.6, 5.7 | Read every line, found no gap, and tested with its own programs: 126 free sums, and all permutation groups of order 4 to 36 on at most 8 points with polytope dimension at most 9. |
| Separate AI session on all six Lean files and the short proof of 5.1 | Rebuilt every file, compared each statement with the paper's wording as quoted, and read the short proof. No gap found. |

To run the computer check of 5.1: `python3 splits.py 5 2` (about 80 seconds, writes `splits_5_2.txt`), then `python3 stab.py LX1.txt`, and the same for `LX2.txt` and `LX3.txt`.

**How to check the Lean statements.** In each file read the definitions at the top and the last theorem.
- `Poly.lean`: `permMat`, `dimP`, `Irred`, `Occurs`, `StablyEquiv` and `conjecture_5_2_false`; then `IsFace`, `CombEquiv`, `dimG` and `conjecture_5_1_false`. `CombEquiv` is a bijection of the vertices that preserves faces in both directions.
- `FreeSum56.lean`: `IsFace`, `CentrallySymmetric`, `freeSumVertices`, `free_sum`.
- `OnlyIf57.lean`: `WedgeFace` lists the faces of a wedge; `conjecture_5_7_only_if`.
- `Wedge57.lean`: `Closed` and `Realizable` describe a polytope by its facets; `B3`, `wedgeB3`, `conjecture_5_7_if_false`. The wedge is given there as a list of facets. That this list is the geometric wedge was checked by a program, not in Lean.
- `Q12.lean`: the facet lists `Q1`, `Q2`.
- `Q55.lean`: `CentrallySymmetric`, `IsProduct`, `IsFreeSum`, the group `E` and `question_5_5`. It is stated for products and free sums of any two polytopes with at least two vertices each, up to combinatorial equivalence.

## What we have not read

- The PDF, on arXiv or in the journal. The statements were quoted from the arXiv version, in full sentences but in pieces, by a tool that reads the page and answers in its own words. **A person should compare the statements, the definitions and Table 2 with the PDF.** The paper does not define "wedge" in the text we saw. If only wedges over facets are meant, the counterexample to the "if" half of 5.7 does not apply.
- Most citing papers. Semantic Scholar lists 34; about ten were opened, the rest are known by title only. A 2017 paper by Salman and Hameed, *Equivalent of permutation polytopes with applications*, says in its abstract that it proves an open conjecture on when permutation polytopes are equivalent. We could not open it.
- A keyword search of OpenAlex (30 December) showed no title that answers any of the six.

For Conjecture 5.1, a bound of the form C·d with C ≥ 3 is not excluded.

**Most useful questions for a specialist:** is a failure of 5.1 or 5.2 already known, and does 5.7 mean wedges over arbitrary faces?
