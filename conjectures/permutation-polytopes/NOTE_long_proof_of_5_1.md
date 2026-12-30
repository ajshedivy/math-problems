# Counterexample to two conjectures on permutation polytopes

30 December 2026.

**This example and its proof were found, written and checked by AI (Claude). No human mathematician has reviewed them.** The refutation of Conjecture 5.2 is also proved in Lean 4 (file `Poly.lean`). The refutation of Conjecture 5.1 is not. "A separate AI session" below means another session of the same AI, so it is not an independent reviewer in the usual sense.

## The conjectures

B. Baumeister, C. Haase, B. Nill, A. Paffenholz, *On permutation polytopes*, Adv. Math. 222 (2009) 431–452, [arXiv:0709.1615](https://arxiv.org/abs/0709.1615).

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

Part (B) is claimed only for this example. For part (A), with s and t in place of 5 and 2, the dimension is s + 2t + 2st and (A) gives degree at least 6st. This exceeds 2d exactly when (s−2)(t−1) > 2.

## Proof of (A)

Let I₀ = {0} ∪ {u_i} ∪ {±v_j} ∪ {u_i ± v_j}. Since G is abelian, an orbit G/K contributes exactly the characters trivial on K. These form a subgroup W of the dual group with |W| = |G/K|. For a stably equivalent representation, each W lies inside I₀, and the W's together cover I₀.

Suppose W contains u_i + v_j. Then W is the product of its 2-part and its 3-part. The 2-part lies in {0, u₁, …, u₅} and contains u_i, so it is {0, u_i}, because u_i + u_k is not in I₀. In the same way the 3-part is {0, ±v_j}. So |W| = 6, and W contains no u_k + v_l other than u_i + v_j. The 10 pairs therefore need 10 different orbits of size 6. ∎

## Proof of (B)

Identify the vertices of P with X = {0,1}⁵ × {0,1,2}². Call a set F of vertices, neither empty nor all of X, a **split** if F and its complement are both faces of P. Being a split depends only on the face lattice. If an affine function on P takes exactly the two values 0 and 1 on X, then its two level sets are faces, so each is a split.

### Step 1. The splits of P

Fixing y gives a face that is a 5-cube. Fixing x gives a face that is a product of two triangles. Both are products of simplices. Two complementary faces of a product of simplices are separated by a single coordinate. So for a split F, the function f = 1_F has this property:

> (∗) For each fixed y, f(·, y) depends on at most one x_i. For each fixed x, f(x, ·) depends on at most one y_j.

**Claim.** A function f with (∗) has one of these forms.
- (I) f(x, y) = h_{x_i}(y) for one i, where h₀ and h₁ each depend on at most one y_j.
- (I′) f(x, y) = h_{y_j}(x) for one j, where each of h₀, h₁, h₂ depends on at most one x_i.
- (II) After relabelling the coordinates x and swapping 0 and 1 in some of them, there are j ≠ k and 0/1-valued functions u(y_j), v(y_k) such that f = x₁, x₂, 1−x₂, 1−x₁ for (u,v) = (0,0), (1,0), (0,1), (1,1).

*Proof.* If only one x_i ever occurs among the functions f(·, y), we have (I). Otherwise, after relabelling and swapping, there are y, y′ with f(·,y) = x₁ and f(·,y′) = x₂. Write a point x as (x₁x₂r).

*Reduction to one changed coordinate.* Fix r. Both f(01r,·) and f(10r,·) differ between y and y′. Say they depend on y_j and y_{j′}, so y and y′ differ in both of these coordinates. Let y″ be y with coordinate j changed to y′_j.
- Suppose j ≠ j′. Then f(01r,y″) = 1 and f(10r,y″) = 1. A function of one coordinate that takes equal values at 01r and 10r does not depend on x₁ or x₂, so f(00r,y″) = 1. But f(00r,y) = 0, and only y_j changed, so f(00r,·) depends on y_j only. Then f(00r,y′) = f(00r,y″) = 1, which contradicts f(·,y′) = x₂.
- So j = j′, and f(01r,y″) = 1, f(10r,y″) = 0. Hence f(·,y″) is x₂ or 1−x₁. If it were 1−x₁, then f(00r,y″) = 1 and f(00r,y) = 0, and the same contradiction follows. So f(·,y″) = x₂.

Replace y′ by y″. Now y and y′ differ in coordinate j only. Whenever x₁ ≠ x₂, f(x,·) differs between y and y′, so it depends on y_j only. If f(x,·) depends on y_j only for every x, we have (I′).

*The remaining case.* Some x = (aar) has f(x,·) depending on y_k with k ≠ j. Take a = 0; the case a = 1 is symmetric. Let z be y with coordinate k changed so that f(00r,z) = 1. Then f(01r,z) = 0 and f(10r,z) = 1, so f(·,z) = 1−x₂. Therefore, whenever x₁ = x₂, f(x,·) differs between y and z, and depends on y_k only.

Let w be any value of y. Where x₁ ≠ x₂, f(·,w) agrees with f(·, y with y_j := w_j). That function equals x₁ where x₁ = x₂, so it is x₁ or x₂. Where x₁ = x₂, f(·,w) agrees with f(·, y with y_k := w_k). That function equals x₁ where x₁ ≠ x₂, so it is x₁ or 1−x₂. Combining the two choices gives the four cases of (II). ∎

**Consequence.** The fraction |F|/|X| of a split is a multiple of 1/6.

### Step 2. Two families of splits can be recognised

For a split F, both |F| and codim F = dim P − dim F depend only on the face lattice. Exact computation over all splits gives:

| fraction | codimension: number of splits |
|---|---|
| 1/6 | 15: 60 |
| 1/3 | 4: 90, 8: 540, 10: 60, **12: 6** |
| 1/2 | 1: 720, 3: 2160, **5: 10**, 7: 120 |
| 2/3 | 2: 690, 6: 6 |
| 5/6 | 1: 60 |

The six splits of fraction 1/3 and codimension 12 are exactly the sets {y_j = b}. The ten of fraction 1/2 and codimension 5 are exactly the sets {x_i = a}.

These two codimensions are easy by hand. The codimension of F is the dimension of the space of affine functions on P that vanish on F. Affine functions on P are sums of functions of single pairs (x_i, y_j). If such a function vanishes on {y_j = b}, then on each of the two other slices of y_j it is an arbitrary affine function of x, which gives 2·(5+1) = 12. If it vanishes on {x_i = a}, then on the other slice it is an arbitrary sum of functions of y₁ and of y₂, which gives 1 + 2·2 = 5. That no other split has the same fraction and codimension is read from the table.

So every automorphism of the face lattice permutes the sets {x_i = a} and permutes the sets {y_j = b}. It therefore lies in A = A_x × A_y, where A_x = S₂ wr S₅ acts on {0,1}⁵ and A_y = S₃ wr S₂ acts on {0,1,2}².

### Step 3. The structure of G′

Let G′ ≤ S_n with P(G′) combinatorially equivalent to P. Identify the elements of G′, which are the vertices of P(G′), with X. We may take the identity to be any chosen point.

Left and right multiplications in G′ are automorphisms of P(G′). They give two commuting regular subgroups L and R of A. Their projections L_x and R_x to A_x commute and are both transitive on {0,1}⁵, so both are regular, of order 2⁵. In the same way |L_y| = 3². Since |L| = 2⁵·3², L = L_x × L_y. So G′ = Q × N with |Q| = 32 and |N| = 9, where Q moves only the x-coordinates and N moves only the y-coordinates, each transitively.

Let O be an orbit of G′ of size m ≥ 2, and H the stabiliser of a point a ∈ O. For b ∈ O, the set {g : ga = b} is where one matrix entry equals 1, so it is a split of fraction 1/m. By Step 1, m ∈ {2, 3, 6}. Since the orders of Q and N are coprime, H = H₂ × H₃ with H₂ of index 1 or 2 in Q and H₃ of index 1 or 3 in the 3-group N. Both are normal, so G′/H is cyclic of order m. As G′ acts faithfully, it embeds in a product of cyclic groups of order dividing 6. So G′ is abelian, and its constituents are characters of order 1, 2, 3 or 6.

### Step 4. Counting

Let c₂, c₃, c₆ be the numbers of constituents of each order. Since dim P(G′) = 29, c₂ + c₃ + c₆ = 29.

- *Order 2.* The kernel K of such a character contains a point stabiliser H, so it is a union of sets {g : ga = b}. Its indicator function is therefore a sum of matrix entries, and K is a split, of fraction 1/2. K contains N, so it depends on x only, and by (∗) on one x_i. So K = {x_i = a}, where a is fixed by the identity lying in K. Hence c₂ ≤ 5.
- *Order 3.* In the same way the kernel contains Q and has the form {y_j = b}. Each kernel belongs to two characters. Hence c₃ ≤ 4.
- So c₆ ≥ 20. Only orbits of size 6 have constituents of order 6, and each has exactly two. So there are at least 10 orbits of size 6, and n ≥ 60. ∎

## What was checked, and how

| Check | Outcome |
|---|---|
| Lean 4, `Poly.lean`: part (A) | `lower_bound` (degree ≥ 6st for all s, t), `dim_le` (dimension ≤ s+2t+2st) and `conjecture_5_2_false` compile with no `sorry`. The last theorem assumes ρ faithful, as the paper does. They use only the axioms `propext`, `Classical.choice`, `Quot.sound`. |
| `splits.py` | Builds the group on 60 points. Order 288; dimension 29 by exact matrix rank and by characters. An exhaustive search finds 4,522 non-constant functions with property (∗). All are affine on P, so these are exactly the splits. It also produces the table in Step 2. |
| `reg1.g` (GAP) and `stab.py`: Steps 3 and 4 without the argument above | See below. |
| Reading by a separate AI session | It read an earlier version and missed a gap in Step 1, which has since been repaired (the case f(·,y″) = 1−x₁). It then checked this version line by line, found it correct, and confirmed by computer that the forms (I), (I′) and (II) give exactly the 4,522 functions found by exhaustive search. |

**The computer version of Steps 3 and 4.** Up to conjugacy, A_x has three regular subgroups of order 32 with a transitive centraliser, and A_y has one of order 9 (Z₃²). For each resulting group, take every subgroup H all of whose cosets are splits.

| G′ | usable orbits of size 2 / 3 / 6 | largest dimension reachable |
|---|---|---|
| Z₂⁵ × Z₃² | 5 / 2 / 10 | 29 |
| Z₄ × Z₂³ × Z₃² | 3 / 2 / 6 | 19 |
| Z₄² × Z₂ × Z₃² | 1 / 2 / 2 | 9 |

Only the first reaches 29, and leaving out any of its ten 6-point orbits lowers the dimension. This does not assume that G′ is abelian. To run it: `python3 splits.py 5 2` (about 80 seconds, and writes `splits_5_2.txt`), then `python3 stab.py LX1.txt` and the same for `LX2.txt` and `LX3.txt`. The files `LX*.txt` and `LY1.txt` are the output of `gap reg1.g` and are included.

**What still rests on reading:** that the fibres are faces, that complementary faces of a product of simplices are separated by one coordinate, that the sets {g : ga = b} are splits, the step from the table to "every automorphism lies in A", and the reduction to commuting regular subgroups at the start of Step 3.

**How to check the Lean statement.** Read the definitions `permMat`, `dimP` (dimension of the affine hull of the permutation matrices), `Irred`, `Occurs` and `StablyEquiv`, then `conjecture_5_2_false`. They are written from scratch and do not use Mathlib's representation theory. Versions: Lean 4.38.0-rc2, Mathlib commit 0d82bbd2.

## What we have not read

- The PDF, on arXiv or in the journal. The conjectures were quoted from the arXiv version, in full sentences but in pieces, by a tool that reads the page and answers in its own words. The journal page gave consistent text, partly paraphrased. **A person should compare both conjectures and the definitions with the PDF.**
- Most citing papers. Semantic Scholar lists 34. About six were opened, one of them only in part (Ladisch's 2018 thesis). The rest are known by title only. Zenodo and GitHub were searched, not read through.
- MathDB. Searches returned no page from it.

We found no earlier answer. The bound 2d fails narrowly here (60 against 58). In the general family with s and t large, the ratio of the degree 6st to the dimension tends to 3. For Conjecture 5.1 we have a written proof for s, t ≥ 2 with s ≠ 2t−1, but its Step 2 was checked by computer at five small pairs only. A larger linear bound in 5.1 remains possible.

**Most useful question for a specialist:** is Step 1, the list of splits, correct and complete, and is a failure of 5.1 already known?
