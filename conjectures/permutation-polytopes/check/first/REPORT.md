# Check of the claimed disproof of Conjectures 5.1 and 5.2 of "On permutation polytopes"

Baumeister, Haase, Nill, Paffenholz, Adv. Math. 222 (2009) 431-452, arXiv:0709.1615. Checked 30 Dec 2026 by an AI session separate from the author session. No human has reviewed it.

**Corrections, 30 Dec, after a second look:**
- The first version of this report did not mention that the written proof has a gap in Step 1 of conjectures/permutation-polytopes/history/first_long_proof_with_gap.md, which I had missed: the sub-case f(.,y'') = 1-x_1 was not excluded. The later NOTE.md repairs it. The verdicts below never depended on it, because the splits were found by exhaustive search.
- The paper defines a permutation representation as a faithful one. The example is faithful, so nothing changes.
- See note_and_lean_review/REVIEW.md for the check of the Lean proof and the note.

## Verdicts

| | Conjecture 5.2 (representations) | Conjecture 5.1 (polytopes) |
|---|---|---|
| Counterexample correct? | Yes | Yes, for the weak (combinatorial) form, so for the strong (lattice) form too |
| Breaks the published statement? | Yes | Yes |
| New? | No earlier answer found; not proven new | Same |
| Importance | Modest; a true answer to a named 2009 question | Modest; the more interesting of the two |

The example is G = Z_2^5 x Z_3^2, order 288, dimension d = 29. Any permutation group giving the same polytope needs at least 60 points; the conjectures allow 2d = 58.

## What the conjectures say
Read through a fetch tool that returns the paper in short quotes, joined here. The journal page gave consistent text, partly paraphrased by the tool.
- 5.1: "Let P be a d-dimensional permutation polytope. Then there exists a permutation group G <= S_{2d} such that P(G) is combinatorially equivalent (or stronger, lattice equivalent) to P."
- 5.2: "Let rho be a permutation representation of a finite group G with d := dim P(rho). Then there exists a stably equivalent permutation representation rho': G -> S_n such that n <= 2d."
- Combinatorial equivalence = isomorphic face lattices. Stably equivalent = same non-trivial irreducible factors (Thm 2.4). dim P(rho) = sum of squared degrees of those factors (Thm 2.5).
- The paper calls 5.1 "daring", and says 5.2 was checked for d <= 4 and would imply the weak form of 5.1.

I did not see the PDF itself, only these quotes.

## Conjecture 5.2
Re-derived by hand; no gap. G is abelian, so an orbit G/K contributes exactly the characters trivial on K, a subgroup W of the dual with |W| = |orbit|. W must lie inside {0, u_i, +-v_j, u_i +- v_j}. If W contains u_i+v_j, its 2-part is {0,u_i} (as u_i+u_k is not allowed) and its 3-part is {0,+-v_j}. So each of the 10 pairs (i,j) needs its own 6-point orbit: degree >= 60 > 58.
The refutation of 5.1 below also implies this one, by a separate computation.

The side claim that no linear bound can hold in 5.2 (ratio about e^gamma log log d for abelian groups) also reads correctly; checked by hand only.

## Conjecture 5.1
Notation: a "split" is a set of vertices such that it and its complement are both faces. It is a property of the face lattice alone. For any G' realising P, each set {g : g sends a to b} is a split, containing 1/m of the vertices, where m is the orbit size.

1. Group and dimension (splits.py). Built on 60 points by closure: order 288. Exact rational rank gives dimension 29; characters give 29.
2. All splits (splits.py). Replaces the hand case analysis. A split restricted to a cube fibre (y fixed) or a triangle-product fibre (x fixed) must depend on at most one coordinate. Exhaustive search finds 4,522 non-constant functions with that property. All 4,522 pass an exact test for being affine on P, so these are exactly the splits. Fractions 1/6, 1/3, 1/2, 2/3, 5/6 only, so m is 2, 3 or 6.
3. Recognisable splits (splits.py). Exact face dimensions: the 6 sets {y_j=b} are the only splits with fraction 1/3 and codimension 12; the 10 sets {x_i=a} are the only ones with fraction 1/2 and codimension 5. So every automorphism of the face lattice lies in A = (S_2 wr S_5) x (S_3 wr S_2), order 3840 x 72.
4. All possible groups (reg1.g, GAP). Left and right multiplication in G' give two commuting regular subgroups of A, and orders force each to be a product (order 32) x (order 9). Up to conjugacy, 3 regular subgroups of order 32 have a transitive centraliser: Z_2^5, Z_4 x Z_2^3, Z_4^2 x Z_2. One of order 9 does: Z_3^2.
5. All possible orbits (stab.py). For each of the 3 groups, every subgroup H all of whose cosets are splits:

| G' | usable orbits of size 2 / 3 / 6 | largest dimension reachable |
|---|---|---|
| Z_2^5 x Z_3^2 | 5 / 2 / 10 | 29 |
| Z_4 x Z_2^3 x Z_3^2 | 3 / 2 / 6 | 19 |
| Z_4^2 x Z_2 x Z_3^2 | 1 / 2 / 2 | 9 |

The author's separate script gives the same split counts for (5,2), (2,3) and (3,2) (it also counts the two constant functions).

Only the first reaches 29, and dropping any one of its ten 6-point orbits loses dimension. So n >= 60. This replaces Steps 3-4 of the written proof (which I also read and found correct) and does not assume G' is abelian.

Parts still resting on hand reasoning: that the fibres are faces, that complementary faces of a product of simplices are separated by one coordinate, and the reduction in item 4. Each is short and I checked it.
The general family (all s,t >= 2 with s != 2t-1) was checked by computer for Steps 1-2 at (2,2), (2,3), (3,2), (4,2), (5,2) only. The codimensions behave as the written proof predicts, including the exception at (3,2).

## Is it new?
Nothing earlier found in: web searches; the 34 citing papers listed by Semantic Scholar (titles only, apart from those opened); GitHub code and issue search; OpenAlex 2025-26 titles (first 50 of 713).
- Opened, no mention of these conjectures being settled: the cyclic-groups paper, Baumeister-Grueninger, Baumeister-Ladisch (settles 5.3 only), Paffenholz on Birkhoff faces, "Indecomposability of 0/1-polytopes" (2026), Ladisch's 2018 thesis (only the opening chapters were readable).
- Baumeister's summer-school notes restate 5.1 as "a very daring conjecture", true for d <= 4, with no disproof.
- Benjamin Nill's 2017 workshop slides still list Conjecture 5.2 as open (https://www.math.uni-bielefeld.de/~baumeist/wop2017/slides/Nill_talk.pdf). Added later on 30 Dec.
- Zenodo 25523259: the page could not be opened (rate limit), but a search result gives its title as "Degree constraints and color gaps in bipartite graphs of maximum degree eight", which is unrelated.
- MathDB: not reached; searches returned no page from it.
- "On the permutation polytopes of some cyclic groups" (2025) and "Equivalent of permutation polytopes with applications" (2017) cite the paper and were not read.

## How much it matters
Modest. It answers two named conjectures in a respected journal paper with a small explicit example. The paper has about 34 citations and I found nobody working on these two questions recently. The bound fails narrowly here (60 against 58); for 5.1 the ratio in this family tends to 3, so a larger linear bound could still be true.

## What would change my mind
- The PDF's wording differing from the quotes, for example a hidden restriction on the group.
- An error in the reduction in item 4, or in the claim that {g : g sends a to b} and its complement are both faces.
- An earlier disproof in the two unread papers, MathDB, or the authors' own later notes.
