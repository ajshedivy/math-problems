# Check of four claims from "On permutation polytopes": Conjecture 4.4, Question 5.5, Conjectures 5.6 and 5.7

Baumeister, Haase, Nill, Paffenholz, Adv. Math. 222 (2009), arXiv:0709.1615. Write-up checked: conjectures/permutation-polytopes/PROOF.md (version of 12:33 UTC, 30 Dec 2026).
Checked 30 Dec 2026 by an AI session separate from the authors' session. No human has reviewed it.

## Verdicts

| Item | Claimed answer | Correct? | Matches the published statement? | New? | Importance |
|---|---|---|---|---|---|
| Conjecture 4.4 | true | Yes | Yes, given the facet lists of Q_1, Q_2 | No earlier answer found; a co-author's 2017 slides still list it as open | Modest: it finishes the paper's list of 4-dimensional faces |
| Question 5.5 | yes, such a face exists | Yes | Yes | No earlier answer found, but the example is easy and may be known to specialists | Small |
| Conjecture 5.6 | true | Yes; proved for all cases | Yes, and stronger (affine, not only combinatorial) | No earlier answer found | Modest; the most useful general construction of the four |
| Conjecture 5.7 | "only if" true, "if" false | Yes, both | Yes | No earlier answer found | Modest |

I found no gap in the written proofs.

## Wording
Exact words from the arXiv version, read as short quotes through a fetch tool. The journal page gave the opening words of all four, in agreement, and marks none as solved. I have not seen the PDF.
- 4.4: "There are no four-dimensional faces of permutation polytopes having the combinatorial type of Q_1 or Q_2 (see Table 2)."
- 5.5: "Is there a centrally symmetric face of a permutation polytope that is not composable as products or free sums of lower dimensional centrally symmetric faces of permutation polytopes?"
- 5.6: "The free sum of centrally symmetric faces of permutation polytopes can be combinatorially realized as a face of a permutation polytope."
- 5.7: "Let F be a face of a permutation polytope. Then the wedge over a face F' of F can be combinatorially realized as a face of a permutation polytope, if (or only if) the complement of F' in F is a face of F."

Two readings to note.
- "Complement" is read as the set of vertices of F outside F'. The paper's Remark 4.5 uses the same idea.
- The paper does not define "wedge". The counterexample to 5.7 uses a triangle F' in a 4-dimensional F, so F' is not a facet. The paper's own Theorem 4.3 has a "wedge W over base edge of square pyramid", also not over a facet, so this is in scope. If someone insisted on facets only, the counterexample would not apply.

## What was checked

**Conjecture 4.4.** Proof read line by line. merge.py rebuilds both face lattices from the facet lists: f-vectors (7,19,23,11) and (8,25,32,15), as printed in the paper. It finds 10 and 5 splittings into complementary faces, and confirms the contradictions used (edge {1,6} with vertex 3; edge {0,6} with vertex 1), plus others. My own reading of Table 2 gave the same facet lists. The table came through garbled, so the match with the printed f-vectors is what supports it.
The remark that exactly 19 types of 4-dimensional faces exist also relies on the paper's Theorem 4.3, which nobody here re-proved.

**Question 5.5.** The example is the 6-dimensional demicube (even words of length 6), with group Z_2^5 on 12 points. Both arguments (not a product, not a free sum) are combinatorial and correct. freesum.py confirms 32 vertices and that the graph of non-edges is connected.

**Conjecture 5.6.** Every step checked:
- the parity argument (for each pair (c,d), exactly one of X_c, Y_d is zero);
- both cases of the claim B cap {0,1}^N = V, including where all-ones is needed;
- the choice of cycle length M, including the torsion part;
- the affine map to the free sum.

freesum.py tests 126 ordered pairs of centrally symmetric faces, including the demicube with a segment. For each it finds all 0/1 vectors in the lattice exactly: they are always just the wanted vertices, the dimensions add, and antipodes stay within each part. It also does this modulo a cycle length; length 3 or 4 was always enough.

**Conjecture 5.7, "only if".** Every step checked, with most care on these:
- the smallest face containing u_0 and u'_1 is a prism over E, because a vertex in F' would have no possible antipode;
- the antipodal map swaps top and bottom, which pins down u_1 and u'_0 as antipodes;
- the barycentre argument, which needs W to be a face of P(G) and uses the linear part of beta.

faces.py is an exhaustive test: all permutation groups up to conjugacy with order 4 to 36, on 3 to 8 points (all points moved for n >= 5), and polytope dimension at most 9 (135 groups; 53 more had larger dimension and were skipped). It lists every face of dimension at most 6 containing the identity, which covers all faces by symmetry, and finds every wedge structure over a non-empty proper face. About 79,000 were found, counting repeats. In all of them the complement was a face. Simplex faces were left out, since there every complement is a face.

**Conjecture 5.7, "if".** F = B_3, F' = two even permutations and one odd. The proof is short and correct: Lemma 4 forces the same height on all three moved vertices, and the single affine dependence of B_3 then contradicts Lemma 2. wedgeB3.py checks it without that argument. It searches all spaces spanned by 0/1 functions of complementary face pairs and finds no realisation. The same search does find candidates for four controls that should pass: B_3, the wedge over a facet of the octahedron, and the wedges of B_3 over a mixed edge and over a facet.

**Types seen.** The enumeration met 11 types of 4-dimensional face besides the simplex, none of them Q_1 or Q_2. That is 12 of the paper's 19, so it supports 4.4 only weakly. The proof is what settles it.

## Earlier answers
None found. Searched: web, GitHub code and issues, abstracts of selected citing papers.
- Benjamin Nill's 2017 workshop slides list Conjecture 4.4 (as "Conjecture 3") and Conjecture 5.2 (as "Conjecture 5") as open: https://www.math.uni-bielefeld.de/~baumeist/wop2017/slides/Nill_talk.pdf
- Paffenholz's web page still lists Q_1 and Q_2 under "Open cases" (undated).
- Baumeister's summer-school notes give 5.5, 5.6 and the "if" half of 5.7 as open.
- Opened, no mention of these four being settled: Haase 2015 (settles 5.8), dihedral groups (5.8), notions of equivalence, polyDB, Friese-Ladisch (shows 5.4 fails for large elementary abelian 2-groups).
- "Equivalent of permutation polytopes with applications" (Salman, Hameed, 2017): its abstract says it proves "an open conjecture" on when permutation polytopes are equivalent. It is about effective versus combinatorial equivalence, so probably not these items. The full text sits behind a login and was not read.
- "On the permutation polytopes of some cyclic groups" (Chen, 2025): opened, does not mention these conjectures or the 2d bound.
- Most of the 34 citing papers are still known by title only. MathDB was not reached.

## Suggested edits to PROOF.md (none affects correctness)
1. Lemma 2: say that an edge of F is also an edge of P(G), so S(y,z) = {y,z}.
2. Section 6: say why a wedge over a non-facet is in scope (Theorem 4.3 has one).
3. Section 2: say the facet lists were read from the authors' TeX file and match the printed f-vectors.
4. Section 5: say that F' empty and F' = F are trivial because the whole set and the empty set count as faces.
5. Section 7: add the group enumeration here as a test of section 5.

## What would change my mind
- A definition of wedge in the paper or its reference [BS96] that allows facets only (affects the "if" half of 5.7).
- Q_1 or Q_2 in the printed Table 2 differing from the lists used.
- An earlier answer in an unread citing paper.
