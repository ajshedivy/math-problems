# At most 2n/r edges: a short proof of the corrected Conjecture 5.1 of arXiv:2612.46824v1

30 December 2026. Found and written by AI. Proved in Lean 4 (`Turan.lean`, `card_le_two_mul_div`, standard axioms only). It replaces the longer proofs in PROOF.md (C) and referee/REFEREE.md, and uses no cited theorem. It does not cover the equality case.

**Theorem.** For r ≥ 4, a linear r-graph on n points with no C₃ and no P₅ has at most 2n/r edges. The r × r grid attains this on r² points (also in Lean).

"Meet" means: are different and share a point. Two facts are used throughout. (D) Three pairwise meeting lines pass through one point. (P) No five lines form an induced path.

**Reduction.** Use induction on the number of lines. If a line has at most one point of degree ≥ 2, remove it and its other r − 1 or more points: r|E| drops by r and 2n by at least 2r − 2. So assume every line has two points of degree ≥ 2.

**Counting.** Call a line *bad* if it has fewer points of degree 1 than points of degree ≥ 3.

*Claim.* A point of degree ≥ 3 lies on at most two bad lines.

Given the claim, a point p of degree d ≥ 3 lies on at least d − 2 lines that are not bad. Hence the sum of d − 2 over these points is at most the sum, over the lines that are not bad, of the number of points of degree ≥ 3, and so at most the number of points of degree 1. So the average degree is at most 2.

**Proof of the claim.** Let a₁, a₂, a₃ be bad lines through p, and let N_i be the lines that meet a_i outside p. By (D) such a line does not meet the other two. If a_i has ℓ points of degree 1 and s of degree ≥ 3, then |N_i| ≥ (r − 1) + (s − 1) − ℓ ≥ r − 1 ≥ 3.

1. *For lines x, y, z from three different parts, the number of meeting pairs is not 1.* If only x and y meet, then y, x, a_i, a_k, z is an induced path.
2. *It is not 3.* Suppose e, f, g meet pairwise. By (D) every other line of N₁ meets exactly one of f, g, and likewise for N₂, N₃. If some x in N₁ other than e misses f, some v in N₂ misses e and some w in N₃ misses e, then e, f, w, x, v is an induced path. So for each of e, f, g, at most one of the other two parts has a line that misses it. Say x in N₁ misses f. Then all of N₃ meets f, so the lines w ≠ g of N₃ miss e; then all of N₂ meets e and the lines y ≠ f of N₂ miss g; then all of N₁ meets g and every line of N₁ other than e misses f. By 1, all these lines of N₁ meet both y and w, and y meets w. By (D) only one line of N₁ can do that, so |N₁| = 2, a contradiction.
3. *No two lines of different parts meet.* Take e in N₁ and a line h that meets e but not a₁. It meets none of the a_i. By (P) it meets every line of N₂, and then every line of N₁. By (D) all lines of N₁ ∪ N₂ are pairwise disjoint, so 2(r − 1) ≤ r, a contradiction.
4. *Otherwise*, by 1 and 2 the lines of N₁ ∪ N₂ ∪ N₃ have two colours, such that lines of different parts meet exactly when their colours differ, and both colours occur.
   - Each colour occurs in each part. Say colour C is in N₁ and N₃ and colour D in N₂ (up to renumbering). If N₃ had no D, a D-line f of N₂ would meet the disjoint lines a₂, all of N₃, and a C-line of N₁, more than r in total. The same argument gives D in N₁, and then C in N₂.
   - Lines of the same colour in one part are disjoint, by (D).
   - In each part some C-line and some D-line are disjoint. Otherwise two lines of one colour (|N_i| ≥ 3) would both meet a line of the other colour, and all would pass through its point on a_i.
   - So there are disjoint c₁, d₁ in N₁ and disjoint c₂, d₂ in N₂. With a C-line c₃ of N₃, the lines c₁, d₂, c₃, d₁, c₂ form an induced path. ∎
