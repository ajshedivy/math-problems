# Two conjectures of Miller and Reiner on differential posets are false (r = 8)

**Source.** A. Miller, V. Reiner, *Differential posets and Smith normal forms*, Order 26 (2009) 197-228, arXiv:0811.1983. For an r-differential
poset P let p_n = |P_n|, U_n : Z^{P_n} -> Z^{P_{n+1}} the up map (sum of the elements covering x), D_n its transpose one rank lower, DU_n = D_{n+1}U_n.
- Conjecture 1.1: in every r-differential poset, for every n, DU_n + tI has a Smith form over Z[t].
- Conjecture 2.4: for every n "the matrix U_n in Z^{p_{n+1} x p_n} has only ones and zeroes in its Smith form over Z" (free cokernel).
Wording read through a page-reading tool. Restated as open in general in S. W. A. Shah, Algebraic Combinatorics 7 (2024) 1887-1897, which proves 1.1 for Y^r and Z(r)
(Cai-Stanley had r = 1); so the conjectures hold for the classical examples and fail for general differential posets.

**Theorem.** There is an 8-differential poset with rank sizes 1, 8, 44, 216, ... in which the cokernel of U_2 has 2-torsion. In it
Conjecture 2.4 fails for n = 2 and Conjecture 1.1 fails for n = 3.

## Construction
Recall: a graded poset with 0 is r-differential iff (i) every x has r more upper covers than lower covers, and (ii) two different elements of the same rank
have as many common upper covers as common lower covers. A finite poset of ranks 0..N satisfying (i), (ii) in ranks < N ("partial r-differential poset") extends to an
r-differential poset by Wagner's construction (Stanley, *Differential posets*, JAMS 1 (1988)): repeatedly put over the top rank P_N one element x_w for each w in P_{N-1}, covering exactly the
elements that cover w, and r elements over each y in P_N covering only y. [Check: y has d(y) + r upper covers; y, y' have the common upper covers x_w with w below both.]

Let r = 8 and M = {01, 23, 45, 67}, a perfect matching of K_8 on {0,...,7}; i* is the partner of i.
- Rank 1: the points 0..7.
- Rank 2: the 28 pairs ij (covering i and j) and for each i two "private" elements i', i'' (covering only i). 44 elements.
- Rank 3: for each point i let V_i be the 6 points other than i, i*. The complete graph on V_i has a 1-factorisation F_1,...,F_5. For each edge jk of it take an
  element c(i;jk) covering the pairs ij and ik; in addition it covers i' if jk in F_1, i'' if jk in F_2, and the pair ii* if jk in F_3. This gives 15 elements for each i. Also one
  element c(i) covering exactly i', i'', ii*. Finally, over each rank-2 element x, elements covering only x, as many as needed to give x
  (number of lower covers of x) + 8 upper covers.

**It is 8-differential up to rank 2.** Rank 0: 8 upper covers. Rank 1: i has 7 + 2 = 9 upper covers; i, j have one common upper cover ij, and one common lower cover 0.
Rank 2, condition (ii): two different elements have at most one common lower cover. All elements c(i;jk), c(i) cover only elements lying over i, and the last kind covers one element, so elements
with no common lower cover have no common upper cover. (Two elements over i that both lie in a c(j;.) with j != i would both lie over i and j; only one does.)
Now fix i. The elements over i are the six pairs ij with j in V_i, and i', i'', ii*. Two pairs ij, ik are both covered by c(i;jk) only. The pair ij and i' are both covered by
c(i;jk) only, where jk is the edge of F_1 at j; the same for i'' and F_2, for ii* and F_3. Two of i', i'', ii* are both covered by c(i) only, as F_1, F_2, F_3 are disjoint. So every
two have exactly one common upper cover.
Condition (i): the number of upper covers before adding the last kind is at most the number wanted: ij with j != i*: 5 (from i) + 5 (from j) = 10 = 2 + 8 (none added);
i', i'': 3 + 1 = 4 <= 9 = 1 + 8 (5 added); ii*: 2(3 + 1) = 8 <= 10 (2 added).
Rank 3 has 8*16 + 16*5 + 4*2 = 216 elements.

**Torsion.** Let H be the 24 pairs ij not in M. Every rank-3 element covers 0 or 2 elements of H: c(i;jk) covers exactly ij and ik, all others cover none (pairs in H have no
elements of the last kind above them). So the vector U_2(sum of H) equals 2y with y in Z^{P_3}. If y were in the image of U_2, y = U_2 z, then U_2(sum of H - 2z) = 0. But U_2 is
injective, because D_3U_2 = U_1D_2 + 8I is positive definite; so sum of H = 2z, impossible. Hence y has order 2 in coker U_2: Conjecture 2.4 fails for n = 2.
Mod 2, rank U_2 <= 43.

**Conjecture 1.1 for n = 3.** Let A = DU_3 = U_2D_3 + 8I, a symmetric 216 x 216 matrix. As U_2 is injective, U_2D_3 has rank 44, so A has eigenvalue 8 with multiplicity
172. The nonzero eigenvalues of U_2D_3 are those of D_3U_2 = U_1D_2 + 8I, so the other eigenvalues of A are 16 (44-8 = 36 times), 24 (8-1 = 7 times) and 32 (once).
Suppose P(A + tI)Q = diag(s_1,...,s_216) with P, Q in GL(Z[t]) and s_1 | s_2 | ... . The product of the s_i is +-det(A+tI), a product of the monic factors t+8, t+16, t+24, t+32,
so each s_i is +- such a product. A is diagonalisable, so no factor occurs twice in one s_i and t+8j occurs in exactly mult(8j) of the s_i, hence in the last mult(8j) ones.
As 172 is the largest multiplicity, s_1,...,s_44 = +-1 and s_45,...,s_216 are divisible by t+8. Put t = 0 and reduce mod 2: A has rank exactly 44 over F_2.
But A = U_2D_3 mod 2 has rank at most rank(U_2 mod 2) <= 43. Contradiction. QED

**Machine check.** check.py (integers only, about a second) builds the poset, checks the differential relations in ranks 0-2 completely, that all row sums over H are 0 or 2,
rank U_2 = 43 mod 2 and 44 mod 10007, and rank DU_3 = 42 mod 2 (44 would be needed).

**A smaller example, r = 4** (check4.py; computer-verified construction, short argument). Ranks 1, 4, 14, 54, 204.
P_1 = four points 0,1,2,3. P_2 = the six pairs and two private elements over each point (4-differential). Over the point 0 lie five elements; cover them by all ten pairs, the set H.
Over each other point put one element covering all five elements above it. Add elements covering one element as needed: P_3, 54 elements. Over each of the five elements z above 0 lie four
elements of H and at most three others; cover the four by their six pairs and attach the t-th other element to both edges of the t-th 1-factor of K_4 (and one more element covering all the
others). Over each other z in P_2 put one element covering everything above it. Add singletons as needed: P_4, 204 elements.
check4.py verifies DU - UD = 4I in ranks 0-3 completely and that every element of P_4 covers 0 or 2 elements of H. So U_3(sum of H) = 2y, and as before y is not in the image of U_3 but 2y is:
coker U_3 has 2-torsion, and Conjecture 2.4 fails for r = 4, n = 3. Also rank U_3 = 53 mod 2 (54 over Q), rank DU_4 = 52 mod 2 where 54 is needed, so Conjecture 1.1 fails for r = 4, n = 4.

**Priority: the refutation is NOT first.** S. Chen, "Torsion realization in differential posets and the Miller-Reiner conjectures", Zenodo, 22 Oct 2026, doi 10.5281/zenodo.23573381, refuted both conjectures before anyone else we know of (record page read, not the full text); the r = 8 poset above is essentially a case of that work. The README of github.com/GrapeJuice429/differential-posets (dated there 16-19 Dec 2026) states that every finite abelian group is the torsion of
the cokernel of U from rank 2 to rank 3 in a suitable r-differential poset, r varying. That already refutes Conjecture 2.4. Whether r = 4 is new was not settled.

**Not claimed.** Nothing here for r = 1, 2, 3 (SAT searches over random posets of small rank found nothing).
