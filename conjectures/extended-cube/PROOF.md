# Independence number of the extended cube EC(n)

Source: Z. Gao, B. D. McKay, R. Naserasr, B. Stevens, "Bipartite edge partitions and the former
Alon-Saks-Seymour conjecture", Australas. J. Combin. 66(2) (2016) 211-228,
https://ajc.maths.uq.edu.au/pdf/66/ajc_v66_p211.pdf

Published conjecture (Section 3; exponents restored, the PDF text layer drops them):
"We conjecture that the independence number of EC(n), alpha(EC(n)), is 2^n - 1 and that each independent
set of size 2^n - 1 is support-dominated by a full-rank vertex." Repeated as Problem 7.2.
The paper verified it for n <= 5 only.

Definitions. M = {0,1,oo}. EC(n) has vertex set M^n minus the all-oo word w. The distance between oo and
anything is 0; x and y are adjacent iff their distance is exactly 1, i.e. there is exactly one coordinate
where one has 0 and the other 1 (a "conflict"). Full-rank: no oo entry. x is support-dominated by y,
written x <= y, if x_i = y_i whenever x_i is not oo. Let D(y) = {x in M^n : x <= y}; |D(y)| = 2^n for full-rank y.

For F in M^n let U(F) be the set of 0/1 words y with x <= y for some x in F.
Call F *good* if no two members have exactly one conflict.

## Theorem 1. If F is good then |F| <= |U(F)| (hence |F| <= 2^n).
Induction on n. n = 0: M^0 has one word; |F| = |U(F)|.
n >= 1: for c in M let F_c = {u in M^(n-1) : uc in F}. Put A = F_0 u F_oo, B = F_1 u F_oo.
(1) A and B are good: distinct u, v in A have lifts in F ending in 0 or oo, so the last coordinate gives no
conflict and u, v have as many conflicts as their lifts. Same for B.
(2) F_0 and F_1 are disjoint: u0 and u1 have exactly one conflict.
(3) The words of U(F) ending in 0 are U(A)0, those ending in 1 are U(B)1. So |U(F)| = |U(A)| + |U(B)|.
By (2), F_0 n F_oo and F_1 n F_oo are disjoint subsets of F_oo, so
  |A| + |B| = |F_0| + |F_1| + 2|F_oo| - |F_0 n F_oo| - |F_1 n F_oo|
            = |F| + |F_oo \ (F_0 u F_1)| >= |F|.
By induction |F| <= |A| + |B| <= |U(A)| + |U(B)| = |U(F)|. QED

## Theorem 2. If F is good and |F| = 2^n then F = D(y) for some full-rank y.
Induction; n = 0 is clear. For n >= 1 the chain above is tight, so |A| = |B| = 2^(n-1) and
F_oo is contained in F_0 u F_1. By induction A = D(y'), B = D(z'), so the all-oo word w' lies in A and in B.
If w' is not in F_oo it lies in F_0 and F_1, against (2). So w' is in F_oo, hence in F_0 u F_1; by symmetry
say w' is in F_0. If some u is in F_1, then w'0 and u1 have exactly one conflict, impossible; so F_1 is empty.
Then F_oo = B has 2^(n-1) elements and F_oo <= F_0 <= A (inclusions), |A| = 2^(n-1), so F_0 = F_oo = D(y').
Hence F = D(y'0). QED

## Conclusion (both parts of the conjecture, all n >= 1)
w has no conflict with anything. If S is independent in EC(n) then S u {w} is good, so |S| + 1 <= 2^n.
D(y) \ {w} is independent of size 2^n - 1. If |S| = 2^n - 1 then S u {w} = D(y) by Theorem 2, so S is
support-dominated by the full-rank vertex y (and S is all of D(y) \ {w}; there are exactly 2^n such sets).

Corollary (noted in the paper as conditional): chi(EC(n)) >= (3^n - 1)/(2^n - 1) > (3/2)^n.

## Check
check_ec.py (SAT, independent of the proof): n = 1..4, alpha = 2^n - 1 and the maximum independent sets are
exactly the 2^n sets D(y) \ {w}.
