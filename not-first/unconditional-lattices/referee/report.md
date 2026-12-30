# Referee report: Question 7.2 (arXiv:2612.45590), claimed answer NO for d >= 4

## Definitions (paper): match proof.md
Def 1.3 (commuting involutive automorphisms; every L_I graded of rank d+1-|I|; Fix(s_I)=L_I), S(x)={i : s_i x != x},
CM = for all x<y reduced homology of the open interval concentrated in degree rk y - rk x - 2. Only L (not each L_I) is assumed CM in Q7.2.

## d=4 example L1402.txt: CORRECT
refcheck.cpp (written before reading any author checking code): lattice, graded rank 5, all 16 L_I/Fix conditions, all 14745 intervals CM
over GF(2) and GF(3). Exactly one support missing: {1,2,3}.
Controls: M (build.py) is unconditional for d=3,4,5 but the checker rejects CM exactly at (0,1), as the proof predicts; a file with a cover deleted is rejected.

## General proof: CORRECT for the Theorem (checked line by line)
Step 1 lattice/rank/Fix/topology ok. Step 2 freeness ok. Step 3: down-set of product => lattice; grading, L_I = M_I for I nonempty, supports ok;
CM (a) product of CM bounded posets ok; (b) join bound and rank truncation argument ok, including empty links (rk q=d) and q=0.
The full Step 3 lattice was built independently and tested only for d=3 (3496 elements; unconditional, CM over GF(2),GF(3)); there nothing is missing, as expected. The d=4 Step 3 lattice was not built.

### Error, outside the theorem
First Remark is FALSE as stated ("for random partitions every I != [d] with |I| >= c log d is missing").
For each i, one of A_i,B_i has >= (d-1)/2 elements and all {i} u S, S inside it, are supports. So supports of every size up to about d/2 occur.
Correct: with balanced partitions every I != [d] with |I| > 1+ceil((d-1)/2) is missing; for random partitions *most* I of size >= c log d are missing.
Minor: Step 3 "with value 2d-rk q-1 >= d-rk q" is fine but only > d-rk q-2 is needed.

## Smaller example
L1210.txt: 1210 elements, d=4, same missing support, passes refcheck over GF(2),(3),(5). Found by greedy orbit deletion (shrink.cpp);
two runs both ended at 1210. No much smaller example found; minimality not claimed. The author's q72.py variant (1090) is not CM.

## Novelty: NOT CLEAR
Search found a public GitHub repo 2217173240/sanyal-cm-supports-counterexample-lean4, PR #1 "Disprove Sanyal's support assertion for a given unconditional action".
Its page could not be read (fetch-service rate limit twice; API access not enabled), so date, d, size and scope are unknown. It must be read before any novelty claim.
No hit found on hexagonmath.org, mathdb.com, worldresearchstate.com (search only; sites not browsed).
