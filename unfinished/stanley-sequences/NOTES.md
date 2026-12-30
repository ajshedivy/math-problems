# b2: modular p-free sets of non-power size (Moy-Rolnick, arXiv:1502.06013, Conjectures 7.3, 7.5). NOT SETTLED.
Quotes were taken through a page-summarising fetch tool; recheck against the PDF.
"Modular" = Def. 6.3 (p-covering by increasing x_1<...<x_{p-1} in [0,N)). We also forbid wrap-around APs with repeated residues,
since A+N*S_p(0) would then contain a genuine AP. "Near-modular" = same, but any linear order on A is allowed (relaxation).
Computer results, p=5 (SAT "UNSAT" answers; no proof certificates saved):
 1. No modular 5-free set mod N of size other than 4, 16 for N <= 96 (sat1.py N<=40, ord.py N=41..96; N=97, 99 timed out).
 2. No near-modular 5-free set for 6 <= N <= 48 except size 16 at N=25 (nearord2.py N<=46, no3.py 47,48, n25.py). N=49 unfinished.
    This is a second encoding, by the same author, that rechecks (1) for N <= 48.
 3. Structured near-modular searches found nothing: prefixes of S_5(0) of size 5..63 (pref.py); 5-block minus small up-sets (down.py);
    subsets of the 125-block mod N for N=30..46 (blk.py); cyclotomic unions mod primes < 200 (cyc.py, rerun after a bug fix, cyc5.txt).
    Unit-symmetric 4-level search, odd N=47..121: 80 UNSAT, 29 timeouts (levsym.py). Greedy sequences from random starts (stan.cpp): powers only.
    SA (sa.cpp) found nothing for p=5 and was never shown to recover the known N=25 set, so it carries no weight.
 4. p=3 only: near-modular L mod N with L+N*(3-block) gave modular sets in 14 tested cases, checked by separate code
    (e.g. 7 mod 25 -> 28 mod 225, 56 mod 675). This is a published lemma of arXiv:1708.01849, not new.
Caution: sat1.py's first p=5 near search (near.py) ignores order; its size 7 mod 13 etc. are NOT modular sets.
