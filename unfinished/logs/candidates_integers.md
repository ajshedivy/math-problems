# c3 log (third hunt)
- 12:15 Gasarch-Moriarty-Tumma 2012 Rado conjectures: 6.2 proved (a>=3), 6.1 proved, 3.7 disproved. 6.1/3.7 already done by continuable-intelligence repo (Dec 2026). See RADO.md.
- Myers thesis 2015 Conj 4.4 (R2(kx+(k+1)y=(k+2)z)=(k+1)(k+2)/2, k>=11): own table gives 97 at k=12 (typo-level); k=13..69 holds (SAT). Not pursued.
- Huang 2018 Conj 2.3 (diversity, n=2k+1): Fano family gives div 23>22 at n=7 -- but already disproved by Chen-Jin arXiv:1903.03585 (same Fano example). Dead.
- Saari / Lyndon factors Open Problem 1 (arXiv:1701.00928): Christoffel attains min for all lengths with min<=15 (C++ enumeration). No counterexample.
- Hegarty EJC 14 (2007) R74 Conj 2.7 (A^b maximum L^b-free for x+by=b^2z): exact MaxSAT check b=2..10 n up to ~300-2400: holds.
- Thanatipanonda 2020 Conj 4.1 (excellent colourings): holds for k=3,4 small coefficients t=2 and several t=3 cases. No counterexample.
- Simpson survey (arXiv 1802.04481) Conj 0.5 (MDL(n)=floor(n/4)) holds n<=40; Conj 0.6 (circular) holds n<=34 -- both already handled by others (arXiv 2604.23188; hexagonmath 2610.00473).
- Larsson 2009 (CANT sessions): mu(16)=4, mu(64)<=8, mu(65)>=9, mu(66)>=9; mu(n)>=sqrt(n) holds n<=66 (SAT). No counterexample.
- O'Bryant 2015 |AA+A|>=|A+A|: no counterexample among small integer/rational sets.
- Mahalingam-Pandoh 2021 Conj 5.6 (max distinct palindromic subsequences): found a complete short proof (outer-letter recursion + interval-uncrossing convexity lemma), checked n<=12 -- but already proved by the-omega-institute/trureturing PR #15641 (Oct 2026) and lean4human (Dec 2026) with the same method. Not new.
- Hegarty Conj 2.7: no general proof; composite b breaks uniform arguments ((b+j)w may leave A). Numerics only.

## Hegarty Conj 2.7 — late LP notes (13:5x–14:xx UTC)
- Local lemma LP (asg.py, with the extra single-element constraint (b^2-1)s): feasible (bound holds fractionally) for b=4 n<=160 and b=5 n<=200; still infeasible for b=3 at n=21,22,24 (integral bound holds there by MaxSAT, so LP slack only).
- Integral disjoint packings reaching |N1|+|N2|: b=4 n<=45, b=5 n<=56, b=6 n<=64 (pack.py, time-capped). No general proof extracted. Status: PARTIAL / numerical only.
