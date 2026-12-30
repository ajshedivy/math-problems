# a4 notes (list3, arXiv 2612.42097-2612.47070)
## Prajapati-Shah / Youssef-Almoreed / Carter-Fox conjecture: every prime graph is odd prime
Restated as open in arXiv 2612.45069 (Chen-Li, 28 Dec 2026) and 2612.33488. Equivalent to: the maximal prime graph R_n
(vertices 1..n, i~j iff gcd(i,j)=1) is odd prime for every n. Literature: verified n<=50 (Carter-Fox 2208.08488).
Result here: R_n is odd prime for every n <= 2500 (so conjecture holds for all orders <= 2500).
Method (ls2.cpp): assign each odd prime p <= (2n-1)/3 a prime sigma(p); require label m placed on a vertex divisible by
lcm{sigma(p): p|m}; bipartite matching (Kuhn) + simulated annealing on sigma. Sufficient condition.
Certificates: cert_*.txt.gz, line = n, then label of vertex 1..n. Checked by verify.py (numpy all-pairs gcd, n<=1000)
and verify2.c (per-prime class check, n<=2500): 0 bad.
Fixed simple rules for sigma (prev-prime, p^alpha, etc.) all fail; density argument shows any rule sending most primes to 2 fails.
Not a proof for all n.
## Question 5.1 of 2612.42293 (planar C_{2k+1}-critical, k=2: 7e >= 9v-6)
Exhaustive kernel search (crit.c): planar C5-critical graphs with e-v = t: t<=4 sanity (finds equality family), t=5 none violate
(none even reach the needed sum), t=6 partial (see out6).
t=6: run timed out after 1700s (incomplete), 0 critical found in the part searched
