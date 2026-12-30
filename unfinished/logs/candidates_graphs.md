# d1 candidates and log (graph theory)
1. List-distinguishing number = distinguishing number for all finite graphs (Ferrara-Flesch-Gethner 2011, question; stated as conjecture in arXiv 2306.06418, 1707.01823, 1111.4989).
   Worked 13:50-14:20. Tests found no counterexample; own partial proof (GL-degeneration + characters: true when a linear character kills all colour stabilizers;
   exchange argument reduces the count version to transitive groups). NOT FIRST: arXiv 2611.02762 (Nov 2026), Thm 1.1 proves D_l = D for all finite graphs. Dropped.
   Still open there: connected infinite locally finite graphs (D <= D_l <= D+1).
2. Bresar et al., Vizing survey (J. Graph Theory 69, 2012), Conj. 9.6: gamma(GxH) >= min{i(G)gamma(H), i(H)gamma(G)}. Disproved here (split graph from QRs mod 19, n=38, H = complement:
   gamma(GxH) <= n by the diagonal, right side 40; gap unbounded). NOT FIRST: disproved, together with Conj. 9.2, in Discrete Appl. Math., "Some results on Vizing's conjecture and related problems" (2012/13).
3. Nowakowski-Rall 1996, ir(G x H) >= ir(G)ir(H) (Cartesian; listed as unknown in arXiv 2203.12397): no counterexample among all 4,095 pairs of connected graphs on <= 6 vertices. 
4. Knor-Skrekovski-Tepeh, minimum Wiener orientation is acyclic: no counterexample on <= 6 vertices (and 7 with <= 15 edges); already reported false by others (Dec 2026 repository). Dropped.
5. Lucky labelling / additive colouring, eta(G) <= chi(G) (Czerwinski-Grytczuk-Zelazny 2009): counting heuristic says dense random k-partite graphs with spread degrees violate it. NOT FIRST: Shitov, "Demolishing the additive coloring conjecture ..." (2026). Dropped.
6. Behboodi-Rakeei 2011, chi(AG(R)) = omega(AG(R)) for annihilating-ideal graphs: NOT FIRST, disproved in arXiv 2609.22769. Dropped before work.
7. Blidia-Maffray-Zemir, d-regular girth-5 graphs (not Petersen) have b-chromatic number d+1: open per arXiv 2311.13283; not attacked beyond a sketch (n >= (2+eps)d^2, d large looks provable).
8. Moshkovitz-Shapira Conj. (JCTB; restated in Gan-Korandi-Sudakov EJC 45 (2015), Chakraborti-Chen-Hasabnis arXiv 2009.07651 Conj 1.1):
   for 1<=s<t, n large, sat(K_{n,n},K_{s,t}) = (s+t-2)n - floor(((s+t-2)/2)^2). Known: s=1, s=t-1, K_{2,4}. RESULT.
   14:37 PROVED for all s <= t (PROOF_MS.md); check_ms.py and exhaust_ms.cpp agree; two extended web searches: no earlier proof found.
   14:48 Lean complete (MS.lean: lower bound, exact value under both definitions, lower bounds for unequal sides). Exact answer for unequal sides added (Theorem 2),
   exhaustive check exhaust_pq.cpp. The original definition allows G to contain K_{s,t}; the proof covers this.
9. Kronenberg-Martins-Morrison, weak saturation numbers of K_{s,t}, Question 2 (arXiv 2004.01289): dropped, linear-algebra bound known not to suffice.
10. Gould-Schmitt 2007, K_{2,2,2}-saturated graphs, ceil((7n-19)/2) edges: local search n = 8..13 found nothing below the value (equal at n=8,9,10,12; best found is one above at n=11,13). Dropped.
11. Girao-Kittipassorn-Popielarz, "Partite saturation of complete graphs" (SIAM J. Discrete Math. 2019, arXiv 1708.01607), Conjectures 13 and 24. DISPROVED: PARTITE.md, PS.lean,
   partite.py, partite_chain.py, partite_sat.py (small values), partite_search.py. Conj. 13 is right only for k=2r-2, (5,4), (6,5); Conj. 24 fails in its whole range.
   Three searches: no earlier disproof found. Weak on "restated later": two later papers cite the article, neither repeats the conjectures.
Also looked at, not attacked: traceability conjecture, distance antimagic graphs, cooperative colourings, Sullivan-Simmons tripartite saturation (arXiv 1408.5927), frank number.
12. Sullivan-Wenger, "Saturation numbers in tripartite graphs" (JGT 2017, arXiv 1408.5927), Conjectures 10, 11. Short local search only. K_{2,1,1}: found 34 edges at sizes (5,5,5) (value 36) and
   32 at (6,5,4) (value 34), but nothing below for larger sizes; the conjecture assumes n3 and n1/n3 large, so this is NOT a counterexample. Open, not pursued. (Item list above named the authors wrongly.)
   Partite saturation, slope below 5/2 for beta_2(k,k-1): searches for steps (+3 parts, +7 vertices) from k=9, 13 found nothing in the time given (timeouts, no conclusion).
