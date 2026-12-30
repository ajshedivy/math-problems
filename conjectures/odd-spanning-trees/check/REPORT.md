# Independent check of two answered graph questions (30 Dec 2026)

Checked by AI, not by a human mathematician. "Other session" = the session that wrote the proofs.

## Verdicts

| | arXiv:2612.46373, hued recolouring | arXiv:2612.42630, Problem 6.1, odd spanning trees |
|---|---|---|
| Claimed answer | No: m_r(K4-minor-free) is not floor(3r/2)+2 for odd r >= 5 | Yes: the two parity obstructions are the only ones |
| Correct? | Yes. Short, fully checked by hand and by program | Yes. Every case of the corrected proof (conjectures/odd-spanning-trees/PROOF.md, section 6) checked by hand; exhaustive at n=10 |
| Depends on | "No": nothing beyond the definition. Exact value floor(3r/2)+3: the paper's own upper bound (Theorem 1.5), whose proof I did not check | Nothing in the paper any more: sections B1 and B2 below replace both cited theorems |
| New? | **No longer new to the public**: the same answer, with the same graph, is on GitHub (section E). Ours was written earlier but never published | No earlier answer found; limited search |
| Importance | Small: closes a gap of one colour for odd r | Small to moderate: a sharp degree-sum theorem in a niche topic |

## Do these answer the questions the papers ask? Yes (updated 11:40 UTC)
I never got through to arXiv myself: every fetch of either paper between 09:00 and 11:35 UTC was rate-limited (a cap of the fetch service, not a refusal by the site). The comparison below uses passages of the PDF text of both papers that the other session had saved by script at 07:33 UTC. The first paper's abstract there agrees with the public arXiv feed copy I read independently, and Problem 6.1 agrees with a third party's paraphrase (Matthew-Eucaristo/math-problems, M7).

| Published text | What was proved | Match |
|---|---|---|
| 2612.46373: finite simple graphs; colourings are maps to {1..k} with (C1) proper, (C2) at least min{d(v),r} colours on N(v); R_k^r adjacency is one changed vertex; m_r(G) = least K with R_k^r nonempty and connected for all k >= K; class value is the supremum | same definitions, used directly in hued_check.py | yes |
| Section 5 (1): "Does m_r(K) = chi_r(K)+1 = floor(3r/2)+2 hold for every odd r >= 5?" K = K4-minor-free graphs | No; it fails for every odd r >= 5, with one explicit graph for each r | yes. Theorem 1.5 gives the upper bound floor(3r/2)+3, so the value is exactly that if the theorem is right |
| 2612.42630 Problem 6.1: "Let G be a connected graph of even order n >= 10 such that d(u)+d(v) >= n-2 for every pair of nonadjacent vertices u, v. If G has no OST, must G be bipartite with both parts of even cardinality or have a bridge whose deletion leaves two components of even order?" Graphs finite, simple, undirected | exactly this, answer yes | yes |
| Theorems 2.2 and 2.4 | same statements as used and tested | yes |

Limits: item (1) of Section 5 goes on to ask about the coefficient of r for planar graphs and for treewidth t >= 3; that part is not answered. I did not read the paper's proofs of Theorems 1.5, 2.2 or 2.4.

**The related repository** 2217173240/chen-zhang-li-odd-spanning-trees-lean4 (created 30 Dec 08:22 UTC): its own description, read through GitHub search, is "A structural criterion for Chen, Zhang and Li Problem 6.3, with a Lean 4 proof and independent graph checks." So it is about 6.3, not 6.1. The README could not be opened (rate-limited on every try), so a side remark on 6.1 is not excluded.

## A. Recolouring
Hand check, r=2n+1, k=3n+3=floor(3r/2)+2: maximum degree is r, so a (k,r)-colouring is exactly a proper colouring of the square. N[u_j] = X_{j-1} + X_j holds for both parities of j, so every closed neighbourhood in the square contains three consecutive blocks, whose colour sets are disjoint and use all k colours. Opposite blocks are at distance >= 3, so the colouring is proper. It is therefore an isolated vertex of R_k^r(G); permuting colours gives other vertices; so R_k^r(G) is disconnected and m_r >= k+1. No gap.
Program (hued_check.py, from the definition, not via squares): r = 3, 5, ..., 51: graph is K4-minor-free, colouring valid, no legal single-vertex move with k colours, moves exist with k+1. At r=3 the same graph gives m_3 >= 7, matching the paper's m_3 = 7.

## B. Odd spanning trees
Case check: I went through A1-A6c and B1-B3 of conjectures/odd-spanning-trees/PROOF.md section 6 line by line and found no missing case and no false step. The original conjectures/odd-spanning-trees/history/first_version.md has the gaps that file lists; use the corrected version. The paper's theorems are used at A3, A5, B2, B3 (Theorem 2.4) and once in A6 (Theorem 2.2, case sx=sy, zeta=2).

### B1. Own proof of Theorem 2.4
*n even, min degree >= n/2, xy an edge. Then some OST contains xy unless (i) 4|n and G=K_{n/2,n/2}, or (ii) n=2 mod 4 and G-xy=K_{n/2,n/2}.*
Take a largest odd tree T containing xy, R = V-V(T), r=|R| (even), and suppose r>=2. Each u in T has at most one neighbour in R (else attach two leaves). Each v in R has at least n/2-(r-1) neighbours in T, so r(n/2-r+1) <= n-r, that is -r^2+(n/2+2)r-n <= 0. The left side is concave and zero at r=2 and r=n/2. Each u in T has >= n/2-1 neighbours in T, so |T|>=n/2 and r<=n/2. Hence r=2 or r=n/2, with equality throughout.
- *r=n/2=m>2.* R is a clique, each vertex of R has one neighbour in T and conversely, and T is a clique: two K_m joined by a perfect matching, m>=4 even. With x',y' the partners of x,y and w another vertex of T: edges xy, xx', yy', yw, x to T-{x,y,w}, x' to R-{x',y'}. All degrees odd: OST.
- *r=2, R={v,v'}.* v~v', and N(v), N(v') split V(T) into A, B of size n/2-1. If T has an edge aa' other than xy with both ends in A (or in B): replace it by a-v-a' and hang v' on v (or swap roles). OST. So every T-edge except possibly xy crosses A|B. Suppose G has an edge f=pq other than xy inside A or inside B. Then f is not in T, and the T-path from p to q does not consist of xy alone, so at one end, say p, the path edge pc is not xy; it crosses. T+f-pc has wrong parity exactly at q and c, which lie on opposite sides. Hang v on the one in A and v' on the one in B. OST. So there is no such f: G-xy or G is bipartite with parts A+v', B+v of size n/2. If xy crosses, G=K_{n/2,n/2} by the degrees, and counting T-degrees over A (|T|-1 edges, odd) gives |A| odd, so 4|n: (i). If xy is inside a side, the degrees give G-xy=K_{n/2,n/2} and the same count gives n=2 mod 4: (ii). QED

### B2. The one use of Theorem 2.2, proved directly
*Setting of A6 with sx=sy=k>=3, Z={z,z'}, n=2k+4. S-degrees are >= k on D and >= k+1 on Z.* W, W' = neighbours of z, z' in D; each has size >= k, |D|=2k. Start from the double star. "u takes v" as in the proof.
**k even** (x, y must keep evenly many children). A common neighbour takes z,z': OST. Otherwise W, W' split D, |W|=|W'|=k>=4, z~z', and each u in W has >= k-1 >= 3 neighbours in D. If u in W has a neighbour p and z has a neighbour q on the same side, p,q,u distinct: u takes z,p; z takes z',q: OST. This always happens if W meets both sides in >= 2 vertices. Otherwise W has >= 3 vertices on one side, say Y; then no u in W∩Y has a Y-neighbour, so u has >= 3 X-neighbours, and any vertex of W∩X would again give the OST. So W=Y is independent and likewise W'=X is independent: G is bipartite with parts X+y+z and Y+x+z', both of even size k+2.
**k odd** (x, y must each lose an odd number).
- O1: common neighbour takes z,z' and some u in D takes p in X, q in Y.
- O2: common neighbour c takes z,z'; z (or z') takes p in X-c, q in Y-c.
- O3 (z~z'): c in W takes z,p; z takes z',q; p,q on opposite sides, both different from c. Same with z,z' exchanged.
Each gives an OST. Suppose none applies.
 - *W, W' disjoint.* They split D, size k, z~z'. Each c in W has >= k-1 >= 2 D-neighbours, so by O3 one of W∩X, W∩Y is contained in {c}. As |W|>=3 this forces W=X or W=Y, with no edges to the other side; the same for W'. Then X and Y are cliques (degrees), and G is two copies of K_{k+2} minus an edge joined by xy and zz'. On each side let the hub (x or y) take two clique vertices f,g, and f take everything else, k-1 vertices. With xy this is an OST.
 - *c in W∩W'.* By O1 no vertex of D has neighbours on both sides. By O2 each of W-c, W'-c lies in one side; both have size >= k-1 >= 2.
   Different sides: say c in X, W-c in X, so W=X and W'-c in Y. Then |W|=k gives z~z'. O3 with c taking z' excludes X-neighbours of c, O3 with c taking z excludes Y-neighbours of c, yet c has >= k-2 >= 1 neighbours in D. Contradiction.
   Same side X, c in Y: W-c and W'-c have >= k-2 >= 1 common vertices c*; O2 with c* applies. Contradiction.
   Same side X, c in X: W=W'=X, z~z', and O3 shows X has no Y-neighbours. Then N_S(b) is inside Y-b for b in Y, of size k-1 < k. Contradiction. (The cases with X,Y exchanged are the same.) QED

### Computation (all own code)
| Test | Result |
|---|---|
| All 1,461,141 connected graphs on 10 vertices with the degree-sum condition, exact OST counts by a signed matrix-tree formula, cross-checked by a second method | 3 without an OST, all of the two allowed types; methods never disagree |
| n=8 | exactly 1 counterexample, so n>=10 is needed; n=6: 5 |
| Theorem 2.4, all graphs with min degree >= n/2, every edge, n=4,6,8,10 | no mismatch |
| Theorem 2.2, all 1,249,973 graphs with min degree >= 4 on 10 vertices | 2 without an OST: 2K_5 and K_{4,6}, as quoted |
| n=12,14,16: about 15.1 million random samples (repeats likely) of edge-minimal graphs of neither allowed type. Any counterexample contains such a graph | none without an OST. Sampled, not exhaustive |
| B1 and B2 run as algorithms, every tree validated, n=4..18 and n=10..20 | no failure; every branch that can occur was reached |

## C. Earlier answers
*Written before the GitHub find in section E, which overrides this section for the recolouring question.*

Web search and GitHub code/issue search for both arXiv numbers and for the statements found no solution of either. Closest: the repository above (Problem 6.3); a public lead list with 6.1 still open; public Lean definitions from the same paper without a theorem. Related work on colouring squares of K4-minor-free graphs and on distance recolouring exists; I saw only search listings of it, not the papers. The papers are 1 and 4 days old, so parallel answers are likely.

## D. What would change my mind
- Either: the saved passages turning out to differ from the published PDFs.
- Spanning trees: a person finding a flaw in the case analysis.
- Novelty of either: a newer version of a paper, or a public repository, with the same answer.

## E. Follow-up, 30 Dec 2026, 17:55 UTC
**Paper of 27 December, "Spanning trees with prescribed odd vertices under Ore's condition"** (Z. Loevseth, hexagonmath.org/2612.09657, 8 pages). Read through a fetch tool that answers in its own words. It does not answer Problem 6.1. Its Theorem 1 assumes d(x)+d(y) >= n+1 for nonadjacent x, y and gives, for every nonempty even set S, a spanning tree with degrees 1 or 3 on S and 2 elsewhere. S = V gives an odd spanning tree, but only under n+1; Problem 6.1 assumes n-2, where exceptions exist. The tool found no result below n+1, no bipartite or bridge exceptions, and no mention of Chen, Zhang and Li. It is dated before our answer (30 December), but on a different question (Wang and Wu, Question 4.2).

**The recolouring answer is already public** (added 18:00 UTC). GitHub repository blakestone-x/math, folder Graph-Theory/Kelvin-LiuWu-Odd-R-Hued-K4-Minor-Free-Reconfiguration-Threshold-20261230 (author line "Stone mathematical research program").
- Same answer: a negative answer to Section 5 Question 1 for every odd r >= 5, with exact value floor(3r/2)+3, taking the upper bound from Theorem 1.5 of the paper as we do.
- Same proof: with r = 2v+1, six hubs in a cycle, alternately joined by an edge plus v-1 degree-2 vertices ("light") or by v+1 degree-2 vertices ("heavy"), 6v+6 vertices, 3v+3 colours, frozen because every closed neighbourhood in the square shows all colours. As far as the text I could read shows, this is the same graph and colouring as not-first/hued-recoloring/PROOF.md with n = v.
- It has program checks for v = 2..100 and says it has no proof-assistant check and no outside review. Our Lean proof is an addition, not a first answer.
- Dates: the other sweep reports it public since 30 December 11:47 UTC. I could not confirm that time myself. not-first/hued-recoloring/PROOF.md had a file time of 07:35 UTC the same day when I first read it (it has been edited since), but it was never public, so public priority is theirs.
- How it was read: the GitHub page refuses automated fetching, so I read the README, the verification note and parts of the manuscript as excerpts from GitHub code search, not the whole manuscript.
- Why I missed it: my last GitHub search for this paper was at about 11:35 UTC, before that time. The 17:30 UTC follow-up searched OpenAlex only, and I should have repeated the GitHub search.
- GitHub code search of the same repository for arXiv:2612.42630 and "odd spanning tree" finds nothing, and a repeat of the general search at 18:00 UTC found no public answer to Problem 6.1.

**OpenAlex title and abstract searches.** "odd spanning tree" since 2025: 124 matches, first 50 titles read; the only ones on existence under degree conditions are the source paper, the paper above, and arXiv:2503.17676 and 2612.41223, which that paper cites. "hued coloring reconfiguration", "recoloring minor-free square", "reconfiguration coloring K4-minor-free": 0 matches. "hued coloring" since June 2025: 103 matches, first 50 titles read, none on recolouring. "distance recoloring graph": 8, one relevant (Distance Recoloring, arXiv:2402.12705); the first five sixths of its text has nothing on K4-minor-free lower bounds. Caution: OpenAlex did not return arXiv:2612.46373 itself, so papers from the last days can be missing.

**Lean proof of the recolouring answer** (lean/NotFirst/Hued.lean, sha256 4f176bca...). Compiled in a fresh directory with Lean 4.37.1 (nixpkgs) and Mathlib v4.37.1 (58f6e1ab, needed modules built from source). One change: `import Mathlib.Tactic` replaced by six narrower imports to save build time; the author's exact import line was not built. No errors; four linter warnings.
- Axioms of Hued.lower_bound: propext, Classical.choice, Quot.sound. No sorry, no native_decide. Kernel replay with leanchecker passes.
- Statement: definitions of (k,r)-colouring, single-vertex step, nonempty and connected, and K4-minor (four disjoint connected sets, pairwise joined) are the standard ones. The theorem says that any K that works for the whole class is >= floor(3r/2)+3.
- lean/Audit.lean restates this in the paper's terms (R_k^r(G) as a graph, m_r(G) as the least positive K, the class value as a supremum over nonempty finite graphs) and derives from Hued.lean: m_r(K) >= floor(3r/2)+3 and m_r(K) is not floor(3r/2)+2, for every odd r >= 5. Same three axioms.
- Not in Lean: the upper bound (Theorem 1.5 of the paper), so the exact value still rests on the paper.

Files: lean/Audit.lean, lean/audit.out, hued_check.py, ost_all.cpp, ost_minimal.cpp, lemma_check.cpp. Graph lists come from nauty geng (geng -c 10, -d4 10, -d5 10).
