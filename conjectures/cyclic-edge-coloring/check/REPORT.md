# Independent check: Petrosyan-Mkhitaryan Conjectures 40 and 41 (interval cyclic edge-colourings)
30 Dec 2026. AI check of an AI proof; no human mathematician has reviewed either. Proof checked: conjectures/cyclic-edge-coloring/PROOF.md.

## Verdict
| | Conjecture 40 | Conjecture 41 |
|---|---|---|
| Statement | connected triangle-free G in N_c: W_c(G) <= \|V(G)\| | connected G in N_c, \|V\| >= 2: W_c(G) <= 2\|V(G)\| - 3 |
| Proof correct? | Yes, no gap found | Yes, no gap found; gives the stronger 2n(D-1)/D, D = max degree |
| Settles it as published? | Yes | Yes |
| New? | No earlier proof found; not certain (see below) | same |
| Tight? | Yes, cycles and many other graphs | Yes for K_2, K_3 and K_6; no other graph with n <= 8 |

## Statement
- The fetch tool returned both conjectures as quotations from arXiv:1411.0290 ("If G is a connected triangle-free graph and G in N_c, then W_c(G) <= |V(G)|"; "If G is a connected graph with at least two vertices and G in N_c, then W_c(G) <= 2|V(G)| - 3").
- The definition was seen verbatim only through a TeX quotation in github.com/kolinhuang0427/open-math-results: finite, undirected, no loops or multiple edges; proper colouring with 1..t, all colours used, edges at v get d(v) consecutive colours modulo t. The fetch tool's paraphrase agrees. The proof uses exactly this definition.
- arXiv:1611.07011 (Casselgren, Khachatrian, Petrosyan) restates both as Conjecture 1.1 and proves only special cases (max degree <= 4 for the first, <= 3 for the second) and weaker general bounds. Its (sqrt3+1)/2 factor is what this proof removes.
- The journal version was not read, so a change of wording there is not excluded.

## Exact computation (own programs, written before the proof was read, except win.cpp)
wc_sat.py: SAT from the definition. win.cpp: different method (arc at each vertex, parity of coverage, then matchings). They agree on all 142 connected graphs with n <= 6 and on 852 of 853 with n = 7 (SAT ran out of time on K_7).
Full runs search t downward from the paper's own proved bounds (Theorems 10, 12), so they rely on those above that point; the n <= 6 SAT run did not.

| connected graphs | number | largest W_c | bound | meeting the bound |
|---|---|---|---|---|
| all, n = 6 with a triangle | 93 | 9 (K_6) | 9 | 1 |
| n = 7 with a triangle | 794 | 10 | 11 | 0 |
| n = 8 with a triangle | 10,850 | 12 | 13 | 0 |
| triangle-free n = 7, 8, 9, 10 | 59, 267, 1,380, 9,832 | 7, 8, 9, 10 | n | 36, 147, 546, 2,351 |
| triangle-free, n = 11 | 90,842 | none above 11 | 11 | not counted |
| all, n = 9 | 261,080 | none above the bound | 15 (9 if triangle-free) | not counted |

No violation. The stronger 2n(D-1)/D also holds wherever W_c was computed in full (all rows except the last two). Agreement with the paper: C_n gives n, K_3 = 3, K_4 = 4, K_6 = 9 (paper: >= 9), K_7 = 9 (paper: >= 9). Every graph with n <= 8 has such a colouring.

## Proof, step by step
1. Lemma, path choice: exists, including one-colour components (k = 1). A colour x skipped by the path always has an index 1 <= i <= k-1 with c_i < x < c_{i+1}, and occurs at v_i.
2. Chord cases: all index ranges re-derived. Each shortcut keeps both end edges because 1 <= i <= k-1. The only survivor is v_0v_2, once, needing a triangle.
3. Off-path vertex w: distance >= 3 shortens, distance 2 lowers the colour sequence, distance 1 is a triangle; three indices cannot be pairwise adjacent, so at most two colours per w.
4. Count: repeated colours on the path only help. Both inequalities follow.
5. Cover: full arcs (d(v) = t) tile the integers and are fine. Simplicity needs G simple and d(v) <= t; both hold. Triangles project to triangles.
6. Strip: at most N+1 arcs per vertex, colours stay consecutive after cutting, components are handled by summing. Disconnected covers, bridges and cut vertices need no special care.
7. Limits and last step: L D/(D-1) <= 2|V|-2+1/(D-1) < 2|V|; D <= n-1 gives t <= 2n-2-2/(n-1), so t <= 2n-3 for n >= 3; n = 2 separately.
Graphs with no colouring make both statements vacuous. Parallel edges break part (ii) (3 colours on 2 vertices), but the paper excludes them.
lemma.py asserts steps 1-6 on cover strips of 3,171 colourings (n = 5 to 9, and K_6): no failure.

For Conjecture 40 the Lemma is not even needed: an ordinary interval colouring of a connected triangle-free graph is known to use at most |V|-1 colours (Asratian-Kamalian), so the cover argument alone finishes it.

## Is it new?
Updated 16:20 UTC: see PRIORITY_CHECK.md, which replaces this section.
- No earlier proof or disproof found: web searches, GitHub code search, arXiv:1611.07011, arXiv:2609.15873.
- Leads from the first session: Discrete Appl. Math. 335 (2023) 25-35 is "Decomposing graphs into interval colorable subgraphs and no-wait multi-stage schedules" (title only; full text would not load), a different topic. Zenodo 25523259 is "Degree constraints and color gaps in bipartite graphs of maximum degree eight" (title only; Zenodo rate-limited three times); another group's notes also call it unrelated. MathDB: nothing surfaced.
- Priority risk: github.com/kolinhuang0427/open-math-results (committed 29 Dec 2026, 15:01 Pacific) works through the SAME paper and claims an answer to its Problem 6, a different question. It does not claim Conjectures 40 or 41. Its notes list 8-9 citing papers and report no solution of Problem 6; update 12:50 UTC: OpenAlex lists seven citing papers, now all identified; four are unread. See LEAN_AND_NOTE_CHECK.md, which also covers the Lean proof.

## How much it matters
Modest but real: two named conjectures, about 12 years old on arXiv and restated by specialists, in a small area with few citations. The proof is short because of one good idea (unrolling to an infinite cover). That ease is a reason to ask a specialist whether it is already known.

## What would change my mind
An unread citing paper or thesis containing the argument; different wording in the journal version; a human reader or the Lean check failing at a step. A counterexample on a small graph is excluded by the table.
