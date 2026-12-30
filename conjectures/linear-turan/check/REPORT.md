# Independent check: the two conjectures in arXiv:2612.46824v1 on linear Turán numbers
30 December 2026. Done by AI; no human mathematician has reviewed it.

## Status of the paper's text (updated 16:47 UTC)
**I still have not opened the paper myself.** arXiv fetches stayed rate limited at every spaced try up to the last one at 16:46 UTC, so the version history, comments field and uncopied parts are unchecked. A web search at that time showed no newer version. The other session has since saved a machine copy of
passages from the PDF in `conjectures/quotes.md` (introduction definitions, part of Section 2, the text of Section 5). It is that session's copy, not mine.

I compared it with the statements below and found no difference in meaning:
- Linear hypergraph, P_k, C_k and "H-free" (no copy as a subhypergraph): same.
- P4'': the copy says "adding e5 = x3 x10 x11 to P4": same.
- Conj 5.1: n >= 5r-4, bound 3n/(3r-5), equality iff disjoint H*_r; no restriction on r is stated. Same.
- Conj 5.2: n >= 11, bound 3n/4, equality iff disjoint H*. Same. Neither conjecture is limited to large n.
- H* built from the copy's Definition 2.1 has 12 points and 9 edges, contains no C3, P5 or P4'', and is the system my r=3 search found (`compare_with_paper_text.out`).
- The paper's P4' has its extra edge at x5, a different configuration. GQ(2,2) contains P4', so it does not affect the paper's Theorem 2.2.
- The copied passages do not mention grids or generalized quadrangles. They leave out parts of the paper (marked "..."), so this is not a statement about all of it.

## Statements checked
- Linear r-graph: two edges share at most one point. "Free" means no copy as a subhypergraph (not only induced).
- C3: three edges meeting pairwise in three distinct points. P_k: k edges, consecutive ones meet in one point, others are disjoint.
- P4'': P4 = x1x2x3, x3x4x5, x5x6x7, x7x8x9, plus the edge x3x10x11.
- Conj 5.1: for n >= 5r-4, ex(n,{C3,P5}) <= 3n/(3r-5), equality iff disjoint copies of H*_r.
- Conj 5.2: for n >= 11, ex_3(n,{C3,P4''}) <= 3n/4, equality iff disjoint copies of H* (12 points, 9 edges).

Evidence that these quotes are not garbled (it comes from the mathematics, not from the paper):
- 5r-4 is the number of points of P5, and 11 is the number of points of P4''.
- My search for r=3 finds exactly one {C3,P5}-free system with 9 edges on 12 points, ratio 3/4. That fits H*.
- H* avoids "P4 plus a pendant edge" only when the edge hangs at x3 (or its mirror x7), or at an end edge's private point, which is just P5.
  At x4, x5 or x6, H* contains the configuration, so it could not be the extremal example. A misplaced pendant edge is therefore very unlikely.
  This matters: GQ(2,2) avoids the x3/x7 version and contains all the others.
- "Large n only" does not rescue either statement. Disjoint copies break 5.2 for every n >= 57, and 5.1 for every large n when r >= 4.

## Verdicts
| Claim | Correct? | New? | Weight |
|---|---|---|---|
| GQ(2,2) refutes 5.2 | Yes, for the statement above | No earlier answer found | Modest. Clean refutation of a conjecture one day old |
| r x r grid refutes 5.1 for every r >= 4 | Yes, for the statement above | No earlier answer found | Modest. Very short; r = 3 is unaffected |
| Bound n for {C3,P4''}, r = 3 | Yes, proof complete | No earlier answer found | Modest. Settles the replacement question, sharp when 15 divides n |
| Theorem C, bound 2n/r for {C3,P5}, r >= 4 | Yes, proof complete without the cited theorem | No earlier answer found | The most substantial of the four; still a narrow topic |

### GQ(2,2)
15 points (pairs from 6), 15 edges (perfect matchings of K6); 15 > 45/4. By hand: in P4'' the edges e1, e2, e5 are three lines through x3. Each point of
GQ(2,2) lies on exactly three lines, so e4 misses every line through x3, but in a generalized quadrangle some line through x3 meets e4.
My program agrees. A smaller counterexample also exists: 10 edges on 13 points (10/13 > 3/4), listed in `extra.out`.

### Grid
2r edges on r^2 points. Any three lines include two parallel ones, so no C3. In a P4 the first and last edges are a row and a column, which meet; so no P4 and no P5.
r^2 >= 5r-4 for r >= 4, and 2r > 3r^2/(3r-5) exactly when 3r > 10. Program agrees for r = 4 to 7.

### Bound n
I checked every step of Theorem B in PROOF.md: the bound, the d >= 4 case, and the equality case. No gap.

### Theorem C
- **Proof via Brandstädt's theorem: not certified by me.** I could not open the original or an open restatement, and PROOF.md and REFEREE.md describe the class
  "enhanced bipartite chain graph" differently (PROOF.md says its only triangle is abc; REFEREE.md says N(a)=C1∪C2, N(b)=C1). Steps 1 to 3 are fine. This route is not needed.
- **Citation-free proof in REFEREE.md: correct.** I re-derived every step: the reduction, facts F1 and F2, that classes meeting three parts are complete, (*), Cases 1 to 4c,
  and (II). No gap in logic. Steps that are too terse for a reader and should be expanded: "complete" (F1 plus shortest paths); Case 2, d >= 4 (why the
  fourth class exists); Case 2, d = 3 (why x misses e: otherwise x, e, g form a C3); (II) Case 2 (why w misses g). r >= 4 is used only in the final counts.
- **Equality case: correct.** Grids, or for even r the C5 blow-up (5r/2 edges, 5r^2/4 points). Program confirms the blow-up for r = 4, 6, 8.

### Exhaustive small cases (own code, grown edge by edge from the definitions)
All connected systems, up to isomorphism; counts in the enum_*.out files:
- r=3, {C3,P4''}: up to 11 edges, never more than n edges.
- r=4, {C3,P5}: up to 11 edges, never above 2n/r. Equality only at 8 edges/16 points (grid) and 10 edges/20 points (C5 blow-up).
- r=5: up to 10 edges, never above 2n/r. Equality only at 10 edges/25 points (grid).
- r=3 control: up to 13 edges, one system above 2n/3 (9 edges on 12 points), matching the r=3 theorem.
Runs were time-limited. They support the proofs and do not replace them.

## Lean file `lean/LinearTuran/Turan.lean` (sha256 d2c453bc...)
I compiled it myself with Lean 4.38.0-rc2 built from source (commit f0762daa) and Mathlib tag v4.38.0-rc2 (3b556f81, a different commit from the other session's).
- It compiles with one style warning. No `sorry`, no declared axioms, no `native_decide`. The four main theorems use only propext, Classical.choice and
  Quot.sound. `lean/Audit.lean` checks this for every declaration in the file. The finite GQ(2,2) checks use `decide +kernel`, which the kernel evaluates and which adds no axiom.
- Definitions match the text: r-uniform with pairwise intersections of at most one point; C3 with three distinct meeting points; P5 and P4'' by their exact
  intersection patterns, which for r-uniform edges is the same as containing a copy.
- Not vacuous: small examples show HasC3, HasP5 and HasP4pp can each hold, and `card_le_sharp` shows the bound's hypotheses can be met.
- Proved: `conjecture_5_1_false` (each r >= 4), `conjecture_5_2_false`, `card_le` (|E| <= n on every finite point set) and `card_le_sharp` (15 edges on 15 points).
- **Not in Lean:** the 2n/r bound and its equality case, and the claim that equality in the bound n happens only for disjoint copies of GQ(2,2).

## Update 18:00 UTC: the 2n/r bound is now proved in Lean, and I confirm it
Checked file: `lean/LinearTuran/Turan.lean`, sha256 2dbe0ee4... This supersedes the "Not in Lean: the 2n/r bound" line above and the Theorem C remarks about needing a Lean proof.
- **It compiles.** Lean 4.38.0-rc2 (own source build), Mathlib tag v4.38.0-rc2. The file imports all of `Mathlib.Tactic`, which was too slow to build here, so I
  replaced that one line with the six imports in `lean_v2/import_change.diff`. Nothing else was changed. No errors, linter warnings only.
- **Axioms:** propext, Classical.choice and Quot.sound for all six main theorems and for all 173 declarations. No sorry, declared axiom, native_decide, macro or option change.
- **`card_le_two_mul_div`:** for r >= 4, any finite point set V and any linear r-graph E on V with no C3 and no P5, r*|E| <= 2*|V|. That is |E| <= 2n/r.
  It uses the definitions already compared with the paper's text, and they are unchanged. It has no extra hypotheses.
- **`card_le_two_mul_div_sharp`:** for each r >= 4, the r x r grid meets those conditions with r*|E| = 2r^2. So the bound is attained at n = r^2, and its hypotheses can be met.
- **`conjectures/linear-turan/PROOF_BOUND.md`:** I read it and found no gap. It is shorter than the earlier proofs and cites no theorem.
- **Still not in Lean:** which systems attain either bound, and the value for n that r^2 does not divide.

### OpenAlex search
OpenAlex (title and abstract) had records dated up to 30 December. I searched: the phrase "linear Turán" since June (11 results); "linear Turán triangle path conjecture" since January (0);
"Turan" since 10 December (206 results; a fetch tool read the title lists, and for page 2 it reported only titles matching my topics); "linear hypergraph" since 15 December (100); "linear 3-graphs triangle" since
January (first 50 of 185); "generalized quadrangle hypergraph" since June 2025 (1); the arXiv number (0).
No title answers either conjecture. Nearest: arXiv:2609.20173, on {P4}-free linear r-graphs (at most (r+1)n/r edges), which does not forbid C3 and does not give 2n/r.
I read titles, and one summarised abstract, not the papers. OpenAlex does not list arXiv:2612.46824 under its number, so very recent papers can be missing.

## Search for earlier answers
Web searches, plus GitHub code, repository and issue searches (by arXiv number, title words, "linear Turán", generalized quadrangle) found no answer.
Not checked: newer versions of the paper, its comments field, and whether the paper itself mentions these examples, because arXiv could not be opened.
With a paper this new, someone else may have an unindexed answer.

## What would change my mind
- The published paper differing from the saved copy of its text.
- A v2 or a comment that already corrects this.
- For Theorem C: a flaw in the case split that both this reading and the first referee missed. A Lean proof of the 2n/r bound would settle that.
