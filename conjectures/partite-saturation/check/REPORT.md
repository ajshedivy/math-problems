# Check of the disproofs of Conjectures 13 and 24, "Partite saturation of complete graphs"

Girão, Kittipassorn, Popielarz, arXiv:1708.01607, SIAM J. Discrete Math. 33 (2019) 2346-2359.
Checked 30 Dec 2026. Claim: conjectures/partite-saturation/PROOF.md and PS.lean. AI-checked only, no human reader.

## Verdict
- **Conjecture 13 is false.** Confirmed by own counterexamples, a line-by-line proof check and a clean Lean rebuild. First failure: (k,r) = (7,5), 10 vertices instead of 11.
- **Conjecture 24 is false at every pair of its published range 5 < r < k < 2r-4.** Confirmed the same way. First case: alpha(7,6) <= 60, conjectured 66. It had no Lean proof; this check wrote one (lean/PartiteSaturation/C24.lean), and it compiles.
- **No earlier answer to either was found.** That is evidence, not proof, of newness. Gaps are listed below.

## 1. Own counterexamples (code/, no shared code)
- small.py: own SAT encoding finds good graphs for (7,5,10), (8,6,13), (7,6,14). ind.py checks each straight from the definition with networkx clique enumeration.
- theirs.py: all six graphs in PS.lean and the (7,6,14) graph printed in PARTITE.md are good.
- c24.py: from my own (7,5,10) graph, builds a K_6-partite-saturated 7-partite graph with an independent transversal X and 60 edges leaving X. It is saturated and X is as required. Blow-ups with n = 4, 8, 12 vertices per part were checked directly: saturated, 60n - 52 edges. So sat(n,7,6) <= 60n - 52 there, against the conjectured 66n + o(n). This does not go through the definition of alpha.
- fam.py: own versions of Lemmas A and B. All 19 pairs of Conjecture 13 claimed to fail with r <= 9, and all 10 pairs of Conjecture 24 with r <= 9, fail as stated.

## 2. Proofs, line by line
No error found.
- **Lemma A, Lemma B:** correct, including empty parts and r_i = 1.
- **Theorem 1:** the case split by c = 2r-k covers every pair. The two sporadic equalities were redone:
  - beta_2(5,4) = 9: plain exhaustive search over all graphs on 8 vertices, no solver (ex548.cpp).
  - beta_2(6,5) = 12: own encoding, 7 size vectors, each UNSAT proof verified by drat-trim (lb6511.py). This closes the gap PARTITE.md admits ("no proof certificates checked").
- **Theorem 2:** correct. The pair (k, r-1) is never an exception, since k >= (r-1)+2.
- **Theorem 3:** correct. The lower bound beta_2 >= 2r relies on Hajnal's 1965 theorem on alpha-critical graphs, cited and not re-proved.
- **Theorem 4** (beta_2(k,k-1) <= (5k-7)/2, odd k >= 7): correct. Transfer rule re-derived and re-implemented (t4.py); it agrees with direct computation at k = 19 and 21, and the profiles cycle (12 = 6), all good. Graphs for k = 9, 11 (the separate one), 13, 15 re-checked (ch.py). Computer assisted, not in Lean.

## 3. Lean
- Official Lean 4.38.0-rc2 release; Mathlib 0d82bbd2 built from source, no cache. PS.lean (sha256 a1a8670a...) compiles, exit 0.
- `PS.conj13_false`: axioms propext, Classical.choice, Quot.sound. No sorry, no native_decide.
- The statement matches the paper: k-partite with empty parts allowed (the paper uses them), K_r-free, any two distinct parts deleted leaves a K_{r-1}, minimum vertex count. `sInf` of an empty set is 0 in Lean, which could make such a statement empty; it is not, because `has_lt` produces actual graphs.
- PS.lean covers the failures only. The equality cases of Theorem 1, and Theorems 3 and 4, are not in Lean.
- **New, lean/PartiteSaturation/C24.lean** (imports PS.lean): defines partite saturation and alpha(k,r) literally, proves the upper bound of Proposition 7, then `conj24_false` (whole range), `not_conj24` and `not_conj13` (plain negations). Same three axioms. It was written by the checker, so somebody else should read its definitions.
- To compile: `lean -R . -o o/PS.olean PS.lean`, then `lean -R . C24.lean` with o/ and Mathlib on LEAN_PATH.

## 4. Wording
- Read through a fetch tool that returns short quotes, not by viewing the PDF. Two copies of the arXiv text agree: "beta_2(k,r) = 4r-k-2 for 2 <= r < k < 2r-1" and "alpha(k,r) = (k-1)(4r-k-6) for 5 < r < k < 2r-4".
- **Range differs in Popielarz's thesis (May 2018):** its Conjecture 2.24 is quoted with 5 <= r <= k <= 2r-4. That version is false too, but not at every point: our bound gives nothing for k = 2r-4, (5,5) or (6,6). The Lean theorem `alpha_lt` covers 6 <= r <= k <= 2r-5 except (6,6). Say "every pair in the published range", not "every case".
- The journal text was not readable (site disallows automated reading), so its wording is unchecked.

## 5. Earlier answers
Citing papers (OpenAlex 5, OpenCitations 2, both contained in this list):
| Paper | Read | Relevant |
|---|---|---|
| Xu, He, Lu, Partite saturation number of cycles, 2410.11194 | opened | cites only |
| Chakraborti et al., Rainbow saturation, 2212.04640 | opened | cites only |
| Xu, He, et al., All minimum C4-saturated multipartite graphs, 2606.28903 | opened | cites only |
| Faudree, Faudree, Schmitt, survey (2021 edition) | opened | repeats the bounds; its Problem 19 is about k >= 2r-2 |
| Porter, Extended Wenger Graphs, thesis | opened | bibliography only |

Also searched, nothing found:
- github.com/kolinhuang0427/open-math-results, 1337isnot1337/solved-conjectures, isitsolved/journal, isitsolved/lean-receipts, Kuprel/isitsolved, ChaloupeMusic/lean-proof-index, ricfulop/mit-cba-gigalean: cloned and text-searched for the arXiv number, the author names and "partite saturation".
- isitsolved.com: all 1,581 PDFs in its public journal mirror (as of 15:08 UTC) converted to text and searched, no hit.
- GitHub code search, web and arXiv searches, Girão's publication page (stored copy of October 2026).
- OpenAlex search for "partite saturation" since 2024 (it also indexes some Zenodo records): 4 results, three of them citing papers above, the fourth on complete bipartite even-cycle saturation (title only).
- Popielarz's thesis states both conjectures and no answer.

Not covered:
- Zenodo and the isitsolved.com search page refuse automated reading; Zenodo was only reached through web search.
- isitsolved papers posted after 15:08 UTC today, Semantic Scholar, Google Scholar and MathSciNet.

## Settled and not settled
- Settled: both conjectures are false as published on arXiv.
- Not settled: the true values. Known: beta_2(r+1,r) lies between 2r and about 5r/2; alpha(k,r) lies between the paper's k(2r-4) and the improved upper bound (k-1)*beta_2(k,r-1).
- Not certain: that this is the first answer.
