# Check of the Moshkovitz-Shapira proof (K_{s,t}-saturated bipartite graphs)
30 December 2026. Checked: not-first/bipartite-saturation/PROOF.md and MS.lean (SHA-256 of MS.lean abc52702...8e66). AI-checked only; no human has reviewed it.

## Verdict
1. **The proof is correct**, and it proves the published conjecture.
2. **It is not new.** The same theorem, with a Lean proof, was public one to two days earlier. Do not describe it as the first proof.

## The earlier proof
- "Unordered biclique saturation in rectangular hosts", Yuming Mao, Zenodo, https://doi.org/10.5281/zenodo.25738979. DataCite registration time: 29 Dec 2026, 04:46 UTC.
- Source: https://github.com/leelan5334-svg/bipartite-saturation. Commits dated 28 Dec 2026, 15:06 and 16:11 UTC. The Zenodo description names "Source revision 2284c88320", which is that repository's latest commit.
- Our proof was logged at 14:37 UTC on 30 Dec (unfinished/logs/candidates_graphs.md; the file times agree with UTC).
- I read the paper's TeX source in the repository in full. I could not open the Zenodo page or its files (fetch limit); its description came through OpenAlex and DataCite.
- It states: for 1 <= s <= t and m <= n, the ordinary and strong minima both equal mn - (m-s+1)_+ (n-t+1)_+ - k(D-k), with D = ((t-s)-(n-m))_+ and k = min((m-t+1)_+, floor(D/2)). It says this "gives the formula conjectured by Moshkovitz and Shapira".
- It covers everything in our Theorem (equal sides) and our Theorem 2 (unequal sides), and also every small host size, which ours does not.
- Its proof reads correctly to me. Its key inequality Z <= u(n-r) + v(m-p-u) is our Step 2-3 bound after u = n-r_ours, v = n-r'_ours (checked for equal sides). The arguments are essentially dual: they measure matrices supported on the missing edges, ours spans a tensor product with the edges. Ours is at most a different presentation.
- Its Lean files contain no sorry, axiom or native_decide by text search, and its logs report standard axioms. I did not compile them: the command was blocked by the session's permission check.

## 1. Line by line
Every step holds. The points most likely to fail, and why they do not:
- Step 1: any s-1 moment-curve vectors are independent, so the relation on a tight s-set has full support. s = 1 works (zero-dimensional space).
- Step 2: the chosen relations contained in one neighbourhood stay independent, and each tight set is counted |N(Q)| >= t-1 times.
- Step 3: the new copy must use the added edge. That gives the t-1 common neighbours before the edge is added. K_{s,t}-freeness is not used. The kernel subspaces are in direct sum because the relations are independent.
- Step 4: both bounds use the same r and r', which the symmetric argument needs. The final minimum is over integers.
- Construction: degrees, freeness, saturation and the edge count are right for n >= floor((s+t-2)/2) + (t-s).

## 2. Small cases, own code
exhaustive.cpp goes through all bipartite graphs, up to reordering one side, with sides 2x2, 3x3, 4x4, 5x5, 2x4, 3x4, 3x5, 2x6, 3x6, 4x5 (both ways round) and 4x6, for all s <= t up to the larger side. No graph beats the lower bound. The minimum is the same with and without the K_{s,t}-free condition. compare_formulas.py: Mao's formula equals the true minimum in all 162 cases.

## 3. Lean
MS.lean compiles without errors (a few style warnings). Setup: official Lean 4.38.0-rc2 release zip from GitHub, Mathlib commit 0d82bbd2 and its pinned packages, all compiled from source with no downloaded build cache. Output: MS_lean_output.txt.
- MS.moshkovitz_shapira, sat_eq, sat_eq', unequal_small and unequal_large depend only on propext, Classical.choice and Quot.sound. The file has no sorry, no added axioms and no native_decide.
- I compared the definitions with the papers by reading. HasKst allows both orientations. Saturated is the K_{s,t}-free definition. NewCopySaturated is the one that allows existing copies and requires the new copy to use the added edge. sat_eq and sat_eq' give the exact minimum for every n >= floor((s+t-2)/2) + (t-s), so they give the conjecture with that n_0.
- The constructions for unequal sides are not in MS.lean; only the lower bounds are.
- Not done: I wrote a separate Lean restatement in the papers' wording, but the command to compile it was blocked by the session's permission check, so it is not evidence and is not included.

## 4. Wording of the three papers
Read through a fetch tool as short quotes; I did not view the PDFs.
| | must the graph be K_{s,t}-free? | orientation | n |
|---|---|---|---|
| arXiv:1209.3598, Conj. 1 | not required ("one may or may not require that G be H-free") | either | "for every n >= n_0" |
| arXiv:1402.2471, Conj. 1.1 | introduction: yes ("contains no copy of H as a subgraph"); the abstract does not say | either | n >= n_0 |
| arXiv:2009.07651, Conj. 1.1 | yes ("does not contain a copy of H") | either | n >= N(s,t), s < t |

- The formulas agree: ordered value - floor((q-p)^2/4) = (s+t-2)n - floor((s+t-2)^2/4). The floor is taken after squaring.
- **Correction needed in PROOF_MS.md:** it says the first two papers do not require K_{s,t}-freeness. The introduction of 1402.2471 does. The theorem is unaffected, since it covers both.

## 5. How the search was done
- Citing papers from OpenAlex (16 for 1402.2471, 4 for 2009.07651, 39 for 1209.3598), going by title for most. Opened: 2410.11194 (calls it a conjecture that has been "studied", no solution), 2604.07109, 2607.04185, 2604.07104 (weak saturation only). Not opened: the rest, including Rainbow Saturation for Complete Graphs and A saturation problem in meshes.
- Ravindran, Zenodo 24437786 (Nov 2026), "Biclique Semisaturation and Bipartite Complement Bounds": a different problem, where only the total s+t is fixed. PDF not opened; from its abstract via OpenAlex and the description in Mao's reference notes.
- GitHub: open-math-results (cloned, commit 747ad033), isitsolved/journal (2,053 papers, cloned) and about ten other collections, searched as text. No other proof found. isitsolved.com's own search page is closed to the fetch tool.
- What found it: an OpenAlex keyword search on title and abstract (it indexes Zenodo), then a GitHub repository search. General web searches and GitHub code searches missed it.
- There could be still earlier proofs. That would not change the verdict.

## Not settled
- No human has reviewed our proof or Mao's.
- Whether the two were found independently cannot be shown from here beyond the dates.
