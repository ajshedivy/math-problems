# Independent check: Hegarty's Conjecture 2.7 for b >= 4

30 Dec 2026. Everything here was done by AI; no human mathematician has reviewed it.

## Verdict
1. **The proof is correct.** I read HEGARTY.md line by line and found no error. The Lean file compiles from a clean setup, and its statement matches the published conjecture for b >= 4.
2. **It is not new.** A public preprint filed on 15 Dec 2026 proves the same theorem and more. Ours must not be called the first proof.
3. What may still be ours: a Lean proof (the preprint says it has no formal verification) and a proof that needs no computer check (the preprint's proof does). I did not find another Lean proof, but cannot rule one out.

## 1. The earlier preprint
"Hegarty's conjecture on sets avoiding x + by = b^2 z", OpenAI Codex (GPT-6), communicated by Luca Müller.
https://isitsolved.com/journal/fbe6320646de (iis:2612.01529), filed 15 Dec 2026 21:33 UTC. The public GitHub mirror has had it since 16 Dec 08:05 UTC (commit a7850a2 of isitsolved/journal).
The site marks it "not yet reviewed", and its authors say it has had no human review and no formal verification.

It claims, for every b: the exact maximum for b >= 4 (Lemma 3 and Theorem 1), all maximum sets, at most max(4, b) of them, a stability bound, and a count of all solution-free sets.

**Does its proof hold?** For the part that overlaps ours, I found no error.
- I read Sections 2 and 3 step by step, and Section 4 more lightly.
- Its finite check is part of the proof. I could not download its code (host blocked here), so I wrote my own from the text (prior_check.cpp). It reproduces three published counts exactly: 51,670 triples, 2,486,650 quadruples, 9,364,068 choices. No violations. I also ran some values beyond its range (b = 48 to 110 with M <= 5; b = 32 to 60 with M = 6 to 12; b = 4 to 12 with M from 100 up), again none.
- I did not check its other results (classification, stability, counting). One spot check agrees: at most 4 maximum sets for b = 2 (at n = 6) and b = 3 (first at n = 15), for n <= 40.

Its method differs from ours, so neither looks copied from the other.

## 2. Our proof, line by line
All of Sections 1 to 5 re-derived: the reduction to b-adic valuation at most 2, facts R1 to R4, Cases 1, 2a, 2b and 3, Fact F, Claims A and B, down to the last exceptional case (b = 4, q = 3, t = 1). No gap found.
Two remarks:
- The conjecture also says the density of the best sets modulo m (Hegarty's rho) equals b^2/(b^2+b+1). HEGARTY.md and the Lean file do not prove that. It follows in a few lines: repeating a set that works modulo m gives rho <= lambda, and the residues modulo b^(3k) with valuation in {0, 3, ..., 3k-3} give the lower bound, because the lowest of the three valuations is unique and below 3k. The earlier preprint includes this.
- b = 2 and 3 rest on Hegarty's own Theorem 2.8, which was not re-proved.

## 3. Own exact solver
exact.py (OR-tools CP-SAT, each value proved optimal), written without using check_heg.py. The maximum equals |A_b ∩ [1,n]| in every case solved:
b = 2, n <= 101; b = 3, n <= 106; b = 4, n <= 121; b = 5, n <= 128; b = 6, n <= 135 (every n); b = 7, n = 1, 4, ..., 172.
These ranges stop where the time limit stopped them.

## 4. Statement against the paper
Read through a page-reading tool in short quotes and paraphrase, from the arXiv PDF and the journal PDF. Nobody here has viewed the PDF directly.
- Conjecture 2.7: every n > 0, every b >= 2, A_b ∩ [1,n] is an avoiding subset of maximum size. The Lean theorem says this for b >= 4 and every n.
- **Repeated numbers count as solutions.** The paper never requires distinct entries, and its proof for b = 2 uses the solutions (2y, y, y), (4y, 4y, 3y) and (4z, 6z, 4z). My solver confirms this is the only reading that works: if x, y, z had to be distinct the conjecture would be false, for example b = 4, n = 12 allows 10 numbers instead of 9.

## 5. Lean
- Clean setup: official Lean 4.38.0-rc2 release from GitHub; Mathlib tag v4.38.0-rc2 (3b556f81), the needed modules built from source with no downloaded cache. Hegarty.lean compiles without errors (sha256 975d1922...). Output: lean.out.
- Axioms of `Hegarty.hegarty`: propext, Classical.choice, Quot.sound. Those are the standard three. The file has no sorry and no native_decide.
- Its definitions match the paper: `A b` is {u b^(3i) : u > 0, b does not divide u}; `Avoids` ranges over all x, y, z in S with no distinctness condition, so repeats count. The theorem says A_b ∩ [1,n] avoids the equation and no avoiding subset of [1,n] is larger.
- I also restated the conjecture separately (Bridge.lean: equation over the integers, size as the greatest element of the set of possible sizes) and derived it from their theorem. That compiles with the same three axioms.
- Not in Lean: b = 2 and 3, and the density statement for sets modulo m.

## 6. Citing papers
OpenAlex lists seven. None that I could read mentions Conjecture 2.7:
- Hancock and Treglown, arXiv:1607.08399 and 1611.08498; their 2016 extended abstract; Choi, Kim, Park, arXiv:1903.04132; Győri et al., arXiv:2506.17117. Read through the page-reading tool; each cites Hegarty only for other results or in passing.
- **Not read:** Hancock's 2019 thesis (the university site blocks automated readers) and "The Chung-Goldwasser problem for real k" (Zenodo 25616981, 25 Dec 2026; fetch limit on every try). By title the second is about x + y = kz over the reals.
- The Semantic Scholar list could not be fetched. The 15 Dec preprint is not in the OpenAlex list, so such lists miss work of this kind.
Also searched: GitHub code and issues, open-math-results (no Hegarty), solved-conjectures (a different Hegarty conjecture), web search. Zenodo's own search is closed to automated readers.

## Settled and not settled
- Settled: the theorem for b >= 4 is true; the statement matches the paper; someone published it first.
- Not settled: whether anything earlier than 15 Dec exists; the preprint's extra results; review by a human.

## Files
exact.py, ext.py, prior_check.cpp (my checkers), Bridge.lean (my restatement), lean.out (compiler output), PRIOR_WORK_SWEEP.md (search for our other results).
