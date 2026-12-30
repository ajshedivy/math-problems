# Independent check: Ehrhart roots of edge polytopes outside the strip -D <= Re <= D-1
30 Dec 2026. Checked by a separate session. AI-checked only; no human has reviewed this.
Claim checked: conjectures/edge-polytopes/PROOF.md (16:49 UTC version), check_edge.py, EdgeRoot.lean.

## Verdict
1. **The mathematics is correct.** There are connected simple graphs whose edge polytope has Ehrhart roots with real part > D-1. Smallest one known: H(12,4), 101 vertices, D = 100, two roots with real part 107.3939...
2. **It was not a conjecture about edge polytopes.** The paper tests the 2005 conjecture for ALL lattice polytopes (false since 2011/12) on edge polytopes. Its only question about them is stability (Question 1.1), and that was already answered in public. Do not write "disproves a conjecture of Matsui et al.".
3. **No earlier statement was found** that the strip fails for edge polytopes, but newness is not proved. One public audit submission about this very paper is still unread; what could be read of that project shows no such result (see Priority).

## 1. Computation (own code)
graphs.py builds the graphs and checks they are simple and connected. Normaliz 3.10.2 then computes the full Ehrhart polynomial of the polytope from its vertices alone, with none of our formulas.
roots.py counts roots right of D-1 twice: certified root enclosures (FLINT/Arb), and an exact Routh count over the rationals.

| graph | vertices | D | roots with Re > D-1 (both methods) | largest real part |
|---|---|---|---|---|
| H(12,4) | 101 | 100 | 2 | 107.39392 |
| Theta(4,14) | 106 | 104 | 2 | 106.93811 |
| S(4,14) | 110 | 108 | 2 | 116.61111 |
| K4, edges -> paths 19,20,19,19,20,19 (Theorem B) | 114 | 112 | 2 | 138.80733 |
| K4, edges -> 20-edge paths (Theorem A, k=10) | 118 | 116 | 2 | 150.05889 |
| S(3,20) (the Lean example) | 119 | 117 | 2 | 123.24722 |

The closed h*-formulas for H, Theta, S and subdivided K4 equal the Normaliz result in these and seven smaller cases. (The mixed-length K4 has no closed formula to compare.)
Small violations: scan.py tested 235 members of these families with 20 <= D <= 112 (K4 up to 116). The smallest D with a violation is 100. Next: 104 (Theta(4,14), and K4 with k = 9). This does NOT show that 100 is minimal among all graphs.

## 2. Proof, line by line
No gap found. Checked: Theorem 1(a),(b); 1'(a),(b); 2 (steps 1 and 2); A(a),(b),(c); B. Points looked at hardest:
- Lattice points: total unimodularity for bipartite graphs; for H(c,m) the parity argument and extraction of even powers of z.
- A(a): the count at the branch vertices is the lattice-point count of a unimodular zonotope, so Stanley's forest sum applies.
- Scaling limit: the error is O(1/k) uniformly on compact sets away from 0, the limit is not identically 0, so Hurwitz applies. Degree drop after cancellation does no harm.
- A(c): needs a root of h_G inside the unit disc. It follows from T_B(0,1) >= 2 for a 2-connected block that is not a cycle; the ear-decomposition proof is right, including digons.
- B: the minimum-cost choice of representative is unique, and being optimal depends only on which bounds are attained; all four numerators re-derived for even and odd lengths.
"For all large k" is not effective: the proofs give no explicit k. The explicit cases rest on the computation above.
The optimality of order D^2 uses Braun's theorem (disc centre -1/2, radius D(D-1/2)); I know that statement but saw only the abstract ("quadratic in d").

**Needs credit:** Theorem A(b) (cactus graphs) is not new in substance. Matsui et al., *Ehrhart series for connected simple graphs* (arXiv:1102.4804, Thm 3.3, Fact 4.1, Lemma 4.5), already has the product formula over blocks, the cycle numerators and the same Rodriguez-Villegas argument.
Their Prop. 4.6 proves the strip HOLDS for bipartite polygon trees (even cycles glued along edges). There is no contradiction: a theta graph is one of those only if one of its paths is a single edge, and ours have all paths long. PROOF_EDGE.md should cite this paper; it is the closest positive result.

## 3. EdgeRoot.lean
- Finished as far as it goes: no sorry, axioms propext, Classical.choice, Quot.sound only.
- It proves: the explicit degree <= 119 polynomial C(t+119,119) - 3C(t+79,119) + 2C(t+59,119), times 119!, has a complex root with real part > 116.
- It does NOT prove: that this is the Ehrhart polynomial of a graph's edge polytope; that D = 117; Theorems A, B, 1, 1', 2. So the counterexample itself is not fully in Lean. The link is the hand proof plus the Normaliz computation.
- The original assumes "C is algebraically closed" as a hypothesis. With Mathlib's own instance that assumption goes away: lean/EdgePolytopes/EdgeRoot_unconditional.lean, compiled here with Lean 4.37.1 and prebuilt Mathlib from nixpkgs.
- The original file does not compile unchanged on Lean 4.37.1: one induction case is named `empty` there, not `zero`. Only that name was changed. I did not re-run it on the version its author used.

## 4. What the paper says
arXiv:1003.5444, compared with the journal copy (numbered 1.1, 2.1, ... there):
- Conjecture 0.1 (journal 1.1), credited to Beck et al.: "All roots alpha of Ehrhart polynomials of lattice D-polytopes satisfy -D <= Re(alpha) <= D-1."
- "For all connected simple graphs of order 2-9, Conjecture 0.1 holds." A computation, not a conjecture for all graphs.
- Question 1.1 (journal 2.1): "For any d and any connected simple graph G of order d, is i(P_G, m) always a stable polynomial?"
- New conjectures there: 1.4 (complete multipartite graphs, a disc) and 3.7 (Gorenstein Fano polytopes, a narrower strip). Our examples touch neither.
Read through a fetch tool that returns short quotes; nobody has viewed the PDF itself.
Fair wording: "The strip bound, known to fail for general lattice polytopes, also fails for edge polytopes of connected simple graphs, with real parts of order D^2."

## 5. Priority
| source | read? | finding |
|---|---|---|
| github.com/lluiseriksson/edge-polytope-stability-disproof | README | Answers Question 1.1 (no) first. Two cliques sharing a vertex (D = 2q) and complements G_q. Real parts unbounded; no comparison with D, no mention of the strip. |
| Does that family break the strip anyway? | computed | Not for the cliques at any tested D from 6 to 100 (cliques.py): the largest real part is only about 1.1 at D = 100. G_q not tested. |
| 1337isnot1337/solved-conjectures PR 2731 | yes, now opened | Merged 22 Dec 2026. Negative coefficients (Ferroni-Higashitani Conj. 4.9(i)) in Lean. Nothing on real parts of roots. Negative coefficients also rule out stability, so this answers Question 1.1 too. |
| kolinhuang0427/open-math-results | README rows 1-458 of 1,902 | No match in those rows, none by search. The other rows are unread. |
| Citing papers | 66 titles (OpenAlex; it counts 69) | No title on this result. Opened or read in abstract: Ferroni-Higashitani 2307.10852, 1102.4804, 1106.4633, 1304.7587, 2409.18902, the 2023 "computational study", Koelbl's 2024 abstract, his thesis (first 5/6). None states it. The rest were judged by title. |
| isitsolved.com | articles, discrete-geometry page, three site searches, part of the journal list | Nothing on Ehrhart or edge polytopes. Its own search page refuses automated readers, so not exhaustive. |
| Zenodo, arXiv 2026 | searches; records 24363216, 24918249 opened | Symmetric edge polytopes only, a different object. |
| github.com/lizaixi01/paper-audit-desk, issues 1069, 1076, 1764 (about this exact paper) | issue pages NO (rate-limited, retried 17:38-17:40 UTC); README and part of data/lean.json yes | The project audits papers and formalizes the results they prove. Its record for issue 1764 (10 Dec 2026) lists only the paper's own propositions, lemmas and theorems, and skips "Other edge-polytope counting and root results". It records no counterexample. The text of the 1076 submission itself is still unread. |

## Settled / not settled
Settled: the counterexamples (computed independently in full), the general theorems (hand proofs, checked line by line), and what the Lean file covers.
Not settled: newness; whether D < 100 is possible; a full Lean proof; an explicit "large k".
Importance: modest. It extends a known failure to a natural family. The sharper parts are the D^2 growth and the classification by non-cactus graphs.

## Files
graphs.py, roots.py, scan.py, cliques.py, check_small.py; normaliz/ (inputs and output heads); lean/. Run from a folder holding the Normaliz .out files with PYTHONPATH set to this folder; needs normaliz and python-flint.
