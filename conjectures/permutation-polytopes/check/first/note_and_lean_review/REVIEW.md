# Review of Poly.lean and NOTE.md (permutation polytopes)

30 Dec 2026, by the AI session that did the first check. Files reviewed: conjectures/permutation-polytopes/ as of 12:09 UTC. The note was not changed.

**Result: the mathematics holds. Fix items 1 to 4 below before sending.**

## Fix before sending

1. **Lean theorem omits "faithful".** The paper, Section 1.3: "A faithful representation rho: G -> S_n is called permutation representation". `conjecture_5_2_false` negates the statement for all homomorphisms rho, faithful or not, so read literally it leaves open that only a non-faithful rho fails. The example is faithful, so this is a gap in the statement, not in the result. `Poly_faithful_suggested.lean` adds the missing hypothesis and a short lemma that the example is faithful. It compiles with the same axioms. Use its theorem, and say in the note that the paper requires rho to be faithful.
2. **"Second reading by a separate AI session: No gap found in either part" is inaccurate.** That reading was mine, of conjectures/permutation-polytopes/history/first_long_proof_with_gap.md. I missed a gap in Step 1 there: from f(01r,y'')=1 and f(10r,y'')=0 it concluded f(.,y'')=x_2 without excluding 1-x_1. NOTE.md now excludes it correctly. Suggested wording: "A second AI session read an earlier version and missed a gap in Step 1, since repaired. It then checked this version line by line and confirmed by computer that forms (I), (I') and (II) give exactly the 4,522 functions found by exhaustive search."
3. **The unread list is too short.** It names two unread citing papers. In fact Semantic Scholar lists 34 citing papers; about six were opened, one of those only in part (Ladisch's 2018 thesis), and the rest are known by title only. Zenodo and GitHub were searched, not read through. Say so.
4. **"The journal page gave matching text for both" is too strong.** It came from my report and is my error. The fetch tool quoted the start of 5.1 and a phrase of 5.2 from the journal page and paraphrased the rest. Say "consistent text". The arXiv quotes were full sentences, in pieces. Note that the quotation file (not included here) still marks this paper as PARAPHRASE.

## Worth fixing, not blocking

5. Before Step 1: "a function in the affine hull coordinates" should be "an affine function on P", and both level sets must be non-empty.
6. "What still rests on reading" should add: the sets {g : ga = b} are splits, and the step from the table to "every automorphism lies in A".
7. State near the theorem that (B) is claimed only for s = 5, t = 2. The last section's remark on the ratio tending to 3 uses the general family; conjectures/permutation-polytopes/history/first_long_proof_with_gap.md claims it for s, t >= 2 with s != 2t-1, checked by computer at five small pairs only.
8. "about 80 seconds" was 69 seconds here. Fine as it is.

## Lean file

- **Compiled from a clean setup.** Official Lean 4.38.0-rc2 release from GitHub; Mathlib checked out at commit 0d82bbd214ae1c2eea21ef3954448dfa8ca8b35e and the needed modules built from source, no downloaded cache. Exit code 0; only unused-variable warnings.
- **Trust.** `#print axioms` gives propext, Classical.choice, Quot.sound for `lower_bound`, `dim_le` and `conjecture_5_2_false`. No sorry, axiom, native_decide, bv_decide, unsafe, implemented_by, macro or notation in the file. I did not run a separate proof checker.

| Lean definition | Paper | Match |
|---|---|---|
| `permMat` | permutation matrix of rho(g) | yes |
| `dimP` = dimension of the span of differences | dimension of the affine hull of P(rho) | yes |
| `Irred` | irreducible over C | yes |
| `Occurs` = non-zero equivariant map into functions on the points | constituent of the permutation representation, for irreducible sigma | yes |
| `StablyEquiv` = same non-trivial irreducibles | Theorem 2.4's characterisation, not the original Definition 2.1 | yes, given Theorem 2.4 |
| rho any homomorphism | rho faithful | **no, see item 1** |
| rho' any homomorphism | rho' faithful | broader, which only strengthens the refutation |
| n <= 2 * dimP rho, n = number of points | n <= 2d | yes |

- **Not vacuous.** `stably_congr` shows renumbered copies are stably equivalent, so the relation is not always false. `lower_bound` would fail if it were always true.
- **Covers** Conjecture 5.2 only. **Not formalised:** all of 5.1; the exact dimension 29 (only <= 29, which is enough here); the equivalence with Definition 2.1; the link from 5.2 to 5.1.

## The note's argument

I checked every sentence.
- (A) is correct, including the condition (s-2)(t-1) > 2.
- (B) Step 1 is correct, including the repaired sub-case. New check (`forms.py`): the union of forms (I), (I'), (II) equals the exhaustively found set, 4,522 functions, for s = 5, t = 2.
- Step 2's table matches my output. The hand values 12 and 5 are right.
- Steps 3 and 4 are correct and agree with the GAP and Python search.
- The bundled scripts, run from a fresh copy, reproduce the note's numbers. `reg1.g` regenerates the four LX/LY files exactly.
- It says plainly at the top that AI did the work and no human has reviewed it, and that 5.1 is not in Lean.
