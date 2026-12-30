# The Lean proofs

One Lake project. Lean 4.38.0-rc2 (`lean-toolchain`), Mathlib at commit `0d82bbd2` (`lakefile.toml`, `lake-manifest.json`).

## Build

Install [elan](https://github.com/leanprover/elan), then:

```
cd lean
lake exe cache get        # downloads a compiled Mathlib; skip it to compile Mathlib yourself (about an hour on 4 cores)
lake build                # the eight folders that use Mathlib
lake build GirthFive Coverings   # no Mathlib
lake build TernaryCodes          # no Mathlib, about 10 minutes per code
LEAN_NUM_THREADS=1 lake build Lottery649   # no Mathlib; about 6 GB of memory per file, so build one file at a time
```

You can also build one folder at a time, for example `lake build LinearTuran`. Each main file ends with `#print axioms`, so the build output shows what the theorems depend on.

Every folder was built in this layout on 30 December 2026 with Lean 4.38.0-rc2, on a 4-core machine with 15 GB of memory. There were no errors, and the axioms were as described below. Mathlib was compiled from source there, so the `cache get` line itself is untested.

## What each folder proves

"Full" means the file proves the answer to the published statement as we read it. Every proof is free of `sorry`. Unless the table says otherwise, the only axioms are Lean's three standard ones: `propext`, `Classical.choice` and `Quot.sound`.

| Folder | Files | What is proved | Not in Lean |
|---|---|---|---|
| CyclicEdgeColoring | Cyc, PaperForm, CycBridge | Conjectures 40 and 41 of arXiv:1411.0290 in full; the bound 2n(D-1)/D; W_c(K_n) = 2n-3 when 6 divides n; W_c(K_{m,n}) = m+n | |
| PermutationPolytopes | Poly (5.1, 5.2), Q12 (4.4), Q55 (5.5), FreeSum56 (5.6), OnlyIf57, Wedge57 (5.7) | The six items of arXiv:0709.1615 | 4.4 depends on the facet lists as we read them in Table 2. In 5.7 the wedge is given as a facet list; a program checked that this list is the geometric wedge |
| LinearTuran | Turan, TuranAudit | Both conjectures of arXiv:2612.46824 false; corrected bounds n and 2n/r, both attained | Which systems attain the bounds |
| PartiteSaturation | PS, C24 | Conjectures 13 and 24 of arXiv:1708.01607 false | The cases where 13 holds, and Theorems 3 and 4 of our proof |
| ExtendedCube | EC, ECBridge | The independence number and structure conjecture, in full | |
| RadoNumbers | Rado, RadoBridge | Conjecture 6.2 of arXiv:1206.4885 for a >= 3, both readings | |
| EdgePolytopes | EdgeRoot, EdgeRoot_unconditional | One explicit polynomial has a root with real part above 116 | That it is the Ehrhart polynomial of an edge polytope, and every general theorem |
| NotFirst | MS, Hegarty, HegartyBridge, Hued, HuedAudit, DiffPoset | Results that others published first; see [../not-first](../not-first) | |
| GirthFive | GirthFive (definitions and checker), Firm1, Firm2, Provisional, Extra242, Cage202 | All 47 graphs exist with the stated size, no triangle and no 4-cycle | That the sizes beat published ones, or are largest possible |
| Coverings | C21_6_5, C36_5_3, Check21, Check36 | C(21,6,5) <= 3786 and C(36,5,3) <= 782 | |
| Lottery649 | K49b and its parts, CheckK49b | 111,100 tickets guarantee a match of 5 in every 6/49 draw | The other 91 lottery designs |
| TernaryCodes | Code72, DerivedP71, DerivedP70, DerivedS71, DerivedS70 | The five codes have the stated length, dimension and distance | The step that lists all 3^14 or 3^15 codewords uses `native_decide`, so it also trusts Lean's compiler. This shows as one extra axiom per code |

No Lean proof here covers the plane graph theorem, the odd spanning tree theorem or the cyclic group polytope theorem. Those rest on hand proofs.

`TernaryCodes/Neg.lean` is meant to fail: it makes a false claim to show that the checker refuses it. The build leaves it out.

This Lean version refuses `native_decide` by default. `lakefile.toml` allows it for TernaryCodes only (`trustEvalAsAxioms`).

`Provisional.lean` keeps an old file name. Its 13 graphs were cleared by the later check.

`Bridge`, `PaperForm`, `Audit`, `Check` and `Sanity` files were written to test the main ones: they restate a result in the source's own terms, or show that a definition is not empty.
