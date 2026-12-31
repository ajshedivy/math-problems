# math-problems

**Authors:** Adam Shedivy, Claude

Answers to open mathematical questions, and new record objects, found by an AI system (Claude, made by Anthropic) on 30 December 2026.

> **Please read this first.**
> - The results were found, written up and checked by AI. **No human expert has reviewed any of them.**
> - "Independent check" means a separate session of the same AI, using its own programs. That is weaker than review by another person.
> - "No earlier answer found" means exactly that. It does not mean ours is the first. We list what we searched and what we could not read.
> - Papers were mostly read through tools that extract page text, so compare our quotations with the originals.

Each row below leads from a claim to its paper, its proof and its check. "Lean" means a machine-checked proof; [lean/README.md](lean/README.md) says exactly what each file proves and what it leaves out.

For the ideas in pictures, see the [animated explainers](explainers/README.md), one for each paper.

## Conjectures and open questions answered

No earlier answer was found for the results in this table. The search is described in [notes/PRIOR_WORK_SWEEP.md](notes/PRIOR_WORK_SWEEP.md) and in each check report.

| Published statement | Answer | Paper | Proof | Lean | Check |
|---|---|---|---|---|---|
| Petrosyan and Mkhitaryan, [arXiv:1411.0290](https://arxiv.org/abs/1411.0290), Conjectures 40 and 41: an interval cyclic edge coloring of a connected graph on n vertices uses at most n colors if the graph has no triangle, and at most 2n-3 in general | **Both true.** Also a sharper bound 2n(D-1)/D for maximum degree D, and 2n-3 is reached by complete graphs when 6 divides n. The method is a small step beyond [arXiv:1611.07011](https://arxiv.org/abs/1611.07011). A preprint by Lin of 4 December 2026, [arXiv:2612.05310](https://arxiv.org/abs/2612.05310), has bounds for ordinary colorings that, with the same step, would give Conjecture 40 and most of 41; it does not mention cyclic colorings as far as we could see | [PDF](papers/interval-cyclic-colorings/interval-cyclic-colorings.pdf) | [proof](conjectures/cyclic-edge-coloring/NOTE.md) | [Full](lean/CyclicEdgeColoring) | [report](conjectures/cyclic-edge-coloring/check) |
| Baumeister, Haase, Nill and Paffenholz, [arXiv:0709.1615](https://arxiv.org/abs/0709.1615), on permutation polytopes: Conjectures 4.4, 5.1, 5.2, 5.6, 5.7 and Question 5.5 | **5.1 and 5.2 false, 4.4 and 5.6 true, 5.5 yes.** 5.7: "only if" true, "if" false, provided wedges over faces that are not facets are allowed. 4.4 rests on our reading of the paper's Table 2 | [PDF](papers/permutation-polytopes/permutation-polytopes.pdf) | [proof](conjectures/permutation-polytopes/NOTE.md) | [Full, with those two provisos](lean/PermutationPolytopes) | [report](conjectures/permutation-polytopes/check) |
| [arXiv:2612.46824](https://arxiv.org/abs/2612.46824), Conjectures 5.1 and 5.2, on linear Turán numbers with no triangle and no short path | **Both false** (5.1 for every r >= 4). Correct bounds: 2n/r and n. The paper was posted on 29 December 2026, and on 30 December this was still its only version | [PDF](papers/linear-turan/linear-turan.pdf) | [proof](conjectures/linear-turan/PROOF.md) | [Full, except which systems reach the bounds](lean/LinearTuran) | [report](conjectures/linear-turan/check) |
| Girão, Kittipassorn and Popielarz, [arXiv:1708.01607](https://arxiv.org/abs/1708.01607), Conjectures 13 and 24, on partite saturation | **Both false**, 24 at every pair in its published range. The true values stay open | [PDF](papers/partite-saturation/partite-saturation.pdf) | [proof](conjectures/partite-saturation/PROOF.md) | [Full](lean/PartiteSaturation) | [report](conjectures/partite-saturation/check) |
| [arXiv:2612.42630](https://arxiv.org/abs/2612.42630), Problem 6.1, on odd spanning trees | **Yes**, the two known obstructions are the only ones | [PDF](papers/odd-spanning-trees/odd-spanning-trees.pdf) | [proof](conjectures/odd-spanning-trees/PROOF.md) | None | [report](conjectures/odd-spanning-trees/check) |
| Du Preez, [Australas. J. Combin. 80 (2021)](https://ajc.maths.uq.edu.au/pdf/80/ajc_v80_p401.pdf), Conjectures 7.3 and 7.4, on girth, face size and diameter of plane graphs | **Both true**; they are one theorem, not two | [PDF](papers/plane-graphs/plane-graphs.pdf) | [proof](conjectures/plane-graphs/NOTE.md) | None | [report](conjectures/plane-graphs/check) |
| Gao, McKay, Naserasr and Stevens, [Australas. J. Combin. 66 (2016)](https://ajc.maths.uq.edu.au/pdf/66/ajc_v66_p211.pdf), Problem 7.2: the independence number of the extended cube is 2^n - 1, with a stated structure | **True**, both parts. Small, and the graph may be known under another name | [PDF](papers/extended-cube/extended-cube.pdf) | [proof](conjectures/extended-cube/PROOF.md) | [Full](lean/ExtendedCube) | [report](conjectures/extended-cube/check) |
| Gasarch, Moriarty and Tumma, [arXiv:1206.4885](https://arxiv.org/abs/1206.4885), Conjecture 6.2, on a Rado number | **True for a >= 3.** As printed it fails for a = 1 and 2. Small | [PDF](papers/rado-numbers/rado-numbers.pdf) | [proof](conjectures/rado-numbers/PROOF.md) | [Full for a >= 3](lean/RadoNumbers) | [programs](conjectures/rado-numbers/check), no written report |
| Baumeister, Haase, Nill and Paffenholz, [arXiv:1109.0191](https://arxiv.org/abs/1109.0191), Conjecture 2.9, on cyclic permutation polytopes | **True**, very easy. A 2025 paper on the topic is unread. A second session read the proof | [PDF](papers/cyclic-group-polytopes/cyclic-group-polytopes.pdf) | [proof](conjectures/cyclic-group-polytopes/PROOF.md) | None | None |
| Not a conjecture of its source: does the strip -D <= Re <= D-1 for Ehrhart roots hold for edge polytopes of connected graphs? ([arXiv:1003.5444](https://arxiv.org/abs/1003.5444) checked it for up to 9 vertices) | **No.** It was already known to fail for general lattice polytopes. We found no earlier example among edge polytopes. [One public check of the paper](https://github.com/lizaixi01/paper-audit-desk/issues/1076) tests its formulas and does not mention the strip | [PDF](papers/edge-polytopes/edge-polytopes.pdf) | [proof](conjectures/edge-polytopes/PROOF.md) | [One step only](lean/EdgePolytopes) | [report](conjectures/edge-polytopes/check) |

## Record objects

These beat the best values we could find on 30 December 2026. The tables they are compared with change daily, so look again before relying on them.

| Object | Result | Paper | Files | Lean | Check |
|---|---|---|---|---|---|
| Graphs with no triangle and no 4-cycle | **45 graphs** on 89 to 220 vertices with more edges than any we found, 18 of them by one edge; one on 242 vertices with nothing published to compare. The constructions for most of them were already public; the edge counts are new | [PDF](papers/girth-five-graphs/paper.pdf) | [files](records/girth-five-graphs/graphs) | [Full](lean/GirthFive) | [report](records/girth-five-graphs/check/REPORT.md) |
| 12-regular graph with no triangle and no 4-cycle | **202 vertices**; the smallest found before has 203 | [PDF](papers/girth-five-graphs/paper.pdf) | [files](records/girth-five-graphs/graphs/k12_n202.txt) | [Full](lean/GirthFive) | [report](records/girth-five-graphs/check/regular_202/REPORT.md) |
| Ternary linear codes | A **[72,15,34]** code, which improves five entries of codetables.de by 1 each: [72,15], [71,15], [71,14], [70,15], [70,14] | [PDF](papers/ternary-code/ternary_72_15_34.pdf) | [files](records/ternary-codes/generators) | [Yes, trusting the compiler for one step](lean/TernaryCodes) | [report](records/ternary-codes/check/ternary_72_15_34/REPORT.md) |
| 6/49 lottery tickets that guarantee 5 correct numbers | **111,100 tickets**; the live table listed 142,351 | [PDF](papers/covering-designs/covering-designs.pdf) | [files](records/covering-designs/designs/L_49_6_5_6_111100.txt) | [Full](lean/Lottery649) | [report](records/covering-designs/check/final/REPORT.md) |
| 91 more lottery designs | All smaller than the live table, 11 of them by under 1% | [PDF](papers/covering-designs/covering-designs.pdf) | [files](records/covering-designs/designs/sizes_and_live_values.tsv) | None | [report](records/covering-designs/check/final/REPORT.md) |
| Covering designs | **C(21,6,5) <= 3786** (best found 3798) and **C(36,5,3) <= 782** (listed 803). Whether 782 is new is open: [another cover](https://zenodo.org/records/25625788) of unread size exists | [PDF](papers/covering-designs/covering-designs.pdf) | [files](records/covering-designs/designs) | [Full](lean/Coverings) | [report](records/covering-designs/check/plain_coverings/REPORT.md) |

Re-check them all from the files alone, in about a minute: `./check_records.sh`. It needs bash, gcc, g++ and Python 3. It tests every possible draw, every codeword and every pair of vertices. It does not test whether anyone else has done better.

## Answered here, but others were first

We found these on our own, then learned that someone had already made the same answer public. The credit is theirs. Links and details are in [not-first/README.md](not-first/README.md).

- Moshkovitz and Shapira's bipartite saturation conjecture
- Hegarty's Conjecture 2.7
- The first problem of arXiv:2612.46373 (r-hued recoloring)
- Question 7.2 of arXiv:2612.45590 (unconditional lattices), read for given involutions
- Six more, listed there

## What did not work

[unfinished/README.md](unfinished/README.md) covers failed attempts, partial results and ties, so that nobody has to repeat them.

## Folders

| Folder | Contents |
|---|---|
| [papers](papers/README.md) | 21 white papers, PDF and LaTeX, with an index |
| [explainers](explainers/README.md) | An animated explainer for each paper, as a single HTML file |
| [conjectures](conjectures) | One folder per result: proof or note, `code/`, and the independent report in `check/` |
| [records](records) | The graphs, codes and designs themselves, search code, and checks |
| [lean](lean) | All Lean proofs, in one project, with build steps |
| [not-first](not-first) | Results others published first |
| [unfinished](unfinished) | What failed or stayed partial |
| [notes](notes) | The search for earlier work |

Where a folder has both a `NOTE.md` and a `PROOF.md`, the note is the fuller account, written for a specialist. Programs in `code/` are the ones actually used. Some search drivers assume working folders that are not here; the checkers run as they are.

Reports were written at different times on the same day, and a later section can replace an earlier one. Paths and wording about our own working setup were edited for this repository.

## License and third-party material

Copyright 2026 Adam Shedivy.

| Material | License |
|---|---|
| Programs and Lean proofs (`.py`, `.c`, `.cpp`, `.sh`, `.g`, `.gp`, `.lean` and build files, in any folder) | [MIT](LICENSE-MIT) |
| Papers, notes, reports and everything else, including the graphs, codes and designs | [CC BY 4.0](LICENSE-CC-BY-4.0) |

These licenses do not cover other people's work:

- **Quotations** from published papers belong to their authors and are cited where they appear.
- **Values from published tables** are quoted for comparison, each with its source. The tables themselves are not copied here. They stay under their owners' terms: [codetables.de](https://www.codetables.de), [coveringrepository.com](https://www.coveringrepository.com) and the graph sources cited in the [graph paper](papers/girth-five-graphs/paper.pdf).
- **The ternary codes** are built from a [82,16,42] code whose polynomial is printed on codetables.de.
- **The fonts in the explainers** come from KaTeX, under its own [MIT license](explainers/KATEX-LICENSE.txt).
- **Mathlib** and its dependencies are downloaded by the Lean build, under their own licenses. They are not included.
