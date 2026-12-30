# Lean proofs prepared for the Palomar registry

This branch of [math-problems](https://github.com/ajshedivy/math-problems) holds three Lean 4 developments in the form that the [Palomar registry](https://palomar-registry.org/) asks for. It is separate from `main` because Palomar requires every Lean file in a submitted commit to follow its rules. The papers, the hand proofs and the other results are on `main`.

**Nothing here has been submitted, and nothing here has been reviewed by a human mathematician.** The mathematics, the Lean files and the text were produced by Claude, an AI system made by Anthropic, at the request of Adam Shedivy, who is responsible for the repository.

| Entry | Read this first | Comparator configuration | What is proved |
|---|---|---|---|
| Interval cyclic edge-colorings | [Challenge.lean](CyclicColoring/Challenge.lean) | `CyclicColoring/comparator.json` | Conjectures 40 and 41 of [arXiv:1411.0290](https://arxiv.org/abs/1411.0290), a sharper bound in terms of the degrees, and graphs that attain the bounds |
| Permutation polytopes, number of points | [Challenge.lean](PermutationPolytopes/Degree/Challenge.lean) | `PermutationPolytopes/Degree/comparator.json` | Conjectures 5.1 and 5.2 of [arXiv:0709.1615](https://arxiv.org/abs/0709.1615) are false |
| Permutation polytopes, which faces occur | [Challenge.lean](PermutationPolytopes/Faces/Challenge.lean) | `PermutationPolytopes/Faces/comparator.json` | Conjectures 4.4 and 5.6 of the same paper are true; of Conjecture 5.7, "only if" is true and "if" is false |

Each folder also has a `Solution.lean`, with the same statements and their proofs, and a `formalization.yaml`, with the sources, the limits of what is proved, and how the work was made. We found no earlier proofs, but the searches were limited and do not establish priority.

## How the proofs work

**Interval cyclic edge-colorings.** Unroll the cyclic coloring to an infinite cover of the graph on which the colors are integers, and cut out a strip that spans `N` periods. A bound for ordinary interval colorings, applied to each component of the strip, bounds `N t` by a multiple of `n (N + 1)`. Letting `N` grow gives the result. The bound for ordinary colorings is proved with a shortest walk between the lowest and the highest color that always takes the least possible color. For the complete graph on `6j` vertices, the vertices are split into three groups of `2j` and an explicit coloring is checked.

**Number of points.** The group `Z_2^5 × Z_3^2` acts on ten orbits of six points, one for each pair of a `Z_2` factor and a `Z_3` factor. For stable equivalence, each of ten characters of order 6 needs an orbit of its own with six points. For combinatorial equivalence, the smallest face containing two given vertices is used to recover the two factors of the group from the face lattice; the generators then have disjoint supports except in ten sets of points, and each of these has at least six points.

**Which faces occur.** For an edge `yz` and another vertex `x` of a face of a permutation polytope, some matrix entry splits the vertices into two complementary faces, one with `x` and one with `y` and `z`. `Q₁` and `Q₂` have no such splitting; this is checked by evaluation in the kernel. For free sums, a centrally symmetric face is described by the 0/1 vectors in a lattice, and an abelian group is built that has the free sum as a face. For wedges, the vertical edges are parallel, so they all change the same rows of the matrices; the vertices of the bottom facet that agree in those rows with the lower end of one vertical edge form the complement. For the counterexample, a wedge over a triangle of `B₃`, linear relations between its nine vertices contradict the values that matrix entries can take.

## Check it yourself

```
lake exe cache get      # a compiled Mathlib; leave it out to compile the needed part from source
lake build
scripts/verify.sh       # Palomar's comparison of each Challenge with its Solution; needs Linux and bubblewrap, and not the root user
```

Lean 4.38.0-rc2, with Mathlib at commit `0d82bbd2`. No proof uses `sorry` or `native_decide`, and only the three standard axioms `propext`, `Quot.sound` and `Classical.choice` occur.

`Challenge.lean` and `Solution.lean` are generated from the `defs.txt`, `thms.txt` and `proofs.txt` beside them by `scripts/gen.py`, so that the statements in the two files are the same text.

Licence: [MIT](LICENSE).
