# Second Lean review: all six items of arXiv:0709.1615

30 December 2026. Done by an AI session (Claude) separate from the one that wrote the proofs. No human has reviewed this.

## Verdict

All six Lean files compile, use only the standard axioms, and state what the paper's items say, as far as we know the paper's wording. No statement is vacuous. The new, shorter proof of the 5.1 disproof in NOTE.md is correct. No earlier answer to any item was found in OpenAlex titles.

## Build

Lean 4.38.0-rc2 (official release), Mathlib at commit 0d82bbd2, compiled from source with no downloaded cache. Every file exits 0. `#print axioms` lists only `propext`, `Classical.choice` and `Quot.sound` for every main theorem. No `sorry`, `native_decide`, added axiom or redefined notation. Finite checks use `decide +kernel`. No second, separate proof checker was run. The copies in `conjectures/permutation-polytopes`, `b3` and `conjectures/permutation-polytopes` are identical (compared 17:30 UTC).

## Statements

| Item | Theorem | Finding |
|---|---|---|
| 5.1 false | `conjecture_5_1_false` | Matches the weaker, combinatorial form, so it refutes the lattice form too. The dimension is that of the affine hull. Covers s = 5, t = 2 only. |
| 5.2 false | `conjecture_5_2_false` | Matches. It now requires a faithful representation, which was the fix asked for earlier. |
| 5.6 true | `free_sum` | Matches, and is stronger: affine, not only combinatorial. Both faces need more than one point; the point case is trivial. |
| 5.7 "only if" true | `conjecture_5_7_only_if` | Matches, and is more general. The case where F' is all of F is excluded and trivial. |
| 5.7 "if" false | `conjecture_5_7_if_false` | Matches, if wedges over faces that are not facets are allowed. The wedge is given as a facet list; that this list is the geometric wedge was confirmed by program, not in Lean. |
| 4.4 true | `Q1_not_realizable`, `Q2_not_realizable` | Matches for the two facet lists, so it depends on Table 2 having been read correctly. |
| 5.5 yes | `question_5_5` | Matches; details below. |

### `IsProduct` and `IsFreeSum` (5.5)

Read by hand; no separate Lean test was written for these two.

- `IsProduct`: vertices are pairs, and the nonempty faces are exactly the products S x T of faces. This is the face lattice of a product. Hand count for the square: 3 x 3 = 9 nonempty faces, as it should be.
- `IsFreeSum`: vertices are those of the two parts, and the faces other than the whole are exactly the unions of a proper (possibly empty) face from each part. This is the face lattice of a free sum. Hand count for the square as a free sum of its diagonals: 3 x 3 = 9 faces including the empty one, as it should be.
- Every genuine product or free sum of two polytopes of positive dimension satisfies these definitions. The factors are not required to be centrally symmetric, of lower dimension or faces of permutation polytopes, so the two negations are stronger than the question needs.
- The example is the whole polytope, taken as a face of itself.

### Tests that the definitions are not empty

In `sanity/`, all compiled: combinatorial equivalence is reflexive and single vertices are faces (Poly); a segment satisfies the hypotheses of `free_sum`; a prism over a point is `WedgeRealizable`. `Q12.lean` itself proves that a segment is `Realizable`. `wedgedef.py` compares `WedgeFace` with a geometrically built wedge for every proper face of B3, the square, cube, octahedron and square pyramid: all agree.

## The new 5.1 argument

Read line by line; no gap found. The Lean proof follows the same route. The general claim (t >= 2, s >= t + 2, at least 6st points) also reads correctly but is not in Lean. In step 3, for general t, "divides 9" should read "is a power of 3".

## Search

OpenAlex, 30 December, `title_and_abstract.search`, titles read only: "permutation polytopes" (39 works); "permutation polytope" since 2024 (4); permutation, group, polytope and conjecture since June 2025 (2); "Birkhoff polytope" since June 2026 (39); polytopes with "permutation groups" since 2024 (6); and 29 works citing the paper. No title answers any item. One further query, "permutation representation" with polytope, was rate-limited and not completed. Possibly related and unread: "Symmetrizing polytopes and posets" (2024), "Combinatorial point configurations and polytopes" (2023), and Salman and Hameed (2017). This does not prove the results are new.

## Suggested edits to NOTE.md (nothing was changed there)

1. The table's "not yet" entries for the short 5.1 proof and the Lean files can now say they were read by a separate AI session.
2. Say that in 5.7 "if" the link from the facet list to the geometric wedge is checked by program, not in Lean.
3. For general t, change "divides 9" to "is a power of 3".

## What remains for a person

Compare the statements, Table 2 and the meaning of "wedge" with the PDF, which we have not viewed.

## Files checked (sha256)

    7001aa41a3e742c1ebc2cfef907ed561097ca79de6399444a8fc8749eec690ea  FreeSum56.lean
    493de766a1560468264c4cee179154aca333417d81851680f5a37f5a8ed24cbc  OnlyIf57.lean
    1320038e2b2049d678e79cad7cc0dbc60d4ae924ef8a082b3fda787c58d40e8d  Poly.lean
    fe165224d0856461a1065ec2c21a8bf6fc987be6faff3ffef08cfe5f5d897bc7  Q12.lean
    a9a38d5140c3abce730a11a9332dbb4330c2d3427d51107e58dd7f26253b7f03  Q55.lean
    dc7036e5f661149dfa15ae5d624be05abcbd4ced7374769e6eb555ac958152b2  Wedge57.lean
