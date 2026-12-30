# Independent check: Du Preez's Conjectures 7.3 and 7.4 on plane graphs

30 Dec 2026. Checked by a second AI session. No human mathematician has reviewed this, and the proof is not machine-checked.
Proof checked: conjectures/plane-graphs/PROOF.md, md5 fdee42b4ec5f8e52a9845963668c9b60.
Source: B. Du Preez, "Plane graphs with large faces and small diameter", Australas. J. Combin. 80(3) (2021) 401-418.

## Verdicts

| | Conjecture 7.3: if mu >= 2D - k (k >= 0) then mu - g <= k | Conjecture 7.4: D >= (2mu - g - 1)/2 |
|---|---|---|
| Correct | Yes. No gap found, no counterexample | Yes. No gap found, no counterexample |
| Faithful to the paper | Yes, with the wording caveat below | Yes, with the wording caveat below |
| New | No earlier proof found; not certain | No earlier proof found; not certain |
| Importance | Modest: the paper's own open conjecture, extending its Corollary 5.6 (k = 0) | Modest: follows from 7.3 plus the paper's Theorems 3.7 and 4.4 |

What is proved is stronger than both: if mu > g then D >= mu - floor(g/2), and this is best possible for every g >= 3.
The two conjectures are close to one result, so count them as one theorem, not two separate discoveries.

## Wording
The journal host is blocked for programs here, so the paper was read through a fetch tool that gives short quotes only.
- Quoted directly: "If mu >= 2D - k, then mu - g <= k"; "A 2-edge-connected plane graph with diameter D, girth g and minimum face-degree mu satisfies" [display]; "The length of a shortest closed walk traversing G[f]" (face-degree); Theorems 3.2, 3.7 and Corollary 5.6.
- Second-hand: the display in 7.4 was garbled in the PDF text and rebuilt by the tool as D >= (2mu - g - 1)/2. Two things agree with it: the paper says mu = g gives (mu-1)/2 <= D, and the author's 2020 thesis has the same formula as Conjecture 4.36 (7.3 is Conjecture 4.35 there). A person should look at the PDF page once.

Conventions: graphs are finite and simple, so no loops or multiple edges. Connectivity is 2-edge-connected, so cut vertices are allowed. All faces count, including the outer one. mu depends on the embedding, and the statement is about each embedding separately. In a graph with no bridges every face is bounded by a circuit, so the closed-walk definition of face-degree equals the number of boundary edges, which is what the proof uses.

## Line-by-line result
- Steps 1 to 3: correct. Step 1 needs G n S to have no bridges. It has none: a bridge inside S would be a bridge of G. The proof should say so.
- Step 4: correct. Points that needed checking: R meets C only in A; R contains at least two faces because its boundary is shorter than mu; the second leaf cannot use the edge e*.
- Step 5: correct. The sector argument at an inner vertex z of A holds because f is the whole interior of the cycle E(f). The minimal choice of w is used properly: z lies in the same side S.
- Step 6: correct. The parent of an inner vertex is never x, since x has maximal depth. The tree path reaches m because no vertex inside R' lies on C.
- No step uses 2-connectivity or 3-connectivity. Cut vertices cause no trouble.
- Deduction: correct. For mu = g, Conjecture 7.4 needs only the standard bound g <= 2D + 1, so the paper's Theorem 3.7 is not needed at all.
Suggested edits: add the no-bridge sentence to Step 1, the reason R n C = A to Step 4, and replace the citation of Theorem 3.7.

## Program checks (own code, written from the definitions)
emb.cpp inserts edges one at a time into faces and so lists every embedding of each graph from nauty's geng. Its embedding counts match a direct count of all rotation systems (brute.py) on three small ranges: 27, 65 and 215.
1. Both conjectures and the stronger theorem: every plane graph with at most 11 vertices, plus 12 and 13 vertices with at most 16 edges. Graphs that satisfy the theorem by an edge count alone were skipped. 54,410 labelled embeddings with 10 to 13 vertices had mu > g, 13,108 of them with equality. No failure.
2. Random subdivisions of small plane graphs, up to 128 vertices: 240,500 trials, 34,414 with mu > g. No failure.
3. Step 1 as a separate statement about one side of a cycle: 1,429,500 discs. No failure, and the bound is attained.
4. Steps 4 to 6 as a separate statement: if every deepest vertex of a disc has two feet at distance h on the boundary cycle, some inner face has degree at most 2r + h. The hypothesis held in 208,060 discs, with equality in 15,103. No failure. This isolates the delicate part and shows it is not true merely because its hypothesis never occurs.
5. Sharpness family: 100 cases, g = 3 to 12, all as claimed (sharp.py).

## Search for earlier work
Nothing found in: web searches on the title, author and formulas; Du Preez's thesis (both stated as open); the author's 2024 paper arXiv:2401.11187 (most of the text, reference list not seen); three public repositories of AI-settled conjectures (kolinhuang0427/open-math-results, rajathgadagkar/conjectures, s66lem/conjectures), searched by text for the author and "face-degree".
Not seen: Google Scholar and Semantic Scholar (both refused), the author's 2022 congress slides (would not load), MathSciNet, zbMATH. OpenAlex lists no citing papers, but its record for this paper looks incomplete.

## What would change this verdict
- A 2-edge-connected simple plane graph with mu > g and D < mu - floor(g/2).
- The PDF showing a different inequality in Conjecture 7.4, or an extra condition in either statement.
- An earlier proof, most likely in the 2022 slides or a citing paper not indexed by OpenAlex.
- A specialist finding a gap that both AI sessions missed. A Lean proof would remove most of that risk.
