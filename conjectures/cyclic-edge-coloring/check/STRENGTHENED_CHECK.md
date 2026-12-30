# Check of the strengthened results (Cyc.lean and NOTE.md of 16:59 UTC, 30 Dec 2026)
By Claude, the same AI that wrote them. Files unchanged. sha256: Cyc.lean 9c5a8e9f..., NOTE.md 8211cdc9...

## Lean: passes
Compiled in a new folder against Mathlib 0d82bbd2 (built from source here earlier today) with Lean 4.38.0-rc2: exit 0, linter warnings only. All five theorems use only propext, Classical.choice, Quot.sound, and `leanchecker` accepts the exported proofs. No sorry, added axiom, native_decide or custom syntax.
| Claim | Lean theorem | Match |
|---|---|---|
| t <= 2n(D-1)/D | `degree_bound`: D t <= 2(D-1) n, if all degrees <= D and D >= 2 | yes, slightly more general |
| W_c(K_n) = 2n-3 for 6 dividing n | `Wc_complete`: W_c = 12j-3 for the complete graph on Fin 3 x Fin 2j, j >= 1 | yes; Bridge.lean (ours) transfers it to K_n on Fin n, same axioms |
| W_c(K_{m,n}) = m+n, m,n >= 2 | `Wc_completeBipartite` | yes |
`HasWc` says "greatest t >= 1 with a colouring", which is the paper's W_c.

## Colourings and tables: pass
- ring.py, written from the note's formulas only: 60 ring colourings (m = 1 and even m up to 30) and K_{m,n} for 2 <= m,n <= 24 all valid; a deliberately broken one is rejected.
- Largest t for n <= 8: agrees with my earlier programs. n = 9: 14 reached; 15 excluded by my program over all 261,080 connected graphs and by the author's SAT program. n = 10: 16 reached, 17 excluded, author's SAT program only.
- Degree-limited patterns agree with my program for D = 3 (n = 5-10), D = 4 (n = 6-8), D = 5 (n = 7-8). Larger n not re-run.
- W_c(K_n) = 3, 4, 6, 9, 9, 12 for n = 3-8: agrees.

## Already known?
**W_c(K_n) = 2n-3 for 6 | n: no earlier result found.** The 2016 paper has only lower bounds, 4n-2-p-q for K_{2n} (n = p 2^q, p odd) and 3n for K_{2n+1}. Its 9-colouring of K_6 is the case n = 6, so the new cases start at n = 12. Neither follow-up (arXiv:1611.07011, 1606.09389) gives a value for complete graphs.
**W_c(K_{m,n}) = m+n: no earlier unconditional result found, but close to the paper.** The paper proves W_c >= m+n and remarks that Conjecture 40, if true, cannot be improved, citing this bound. So equality is an immediate consequence of Conjecture 40, not a separate discovery.
Searched: the papers in PRIORITY_CHECK.md, web, GitHub code and kolinhuang0427/open-math-results.

## isitsolved.com
No claim on Conjectures 40 or 41 or on these values was found.
- Its claims feed gives the newest 1,000 (IIS-C-7609 upward). The only entry on the paper is IIS-C-7787: the known open-math-results answer to Problem 6.
- Journal (153 papers): no title on this topic in the part that loaded, which was most of the page.
- Older claims: not read directly, because the search page does not allow automated access. The open-math-results notes record their own searches there for "interval cyclic" and "Petrosyan" up to 29 Dec, with nothing relevant.
- Someone can finish this in a minute at https://isitsolved.com/search with "Petrosyan" and "interval cyclic".

## Fix in the note
1. "New exact values": say that W_c(K_{m,n}) = m+n follows at once from Conjecture 40 and the paper's Corollary 30.
2. "Here the colouring is new too": say "we found no earlier one", and that n = 6 is the paper's own.
3. Heading "The bounds are best possible" is too strong for part 2. Bound 1 and 2n-3 are attained for infinitely many n, but 2n(D-1)/D is shown sharp only for cycles (D = 2) and up to a term of order 1/D; the note's own search finds it is not reached for D = 3 with 5 <= n <= 16.
4. Out of date: "it has not yet seen the last three theorems" (now rebuilt and checked) and "the two theorem headers" (now five, plus `HasWc`).
5. Literature: replace "only one web search" with the findings above, and add isitsolved.com.
Nothing else in the note was found wrong.
