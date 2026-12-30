# Check of Cyc.lean and NOTE.md (conjectures/cyclic-edge-coloring/)
30 Dec 2026. Checked by Claude, the same AI that wrote both. Files left unchanged.
sha256: Cyc.lean 40374cf8..., NOTE.md 8d5a6008...

## Lean file: passes
- Clean setup: official Lean 4.38.0-rc2 release binary; Mathlib commit 0d82bbd214ae1c2eea21ef3954448dfa8ca8b35e and its pinned packages, compiled from source with no downloaded build cache.
- Cyc.lean compiles with exit code 0 and no errors. `conjecture40` and `conjecture41` depend only on `propext`, `Classical.choice`, `Quot.sound`.
- No sorry, axiom, native_decide, custom syntax, instance or option in the file.
- The proof terms were exported and re-checked by Lean's separate `leanchecker`: accepted.

## Lean statements against the paper: they match
| Point | Finding |
|---|---|
| Graph | `SimpleGraph` on a finite type: no loops or parallel edges, as in the paper |
| Colours | residues mod t instead of 1..t; harmless relabelling |
| Proper, all colours used | both present; `surj` asks for an actual edge of G |
| Colours at a vertex | exactly d(v) consecutive residues; vertices of degree 0 exempt, which only weakens the hypothesis |
| t | any t >= 1; t = 0 is excluded, as in the paper |
| W_c | not defined; the theorem bounds every feasible t, which is the same |
| Connected | not assumed, so the theorem is stronger |
| Small cases | n = 1 has no colouring; n = 2 handled separately; `t + 3 <= 2n` avoids truncated subtraction |
| Vacuous? | No: the file colours the triangle with 3 colours |

To test this rather than trust it, PaperForm.lean restates the paper's definition with colours 1..t as natural numbers, defines W_c as a maximum, assumes G connected and in N_c, and derives both conjectures from Cyc.lean. It compiles with the same three axioms, and also proves that the maximum is attained.

## Note: fix before sending
1. **Sharpness, first bullet is false for the triangle.** "Bound 1 is attained by every cycle" should be "every cycle of length at least 4"; C_3 is not triangle-free.
2. **Opening overstates Lean.** "The main theorem is also proved in Lean 4": only the two conjectures are. The bound 2n(D-1)/D in part 2 is not, as the table further down says.
3. **Quoted text.** The note says the tool "returns page text". It answers in its own words and quotes some sentences. Both conjectures came back as quotations twice, but a person should open the arXiv PDF and compare Conjectures 40 and 41 and the definition word for word.
4. **Citing papers are no longer unidentified.** OpenAlex lists seven, the latest from 2018-2019:
   - looked at through the fetch tool: arXiv:1611.07011 (restates the conjectures), 1606.09389 and 1711.04292 (neither settles nor states them);
   - not read: (3,5)-biregular graphs (10.1016/j.disc.2016.09.020), Further results on the deficiency of graphs (10.1016/j.dam.2017.04.005), multigraphs with large palette index (10.26493/1855-3974.1528.d41), cyclically interval colorings of simple cycles (10.4236/ojdm.2016.63016).
   Another group's notes count eight or nine in other indexes. H. Khachatrian's 2017 PhD thesis (source on GitHub) was text-searched: it cites the paper only for a colouring of complete graphs.
5. **Running the scripts.** `wc_sat.py` crashes without an argument: it needs `full` or `above`, and so does `win.cpp`. `check.py` is attached but never mentioned, and needs `networkx`.

## Note: worth improving
6. Give the reference for the Asratian-Kamalian theorem: Investigation on interval edge-colorings of graphs, J. Combin. Theory Ser. B 62 (1994), and their 1987 paper; it is Theorem 1.2 of arXiv:1611.07011.
7. Say that the "separate AI session" was also Claude, so it is not an independent reviewer in the usual sense.
8. `lemma.py` tests the Lemma's claims and the strip's vertex count and colours. It does not test the covering property or the limit, so "each claim of Steps 1-3" is too strong.
9. Add to the Lean row: rebuilt from source and re-checked by a second session.

Every other sentence of the note was checked and is correct, including the proof text, the last step to 2n-3, the disconnected remark, the multigraph example and the computed table.
