# Independent check: extended-cube conjecture and Rado-number Conjecture 6.2 (30 Dec 2026)

Done by a separate AI session. No human mathematician has reviewed either proof.

| | Cube (Gao, McKay, Naserasr, Stevens 2016) | Rado (Gasarch, Moriarty, Tumma 2012, Conj. 6.2) |
|---|---|---|
| Correct | Yes, both parts, every n | Yes for every a >= 3, both readings |
| Faithful to the paper | Yes | Yes, with the a >= 3 restriction, which the paper does not print |
| New | No earlier proof found; not proven new | No earlier proof found; not proven new |
| Importance | Small to modest: a stated conjecture and listed problem, but the proof is a short induction | Small: one value in a family, one-page proof |

## 1. Extended cubes

**Published statement.** "Bipartite edge partitions and the former Alon-Saks-Seymour conjecture", Australas. J. Combin. 66(2) (2016) 211-228, https://ajc.maths.uq.edu.au/pdf/66/ajc_v66_p211.pdf
Section 3: "We conjecture that the independence number of EC(n) ... is 2^n - 1" and "each independent set of size 2^n - 1 is support-dominated by a full-rank vertex." (exponents restored; the text layer drops them). Checked by the authors for n <= 5. Problem 7.2 asks for the number again. Vertices are words over {0,1,oo} except all-oo; adjacent when exactly one coordinate has 0 against 1.

**My own proof (found before opening theirs).** Allow the all-oo word too; it is adjacent to nothing, so the claim becomes |F| <= 2^n. Slice F by the last coordinate into F0, F1, Foo.
F0 and F1 are disjoint, since u0 and u1 are adjacent. The sets F0 u Foo and (F0 n Foo) u F1 are both independent in dimension n-1, and their sizes add to exactly |F|. Induction gives |F| <= 2^(n-1) + 2^(n-1).
This is a slightly different split from the session's proof and reaches the same bound. The equality case I took from Lean, not from a separate hand proof.

**Computation.** ec_bt.py (plain search, n <= 3) and ec.py (SAT, n <= 4): maximum 2^n - 1, and the 2^n conjectured sets are the only maximum ones. n = 5 was not rerun exactly; the authors did it. ref_ec.py tested the slicing step on every independent family for n = 2 and random ones for n = 3 to 6.

## 2. Rado numbers

**Published statement.** arXiv:1206.4885, Section 6.2, headed "4-Variable Conjuncture" [sic]: R(x + a(x + y) = 2aw) = a^2, followed by a note that the lower bound comes from Section 3.2. No range for a is printed.

**Which equation was meant.** Almost certainly x + a(y + z) = 2aw. The heading says four variables and the printed equation has three; the lower-bound theorem (3.5) covers both. This is my inference; the authors have not been asked. It does not affect the verdict for a >= 3.

**Computation (rado.py, SAT from the definition).**

| a | printed equation | four-variable equation | a^2 |
|---|---|---|---|
| 1 | 4 | 4 | 1 |
| 2 | 10 | 4 | 4 |
| 3 | 9 | 9 | 9 |
| 4 | 16 | 16 | 16 |
| larger | a^2 for a = 5 to 14 | a^2 for a = 5 to 9 | |

So as printed, with no range, the conjecture is false at a = 1 and 2. Under the four-variable reading it fails only at a = 1. It should be described as "true for a >= 3", not simply "true".
rado_big.py checks the lower-bound colouring (a <= 30) and that every solution used in the written upper-bound argument really is one and lies in [1, a^2] (a = 5 to 299).
Every solution of the printed equation is a solution of the four-variable one with z = x, so one upper bound serves both.

**Correction needed in conjectures/README.md, row D.** It says "false for a = 1, 2" and then "same for the reading x+a(y+z)=2aw". The four-variable reading is true at a = 2. RADO.md has this right.

## 3. Lean

Compiled on a clean setup: official Lean 4.38.0-rc2 release, Mathlib tag v4.38.0-rc2 (3b556f81) built from source.
- EC.lean (sha256 14602ac4...) and Rado.lean (30e4bad6...) compile with no errors.
- No sorry, added axioms, native_decide, unsafe code or custom syntax. All four final theorems use only the three standard axioms (propext, Classical.choice, Quot.sound).
- Definitions compared line by line with the papers. EC: words as Fin n -> {none, 0, 1}, the all-none word excluded, edge = exactly one clash, and the theorem gives both existence of a set of size 2^n - 1 and the upper bound, for every n. Rado: repeated values allowed, all variables in [1, N], and "least N" is stated in full. Nothing weaker or vacuous found.
- As a further test I restated both conjectures from scratch and derived them from the session's theorems: ECBridge.lean uses Mathlib's own graph type and independence number (part1, part2); RadoBridge.lean colours only the numbers 1 to N with two colours (printed, fourvar). Both compile with the same three axioms.
- Harmless slip: Rado.lean's header gives an author as "B. Moriarty"; another index gives the first name as Russel Moriarty.

## 4. Search for earlier solutions

Nothing found for either. What was looked at:
- OpenAlex lists 3 works citing the cube paper: arXiv:2605.28915 and 2608.02533 (both cite it only for the "up to 9" result) and "Coloring temporal graphs" (its arXiv version, 1811.04753, does not mention it; the journal version was not read). The last sixth of 2608.02533 was not read.
- OpenAlex lists 2 works citing the Rado paper; neither is on this equation by title and record. Also checked: two 2026 surveys on Gasarch's site, Robertson-Myers on four-variable equations (x+y+kz=lw), Myers's thesis, the paper on ax+by=(a+b)z, a 2023 paper on x+y+c=kz, arXiv:2410.16051, and Ichikawa's 2026 Rado preprints (a different four-variable equation: 2c(x-y)=b(z+w); search excerpts only).
- GitHub code and issue search, and general web search, including the cube problem restated as partial assignments or subcubes. A public repository (continuable-intelligence) settles Conjectures 6.1 and 3.7 of the same Rado paper; a search inside it found no 6.2.

Not covered: MathSciNet, zbMATH, Google Scholar, MathDB, theses in general. The cube bound is easy enough that it may exist under another name, for example for sets of clauses in which no two clash in exactly one variable.

## 5. What stays second-hand

Both papers were read through a fetch tool that returns short quotes, not the PDF pages. The key sentences were quoted directly; superscripts were lost in the cube paper and restored from context (the bound 2^n - 1 is confirmed by the small cases).

## 6. What would change my mind

- Cube: a source stating the bound for partial assignments or clause sets before 2016 or since.
- Rado: the authors saying they meant a third equation, or an earlier table or theorem covering coefficients (1, a, a, -2a) or (a+1, a, -2a).
- Correctness of either: only an error in Lean itself or in the definitions, which are short enough to check by eye.
