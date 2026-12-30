# Records: bilinear complexity of FULL polynomial multiplication over small fields

Compiled 2026-12-30 (literature/web check through 30 Dec 2026).

**Object.** M_q(n) = R_{F_q}(P_n), the tensor rank over F_q of the n × n × (2n−1) tensor of the full product of two n-term polynomials (all 2n−1 coefficients). This is **not** gate count, **not** truncated (mod x^n), **not** cyclic. Those are kept apart in the secondary tables at the end.

Legend: **P** = published (journal or conference); **PP** = preprint or online post (not peer reviewed); **D** = derived by me from published pieces with a standard composition rule. D values are not stated anywhere I could find; they are bars, not records.

---

## 1. F2 (n = 6..20)

| n | best UB | UB source | best LB | LB source | notes |
|---|---|---|---|---|---|
| 6 | **17** | Montgomery, IEEE TC 54(3) 2005 | **17** (exact) | Scientist42, Zenodo 10.5281/zenodo.24774918 (3 Dec 2026, Lean 4) PP | Wang 2603.07280: ≥16. BDEZ 2012: no 14 |
| 7 | **22** | Montgomery 2005. Re-done by CRT in Cenk–Özbudak (CO) 2009 | 20 | Scientist42 (Lean kernel) PP | Wang ≥19. SLIME: 76 flip-graph runs from rank-22 seeds all stuck at 22 ([issue #7](https://github.com/wcgbg/tensor-rank-lower-bound/issues/7)). animaresearch posts two rank-22 witnesses ([repo](https://github.com/animaresearch/gf2-poly-mult-rank-experiments)) |
| 8 | **26** | Fan & Hasan, "Comments on 'Five, six, and seven-term Karatsuba-like formulae'", IEEE TC 56(5) 2007, Table I ([pdf](https://ece.uwaterloo.ca/~ahasan/web_papers/journal_articles/web_Montgom_567.pdf)); CO 2009 | 22 | Pullagurla, decomposition.ai, 24 Dec 2026 ([page](https://decomposition.ai/papers/ff-ranks-small-extensions), Cor. 1.3) PP | Wang ≥21. A checked rank-26 witness is posted in [issue #10](https://github.com/wcgbg/tensor-rank-lower-bound/issues/10) (23 Dec). Nobody has shown 25 |
| 9 | **30** | CO, IEEE TC 58(4) 2009 (Table 2) | 26 | Scientist42 (via Grassl code tables) PP | Fan–Hasan 31 |
| 10 | **35** | Fan–Hasan 2007; CO 2009 | 29 | Scientist42 (code tables) PP | |
| 11 | **39** | CO 2009 | 31 | Scientist42 (code tables) PP | |
| 12 | **44** | Fan–Hasan 2007; CO 2009 | 31 | restriction: P_n ≥ P_11, and P_n ≥ T_n (T12 ≥ 31, KΛRMA) | |
| 13 | **48** | CO 2009 | 31 | restriction | |
| 14 | **53** | Fan–Hasan 2007; CO 2009 | 31 | restriction | |
| 15 | **57** | CO 2009 | 31 | restriction | |
| 16 | **63** | CO 2009 | 31 | restriction | Karatsuba 3·M(8)=78 is worse |
| 17 | **68** | CO 2009 | 31 | restriction | |
| 18 | **73** (P) / **72** (D) | 73: CO 2009 Table 2. 72: same CRT method plus one degree-6 residue charged μ2(6)=15 | 31 | restriction | D config: (x−∞)^3, x^3, (x+1)^3, x²+x+1, both cubics, all three quartics, one sextic. Degrees 3+3+3+2+3+3+12+6 = 35; cost 5+5+5+3+6+6+27+15 = 72 |
| 19 | **79** (P) / **78** (D) | 79: stated in CO 2009 / Cenk thesis 2009 text (not in their table). 78: as n=18, with (x²+x+1)² charged 9 | 31 | restriction | |
| 20 | **83** (D) | no published value found. CRT: (x−∞)^3, x^3, (x+1)^3, x²+x+1, 2 cubics, 3 quartics, 2 quintics = 39 degrees, cost 83 | 31 | restriction | |

**F2 sources.** CO 2009 = M. Cenk, F. Özbudak, "Improved polynomial multiplication formulas over F2 using Chinese remainder theorem", IEEE TC 58(4):572–576, 2009. The same table is Table 3.2 of Cenk's METU PhD thesis (2009), [pdf](http://etd.lib.metu.edu.tr/upload/3/12610363/index.pdf). Its values: 13, 18*, 22, 26, 30, 35, 39, 44, 48, 53, 57, 63, 68, 73 for n = 5..18 (*Montgomery's 17 is better at n=6). It gives 79 for n=19 in the text.

Koyfman, arXiv [2612.03901](https://arxiv.org/html/2612.03901v2) Table 7 (Dec 2026), and Pokhriyal, arXiv [2612.34217](https://arxiv.org/abs/2612.34217) §II-A (Dec 2026), both list the same F2 values (17, 22, 26, 30, 35, 39, 44, 48, 53, 57 for n=6..15) as the current published full-product bounds. Neither knows anything lower.

**Not checked:** Oseledets, "Improved n-term Karatsuba-like formulas in GF(2)", IEEE TC 60(8) 2011. It optimizes the choice of CRT moduli and may already contain 72/78 (or other values) for n ≥ 16. Koyfman cites it for M(9)=30. I could not get its tables.

**Flip-graph / AI searches on full P_n over F2:**
- Chen & Kauers, arXiv 2502.06264 (2025). Small degrees only; optimal ranks proved by SAT up to 4-term × 4-term.
- animaresearch (Dec 2026). P3 = 6 exhaustive; P7 and P8 witnesses at 22 and 26; no improvement.
- SLIME / viftode4 (Dec 2026). P7 stuck at 22. A P8 flip walk from rank 27 found nothing below 27.
- carlostoledo.co report. Only P2–P4.
- **I found no posted flip-graph or SAT result for P_n with n ≥ 9 over F2 or F3.** All AI-group activity in Nov–Dec 2026 has been on truncated, cyclic and field products.

## 2. F3 (n = 5..16)

| n | best UB | UB source | best LB | LB source | notes |
|---|---|---|---|---|---|
| 5 | **12** (exact) | CO, AFRICACRYPT 2008 (LNCS 5023); Kaminski–Bshouty 1989 | 12 | Kaminski–Bshouty, JACM 36 (1989): exact 3n−3 for n ≤ 5 over F3; BDEZ 2012 search | |
| 6 | **15** (exact) | CO 2008 (Cenk thesis Table 4.2, explicit formula); BDEZ 2012 (symmetric) | 15 | Scientist42 (Lean) PP | Wang ≥14 |
| 7 | **19** | CO 2008 | 17 | Scientist42 (Lean) PP | BDEZ Table 2: no *symmetric* formula with 17 |
| 8 | **23** | CO 2008 | 19 | Scientist42 (code tables) PP | |
| 9 | **27** | CO 2008 | 22 | Scientist42 (Lean) PP | |
| 10 | **31** | CO 2008 | 25 | Scientist42 (Lean) PP | |
| 11 | **35** | CO 2008 | 27 | Scientist42 (Lean) PP | |
| 12 | **39** | CO 2008 | 27 | restriction | |
| 13 | **43** | CO 2008 | 27 | restriction | |
| 14 | **47** | CO 2008 | 27 | restriction | |
| 15 | **51** | CO 2008 | 27 | restriction | |
| 16 | **55** | CO 2008 | 27 | restriction | |

**F3 sources.** M. Cenk, F. Özbudak, "Efficient multiplication in F_{3^{ℓm}}, m ≥ 1 and 5 ≤ ℓ ≤ 18", AFRICACRYPT 2008, LNCS 5023. The same table is Table 4.2 of the Cenk thesis: M3(n) ≤ 3n−3 for 2 ≤ n ≤ 6 and M3(n) ≤ 4n−9 for 7 ≤ n ≤ 18. It is a CRT construction over x−∞, the three linear factors, the three quadratics and the cubics. These are the same "published" values that Pullagurla (decomposition.ai, Nov 2026) and Scientist42 (Dec 2026) use.

I re-ran the CRT knapsack with today's cheaper pieces (F3 truncated T6=13, T7=16, T8=19; μ3(5)=11 from BDEZ). It reproduces exactly 4n−9 for n = 7..18, so none of the 2026 truncated improvements lowers a full-product bound by plain CRT.

## 3. F4 and F5 (n ≤ 10)

Kaminski–Bshouty (JACM 1989), with N = number of terms: M_q(N) = 2N−1 for N ≤ q/2+1, and M_q(N) = 3N − 2 − ⌊q/2⌋ exactly for q/2+1 < N ≤ q+2. Their Prop. (App. B) gives the upper bound 3N − 2 − ⌊q/2⌋ for N−1 ≤ (q²+1)/2.

| n | F4 UB | F4 LB | F5 UB | F5 LB |
|---|---|---|---|---|
| 2 | 3 | 3 | 3 | 3 |
| 3 | 5 | 5 | 5 | 5 |
| 4 | 8 | 8 (KB) | 8 | 8 (KB) |
| 5 | 11 | 11 (KB) | 11 | 11 (KB) |
| 6 | 14 | 14 (KB) | 14 | 14 (KB) |
| 7 | 17 (KB prop.) | — | 17 | 17 (KB) |
| 8 | 20 (KB prop.) | — | 20 (KB prop.) | — |
| 9 | 23 (KB prop.) | — | 23 (KB prop.) | — |
| 10 | 27 (D: CRT over 5 points, 6 quadratics, cubics with μ4(3)=5) | — | 26 (KB prop.) | — |

Lower bounds for F4 n ≥ 7 and F5 n ≥ 8 are not tabulated anywhere I found. Artzi–Kaminski extend exactness only marginally for these small q. I did not search hard for newer F4/F5 tables; treat F4 n=10 as a derived bar only.

## 4. Composition rules people use (so implied bounds count)

1. **CRT with a place at infinity** (Fan–Hasan 2007; CO 2008/2009). M(n) ≤ Σ cost(residues) as long as w + Σ ℓ_i·deg f_i ≥ 2n−1. The costs:
   - (x−∞)^w and (x−a)^ℓ cost T_w (truncated rank: 1, 3, 5, 8, 11, 14, 18, ...).
   - An irreducible f of degree d costs μ_q(d), the field-multiplication rank (F2: 3, 6, 9, 13, 15, 22 for d = 2..7).
   - f^ℓ costs at most λ(ℓ)·μ_q(d) (CO 2009).
   - Small saving: a shared product (e.g. M2(5) = 14 − 1 = 13).
2. **Karatsuba / nesting**: M(mn) ≤ M(m)·M(n), M(2n) ≤ 3M(n). These never beat CRT for n ≤ 20 here.
3. **Unbalanced split**: M(m+k) ≤ 2M(m) + M(k) for k ≤ m. Worse than CRT.
4. **Truncated rules** (for the secondary table, from Cenk–Özbudak TCS 412 (2011)):
   - Thm 3.1: T(m+k) ≤ M(m) + 2T(k).
   - Prop 4.3: T(m+k) ≤ M(m) + k(k+3)/2 for k = 2, 3, 4 (increments 5, 9, 14).
   - Pokhriyal 2612.34217 adds interpolation on curves plus "boundary maps" J_{s,k} (16, 20, 28).
5. **Restriction / projection** for lower bounds: R(P_n) ≥ R(P_{n−1}) and R(P_n) ≥ R(T_n).

My knapsack scripts for (1) are at /tmp/work/crt.py (F2), crt3.py (F3) and crtq.py (F4/F5). They are in the session container and not saved.

---

## 5. Secondary: truncated products T_n = mult. mod x^n (state as of 30 Dec 2026)

### F2

| n | UB | UB source | LB | LB source |
|---|---|---|---|---|
| 6 | 14 | CO 2011 | 14 | Scientist42 (Wang 13) |
| 7 | 18 | CO 2011 | 18 | Wang 2603.07280 |
| 8 | 22 | CO 2011 | 20 | Scientist42 |
| 9 | 25 | SLIME issue #2 (2 Dec); Scientist42 (3 Dec); Pokhriyal | 22 | Scientist42; KΛRMA (Lean) |
| 10 | 30 | same | 25 | KΛRMA, 28 Dec ([release](https://github.com/karma012382/truncated-poly-rank-f2-lower-lean4/releases/tag/v1.0.0)) |
| 11 | 34 | SLIME / Scientist42 (credited by Pokhriyal) | 28 | KΛRMA |
| 12 | 38 | Pokhriyal arXiv 2612.34217 | 31 | KΛRMA |
| 13 | 42 | pallav0107/gf2-truncated-products (after 23 Dec) | 31 | restriction |
| 14 | 47 | Pokhriyal | 31 | restriction |
| 15 | 51 | Pokhriyal | 31 | restriction |
| 16 | 56 | KΛRMA, Zenodo 10.5281/zenodo.25573159 (23 Dec) | 31 | restriction |
| 17 | 61 | Pokhriyal | | |
| 18 | 65 | Pokhriyal | | |
| 19 | 69 | KΛRMA | | |
| 20 | 74 | KΛRMA | | |

Further values from Pokhriyal Table I, with GitHub/KΛRMA improvements applied:
- n = 21..30: 79 (KΛRMA), 83 (pallav0107), 89, 94, 98 (pallav0107), 104, 108, 113 (pallav0107), 118 (pallav0107), 123.

Over Z: T9 ≤ 25 and T10 ≤ 30 (KΛRMA, 30 Dec; [Benchmarque](https://thebenchmarque.com/articles/2026-12-30-truncated-products-over-the-integers-25-and-30-multiplications)).

### F3

| n | UB | UB source | LB | LB source |
|---|---|---|---|---|
| 6 | 13 | Pullagurla (26 Nov) | 13 | Scientist42 |
| 7 | 16 | Pullagurla / Scientist42 | 16 | Scientist42 |
| 8 | 19 | Pullagurla / Scientist42 | 18 | Scientist42 |
| 9 | 23 | Pullagurla / Scientist42 | 20 | Scientist42 |
| 10 | 26 | Scientist42 (3 Dec). Pullagurla 27 (28 Nov) | 22 | Scientist42 |
| 11 | 30 | Scientist42 | 24 | Scientist42 |
| 12–24 | 4n−13 | Pullagurla CRT-jet family (decomposition.ai) | — | |

### Cyclic C_n (Scientist42 Dec 2026 table)

- **F2:** C7 = 13; C8 ∈ [20, 22]; C9 = 19; C10 ∈ [24, 27]; C11 ∈ [28, 36].
- **F3:** C7 ∈ [15, 16]; C8 = 11; C9 ∈ [20, 23]; C10 ∈ [19, 20]; C11 ∈ [21, 23].
- **F3 negacyclic:** C7⁻ ∈ [15, 16]; C8⁻ ∈ [17, 18]; C9⁻ ∈ [20, 23]; C10⁻ ∈ [20, 21]; C11⁻ ∈ [21, 23].

---

## 6. Uncertainty flags

- **F2 n=18, 19, 20 (72, 78, 83)** are my own CRT derivations (D). n=18 and n=19 rely on μ2(6) ≤ 15 (Cenk thesis Ch. 5 / CO J. Complexity 2010). Oseledets 2011 might already list these or lower values. I could not read it.
- **F2 n=19 = 79** comes only from the text of CO 2009 / the Cenk thesis, not from a table row.
- **Scientist42 lower bounds** (F2 P6=17, P7≥20; F3 P6=15, P7≥17, P9≥22, P10≥25, P11≥27; code-table bounds) come from a single pseudonymous Zenodo preprint. They are Lean-certified per the authors, but nobody else has checked them.
- **Pullagurla's P8 ≥ 22** is computer-assisted and not peer reviewed.
- **The F3 table rests on one source**: CO AFRICACRYPT 2008, read via the Cenk thesis, and I did not find any later improvement. BDEZ 2012 Table 2 shows only that a 7-term product over F3 has no *symmetric* 17-term formula.
- **F4/F5:** the n ≥ 7 upper bounds rely on my reading of the Kaminski–Bshouty Appendix B proposition. F4 n=10 = 27 is derived. Lower bounds there are open or untabulated.
- **Fan–Hasan n=8 = 26:** SLIME at first questioned how the (x²+x+1)² residue was charged. They later posted a checked 26-term witness, so 26 stands.

## Main links

- Wang, arXiv [2603.07280](https://arxiv.org/abs/2603.07280) (Tables 2/4–7; lower bounds, P6..P8)
- Scientist42, [Zenodo 24774918](https://zenodo.org/records/24774918) (105-cell table, n=2..11, F2 and F3)
- Cenk PhD thesis (METU 2009), [pdf](http://etd.lib.metu.edu.tr/upload/3/12610363/index.pdf) (Tables 3.2 for F2 and 4.2 for F3)
- Fan–Hasan comment, IEEE TC 2007, [pdf](https://ece.uwaterloo.ca/~ahasan/web_papers/journal_articles/web_Montgom_567.pdf)
- BDEZ, [hal-00640165](https://inria.hal.science/hal-00640165/document)
- Pokhriyal, arXiv [2612.34217](https://arxiv.org/abs/2612.34217); Koyfman, arXiv [2612.03901](https://arxiv.org/abs/2612.03901)
- decomposition.ai: [P8 ≥ 22](https://decomposition.ai/papers/ff-ranks-small-extensions); [F3 truncated](https://decomposition.ai/papers/f3-truncated-crt-jet)
- wcgbg/tensor-rank-lower-bound issues [#2](https://github.com/wcgbg/tensor-rank-lower-bound/issues/2), [#7](https://github.com/wcgbg/tensor-rank-lower-bound/issues/7), [#10](https://github.com/wcgbg/tensor-rank-lower-bound/issues/10)
- KΛRMA: [Benchmarque hub](https://thebenchmarque.com/karma-research)
- Kaminski–Bshouty, JACM 36(1):150–170, 1989
