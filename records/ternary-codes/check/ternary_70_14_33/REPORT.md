# Independent check: [70,14,33] linear code over GF(3)

Checked 30 Dec 2026 (about 08:20 UTC) by a separate session. The other session's scripts were not read or run.
The other session's README was read only after question 1 was settled.

## Verdict
1. **The code is what it claims to be: CONFIRMED.** Length 70, rank 14, minimum distance exactly 33,
   with 760 codewords of weight 33 (380 up to sign).
2. **It is new, as far as I could look: LIKELY NEW, not proven.** codetables.de, MinT and every public 2026 list of
   new codes I could reach give 32 at most for [70,14] over GF(3), and none of their entries yields 33 by
   puncturing, shortening, padding or taking a subcode. Caveat: it is a modest improvement. The code is the table's own
   2001 parent, the [82,16,42] constacyclic code, shortened at 2 and punctured at 10 well-chosen positions
   (generic positions give 32).

## Question 1: is the code what it claims to be?
Input: `candidate_generator.txt`, a byte-identical copy (SHA-256 cf0bc0c8...a67609) of
`codes/candidates/ternary_70_14_33_generator.txt`.

| Check | Method | Result |
|---|---|---|
| Method 1 | `mindist3.c` (C): rank by Gaussian elimination; all 3^14 codewords as sums of two half-tables of 3^7 | n=70, rank 14, d=33, A_33=760 (`method1_c.out`) |
| Method 2 | `method2_numpy.py`: all 3^14 coefficient vectors times G mod 3; rank by counting distinct codewords (4,782,969 = 3^14) | d=33, A_33=760; full weight distribution identical to method 1 (`method2_numpy.out`) |
| Consistency | MacWilliams transform of the weight distribution | dual distribution is integral and non-negative, sums to 3^56; dual distance 6 |
| Provenance | `rebuild_from_table.py`: rebuilt from the generator polynomial as printed on codetables.de, shortened at {8,32}, punctured at {2,16,19,31,38,43,48,67,70,78} | g(x) divides x^82-2; rebuilt code spans the same space as the candidate |

The two methods share no code and differ in language, enumeration and rank test.

Checker tests (`tests/`): ternary Golay [11,6,5] gives 1,132,132,330,110,24 and extended Golay [12,6,6] gives
264,440,24, both the textbook distributions; simplex [13,3,9] gives 26 words of weight 9. A copy of the candidate with
one row replaced by a weight-3 word is reported as d=3; a copy with a duplicated row is reported as rank 13.

Full weight distribution: 0:1 33:760 34:3872 35:11536 36:20136 37:28764 38:38260 39:58968 40:110888 41:180614
42:247096 43:319732 44:372594 45:409472 46:470280 47:494812 48:456852 49:421172 50:348632 51:263986 52:203944
53:139116 54:83914 55:48672 56:25234 57:13110 58:6536 59:3194 60:618 61:140 62:14 63:44 64:6

## Question 2: is it new?
Where I looked:
- **codetables.de, [70,14] over GF(3)** (fetched 30 Dec 2026; direct access from this container is blocked, so through a
  fetch service that reported the page as acquired today): lower bound 32, upper bound 37. Construction: [82,16,42]
  constacyclic, punctured to [72,16,32], shortened to [70,14,32]; "last modified 2001-12-17".
- **codetables.de grid, n=66..90, k=12..30**: no entry gives [70,14,>=33] by shortening, puncturing, padding or a
  subcode (checked by script over all 475 cells). Neighbours: [71,14]=33, [72,15]=33, [73,16]=33, [70,15]=31, [71,15]=32, [72,16]=32.
- **MinT** (Salzburg): best known [70,14] over GF(3) is d=32, upper bound 37; database last updated 2024-09-05.
- **Cole-Godfrey/new-linear-codes `data/known_extra.txt`** (read 26 Dec 2026 by its author): 809 GF(3) entries from about 45
  lists of 2026 codes not yet in the table (largewit Best Known Vol. 1, verifyhash, Kriebel, nondoli11, quantavane and others).
  No entry implies [70,14,>=33]. Nearest: verifyhash [70,13,34] and [69,13,33] (13 Dec 2026; same parent code),
  largewit [75,17,33] (gives only [70,14,31]).
- Web searches for "[70,14,33]" and new ternary codes 2025-2026 (GitHub code search, arXiv, Zenodo, Hexagon,
  sambale.be, which covers q=3 only to n=64): nothing at [70,14] with d>=33.

What I could not check: codetables.de's backlog of private submissions; lists published 27-30 Dec 2026 that
search engines have not indexed; Chen's quasi-twisted database (reported offline); papers not online.

## What would change my mind
- Q1: an explicit nonzero codeword of weight <=32 in the row space of the generator file. Both methods enumerate
  every codeword, so this would mean both programs are wrong in the same way.
- Q2: any earlier public [70,14,>=33]_3 code, or any [n,k,d]_3 with k>=14 and d - max(0, n-k-56) >= 33 published before
  30 Dec 2026, or codetables.de showing 33 for this cell from a submission dated earlier.

## Files
- `mindist3.c`, `method1_c.out`: method 1 (build: `gcc -O2 -o mindist3 mindist3.c`; run: `./mindist3 candidate_generator.txt`)
- `method2_numpy.py`, `method2_numpy.out`: method 2 and MacWilliams check
- `rebuild_from_table.py`: rebuild from the codetables.de parent polynomial
- `tests/`: Golay, simplex, mutant and duplicate-row test inputs
