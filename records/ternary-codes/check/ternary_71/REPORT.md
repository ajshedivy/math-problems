# Independent check: [71,14,34] and [71,15,33] linear codes over GF(3), and their consequences

Checked 30 Dec 2026, about 09:55-10:10 UTC, by the session that checked [70,14,33] (../ternary_70_14_33/REPORT.md).
Question 1 was settled from the generator files alone; the other session's READMEs were read afterwards and its scripts
were never read or run.

## Verdicts
| Code | Correct? | New? | codetables.de (read live 30 Dec) |
|---|---|---|---|
| [71,14,34] | **Confirmed**: rank 14, d = 34 exactly, A_34 = 1596 | **Likely new** | 33 (upper 38), dated 2001-12-17 |
| [71,15,33] | **Confirmed**: rank 15, d = 33 exactly, A_33 = 1428 | **Likely new** | 32 (upper 37), dated 2001-12-17 |
| [70,15,32] from [71,15,33] | **Confirmed**: every one of the 71 punctures has d = 32 | **Likely new** | 31 (upper 36) |
| [70,14,33] from [71,15,33] | **Confirmed**: every one of the 71 shortenings has d = 33 | Same cell as the code already confirmed | 32 (upper 37) |

So these two codes improve four table cells: [70,14], [70,15], [71,14] and [71,15], each by 1. [70,14,33] also follows from
[71,14,34] by puncturing at any of its 71 coordinates (checked). Other cells these codes reach only tie the table or the
2026 lists, for example [70,13,34] and [69,13,33], which verifyhash already has.

As with [70,14,33], both are the table's own [82,16,42] constacyclic parent with specially chosen shortened and punctured
positions. That is a modest improvement, not a new construction.

## Question 1: correctness
Copies: `g71_14_34.txt`, `g71_15_33.txt` (SHA-256 identical to the files in codes/candidates/).
- Method 1 (`mindist3.c`, C): rank by elimination; all 3^k codewords from two half-tables. Outputs `*.method1.out`.
- Method 2 (`method2_numpy.py`): all 3^k coefficient vectors times G mod 3; rank by counting distinct codewords. Outputs `*.method2.out`.
- For both codes the full weight distributions from the two methods are identical; the MacWilliams transforms are integral and
  non-negative (dual distances 6 and 7).
- Checker tests: ternary Golay [11,6,5] and [12,6,6] give the textbook distributions (`tests/`). The same checkers passed
  the mutant and duplicate-row tests in ../ternary_70_14_33/tests/.
- Consequences: `derive.py` punctures or shortens at one coordinate. All 71 punctures and all 71 shortenings of [71,15,33],
  and all 71 punctures of [71,14,34], were run through method 1 (`consequences_*.txt`). One of each kind for [71,15,33]
  was also run through method 2: `c70_15_32_punct0.*` (d = 32, A_32 = 616) and `c70_14_33_short0.*` (d = 33, A_33 = 812).
- Provenance: `rebuild_from_table.py` rebuilds each code from the parent polynomial as printed on codetables.de, using the
  positions in the other session's READMEs. Both rebuilt codes span the same spaces as the candidates.
- The two codes are unrelated: stacked, their generators have rank 29.

[71,15,33] weight distribution: 0:1 33:1428 34:7476 35:22702 36:40758 37:60124 38:82262 39:130950 40:253624 41:428434
42:604084 43:811294 44:978644 45:1119444 46:1335864 47:1463012 48:1409538 49:1358914 50:1179862 51:938788 52:760270
53:549288 54:349136 55:217500 56:118736 57:66426 58:35938 59:18940 60:3916 61:964 62:134 63:402 64:50 71:4

[71,14,34] weight distribution: 0:1 34:1596 35:6216 36:16486 37:22960 38:33252 39:41470 40:71584 41:137640 42:207710
43:267322 44:346164 45:379488 46:418236 47:488100 48:487456 49:432814 50:407484 51:318038 52:238750 53:186960
54:120776 55:70584 56:41976 57:20200 58:11158 59:5460 60:2696 61:220 62:120 63:2 64:50

## Question 2: novelty
- **codetables.de**: read [71,14], [71,15] and [70,15] live on 30 Dec 2026, 09:55 UTC, with the built-in fetch.
  Bounds are as in the table above. All three constructions are the [82,16,42] parent, punctured and shortened, dated 2001-12-17.
- **Simple consequences of known codes**: checked by script against the codetables.de grid (n 66-90, k 12-30, read
  earlier today) and against Cole-Godfrey's `known_extra.txt`. That file has 809 GF(3) entries from about 45 lists of 2026
  codes not yet in the table; I re-downloaded it at 09:57 UTC and it is unchanged. Nothing gives [71,14,>=34], [71,15,>=33],
  [70,15,>=32] or [70,14,>=33] by shortening, puncturing, padding or a subcode.
- **MinT** (earlier today): [70,14] best is 32; the database was last updated 2024-09-05.
- **Web searches** (built-in, extended) for the exact parameters and for new 2026 ternary codes found only lists already
  covered by known_extra (verifyhash, jeckside, LiuXiu025, Cole-Godfrey).
- **Not checkable**: codetables.de's backlog of private submissions, lists from 27-30 Dec that are not indexed yet,
  Chen's quasi-twisted database, and papers that are not online.

## What would change my mind
- Correctness: a nonzero codeword of weight below the claimed d in either row space. Both methods enumerate everything.
- Novelty: any public code from before 30 Dec 2026 that gives one of these four cells, directly or by shortening,
  puncturing, padding or a subcode.
