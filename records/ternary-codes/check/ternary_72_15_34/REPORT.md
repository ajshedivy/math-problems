# Independent check: [72,15,34] linear code over GF(3)

Checked 30 Dec 2026, about 10:15-10:35 UTC, by the session that checked the [70,14,33] code (../ternary_70_14_33/) and
the length-71 codes (../ternary_71/). Correctness was settled from the generator file alone; the other session's README
was read afterwards, and its scripts were never run.

## Verdict
- **Correct: CONFIRMED.** Length 72, rank 15, minimum distance exactly 34, with A_34 = 3024 (1512 up to sign).
- **New: LIKELY, not proven.** codetables.de [72,15], read live at 10:20 UTC: lower bound 33, upper bound 38, dated
  2001-12-17. No known code gives 34 by standard operations (details below).
- **The earlier candidates all follow from it.** Each of its 72 punctures is a [71,15,33] code, each of its 72
  shortenings is a [71,14,34] code, and puncturing twice or puncturing then shortening gives [70,15,32] and [70,14,33].
- **Complete count: 5 table cells improved, each by 1:** [72,15] 33->34, [71,15] 32->33, [71,14] 33->34,
  [70,15] 31->32, [70,14] 32->33. Two further cells, [70,13] 33->34 and [69,13] 32->33, also beat the table, but
  verifyhash already published those on 13 Dec 2026, so they are ties with that list, not new.

## Correctness
- Copy `g72_15_34.txt`: its SHA-256 matches the candidates file.
- Method 1, `mindist3.c` (C), and method 2, `method2_numpy.py` (numpy), each list all 3^15 codewords and give identical
  full weight distributions (`*.method1.out`, `*.method2.out`). The MacWilliams transform is integral and non-negative;
  the dual distance is 7. The checkers were tested on the ternary Golay codes and on deliberately broken codes (see the
  earlier reports).
- Weight distribution: 0:1 34:3024 35:12096 36:32972 37:47232 38:70416 39:90480 40:161064 41:319680 42:498504 43:663696
  44:890136 45:1011968 46:1158192 47:1405728 48:1462368 49:1354896 50:1333584 51:1090416 52:859500 53:708480 54:483104
  55:298944 56:188892 57:96960 58:57384 59:30240 60:16176 61:1440 62:864 63:16 64:450 72:4

## Consequences, each checked by running the code itself
| Operation (`derive.py`, `extend.py`) | Cases | Result | File |
|---|---|---|---|
| puncture at one coordinate | all 72 | [71,15,33], every time | `single_ops.txt` |
| shorten at one coordinate | all 72 | [71,14,34], every time | `single_ops.txt` |
| puncture at the last coordinate, then puncture again | all 71 | [70,15,32] | `two_ops_sample.txt` |
| puncture at the last coordinate, then shorten | all 71 | [70,14,33] | `two_ops_sample.txt` |
| add a parity column | 1 | [73,15,34]: no gain, table has 34 | below |
| shorten at one coordinate, then add a parity column | all 72 | [72,14,34]: no gain, table has 34 | below |
| shorten at two coordinates, then add a parity column | all 2556 pairs | [71,13,34]: no gain, table has 34 | `shorten2_extend_pairs.txt` |

Puncturing at the last column gives exactly the earlier [71,15,33] candidate (same row space), which matches the
README's Construction X account. The earlier [71,14,34] candidate is a different code from the shortenings of this
one, but its cell is covered all the same.

## Novelty and the count
- Every cell of the codetables.de grid for n 66-90 and k 12-30 (read today) was compared with what [72,15,34] gives by
  shortening, puncturing, padding and taking subcodes. It was also compared with the best that any of the 809 GF(3) entries in
  Cole-Godfrey's `known_extra.txt` gives the same way. That file collects about 45 lists of 2026 codes; I re-downloaded it
  at 09:57 UTC and it was unchanged. The five cells above are the only ones where this code beats both. Shortening more
  than twice reaches [69,12,34] and below, where the table already has 34 or more.
- Parity extension adds nothing anywhere (see the table above).
- The live pages for [72,15], [71,15], [71,14] and [70,15] were all read today; their constructions are the
  [82,16,42] constacyclic parent, dated 2001-12-17. MinT's [70,14] value is 32 (database dated 2024-09-05).
- Not checkable: codetables.de's private submission backlog, lists published 27-30 Dec 2026 and not yet indexed,
  Chen's quasi-twisted database, and papers that are not online.

## What would change my mind
- Correctness: a nonzero codeword of weight 33 or less in the row space.
- Novelty: any public code from before 30 Dec 2026 that reaches one of the five cells by standard operations.
