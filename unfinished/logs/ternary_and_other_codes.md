# Codes session log (30 Dec 2026, times UTC)

07:30 Read Brouwer's constant weight table live (snapshot brouwer_andw_2026-12-30.md). Very crowded in Oct-Dec 2026.
07:45 Built cw.c (prescribed group orbits + max weight independent set + word-level polishing).
      PSL(2,27) orbit codes for A(28,6,12..14): 31k-43k words, far below records (40237, 49510, 53046).
07:55 Found the table's A(29,6,13)=80837 and A(29,6,14)=92366 are exactly the largest Graham-Sloane class (Bose Sidon set mod 840);
      A(28,6,12..14) (Jin-Xing) are 22-29 above the largest Singer class mod 757. Polishing those classes: no gain at all
      (only 5 of 40M non-code words are blocked by a single codeword; codes are maximal and rigid).
08:05 Weak Sidon sets (would shrink the number of classes): tabu search can't even find ordinary Sidon sets of size 28 mod 840. Dropped.
08:10 Binary coset-union search (coset.c) with random linear S: far below A(23,10)>=96. Random S too weak.
08:15 Tabu conflict search for constant weight codes from random starts (cwt.c): can't even reach 40 for A(29,10,7)=42 (cyclic). Dropped.
08:30 Quaternary table A4(n,d) is much quieter. Started union-of-cosets search over additive quaternary codes (qcoset.c).
08:45 Quaternary coset unions with random additive codes: ties at best (A4(10,6)=256, A4(9,5)=256), below elsewhere. Random S too weak.
08:55 Quaternary orbit search (qcw.c) with cyclic x scalar x Frobenius group on n=11, d=7: 84 vs record 145. Dropped.
09:00 Grassl GF(3) table (codetables.de, read 30 Dec) parsed for n=40..140, k=6..14 (t3.json). Built terqc.c: exact search over ternary
      quasi-twisted codes (bitsliced GF(3), Gray-code enumeration, early abort), plus a one-column extension test
      (find h with u.h != 0 on every minimum-weight message u => [n+1,k,d+1]).
09:15 Targets: 40 "flat step" cells where lb(n+1,k) = lb(n,k) with n = p*k, so an extendable QT code at lb(n,k) gives a record at n+1.
      Competition check: Cole-Godfrey's known_extra.txt (809 GF(3) entries from 2026 lists) saved as known_extra.txt.

## 2026-12-30 ~07:30-09:05 UTC
- Smart shorten+puncture ("derive", SA over S,P with inverted index) on the table's own [82,16,42] constacyclic parent:
  - [70,14,33]_3 (table 32) -> CANDIDATE, independently verified by the verification session.
  - [71,14,34]_3 (table 33) -> CANDIDATE, self-checked (lincheck: d=34, 1596 min words). Files in candidates/.
- Failed/near misses from the same parent (best violations left): [73,16,34] 192, [72,15,34] 95, [72,16,34] 1346, [73,16,35]... (s=0 runs hopeless);
  [66,13,31] 7, [67,14,31] 24, [67,13,32] 27, [64,14,29] 24, [61,13,28] 25, [71,13,35] 46, [71,11,37] 39.
- Construction X on [71,14,34]: no 13-dim subcode avoids all weight-34 words (min 172 hits over all functionals).
- QT search (terqc) stopped: hours of runs, no hits.
- Harvested 32 parent codes from codetables. Generators rebuilt and all d checked: par/ (src). Ranked targets by expected violations (rank.py).
- Started census of all cyclic/constacyclic ternary codes n=60..110, k=8..18 (census.py) and an exact CP-SAT lazy-constraint solver (cpsat.py).

## 2026-12-30 ~09:05-10:45 UTC
- CP-SAT (lazy and full models, hitting-set form) too slow: could not re-find a known solution. Dropped.
- Key insight: past derive hits came in the first few thousand iterations -> many short restarts (derive2 CNT mode).
- [71,15,33] found (S={77}, P={6,11,19,37,55,57,63,68,78,79}); table 32. Read k=15..20 rows of codetables.
- [72,15,34] (table 33): one-column extension of [71,15,33] by functional h=212021112020110 (subx.c finds functionals nonzero on all min-weight words). Supersedes all earlier candidates. A second independent [72,15,34] found later by the pipeline.
- Extension test on all 31 table parents: only ties. Construction X from [82,18,32] supercode: ties. 48 [69,16,30] codes: none extend to [70,16,31].
- Census of cyclic/constacyclic codes n=60..110 (k 8..18, sampled): ties only ([61,11,31], [80,15,41], [80,16,40], [82,17,36], [74,18,30], ...).
- Pipeline (pipe2.py: derive then extend repeatedly) running on flat-step targets.

## 2026-12-30 ~10:45-11:50 UTC
- Pipeline found 19 more [72,15,34] codes (from different [71,15,33] cuts), but all have identical low-weight counts (4452 words of weight <35 in the [71,15,33]): very likely all equivalent. None takes a second column ([73,15,35] would beat table 34). No [71,15,33] has a codim-1 subcode with d>=35.
- Shortening [72,15,34] at 1 or 2 positions and extending: no [72,14,35] or [71,13,35].
- Census (12,230 cyclic/constacyclic codes) finished: ties only; as parents they reduce to the same [82,16,42] family.
- Cuts of [72,15,34] itself toward [66,13,31]/[67,14,31] and p82 cuts toward [66,13,31], [61,16,25], [61,15,26], [64,15,28]: no record.
- Status: best result [72,15,34]_3 (table 33), self-checked, sent for independent verification.
