# Covering design hunt: log
- Baseline table: tables/best.json = min over live Covering Repository archive (copy dated 2026-12-23, in viftode4/slime-covering-designs) and ~25 public GitHub result sets cloned 2026-12-30. NOT included: Pyo's 107 cells (Zenodo 25678512), other Zenodo-only sets, live changes after 12-23. Any candidate must be re-checked against those.
- orb.cpp: annealing on block orbits. Too weak (18% above records).
- orbw.cpp: weighted local search with point swaps on orbits. Better for small k, still 7-20% above.
- km.cpp: list ALL block orbits of a random group (C(v,k)/|G| <= 120k), weighted set cover. Within 0-5% of records in 30 s. This is the main tool.
- ref.cpp: same, then descends to random subgroups starting from the best cover.
- 08:50 UTC: baseline refreshed from the live archive as served 2026-12-29 20:51 UTC (tables/live29.txt).
- C(36,5,3): 796 from km (|G|=48), 788 after ref descent to |G|=3. Listed 803. Best other claim found: 812 (V3R1T4S PR 600).
- pol.cpp is our own code (published clause-weighting idea). No third-party search program was run.
- k=5,t=3, v=37..64 with small groups (|G| 20-150): only v=38 ties (942); others 1-8% above. Not a general gap.
- dp.py (combining constructions over merged table): 157 cells below table, but nearly all stale k>12 entries or combinations of other people's designs. Not claimed.
- 09:20 UTC: km2/ref2 add "mix" groups whose point orbits have different sizes (seeds >= 4e12).
- 10:30 UTC: plain sweep (336 closest cells, mix groups) gave ~10 exact ties and no more records; table is tight there.
- Moved to lottery designs C(v,k,t,m). Baseline tables/lbest.json = live archive of 2026-11-16 (from arhancanli/quantavane-benchmark, 54,121 open cells) + later public GitHub results. NOT live-checked after that; needs the current full archive (https://coveringrepository.com/download_archive.aspx).
- lot.cpp / lotref.cpp / lpol.cpp / lpipe.py: same method for lottery. 4 of first 38 cells beat baseline in 22 s.
- 11:35 UTC: lottery hits checked against classical constructions: products (turan.py) reproduce the table's values exactly, Sidorenko/Frankl-Rodl cyclic partition (sidor.py) is ~2x larger. Hits are below both.
- 12:05 UTC: batch2/ frozen: 31 lottery designs, all VALID by lverify.py, manifest.tsv lists baselines. Do not modify; later improvements stay in constructions/lottery/.

## 12:15-12:45 UTC, 30 Dec
- Loaded the live sizes from the lottery batch check into the baseline (li1.txt). 9 of batch2 are behind; do not chase them on old numbers.
- lot2.cpp / lotref2.cpp: the orbit incidence is now built by listing the m-sets each block meets, not by testing every pair. (35,5,5,7): 33.7 s down to 0.3 s. Checked: result still VALID by lverify.py.
- ljob.sh now races: about 1 s per random group, then 6 s on the best three.
- Big gains followed in (v,6,5,6) for v = 31, 32, 37, 40, 42. The winning groups are often F_2^4 acting on orbits of unequal size (16, 4, 4, 4, 1, 1, 1 and so on).
- Lesson: the (18,6,5,6) size in the 16 Nov table is stale (471; live 468). Always read the live page.

## 12:45-13:25 UTC, 30 Dec
- (49,6,5,6), the 6/49 "5 if 6" design: 124,556 against 142,351 live (history page 17272, 32 rows since 2021). VALID by lverify.py. Group: F_2^4 acting on orbits 16, 16, 16, 1, order 4608, then subgroup of order 1536, then 384.
- (40,6,5,6) 40,548 against 48,210; (37,6,5,6) 27,748 against 31,536; (42,6,5,6) 54,036 against 62,421; (32,6,5,6) 12,350 against 13,742.
- lotref5: a restart from a saved cover now computes the subgroup that really preserves it (the first try printed INIT NOT COVER because of this). WS=n updates weights on n uncovered rows only: 15 times more steps, same final size.
- Going below group order about 400 on v=49 gave almost nothing. A different group matters more than more time.
- (v,5,4,5) for v = 38 to 50: no improvement, 2% to 13% above the listed sizes.
- Seeds 5e12 and up force F_2^e groups with unequal orbits.

## 14:00-14:50 UTC, 30 Dec
- batch3 frozen: 62 files, all VALID by fverify.cpp (new checker: tests every m-set in turn; 0.7 s for v=49). batch3 was handed over for an independent check. An earlier copy of batch3 had a half-written file for (51,6,5,6); caught, removed, and the batch was rebuilt before hand-over.
- shrink.cpp/chain.py: delete a point or add a point to go between neighbouring v.
- (49,6,5,6) now 117,448 (listed 142,351). F_2^4 on 16,16,16,1 with a group of order 2688, then a subgroup of order 1344.
- A 2.6 s race does not predict the final size well (130,496 went to 117,448; 131,328 only to 130,295), so deep.sh adds a second 25 s round.

## 14:45-16:30 UTC, 30 Dec
- Bug fixed: the search wrote the cover to disk at every improvement, which used up most short runs. lot6/lotref6 write once per group.
- Lean: kernel-only proofs for C(21,6,5) <= 3786, C(36,5,3) <= 782 and L(49,6,5,6) <= 117448. See lean/README.md. First try at one big final file ran out of memory (16 GB); splitting it by subtree and by first number fixed that.
- `nice` did not slow my searches down while Lean was building; pausing them (SIGSTOP) did.
- (48,6,5,6) 104,448; (45,6,5,6) 74,151; (43,6,5,6) 58,846; (40,6,5,6) 38,028.

## 16:45-17:55 UTC, 30 Dec
- batch4 (81 files) frozen and checked: all valid, 80 ahead of the live site.
- New group family, "TD" (lot7q.cpp, lotref7q.cpp; seeds 6e12 and up; env QQ fixes q): V = F_q^2 acting on s blocks of q points, block i seeing the quotient of V by a different line, plus f fixed points, extended by scalars, a linear map and Frobenius. q=8, s=6 is by far the best for v = 48 to 52.
- The winning groups have order 1344 with 9,433 (v=48) or 10,793 (v=49) orbits of draws. Races look ordinary (about 124,000 for v=49); two minutes in the right order-1344 subgroup gives 111,100 to 113,000. Several starts end near 111,100 to 112,000.
- (47 to 59,6,5,6) all improve. v = 53 to 59 are v=52 plus one point at a time using own (v,5,4,5) covers. Direct searches at v = 55, 56, 57 raced 12% to 15% above the listed sizes.
- No gain from q=8 or 9 for v = 36 to 45 (q=8, 9, 7), (v,5,4,6), or (v,6,5,7) for v = 40 to 49.
- Lean: 111,100 proved, about 10 minutes (lean/k49_111100).
- batch5: 24 files. (31,7,5,6) and (20,5,5,6) were dropped, already beaten on the live site.
- batch5_late (3 files) replaces (48, 50, 51;6,5,6). Independent check 17:58 UTC: batch5 and batch5_late all valid and ahead of the live site; K49b compiles on the official Lean release. 92 designs ahead in total, 11 by under 1%.
