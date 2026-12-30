# Check of the second set: 45 graphs for ex(n; {C3, C4}), and one on 242 vertices
30 December 2026. Inputs: `../graphs/`, not changed. It follows an earlier check of 40 graphs, which these replace.

## Result
- **Valid: 45 of 45**, and the 242-vertex graph too. Same checker as before (two methods, tested on known and broken graphs).
- **Above everything found: 45 of 45.** 27 by 2 to 7 edges, 18 by one edge. My baseline, rebuilt separately, equals the other session's strict bar at all 45 orders.
- **n = 89 to 177: 32 graphs.** 18 by 2 or more, 14 by one. Largest: +7 at n = 170 and 171.
- **n = 189 and 209 to 220: 13 graphs**, by 1 to 4 edges. They were provisional until a longer run of math0's program failed to match them (see below).
- **n = 242: 1683 edges.** No published value for this order was found. The best I could derive from public work is 1675, so it is 8 ahead.

"Found" means the sources below. It is not a proof of priority.

## Sources read again
- Every public repository (arXiv authors' data, AlphaEvolve, JeetuSK0808, TheLarkInn, Jacklinge12, math0 main and its branch `study/affine-girth-five-graphs`) is at the same commit as this morning. No value moved.
- Bong 2017, Table 1: read again, same values. It ends at n = 209 (1298).
- arXiv 2508.05562v2 was not fetched again. The authors' data repository is unchanged.
- Zenodo 25607898: the record page opened this time and lists only version 3 (24 December). The PDF did not come through as text, so its values are still second-hand via math0. This matters at n = 136, where the best posted value (706) is Pullagurla's.

## n = 204 and up
Published values found: Bong to 209, Pullagurla's archive for 204-210 (via math0; 1271 at n = 210), math0 to 220. math0 is the highest throughout. Nothing was found for 221 to 242.

Known constructions, compared with the candidates:

| Construction | n = 209 | n = 220 | n = 242 |
|---|---|---|---|
| Candidate | 1324 | 1441 | 1683 |
| Adding or deleting vertices from public graphs (`closure.cpp`) | 1323 | 1437 | **1675** |
| math0's full order-11 plane with edges in each class (`known242.py`) | - | - | 1672 |
| Polarity graph, order 16 or 17, triangles broken, vertices deleted greedily (`polarity.py`) | 1111 | 1199 | 1376 |
| Deleting from the 13-regular graph on 226 vertices (math0's ceiling) | - | 1397 | - |

Order-13 plane (338 vertices): I only estimated this. Even with 21 extra edges in all 26 classes (2743 edges), deleting 118 vertices leaves about 1410 at n = 220, below 1441.

## The longer run of math0's program (n = 189 and 209-220)
math0 published its search program, and these 13 candidates start from the same order-11 plane method. So I ran math0's own search for longer with new seeds (`math0_longer.cpp`, output in `math0_longer_run*.txt`).

- n = 189: about 8 times math0's published search effort. Best 1117, the same as posted. The candidate has 1121.
- n = 209-220: about 2.6 times the effort, over two runs. Best equals math0's posted value at every order except n = 214, where it found 1371 instead of 1370. The candidates are 5 to 7 above the posted values, and 6 above 1371 at n = 214.

So more time on math0's program does not explain the gains. Two limits: the effort was only a few times larger, and the program does no further search on the finished graph. The add/delete baseline is still the closer rival, and the margins over it are 1 to 4 edges.

## Is the construction for n = 164 to 177 new?
**No, the method is already published. The edge counts are what is new.**
- The 945-edge graph on 162 vertices: Bong's 2017 table lists 945 at n = 162. math0's report (27 December 2026) builds it explicitly: order-9 plane, 729 edges, plus 12 edges in each of 18 classes.
- Attaching new vertices to a few vertices of one class, and to each other: math0's report does this for n = 164-171, reaching 985 at 171. The candidate has 992.
- So these should be described as a better search on a known construction.

## The 242-vertex graph
It has 1331 plane edges and 16 edges in each of the 22 classes. No graph on 11 vertices with girth 5 has more than 16 edges, so 1683 is the most this type of construction can give at order 11. math0's version gets 15 on one side and 16 on the other, for 1672. The step up comes from a quadratic shift of the classes (x^2 and -m^2/4). I did not find that shift in three recent papers on this problem (Howe et al., Nagy, Quintero), but I read those through summaries, not in full. A fourth, by Ye, was not read.

## All 45

| n | candidate | best posted | posted by | gain | simple consequence | gain over both |
|---|---|---|---|---|---|---|
| 89 | 383 | 382 | arXiv 2508.05562v2 | 1 | 382 | 1 |
| 90 | 390 | 389 | arXiv 2508.05562v2 | 1 | 389 | 1 |
| 91 | 397 | 396 | arXiv 2508.05562v2 | 1 | 396 | 1 |
| 92 | 405 | 403 | arXiv 2508.05562v2 | 2 | 403 | 2 |
| 93 | 411 | 410 | arXiv 2508.05562v2 | 1 | 410 | 1 |
| 94 | 419 | 417 | arXiv 2508.05562v2; Bong 2017 | 2 | 417 | 2 |
| 95 | 426 | 424 | arXiv 2508.05562v2; Bong 2017 | 2 | 425 | 1 |
| 96 | 434 | 432 | arXiv 2508.05562v2; Bong 2017 | 2 | 433 | 1 |
| 98 | 450 | 449 | Bong 2017 | 1 | 449 | 1 |
| 100 | 458 | 455 | Bong 2017 | 3 | 457 | 1 |
| 102 | 467 | 462 | arXiv 2508.05562v2; Bong 2017 | 5 | 466 | 1 |
| 103 | 472 | 468 | arXiv 2508.05562v2 | 4 | 471 | 1 |
| 104 | 478 | 474 | arXiv 2508.05562v2 | 4 | 476 | 2 |
| 105 | 483 | 482 | arXiv 2508.05562v2 | 1 | 482 | 1 |
| 136 | 708 | 706 | Pullagurla v3 (via math0) | 2 | 706 | 2 |
| 137 | 717 | 715 | math0 | 2 | 715 | 2 |
| 138 | 727 | 724 | math0 | 3 | 724 | 3 |
| 139 | 734 | 733 | math0 | 1 | 733 | 1 |
| 164 | 954 | 953 | math0 | 1 | 953 | 1 |
| 165 | 959 | 957 | math0 | 2 | 957 | 2 |
| 166 | 964 | 961 | math0 | 3 | 961 | 3 |
| 167 | 969 | 966 | math0 | 3 | 966 | 3 |
| 168 | 975 | 970 | math0 | 5 | 970 | 5 |
| 169 | 980 | 975 | math0 | 5 | 975 | 5 |
| 170 | 987 | 980 | math0 | 7 | 980 | 7 |
| 171 | 992 | 985 | math0 | 7 | 985 | 7 |
| 172 | 998 | 992 | arXiv 2508.05562v2 | 6 | 992 | 6 |
| 173 | 1004 | 998 | arXiv 2508.05562v2 | 6 | 998 | 6 |
| 174 | 1009 | 1005 | arXiv 2508.05562v2 | 4 | 1005 | 4 |
| 175 | 1015 | 1012 | arXiv 2508.05562v2 | 3 | 1012 | 3 |
| 176 | 1022 | 1020 | arXiv 2508.05562v2 | 2 | 1020 | 2 |
| 177 | 1028 | 1027 | arXiv 2508.05562v2 | 1 | 1027 | 1 |
| 189 | 1121 | 1117 | math0 | 4 | 1120 | 1 |
| 209 | 1324 | 1319 | math0 | 5 | 1323 | 1 |
| 210 | 1335 | 1330 | math0 | 5 | 1333 | 2 |
| 211 | 1346 | 1341 | math0 | 5 | 1344 | 2 |
| 212 | 1357 | 1352 | math0 | 5 | 1354 | 3 |
| 213 | 1367 | 1361 | math0 | 6 | 1365 | 2 |
| 214 | 1377 | 1370 | math0 | 7 | 1375 | 2 |
| 215 | 1386 | 1381 | math0 | 5 | 1385 | 1 |
| 216 | 1397 | 1392 | math0 | 5 | 1396 | 1 |
| 217 | 1408 | 1403 | math0 | 5 | 1406 | 2 |
| 218 | 1419 | 1413 | math0 | 6 | 1417 | 2 |
| 219 | 1429 | 1424 | math0 | 5 | 1427 | 2 |
| 220 | 1441 | 1434 | math0 | 7 | 1437 | 4 |

## Not checked
The Zenodo PDF and archive; Marshall's 2011 thesis; Abajo, Balbuena and Dianez 2010 (Table 2, which math0 says ends at n = 176); Abajo et al. 2019; House of Graphs; unpublished work.

## What would change this
- A value at or above a candidate in one of the unchecked sources.
- A much longer run of math0's program, or that program followed by a local search, reaching the counts at n = 189 or 209-220.
- A wider add/delete search. It is a heuristic, so the 18 one-edge gains are the easiest to lose.
- For n = 242: any published graph with 1683 edges, most likely in work on small regular graphs of girth 5.
