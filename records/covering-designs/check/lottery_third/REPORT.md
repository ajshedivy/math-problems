# Independent check of the third lottery batch (62 designs)

Checked 30 December 2026. Published sizes read 14:16 to 14:19 UTC (8:16 to 8:19 AM Chicago).

**Verdict: all 62 are valid, and all 62 are smaller than every published size found.** That includes (49,6,5,6) with 124,556 tickets against 142,351.

## (49,6,5,6), the headline

- **Meaning:** whichever 6 of 49 numbers are drawn, some ticket has at least 5 of them.
- **Valid:** all 13,983,816 possible draws were checked, none missed. A second program in a different language, using a different method, agrees. It also agrees for v = 40 and v = 37.
- **Sensitive check:** five tickets were removed one at a time. Each removal left between 19 and 85 draws missed, so the checker notices a single missing ticket.
- **Published best:** 142,351, by Giovanni Acerbi and Weber Azevedo, 18 April 2026. The history page has 32 entries. [arXiv 2603.24170](https://arxiv.org/pdf/2603.24170) also gives 142,351 as the record (copy read was stored on 21 November).
- **Possible in principle:** that paper cites a proven minimum of 62,151 (Gründlingh, 2004), so 124,556 breaks no known limit. The old record was well above the proven minimum, which leaves room for a gain this large.
- **Outside sources:** two arXiv papers on 6/49, web searches of wheel forums, and 24 public repositories were searched. No smaller design was found.

## Two corrections to the brief

- **(v,6,5,6) is not the covering number C(v,6,5).** C(v,6,5) is (v,6,5,5): every 5-set must be inside a ticket. (v,6,5,6) only needs 5 matches out of 6 drawn, so it takes far fewer tickets. For v = 49 the covering number is 325,205, which arXiv 2603.24170 says is exact. The entries agree in the direction they must: every C(v,6,5) size is above the (v,6,5,6) size. The C(21,6,5) result is a separate problem.
- **The 49 case has 13,983,816 draws, not 1.9 million.** 1,906,884 is the number of 5-sets.

## All 62

| (v,k,t,m) | Ours | Published | Gain | Holder | Date |
|---|---:|---:|---:|---|---|
| (40,6,5,6) | 39,340 | [48,210](https://www.coveringrepository.com/history.aspx?id=17263) | 8,870 (18.4%) | Weber Azevedo | 2024-08-01 |
| (37,6,5,6) | 26,585 | [31,536](https://www.coveringrepository.com/history.aspx?id=17260) | 4,951 (15.7%) | Weber Azevedo | 2024-03-28 |
| (41,6,5,6) | 46,592 | [54,988](https://www.coveringrepository.com/history.aspx?id=17264) | 8,396 (15.3%) | Weber Azevedo | 2024-08-01 |
| (38,6,5,6) | 31,276 | [36,680](https://www.coveringrepository.com/history.aspx?id=17261) | 5,404 (14.7%) | Weber Azevedo, Evandro De Simone | 2024-03-25 |
| (24,6,6,8) | 9,012 | [10,521](https://www.coveringrepository.com/history.aspx?id=18483) | 1,509 (14.3%) | Steve Muir, Jan de Heer | 2021-10-27 |
| (36,6,5,6) | 23,250 | [27,038](https://www.coveringrepository.com/history.aspx?id=17259) | 3,788 (14.0%) | Weber Azevedo, Evandro De Simone | 2024-03-28 |
| (42,6,5,6) | 54,036 | [62,421](https://www.coveringrepository.com/history.aspx?id=17265) | 8,385 (13.4%) | Weber Azevedo | 2024-08-01 |
| (39,6,5,6) | 36,557 | [42,128](https://www.coveringrepository.com/history.aspx?id=17262) | 5,571 (13.2%) | Weber Azevedo, RosarioMarino | 2024-08-01 |
| (49,6,5,6) | 124,556 | [142,351](https://www.coveringrepository.com/history.aspx?id=17272) | 17,795 (12.5%) | Giovanni Acerbi, Weber Azevedo | 2026-04-18 |
| (32,6,5,6) | 12,076 | [13,742](https://www.coveringrepository.com/history.aspx?id=17255) | 1,666 (12.1%) | RenzoDB, Weber Azevedo | 2026-04-15 |
| (25,6,6,8) | 12,432 | [14,140](https://www.coveringrepository.com/history.aspx?id=18484) | 1,708 (12.1%) | Terenzio Lazzarotto | 2024-05-28 |
| (29,6,5,6) | 6,888 | [7,811](https://www.coveringrepository.com/history.aspx?id=17252) | 923 (11.8%) | Marco Meoli, Nino Aspesi | 2021-10-21 |
| (43,6,5,6) | 62,846 | [70,974](https://www.coveringrepository.com/history.aspx?id=17266) | 8,128 (11.5%) | Weber Azevedo | 2024-08-01 |
| (50,6,5,6) | 141,755 | [158,810](https://www.coveringrepository.com/history.aspx?id=17273) | 17,055 (10.7%) | Weber Azevedo | 2025-01-01 |
| (33,6,5,6) | 14,666 | [16,403](https://www.coveringrepository.com/history.aspx?id=17256) | 1,737 (10.6%) | Weber Azevedo | 2024-08-01 |
| (34,6,5,6) | 17,488 | [19,526](https://www.coveringrepository.com/history.aspx?id=17257) | 2,038 (10.4%) | Weber Azevedo, Evandro De Simone | 2024-03-25 |
| (31,6,5,6) | 10,296 | [11,429](https://www.coveringrepository.com/history.aspx?id=17254) | 1,133 (9.9%) | RenzoDB | 2026-07-27 |
| (48,6,5,6) | 115,426 | [127,522](https://www.coveringrepository.com/history.aspx?id=17271) | 12,096 (9.5%) | Weber Azevedo | 2025-01-01 |
| (51,6,5,6) | 160,684 | [176,877](https://www.coveringrepository.com/history.aspx?id=17274) | 16,193 (9.2%) | Weber Azevedo, Evandro De Simone | 2024-03-13 |
| (44,6,5,6) | 73,053 | [80,162](https://www.coveringrepository.com/history.aspx?id=17267) | 7,109 (8.9%) | Weber Azevedo | 2024-08-01 |
| (30,6,5,6) | 8,627 | [9,463](https://www.coveringrepository.com/history.aspx?id=17253) | 836 (8.8%) | RenzoDB, Weber Azevedo | 2023-06-28 |
| (26,6,6,8) | 16,938 | [18,500](https://www.coveringrepository.com/history.aspx?id=18485) | 1,562 (8.4%) | RenzoDB | 2026-10-19 |
| (28,6,5,6) | 5,814 | [6,342](https://www.coveringrepository.com/history.aspx?id=17251) | 528 (8.3%) | RenzoDB, Weber Azevedo | 2026-02-02 |
| (27,6,6,8) | 22,250 | [24,255](https://www.coveringrepository.com/history.aspx?id=18486) | 2,005 (8.3%) | Terenzio Lazzarotto | 2026-10-25 |
| (28,6,6,8) | 28,986 | [31,530](https://www.coveringrepository.com/history.aspx?id=18487) | 2,544 (8.1%) | Evandro De Simone, Wynand van Staden | 2026-11-05 |
| (24,6,5,7) | 956 | [1,036](https://www.coveringrepository.com/history.aspx?id=17330) | 80 (7.7%) | rené cadière | 2026-11-30 |
| (35,6,5,6) | 21,365 | [23,033](https://www.coveringrepository.com/history.aspx?id=17258) | 1,668 (7.2%) | Weber Azevedo, Evandro De Simone | 2024-08-01 |
| (45,6,5,6) | 84,452 | [90,437](https://www.coveringrepository.com/history.aspx?id=17268) | 5,985 (6.6%) | Weber Azevedo | 2024-08-01 |
| (24,6,5,8) | 526 | [562](https://www.coveringrepository.com/history.aspx?id=17412) | 36 (6.4%) | rené cadière | 2026-09-13 |
| (29,6,6,8) | 37,620 | [40,104](https://www.coveringrepository.com/history.aspx?id=18488) | 2,484 (6.2%) | Evandro De Simone, Wynand van Staden | 2026-11-05 |
| (26,6,5,8) | 872 | [929](https://www.coveringrepository.com/history.aspx?id=17414) | 57 (6.1%) | RosarioMarino, Alessandro Jurcovich | 2025-03-17 |
| (32,5,5,7) | 23,778 | [25,174](https://www.coveringrepository.com/history.aspx?id=12214) | 1,396 (5.5%) | Bluskov, Sidorenko | 2023-07-21 |
| (30,5,5,7) | 16,502 | [17,456](https://www.coveringrepository.com/history.aspx?id=12212) | 954 (5.5%) | Bluskov, Sidorenko | 2023-07-21 |
| (27,6,5,6) | 4,828 | [5,076](https://www.coveringrepository.com/history.aspx?id=17250) | 248 (4.9%) | Weber Azevedo | 2024-05-24 |
| (46,6,5,6) | 96,789 | [101,636](https://www.coveringrepository.com/history.aspx?id=17269) | 4,847 (4.8%) | Weber Azevedo | 2024-08-19 |
| (26,6,5,6) | 3,832 | [4,009](https://www.coveringrepository.com/history.aspx?id=17249) | 177 (4.4%) | Weber Azevedo | 2024-05-24 |
| (34,5,5,7) | 33,784 | [35,331](https://www.coveringrepository.com/history.aspx?id=12216) | 1,547 (4.4%) | Terenzio Lazzarotto | 2024-12-13 |
| (23,6,6,8) | 6,803 | [7,107](https://www.coveringrepository.com/history.aspx?id=18482) | 304 (4.3%) | RenzoDB | 2026-12-21 |
| (47,6,5,6) | 109,572 | [114,030](https://www.coveringrepository.com/history.aspx?id=17270) | 4,458 (3.9%) | Weber Azevedo | 2024-08-19 |
| (25,6,5,8) | 710 | [738](https://www.coveringrepository.com/history.aspx?id=17413) | 28 (3.8%) | RosarioMarino, Nino Aspesi | 2025-06-20 |
| (18,6,5,7) | 186 | [192](https://www.coveringrepository.com/history.aspx?id=17324) | 6 (3.1%) | rené cadière | 2026-08-28 |
| (33,5,5,7) | 28,976 | [29,904](https://www.coveringrepository.com/history.aspx?id=12215) | 928 (3.1%) | Terenzio Lazzarotto | 2024-12-13 |
| (20,6,6,8) | 2,440 | [2,514](https://www.coveringrepository.com/history.aspx?id=18479) | 74 (2.9%) | RenzoDB | 2026-12-21 |
| (26,6,5,7) | 1,641 | [1,686](https://www.coveringrepository.com/history.aspx?id=17332) | 45 (2.7%) | rené cadière | 2026-11-30 |
| (30,6,6,8) | 49,872 | [51,155](https://www.coveringrepository.com/history.aspx?id=18489) | 1,283 (2.5%) | Terenzio Lazzarotto | 2025-02-18 |
| (18,6,6,8) | 1,068 | [1,092](https://www.coveringrepository.com/history.aspx?id=18477) | 24 (2.2%) | RenzoDB | 2026-12-18 |
| (21,6,6,8) | 3,496 | [3,574](https://www.coveringrepository.com/history.aspx?id=18480) | 78 (2.2%) | RenzoDB | 2026-12-17 |
| (26,7,6,8) | 4,118 | [4,202](https://www.coveringrepository.com/history.aspx?id=24670) | 84 (2.0%) | Terenzio Lazzarotto | 2026-11-30 |
| (25,6,5,6) | 3,068 | [3,129](https://www.coveringrepository.com/history.aspx?id=17248) | 61 (1.9%) | Marco Meoli | 2022-05-23 |
| (22,6,6,8) | 4,909 | [5,000](https://www.coveringrepository.com/history.aspx?id=18481) | 91 (1.8%) | RenzoDB | 2026-12-17 |
| (29,5,5,7) | 14,096 | [14,357](https://www.coveringrepository.com/history.aspx?id=12211) | 261 (1.8%) | Giovanni Acerbi | 2020-05-16 |
| (20,7,6,8) | 589 | [598](https://www.coveringrepository.com/history.aspx?id=24664) | 9 (1.5%) | rené cadière | 2026-10-24 |
| (22,5,4,5) | 510 | [517](https://www.coveringrepository.com/history.aspx?id=10882) | 7 (1.4%) | rené cadière | 2026-12-04 |
| (19,6,6,8) | 1,701 | [1,720](https://www.coveringrepository.com/history.aspx?id=18478) | 19 (1.1%) | RenzoDB | 2026-12-17 |
| (28,5,5,7) | 11,336 | [11,437](https://www.coveringrepository.com/history.aspx?id=12210) | 101 (0.9%) | Adam Faust (MOBLUEHQ) | 2026-12-30 |
| (25,6,5,7) | 1,328 | [1,335](https://www.coveringrepository.com/history.aspx?id=17331) | 7 (0.5%) | rené cadière | 2026-11-30 |
| (27,4,4,6) | 2,389 | [2,398](https://www.coveringrepository.com/history.aspx?id=6996) | 9 (0.4%) | Bluskov, Sidorenko | 2023-06-16 |
| (22,5,5,7) | 2,702 | [2,710](https://www.coveringrepository.com/history.aspx?id=12204) | 8 (0.3%) | RenzoDB | 2026-12-21 |
| (28,4,4,6) | 2,803 | [2,810](https://www.coveringrepository.com/history.aspx?id=6997) | 7 (0.2%) | Bluskov, Sidorenko | 2023-06-16 |
| (23,5,5,7) | 3,509 | [3,517](https://www.coveringrepository.com/history.aspx?id=12205) | 8 (0.2%) | RenzoDB | 2026-12-21 |
| (25,4,4,6) | 1,698 | [1,700](https://www.coveringrepository.com/history.aspx?id=6994) | 2 (0.1%) | Bluskov, Jan de Heer | 2023-05-04 |
| (27,6,5,7) | 2,119 | [2,120](https://www.coveringrepository.com/history.aspx?id=17333) | 1 (0.0%) | rené cadière | 2026-12-05 |

## Validity

Same checker as the last batch (`check_lottery.cpp`), where it matched brute force on 400 random small designs. Two internal methods had to agree on every file. Ticket count, size, repeats and point range were checked too. See `checker_output.txt`.

## Novelty

- **Live sizes:** all 62 history pages were read for this batch, including the ones last read at 12:11 UTC. Each page's parameters were matched. All 62 agree with the "listed" column in `manifest.tsv`.
- **Constructions:** `dp.cpp` applied adding and deleting a point, sums, point splits and product partitions to about 12,000 published sizes, updated with the live ones. None explains any gain. The only improvement on a listed size is (29,5,5,7), 14,247 instead of 14,357. Ours is 14,096. For (v,6,5,6) no construction from published sizes beats the listed values.
- **Public code:** the seven most active repositories were refreshed at 14:18 UTC. Nothing smaller.

## Limits

- Site sizes were quoted by a page-reading tool. Most were read once for this batch.
- Eight leads are under 1%, listed at the bottom of the table. (27,6,5,7) leads by 1, (25,4,4,6) by 2.
- Li and van Rees's printed lotto tables (2002) could not be opened. They could only matter for the small cases with v up to about 20.
- The public copies of some inputs to `dp.cpp` date from October, so newer building blocks could lower its results slightly. The gap for the four main results is 12% to 18%.
- Private designs, paid wheels and unopened Zenodo files cannot be ruled out.

## What would change this

A draw that no ticket covers, or a public design of equal or smaller size. Re-read each history page just before any submission.
