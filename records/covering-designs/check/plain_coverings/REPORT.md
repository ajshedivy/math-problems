# Independent check of C(36,5,3) ≤ 782 and C(21,6,5) ≤ 3,787

All times UTC, 30 December 2026 unless stated. The other session's code, log and notes on the method were not used for the validity check.

## Verdicts

| Design | Valid? | New? |
|---|---|---|
| C(36,5,3) ≤ 782 | **Yes** | **Open. 21 below the live table, but A. Zilm published a C(36,5,3) cover on 25 December whose size could not be read** |
| C(21,6,5) ≤ 3,787 | **Yes** | **Nothing smaller or equal found.** Best public size found is 3,798, in two places |

## 1. Validity

`check_cover.py` was written from scratch. It uses two methods that must agree: intersecting block-incidence bitmasks for every t-subset, and listing every t-subset of every block.

| File | SHA-256 (start) | Blocks | Distinct | Block size | Points | t-subsets | Uncovered |
|---|---|---:|---:|---:|---|---:|---:|
| C_36_5_3_782.txt | c90eff389a1d | 782 | 782 | 5 | 1..36 | 7,140 | 0 |
| C_21_6_5_3787.txt | 4709a8432ba9 | 3,787 | 3,787 | 6 | 1..21 | 20,349 | 0 |

- Accepted, as they should be: Fano plane (7 blocks), S(5,6,12) (132), S(5,8,24) (759), all 6-subsets of 9 points.
- Rejected, as they should be: missing block, wrong count, one changed point, point 0, point v+1, repeated point, short block.
- 20 random one-point changes to each design were all rejected.
- Deleting any single block of the 782 breaks it. For the 3,787, only every 37th block was tried (103 blocks); each deletion broke it.

Full output: `checker_output.txt`.

## 2. Novelty: readings

| Source | Read at | C(36,5,3) | C(21,6,5) |
|---|---|---:|---:|
| Covering Repository (v,k,t) archive, www.coveringrepository.com/download_archive_vkt.aspx | about 08:32, response carried no "stored copy" mark | 803 | 3,798 |
| Same archive without "www" | stored copy of 29 Dec 20:51 | 803 | 3,798 |
| C. Pyo, 107 bounds, Zenodo 25678512, `records.csv` | about 08:33 | not included (v is 16 to 35) | **3,798** |
| D. Ayuso, GitHub covering-designs-genesis, commit 7eec4cb of 23 Dec | 08:30 | not included | 3,834 |
| V. Korol v2, Zenodo 25654452, landing page | stored copy of 27 Dec 00:32 | no size; says Zilm published the same or smaller size | not mentioned on page |
| A. Zilm, Zenodo 25625788, 25 Dec | landing page and DOI tried 08:31 to 08:34, all failed (fetch limit or server error); DataCite summary read about 08:33 | **size unknown**; Korol says Zilm has one | unknown |
| V3R1T4S pull request 600, October | stored copy of 22 Dec | 812 | - |
| codeNinja62 copy of La Jolla data | 08:33 | 821 | - |

- Pyo's 3,798 was made from Ayuso's 3,834 cover and van Staden's search program. It equals the live table value, so 3,787 is 11 below both.
- 10.5281/zenodo.24119701 is the frozen La Jolla table, not a new paper. Its page was not opened here.
- Simple combination bounds from the live table do not help: C(35,5,3) + C(35,4,2) = 707 + 105 = 812, and C(20,6,5) + C(20,5,4) = 2,776 + 1,061 = 3,837.
- 23 public GitHub repositories were cloned and searched by file name and by text for both parameter sets: Ayuso, Bizzio, 113121101, mobluehq, JackYBT, Farahani, Lastoneparis, keyolk, verifyhash, V3R1T4S, math0, tns-research, origami-65537, RO-BURa, leaps-in-bounds, Morello, Unal, viftode4, van Staden, yuanminjie1, thebrockchain, codeNinja62 and numaro-tech. None has a smaller size.

## 3. Limits

- WebFetch reports page contents through a model. Rows are its quotations, not raw bytes. The Covering Repository rows agreed in three separate reads.
- The repository's per-parameter pages (k=5,t=3 and k=6,t=5) failed to load, so the holder and date of the current values are unknown.
- V. Korol's `records.csv` and zip files were not read, so any C(21,6,5) or C(36,5,3) size in them is unknown here. Both predate the live reading, but authors do not always submit to the repository.
- Text search can miss a cover in a file that does not name its parameters. Private and unsubmitted results cannot be checked.

## 4. What would change these verdicts

- Validity: an uncovered t-subset in either file. Both methods would have to be wrong in the same way.
- C(36,5,3): any public cover with 782 or fewer blocks, first of all in Zilm's or Korol's files.
- C(21,6,5): any public cover with 3,787 or fewer blocks. Korol's data is the main unread place.
- The table changes daily. Re-read it immediately before any submission.

## 5. Update, 09:24 UTC

- Live table read again, no "stored copy" mark: still 803 and 3,798.
- Zilm's record and Korol's README were tried again at 08:47 and 09:24. Both times the fetch service's limit on Zenodo blocked them. C(36,5,3) novelty stays open.
- The other session has since saved `C_21_6_5_3786.txt` (SHA-256 start 3b331b0d013a). It was checked with the same program: 3,786 distinct blocks, 0 of 20,349 subsets uncovered, valid. The C(21,6,5) novelty finding applies to it equally.

## 6. Final update, about 10:56 UTC

- Live table read again: still 803 and 3,798.
- Korol's README opened: it does not mention C(36,5,3), C(21,6,5) or Zilm. Korol's size list (`records.csv`, probably inside the zip files) is still unread.
- Zilm's record was blocked again by the fetch service's limit. This was the last planned try. **C(36,5,3) ≤ 782 is valid, but its novelty stays open** until someone reads the size in https://zenodo.org/records/25625788. 783 or more there clears that source; 782 or fewer ends the claim.

## 7. Added from another session's reading, 10:57 UTC (not read by this checker)

- Zilm's landing page (25625788) loaded for that session. It says there are 21 covers smaller than the La Jolla sizes but does not list them. They are in `covering-designs-2026-12-24.zip` (1.7 MB), which was not opened. So the page alone will not settle C(36,5,3); the zip must be opened.
- Korol's page (stored copy of 27 December) says Zilm's C(36,5,3) cover has the same or smaller size than Korol's. This matches the reading in section 2.
- Korol's record covers 3,708 cells (t 2 to 8, v below 100, k up to 25), so it could include C(21,6,5). The page does not mention that cell.
- A rival C(36,5,3) cover exists and its size is unknown. That claim stays open.
