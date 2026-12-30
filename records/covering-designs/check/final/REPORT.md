# Covering designs: independent check of the final results

**Latest (30 December 2026, 11:50 AM to 12:00 PM Chicago time): the 6/49 design now has 111,100 tickets, against a published 142,351, which is 22.0% fewer. It is valid and its Lean proof compiles on an official Lean release.** This replaces the 117,352 and 117,448 designs described further down.

## Newest designs (batch5 and batch5_late)

- **Valid:** all 24 files in batch5 and all 3 in batch5_late (`batch5_checker.txt`). The separate Python program agrees on every one of type (v,6,5,6) (`batch5_second_checker_v656.txt`).
- **Smaller than the live site:** all of them. I read the page of each design between 11:50 and 11:54 AM Chicago time. Every listed size in the manifest was right.
- **Standard constructions:** none of the usual ways of combining published designs does as well as any of the 24 (`batch5_constructions.txt`). For 54 to 64 numbers my table of published sizes is thin, so that test is weaker there.
- **Lean, 111,100 tickets:** all files compile on official Lean 4.38.0-rc2, with only propext, Classical.choice and Quot.sound. No sorry, no native_decide, no added axiom. The statement says there are 111,100 tickets, each has 6 of the 49 numbers, and every draw of 6 shares at least 5 with some ticket. My own restatement follows from it (`lean_check/CheckK49b.lean`). The tickets inside the proof are the same set as the ticket file.
- **Kernel replay of the 111,100 proof:** passed. Lean's separate checking tool, leanchecker, accepted it from an exported copy in 707 seconds.

## Where everything stands

`current_best_sizes.tsv` lists the best size for each of the 92 lottery designs that are ahead of the live site, with links. Eleven leads are under 1%. (29,7,5,6) is left out because it is already beaten. The two plain coverings, C(21,6,5) and C(36,5,3), are below.

# Earlier check

Checked 30 December 2026, 10:28 to 10:50 AM Chicago time.

## Result

| Design | Size | Best public size read | Valid (own checker) | Lean proof rebuilt |
|---|---:|---:|---|---|
| 6/49 lottery, match 5 of 6 | 117,448 | 142,351 (10:38 AM) | yes, two programs | yes, plus kernel replay |
| 6/49 lottery, match 5 of 6 | 117,352 | 142,351 (10:38 AM) | yes, two programs | not in Lean |
| C(21,6,5) | 3,786 | 3,798 (earlier report) | yes (earlier report) | yes, plus kernel replay |
| C(36,5,3) | 782 | 803 (10:32 AM) | yes (earlier report) | yes, plus kernel replay |

I could not break any of these. Whether 782 for C(36,5,3) is new is still open, see below.

## Lean

- **Release used:** Lean 4.38.0-rc2, commit f0762daa887268d43a6198ba4c4eed7f8e3ad59b, from the official Linux download (sha256 b812fbdacc61221f732a61f451e5a67a334e271a634272d4fca2f537a2e4f84a). It is a release candidate. I could not load the release page to compare the hash with a published one.
- **Build:** every file compiled without an error. See `lean_check/build_log.txt`. The two "exit 1" lines for C21_6_5 and C36_5_3 there were my own path mistake; run from the right folder, both compiled.
- **Shortcuts:** no sorry, no native_decide, no added axiom, no unsafe code in the sources.
- **Axioms:** propext, Classical.choice and Quot.sound, Lean's three standard ones, and nothing else.
- **Statements:** they say the size, that every block is a valid set of the right size, and that every possible draw (or t-set) is covered. I restated each without the author's helper function and proved the restatement from the original (`Check21.lean`, `Check36.lean`, `CheckK49.lean`).
- **Same design:** the blocks inside each proof equal the published ticket file as a set.
- **Kernel replay:** Lean's separate checking tool, leanchecker, accepted all three proofs from exported copies. The 6/49 replay took 700 seconds.
- **Not proved by Lean:** that a size is new, or the smallest possible.

## Two 6/49 ticket files

Both were tested against all 13,983,816 possible draws by my C++ program and by a separate Python program. Nothing was missed. Output and file hashes are in `checker_output.txt`.

## Sources tried again

- **Zilm** (zenodo.org/records/25625788): the record page loaded and does not give a size for C(36,5,3). The 1.7 MB zip that would answer it did not load in any of 5 tries, because the fetch service's limit for Zenodo was reached.
- **Korol** (10.5281/zenodo.25654452): the page says Zilm has a C(36,5,3) cover "of the same or smaller size" than Korol's. It lists two large zips and a README, and no separate records.csv. An earlier version (records/25539694), said to have that file, did not load in 3 tries.

## What would change my mind

- A size of 782 or less for C(36,5,3) in Zilm's or Korol's files would end that claim to a record.
- A 6/49 design with fewer than 117,352 tickets published somewhere I have not looked. I read the live repository page and the sources listed in the earlier batch reports.

## Final batch: 81 lottery designs (batch4)

- **Valid:** all 81. My C++ program tested every possible draw for each one, and every size matches its file name (`final_batch_checker.txt`). The separate Python program agreed on the 27 designs of type (v,6,5,6) (`final_batch_second_checker_v656.txt`).
- **Smaller than the live site:** 80 of 81. I read all 81 pages between 10:38 and 10:47 AM Chicago time, and each page showed the right parameters. Sizes and links are in `final_batch_sizes.tsv`.
- **Already beaten, 1:** (29,7,5,6). Ours is 2,796; René Cadière posted 2,677 on 7 December 2026. The manifest used the 16 November table.
- **Smaller lead than the manifest says, 1:** (28,7,5,6). Ours is 2,136 against a live 2,178, not 2,272, so the lead is 1.9%.
- **Leads under 1%, 10:** (30,7,6,8), (28,5,5,7), (29,6,5,7), (27,4,4,6), (22,5,5,7), (32,6,5,7), (28,4,4,6), (23,5,5,7), (25,4,4,6), (27,6,5,7). The last leads by 1 ticket. These could fall any day.
- **Standard constructions:** none of the usual ways of combining published designs reaches any of the 80 (`final_batch_constructions.txt`).
- **Public code:** 23 of the 24 public repositories I follow had not changed since I copied them, and the other's changes are not about these designs. An automatic search of the five with lottery tables, plus the La Jolla data, found nothing smaller. Fetched at 10:46 AM.
- **Not covered:** private or paid designs, and Zenodo files I could not open.
