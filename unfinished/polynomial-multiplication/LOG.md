# Algorithms session: log (fewer-operations records)

Target area: bilinear complexity (number of multiplications) of FULL polynomial products P_n
(two n-term polys, all 2n-1 coefficients) over F2 and F3. Records: see records_polymult.md.
F2: P8 26, P9 30, P10 35, P11 39 (2007-2009 CRT constructions). F3: 4n-9 for 7<=n<=18 (Cenk-Ozbudak 2008).

## Code (code/)
- flip.cpp: flip-graph random walk over GF(2)/GF(3) with plus transitions and restarts; reads any 3-tensor
  file and an optional starting scheme (env INIT). Build: g++ -O2 -march=native -o flip2 flip.cpp
- crt.py / mk_crt.py: builds CRT bilinear schemes (place at infinity + coprime moduli), pieces found by flip2.
  Reproduces the published F2 values 26, 30, 35, 39, 44 for P8..P12.
- check_scheme.py: independent checker (no shared code): exact tensor identity + exhaustive/random evaluation.

## What failed (07:30-09:40 UTC)
- Span-cover simulated annealing (choose r rank-one matrices whose span contains the Hankel matrices): could not
  even reach P5=13 over F2. Landscape too flat. Dropped.
- Flip graph from schoolbook: reproduces P5=13, P6=17, P7=22 over F2 (some seeds), but P8 runs stalled at 36-48.
- Flip graph over F3 from schoolbook: very slow reductions (P7 stuck ~40).
- Flip graph for GF(2^7) multiplication: reaches 26 in 20 s vs record 22.
- Flip walks started from the CRT record schemes (P8, P9 over F2; P7, P8 over F3): no moves below the record.
  CRT schemes share almost no vectors, so the walk is nearly frozen. Dropped (10:30 UTC).

## What works (from 10:40 UTC)
- ts.cpp: tabu search over SYMMETRIC algorithms. A symmetric algorithm with r products is a set S of r
  projective points u (products (u.a)(u.b)) such that every Hankel matrix H_k lies in span{u u^T}; the
  output weights then follow by linear algebra (sym2triples.py). Objective = number of Hankel directions not
  covered; full neighbourhood (swap one point), tabu tenure ~10-20, perturb after 2000 non-improving steps.
- It reproduces records in minutes: F2 P6=17 (25 s), P7=22 (17 s), P8=26 (164 s); F3 P6=15 (13 s), P7=19 (145 s).
- runloop.sh restarts with new seeds every 30 min; a found scheme is copied to schemes/.
- Running since 10:50 UTC: F2 P8 r25, F2 P9 r29, F3 P7 r18, F3 P8 r22.
- 11:10-12:40 UTC: ts2 (faster tabu) below-record runs, ~30-60 CPU-min each: F2 P8 r25, F2 P9 r29, F3 P7 r18,
  F3 P8 r22 all stall at defect 1 (one Hankel direction uncovered). F3 P9/P10 from random starts stall at defect 8/13
  (cannot even reach the record there). F2 P10 record 35 not reproduced from random starts in 15 min.
- ts3 (breakout weights on Hankel slices): worse than ts2. Dropped.
- 12:50: field multiplication targets (MOD option): reproduces mu2(4..7)=9,13,15,22 quickly. Running mu3(6) r14
  (open, [14,15]), mu2(8) at the record 24 (not yet reproduced), mu2(7) r21 (open, [19,22]) stalled at defect 1 for 15 min.
- 13:20: symcrt.py builds SYMMETRIC CRT schemes (pieces from ts2m) -> exact record schemes F2 P10 35, P11 39, P12 44;
  F3 P9 27, P10 31. ts2s seeds the tabu search with these points at record-1.
- NOTE: clock times above after 09:40 were my estimates and run ~2.5 h fast; real time at this entry is 11:05 UTC.
- 11:05: nonsymmetric mode (NONSYM=1: candidates are all pairs (u,v)), seeded from symmetric record schemes.
  Nonsym from random start cannot reproduce P6=17 in 3 min, so it is only used next to a known record.
  Running: F2 P8 r25 (nonsym), mu3(6) r14 (nonsym), mu2(7) r21 (nonsym), seeded F2 P10-P13 at record-1 (sym).
  Stopped: mu2(8) (record 24 never reproduced symmetrically), F3 P9/P10 seeded (defect 1 after 20 min each).
- 11:15-12:30 UTC: GF(4) version (ts4.cpp, gf4target.py, independent check_gf4.py). Reproduces mu4(5)=11, mu4(6)=14
  in seconds and F4 P7 = 17 (Kaminski-Bshouty record) in ~10 min. mu4(7) record 17 not reproduced symmetrically
  (defect 3). F4 P7 at 16 and F4 P8 at 19: stall at defect 1-2.
- Nonsymmetric mode seeded at the symmetric record: F2 P8 r25, mu3(6) r14, mu2(7) r21 all stall at defect 1.
- Seeded symmetric CRT for F2 P12-P16 (exact CO 2009 values 44, 48, 53, 57, 63 reproduced): one below stalls at defect 1.
- 12:30: tried open cyclic/negacyclic intervals (Scientist42 Dec 2026 table):
  F2 C10 in [24,27]: local factor F2[x]/((x^4+x+1)^2) found at 24 (= current 27 with T2=3); 23 stalls at defect 1.
  F3 C7 at 15 ([15,16]) defect 1; F3 C8- at 17 ([17,18]) defect 3; F3 C10/C11 too large for full-neighbourhood tabu.
