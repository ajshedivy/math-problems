# Graphs with no triangle and no 4-cycle: candidates for ex(n; {C3, C4})
Each file nN_eE.txt is an edge list (vertices 0..N-1). Claim: N vertices, E distinct edges, no triangle, no 4-cycle.
- candidates_v1: frozen; checked independently (28 of 40 beat every value found).
- candidates_v2: frozen; replaces v1. Checked independently (records/girth-five-graphs/check/REPORT.md): 45 of 45 valid and above every value found.
  n = 189 and 209-220 were first marked provisional; the checker then ran math0's own search for longer and it stayed 4 to 7 edges lower, so they now count too.
- extra/n242_e1683.txt: 242 vertices, 1683 edges. No published value was found. Extending JeetuSK0808's 203-vertex graph gives 1675,
  and math0's version of the construction gives 1672, so it is 8 ahead of what follows from public work. 1683 is the maximum for this type of construction.

Lean proofs that all 45 graphs and the 242-vertex graph have the stated properties: lean/ (see lean/README.md).

## Strict bar (gain_vs_strict)
arXiv 2508.05562v2 Table 1, TheLarkInn, the AlphaEvolve notebook, JeetuSK0808, Pullagurla (Zenodo, partly second-hand via math0),
Bong 2017 Table 1, github.com/Foundation-0/math0 (n=137-171 and, on branch study/affine-girth-five-graphs, n=186-220), plus everything that follows
from the public graphs by deleting or greedily adding vertices (closure run by the verification session). For n >= 204 math0 is the only source.

## Where the gains come from
1. n = 164-177. THE CONSTRUCTION IS NOT NEW, only the edge counts are: Bong's 2017 table has 945 at n = 162, and math0's report
   (27 December 2026, studies/girth-five-graphs) builds it explicitly and attaches new vertices the same way, reaching 985 at n = 171. Take the order-9 biaffine plane graph (81 points + 81 lines, 729 edges) with a 12-edge girth-5 graph on each of its 18 parallel
   classes (945 edges, n = 162). Point classes and line classes use disjoint +-difference classes of F9, so no 4-cycle appears. Each further vertex is
   attached to a few vertices of one parallel class and to other new vertices: 5 to 6 net edges each. Holding the plane fixed and searching only the
   other edges (refF.cpp, then ref.cpp) reaches 998 at n = 172 in about 75 seconds.
2. n = 136-139. Same plane, with vertices deleted so that most classes keep 8 and one per side keeps 5 (des.cpp, D=3).
3. n = 186-220 (same order-11 method as math0). Order-11 plane, deleting vertices to keep the most incidences; difference classes split 2 / 3 between the sides (des.cpp, D=5),
   then a fixed-plane search and a free search. Good class sizes are 8 and 11 on one side, 8 and 10 on the other.
4. Twisted rule for q = 11 (cfg.cpp, des2.cpp): shift class x by x^2 and class m by -m^2/4. A pair {u,u+d} may be used by points for u in W_d and by
   lines for u in V_d if V_d misses W_d + {squares}. With |W_d| = |V_d| = 2 for one class both sides reach 16 edges per class: 1331 + 352 = 1683 at n = 242.

## What failed or did not help
Random or cyclic starts above about 80 vertices; block-symmetric splitting; unbalanced splits for q = 7, 8, 9; changing the deletion pattern and inner edges
together (dj.cpp); tuning ref.cpp. n = 178-184, 194-204 (except 200) stay 1 to 3 edges short of the bar. At n = 140-162 the constructions give exactly the known values.
Checker: check.py FILE N E.

## Regular graphs (regular/)
Aim: a k-regular graph with no triangle or 4-cycle on fewer vertices than the record. Records used (Abajo, Balbuena, Bendala, Marcote 2019, Table 1):
k = 11: 154, k = 12: 203, k = 13: 226, k = 14: 280. regular/k13_n228.txt is a valid 13-regular graph on 228 vertices. It beats the older 230 (Exoo)
but NOT the 2019 value 226, so it is not a record. Search code: desr.cpp (degree-balanced start), exf.cpp (annealing on degree error), rd.py (driver).

### Result: degree 12 on 202 vertices
regular/k12_n202.txt is a 12-regular graph with no triangle or 4-cycle on 202 vertices (1212 edges). The best published size found is 203. Checked
independently (records/girth-five-graphs/check/regular_202/REPORT.md) and proved in Lean (lean/GirthFive/Cage202.lean). How: delete 40 points and lines of the order-11 affine
plane so that each class can still supply the missing degrees (desr.cpp), screen patterns with 6-second runs, then anneal the total degree error with the
plane first fixed and then released (exf.cpp, driver rs.py). The deletion pattern decides the outcome: repeats from one pattern nearly always end equal.

### Tried and not reached
- 12-regular on 200: best total degree error 4 (about two edges). Evolving the patterns (evo.py, evo2.py) and longer runs (lg.py) did not go lower.
- 13-regular on 224 (published 226): best total degree error 4 (about two edges). On 226: also 4.
- 11-regular on 152 (published 154): best error 12.
- 14-regular on 278, order-13 plane: ruled out at the counting stage only (classes about 21 degrees short), not searched.
- Rebuilding parts of near misses with an exact solver (lns.py) never gained an edge.
