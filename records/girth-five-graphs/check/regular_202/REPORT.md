# Check of the 12-regular girth-5 graph on 202 vertices
30 December 2026. Input: `records/girth-five-graphs/graphs/k12_n202.txt`, not changed.

## Result
- **Valid.** 202 vertices, 1212 distinct edges, every degree 12, girth exactly 5. Checked with the two-method checker from `../`.
- **No published 12-regular girth-5 graph on 202 or fewer vertices was found.** The best found is 203, so this improves it by one.
- This is a search result, not proof of priority.

| Degree | Best published order found | Proved lower bound | The session's target |
|---|---|---|---|
| 12 | 203 | 149 | 202 done; trying 200 |
| 13 | 226 | 174 | trying 224 |

## Evidence
| Source | What it says |
|---|---|
| Leaps in Bounds (leapsinbounds.org), read today; repository last changed 30 December 2026 | Degree 12: 203. Degree 13: 226. Both have a checked graph on file. No pending claim is listed |
| Its latest 400 pull requests (686-1087), certificate file names | Nothing better than 203 or 226 |
| House of Graphs cage table | The page needs JavaScript, so I could not read it. math0's source notes record 203 and 226 there on 27 December 2026 |
| Exoo's page | Not opened. Leaps in Bounds took its 203 graph from it |
| "Regular graphs of girth 5 from elliptic semiplanes of type C" (2021) | Most of the text was readable. Its theorems need q = 2^(2s) or 2^(2s+1) with s >= 3, so q is at least 64. That is far above degree 12 or 13. Its final tables were not readable |
| arXiv 2511.07247v2, "New small regular graphs of given girth" (July 2026) | Its general girth-5 table stops at degree 6; no degree 12 or 13 entry |
| arXiv 2508.05562v2 (September 2026) | Uses the 203-vertex graph as its start graph; no 12-regular graph on fewer vertices reported |
| TheLarkInn/biregular-cage-records (December 2026) | Graphs with two different degrees, so a separate problem |
| Web searches for GitHub, Zenodo and arXiv claims | Nothing for degree 12 below 203 or degree 13 below 226 |

## Credit for 203
Exoo is the usual credit. Leaps in Bounds dates the value to Royle's cages web page, archived 23 April 2002, so 203 has probably stood for over 24 years. For 226 the credit is Abajo, Balbuena, Bendala and Marcote (2019).

## Not checked
House of Graphs and Exoo's page directly; the 2019 paper's Table 1 (its page would not open); the 2021 paper's final tables; unpublished graphs. Asking Exoo or the 2019 authors would be the strongest remaining test; it has not been done.

## What would change this
Any posted 12-regular girth-5 graph on 202 or fewer vertices.
