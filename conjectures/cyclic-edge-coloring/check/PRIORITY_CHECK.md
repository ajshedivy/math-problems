# Did anyone prove Conjectures 40 and 41 before us?
30 Dec 2026, about 16:20 UTC. Searched and read by AI through web tools, not by a person.

## Answer
No earlier proof found, and the field's own later papers point to the statements still being open. This is strong evidence, not certainty.

**Best evidence.** Petrosyan, who made the conjectures, gave a talk "On cyclic interval colorings of graphs" at the International Conference Algebra, Logic and their Applications (Armenia, 13-19 October 2024; [abstract volume](https://gavrylkiv.cnu.edu.ua/wp-content/uploads/sites/188/2024/11/conference__armenia2024.pdf), p. 81). Its only upper bound on W_c is for outerplanar graphs with max degree D >= 3: W_c(G) <= |V|+D-3. That is a special case still carrying the degree term the conjectures would remove. The abstract does not mention the conjectures.

**Why it may have been missed.** The 2016 follow-up (arXiv:1611.07011, Lemma 2.5) already cuts a cyclic colouring open into an ordinary one, but uses one period, so it pays for every split vertex. Our proof uses N periods and lets N grow, so that cost vanishes. The new step is small and close to known work: describe it that way to a specialist.

## The 2016 paper itself
- Conjectures 40 and 41 came back word for word the same on two separate reads, hours apart, of the arXiv PDF's text, and arXiv:1611.07011 restates both. The definitions of an interval cyclic t-colouring, of W_c, and "finite, undirected, and have no loops or multiple edges" were also quoted from the arXiv text (ar5iv). All match what was proved.
- These reads were of text converted from the PDF; the PDF pages were not viewed. arXiv has one version only (2 Nov 2014).
- Journal version: NOT read. ScienceDirect, ACM and ResearchGate refused; the Armenian library record has the abstract only. The 2018 follow-up by one of its authors cites the journal version and gives the same two conjectures, so a changed statement is unlikely.

## Papers citing the 2016 paper
OpenAlex lists 7. Semantic Scholar's 9 are the same 7 plus two duplicate records. So nothing is unidentified.
| Paper | Read | Finding |
|---|---|---|
| Casselgren, Khachatrian, Petrosyan, number of colours (1611.07011; accepted version on DiVA) | yes | states both as open; proves special cases |
| Asratian, Casselgren, Petrosyan, JGT 2018 (1606.09389) | yes | does not state or settle them |
| Asratian, Casselgren, Petrosyan, Cyclic deficiency (1711.04292) | yes | only quotes the diameter bound |
| Petrosyan, Khachatrian, Deficiency (1608.00904) | yes | cites it for one colouring of K_n |
| Avesani, Bonisoli, Mazzuoccolo, Palette index (1801.01336) | yes | passing citation |
| Wang, Zhao, Simple cycles (OJDM 2016) | yes | passing citation; cycles only |
| Casselgren, Petrosyan, Toft, (3,5)-biregular (DM 2017) | abstract only | existence of colourings, not the maximum; predates the 2018 paper that calls the conjectures open |

## Papers citing the two follow-ups
- Of 1611.07011: OpenAlex shows 6 (its counter says 7; Semantic Scholar refused). Checked: 1805.00260, 1912.01546, 2409.18088, Hambardzumyan-Muradyan (DM 2024, publisher page), Petrosyan-Muradyan (Proc. YSU 2024). None treats the conjectures. Not opened: a 2018 paper on graph folding and radio frequencies.
- Of JGT 2018 (11 listed): also 2106.03531 (cyclic colourings, but not W_c) and 2609.15873 (Sept 2026, Casselgren-Petrosyan; no W_c). Judged by title only: 2106.13985, four 2026 Zenodo items on palette index and biregular graphs, and Kubiak's chapter "Compact Scheduling of Open Shops" (Springer refused).

## Theses, other names, other languages
- Khachatrian's PhD thesis (Yerevan 2017, source text-searched) and Foster's master's thesis (UCF 2016): neither treats the conjectures. No thesis by Mkhitaryan was found.
- Petrosyan's publication pages at Yerevan State University and the Russian-Armenian University: the 2024 talk was the only unknown item on this topic. The YSU web list showed its first page only.
- "Compact circular/cyclic" colouring and scheduling: Dereniowski-Nadolski (DMTCS 2008) and Altinakar-Caporossi-Hertz (2009) read; no bound by number of vertices. Nadolski's 2008 "Compact cyclic edge-colorings" could not be opened, but it predates the conjectures, and their authors cite its results.
- Axenovich-Zheng (2205.05947) and Lin's Takagi-function paper (2612.05310, Dec 2026): ordinary interval colourings only.
- Armenian and Russian searches found nothing relevant. Web search covers these languages poorly.

## Recent AI claims
- GitHub code, issues, pull requests and commits: no claim on either conjecture. kolinhuang0427/open-math-results (last commit 29 Dec, 22:00 Pacific) still claims only Problem 6 of the paper. KenWuqianghao/kenwu-lab (14 Dec) disproves the separate cyclic-deficiency conjecture.
- T. B. Hughes (Hexagon, Zenodo) is active in this exact area and disproved the same cyclic-deficiency conjecture. That list of 92 works was readable only in part: about 40 titles, none on this.
- Zenodo: web search only; the site rate-limited every direct read. MathDB: no page found.

## What remains open
1. Journal version unread.
2. The (3,5)-biregular paper's body, Kubiak's chapter and Nadolski's 2008 paper unread.
3. About half of Hughes's titles, Zenodo's own search and MathDB not seen.
4. Unpublished knowledge: referee remarks, talks, folklore. Only the authors could settle this.
Item 4 is the main remaining risk. The field is active, so repeat the GitHub, Zenodo and Hexagon search just before any announcement.

## Added 17:20 UTC
isitsolved.com searched as far as it allows: no claim on either conjecture. Details, and the check of the new K_n and K_{m,n} values, are in STRENGTHENED_CHECK.md.
