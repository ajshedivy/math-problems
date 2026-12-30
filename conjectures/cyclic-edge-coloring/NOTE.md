# Two bounds of Petrosyan and Mkhitaryan on interval cyclic edge-colourings

30 December 2026.

**This proof was found, written and checked by AI (Claude). No human mathematician has reviewed it.** Both conjectures, the stronger bound in part 2 of the theorem, and the exact values for complete and complete bipartite graphs below are also proved in Lean 4 (file `Cyc.lean`). "A separate AI session" below always means another session of the same AI, so it is not an independent reviewer in the usual sense.

## The conjectures

P. A. Petrosyan and S. T. Mkhitaryan, *Interval cyclic edge-colorings of graphs*, Discrete Math. 339 (2016) 1848–1860, [arXiv:1411.0290](https://arxiv.org/abs/1411.0290).

> **Conjecture 40.** If G is a connected triangle-free graph and G ∈ 𝔑_c, then W_c(G) ≤ |V(G)|.
>
> **Conjecture 41.** If G is a connected graph with at least two vertices and G ∈ 𝔑_c, then W_c(G) ≤ 2|V(G)| − 3.

Graphs are finite and simple. An *interval cyclic t-colouring* is a proper edge-colouring with colours 1,…,t, all of them used, in which the colours at each vertex v are d(v) consecutive colours modulo t. 𝔑_c is the class of graphs that have one for some t, and W_c(G) is the largest such t. Casselgren, Khachatrian and Petrosyan ([arXiv:1611.07011](https://arxiv.org/abs/1611.07011)) restate both as their Conjecture 1.1 and prove special cases (maximum degree at most 4 for the first and at most 3 for the second).

## The result

**Theorem.** Let G have n vertices and maximum degree D, and an interval cyclic t-colouring.

1. If G is triangle-free, then t ≤ n.
2. If D ≥ 2, then t ≤ 2n(D−1)/D.

So both conjectures are true. For Conjecture 41 with n ≥ 3 we have 2 ≤ D ≤ n−1, so t ≤ 2n(n−2)/(n−1) = 2n − 2 − 2/(n−1) < 2n − 2. For n = 2, t = 1. Connectedness is needed only to guarantee D ≥ 2 when n ≥ 3; without it, D = 1 gives t ≤ n/2.

**New exact values.** The bounds settle parts of two open problems of the same paper:

- W_c(K_{m,n}) = m + n for all m, n ≥ 2 (part of Problem 4). This follows at once from Conjecture 40 and the lower bound in Corollary 30 of the paper, so it is not a separate discovery.
- W_c(K_n) = 2n − 3 whenever n is a multiple of 6 (part of Problem 3). We found no earlier colouring of this kind for n ≥ 12. The case n = 6 is the paper's own example.

So Conjecture 41 cannot be improved for infinitely many n.

**Idea.** Unroll the cyclic colouring to an infinite cover of G on which the colours are integers. A strip of N periods has about nN vertices and uses Nt colours. Apply a bound for ordinary interval colourings to the strip and let N grow. The boundary error disappears in the limit. Cutting a cyclic colouring open into an ordinary one is not new: Lemma 2.5 of arXiv:1611.07011 does it with one period, and pays for every vertex that is split. Using many periods is the new step.

## Step 1: a lemma for integer colourings

**Lemma.** Let H be a finite connected simple graph with a proper edge-colouring by integers in which the colours at each vertex are consecutive. Let L ≥ 1 be the number of colours used. Because H is connected these are lo, lo+1, …, hi with hi = lo+L−1.

- (a) If H is triangle-free, L ≤ |V(H)| − 1.
- (b) In general there is k ≥ 1 with L ≤ 2|V(H)| − k − 1 and L − 1 ≤ (k−1)(D(H)−1).

Part (a) is a known theorem of Asratian and Kamalian (1987; *Investigation on interval edge-colorings of graphs*, J. Combin. Theory Ser. B 62 (1994)), quoted as Theorem 1.2 in arXiv:1611.07011. It is proved here only to be self-contained.

*Proof.* Consider paths v₀v₁…v_k, with c_i the colour of v_{i−1}v_i, such that c₁ = lo and c_k = hi. Take k as small as possible, and then (c₁,…,c_k) lexicographically least. Two consecutive path edges share a vertex v_i, so c_{i+1} − c_i ≤ d(v_i) − 1. Summing gives L − 1 ≤ (k−1)(D(H)−1).

Let x be a colour in [lo, hi] that is not on the path. Choose i = i(x) with 1 ≤ i ≤ k−1 and c_i < x < c_{i+1}. Colour x occurs at v_i, on an edge v_i u_x, which is not a path edge.

*Case 1: u_x = v_j is on the path.* Then |i−j| ≥ 2.
- If 1 ≤ j ≤ k−1, the chord shortens the path and keeps both end edges. This is impossible.
- If j = 0 and i ≥ 3, the path v₁v₀v_i…v_k is shorter. Impossible.
- If j = k and i ≤ k−3, the path v₀…v_i v_k v_{k−1} is shorter. Impossible.
- If j = k and i = k−2, that same path has length k and colours c₁,…,c_{k−2}, x, hi with x < c_{k−1}. This contradicts the lexicographic choice.
- The case j = 0, i = 2 remains. It concerns the single edge v₀v₂, so at most one colour x, and it needs the triangle v₀v₁v₂.

*Case 2: u_x = u_y = w is off the path and x ≠ y.* Then i(x) ≠ i(y), since v_i w is one edge. Say i = i(x) < i' = i(y).
- If i' − i ≥ 3, going v_i w v_{i'} shortens the path.
- If i' = i+2, replacing v_{i+1} by w keeps the length and both end edges, keeps c₁,…,c_i, and lowers c_{i+1} to x. This contradicts the lexicographic choice.
- So i' = i+1, and v_i v_{i+1} w is a triangle.

Hence each w off the path is u_x for at most two colours x, and for at most one if H is triangle-free. At least L − k colours are off the path, and |V(H)| − k − 1 vertices are. In the triangle-free case L − k ≤ |V(H)| − k − 1. In general L − k ≤ 2(|V(H)| − k − 1) + 1. ∎

## Step 2: the cover

Drop isolated vertices. For each vertex v pick an integer a_v such that the colours at v are the residues of a_v, …, a_v + d(v) − 1. (Here d(v) ≤ t; if d(v) = t, any a_v works.) Define a graph Ĝ with vertices (v, m), m ∈ ℤ, and intervals I(v,m) = [a_v + mt, a_v + mt + d(v) − 1].

For fixed v these intervals are disjoint, and an integer C lies in one of them exactly when C mod t occurs at v. For each edge uv of colour c and each integer C ≡ c (mod t), join the unique (u,m) and (v,m') whose intervals contain C, and give that edge the colour C.

Each (v,m) sees each colour of I(v,m) exactly once. The projection to G is a covering map, so Ĝ is simple, has maximum degree D, and is triangle-free if G is. Every integer is used as a colour.

## Step 3: the strip

For N ≥ 1 let H be formed by the edges of Ĝ with colours in [1, Nt] and their end vertices. The colours at each vertex are still consecutive. For fixed v at most N+1 of the intervals I(v,m) meet [1, Nt], so |V(H)| ≤ n(N+1). Let H_i be the components of H, using L_i colours. Then ΣL_i ≥ Nt.

1. *Triangle-free.* By (a), Nt ≤ Σ(|V(H_i)| − 1) < n(N+1). So t < n + n/N for every N, and t ≤ n.
2. *General.* By (b), k_i ≥ 1 + (L_i−1)/(D−1). So L_i ≤ 2|V(H_i)| − 2 − (L_i−1)/(D−1), which gives L_i·D/(D−1) ≤ 2|V(H_i)| − 2 + 1/(D−1) < 2|V(H_i)|. Summing, Nt·D/(D−1) < 2n(N+1). Divide by N and let N → ∞. ∎

## How sharp the bounds are

The bounds n and 2n − 3 are attained for infinitely many n. The bound 2n(D−1)/D is attained for D = 2 (cycles); for larger D we show only that it is right up to a term of order 1/D, and the search below shows it is not reached for D = 3 when 5 ≤ n ≤ 16.

**Bound 1** is attained by every cycle of length at least 4 and by every K_{m,n} with m, n ≥ 2. For K_{m,n} take vertices x_0,…,x_{m−1} and y_0,…,y_{n−1}, give the edge x_i y_j the colour i + j, and then change the colour of x_{m−1}y_0 from m−1 to m+n−1. Modulo m+n every vertex still sees consecutive colours, and all m+n colours occur.

**2n − 3, and the bound with D.** Let k ≥ 3, let m be even or m = 1, and put T = 2m − 1. Take k groups of m vertices (i, x), with i modulo k and 0 ≤ x < m. Join all pairs inside a group, and all pairs in cyclically consecutive groups. Let κ be a proper edge-colouring of K_m with colours 0,…,m−2 in which every vertex sees every colour; this exists because m is even. Use colours modulo kT:

- the edge between (i,x) and (i,y) gets iT + m + κ(xy);
- the edge between (i,x) and (i+1,y) gets iT + (2m−1) + ((x+y) mod m).

At (i,x), relative to iT, the edges to group i−1 have colours 0,…,m−1, the edges inside the group have m,…,2m−2, and the edges to group i+1 have 2m−1,…,3m−2. These are 3m−1 consecutive colours, so this is an interval cyclic colouring with **t = k(2m−1) colours on n = km vertices, regular of degree D = 3m−1**.

- For k = 3 the graph is the complete graph K_{3m} and t = 6m − 3 = 2n − 3. So **Conjecture 41 is attained by K_n for every n divisible by 6** (and for n = 3).
- For general k, t = n(2 − 3/(D+1)), against the upper bound n(2 − 2/D). So for fixed D = 3m−1 the coefficient of n in part 2 is right up to a term of order 1/D. The number 2 cannot be lowered.

**Small cases, by exact search over all graphs of each size.** The largest t for any graph with n vertices:

| n | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 |
|---|---|---|---|---|---|---|---|---|---|
| largest t | 1 | 3 | 4 | 6 | 9 | 10 | 12 | 14 | 16 |
| 2n − 3 | 1 | 3 | 5 | 7 | 9 | 11 | 13 | 15 | 17 |

With the maximum degree limited to D, the largest t was n for D = 3 (4 ≤ n ≤ 16), ⌊5n/4⌋ for D = 4 (5 ≤ n ≤ 14), and 3⌊n/2⌋ for D = 5 (6 ≤ n ≤ 13). We have no proof that these patterns continue. If they do, part 2 is not exact for D = 3, 4 and 5.

Exact values for small complete graphs, by the same method: W_c(K_n) = 3, 4, 6, 9, 9, 12 for n = 3,…,8.

Simplicity is needed: two vertices joined by three parallel edges use 3 colours, more than 2n(D−1)/D = 8/3.

## What was checked, and how

| Check | Outcome |
|---|---|
| Lean 4 proof, `Cyc.lean` | `conjecture40`, `conjecture41`, `degree_bound` (part 2), `Wc_completeBipartite` (W_c(K_{m,n}) = m+n) and `Wc_complete` (W_c(K_{6j}) = 12j−3) compile with no `sorry`. They use only the standard axioms `propext`, `Classical.choice`, `Quot.sound`. A separate session (the same AI) rebuilt Lean's library from source, recompiled the file and re-checked all five with `leanchecker`. |
| `sharp.py` | Builds and checks the ring colourings for m = 1, 2, 4, 6, 8, 10, 16 and k = 3,…,8, and K_{m,n} for 2 ≤ m, n ≤ 12. All pass. |
| `ext.py`, `kn.py` | SAT searches behind the table of small cases. Every colouring found was checked again from the definition. The upper values rest on the solver and start from the bounds proved here. |
| `PaperForm.lean` | Restates the definition with colours 1,…,t and W_c as a maximum, assumes G connected, and derives both conjectures from `Cyc.lean`. Compiles with the same axioms. |
| Second reading by a separate AI session | No gap found. It wrote its exact programs before reading the proof (except `win.cpp`). |
| Exact W_c for all connected graphs with n ≤ 8, and triangle-free ones with n ≤ 10 | No violation. SAT and a different search method agree on every graph with n ≤ 7 except K₇, where SAT timed out. |
| All 261,080 connected graphs with n = 9; the 90,842 connected triangle-free graphs with n = 11 | None exceeds the bound. |
| `lemma.py`: the claims of the Lemma and the vertex and colour counts of the strip, on strips from 3,171 colourings. It does not test the covering property or the limit. | No failure. |
| `check.py`: a third program, by plain backtracking, for all connected graphs with n ≤ 6, with the same tests on 1,124 colourings | No failure. |

**Running the scripts.** They need the Python packages `python-sat` and `networkx`. These commands take a few seconds each and cover all 142 connected graphs with 2 to 6 vertices:

```
python3 make_graphs.py 6 > graphs.g6
python3 wc_sat.py full < graphs.g6
g++ -O2 -o win win.cpp && ./win full < graphs.g6
python3 lemma.py 1 < graphs.g6
python3 check.py 6
python3 sharp.py
python3 ext.py 4 5 10      # max degree 4, n = 5..10
python3 kn.py 3 4 5 6 7
```

`wc_sat.py` and `win` print n, edges, maximum degree, 1 if triangle-free, W_c, and the graph. With `above` in place of `full` they look only for colourings that break the bounds. The larger runs in the table used graph lists that are not included. To compile `PaperForm.lean`, first compile `Cyc.lean` to `Cyc.olean` in the same folder.

The searches for n ≥ 7 start from the upper bounds proved in the original paper and so rely on those.

**How to check the Lean statement.** Read the structure `IsCyclicIntervalColoring` (three conditions: proper, all colours used, an interval at each vertex of positive degree) and the five theorem headers; `HasWc G w` says that w is the largest t ≥ 1 for which G has such a colouring. Colours are residues in `ZMod t`; `t + 3 ≤ 2 * Fintype.card V` is t ≤ 2n−3. Connectedness is not assumed. Versions: Lean 4.38.0-rc2, Mathlib commit 0d82bbd2.

## Literature

**Closest recent work.** Y.-C. Lin, [arXiv:2612.05310](https://arxiv.org/abs/2612.05310) (4 December 2026), bounds ordinary interval colourings of K_{r+1}-free graphs by (2 - 2/r)n + O(1) colours (Theorem 10.2). It does not mention cyclic colourings. Put into the covering argument above, it would give Conjecture 40, the bound 2n(D-1)/D for graphs without a K_{D+1}, and Conjecture 41 for every graph except K_n, where it gives only 2n - 2. It does not give the value of W_c(K_n). We read its statements through a text tool and did not check its proofs. Our proof does not use it.

**No earlier proof found.** Details are in the project file `PRIORITY_CHECK.md`.

- Both conjectures came back word for word the same on two separate reads of text converted from the arXiv PDF, and arXiv:1611.07011 restates both. The definitions were quoted from the arXiv text too and match. **A person should still compare them with the PDF.**
- All seven papers that cite the 2016 paper are identified. Six were read; none proves either conjecture. The seventh, on (3,5)-biregular graphs, was seen only as an abstract.
- In October 2024 Petrosyan, who made the conjectures, gave a talk on this topic whose only upper bound was W_c(G) ≤ |V(G)| + D − 3 for outerplanar graphs with D ≥ 3. This suggests the conjectures were still open then.
- Another group published an answer to a different question from the same paper (its Problem 6) on 29 December 2026 ([repository](https://github.com/kolinhuang0427/open-math-results)). It does not claim Conjecture 40 or 41.
- Not read: the journal version, and MathDB. 
- For the value of W_c(K_n) with 6 | n, the 2016 paper has only the lower bounds 4n−2−p−q for K_{2n} (n = p·2^q, p odd) and 3n for K_{2n+1}, and arXiv:1611.07011 and arXiv:1606.09389 give no value for complete graphs. Web and GitHub searches found nothing earlier. On isitsolved.com, the recent claims and most of the journal list show nothing; its search page refuses automated reading, so a person should search it for "Petrosyan" and "interval cyclic".

**Most useful question for a specialist:** is the covering argument, either bound, or the colouring of K_n with 2n − 3 colours already known?
