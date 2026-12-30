# Cyclic interval colourings: proof of the Petrosyan–Mkhitaryan bounds
Status: AI-written, not reviewed by a human or by a second referee.
Source: P.A. Petrosyan, S.T. Mkhitaryan, Interval cyclic edge-colorings of graphs, Discrete Math. 339 (2016) 1848-1860
(arXiv:1411.0290), Conjectures 40 and 41; restated as Conjecture 1.1(i),(ii) of arXiv:1611.07011.

Graphs are finite and simple. A cyclic interval t-colouring is a proper edge colouring by Z_t, all t colours used, in which
the colours at each vertex v form an arc of d(v) consecutive residues. W_c(G) is the largest such t.

**Theorem.** Let G have n vertices, maximum degree D, and a cyclic interval t-colouring.
(i) If G is triangle-free then t <= n.
(ii) If D >= 2 then t <= 2n(D-1)/D. Hence t <= 2n-3 whenever n >= 2 and G is connected.
(Last step of (ii): D <= n-1, so t <= 2n(n-2)/(n-1) = 2n-2-2/(n-1) < 2n-2 for n >= 3; for n = 2, t = 1.)

**Lemma.** Let H be a finite connected simple graph with a proper edge colouring by integers in which the colours at each
vertex are consecutive, and let L >= 1 be the number of colours used. They are lo,...,lo+L-1 =: hi (H is connected).
(a) If H is triangle-free, L <= |V(H)|-1.  (b) In general L <= 2|V(H)|-k-1 for some k >= 1 with L-1 <= (k-1)(D(H)-1).

Proof. Consider paths v_0...v_k, with c_i the colour of v_{i-1}v_i, such that c_1=lo and c_k=hi (one exists by connectivity).
Take k minimal, then (c_1,...,c_k) lexicographically least. Consecutive path edges share a vertex v_i, so
c_{i+1}-c_i <= d(v_i)-1; summing gives L-1 <= (k-1)(D(H)-1).
For each colour x in [lo,hi] not among the c_i choose i=i(x), 1<=i<=k-1, with c_i < x < c_{i+1}. Colour x occurs at v_i;
let v_i u_x be that edge. It is not a path edge.
 1. *u_x on the path.* Say u_x=v_j, |i-j|>=2. If 1<=j<=k-1 the chord shortens the path and keeps both end edges: impossible.
    If j=0, i>=3: v_1 v_0 v_i ... v_k is shorter: impossible. If j=k, i<=k-3: v_0...v_i v_k v_{k-1} is shorter: impossible.
    If j=k, i=k-2: that path has length k and colours c_1..c_{k-2},x,hi with x<c_{k-1}: contradicts lexicographic choice.
    Left: j=0, i=2, which happens for at most one x and needs the triangle v_0v_1v_2.
 2. *u_x=u_y=w off the path, x != y.* Then i(x) != i(y); say i=i(x)<i'=i(y). If i'-i>=3, going v_i w v_i' shortens the path.
    If i'=i+2, replacing v_{i+1} by w keeps the length and both end edges, keeps c_1..c_i, and lowers c_{i+1} to x:
    contradiction. So i'=i+1, and v_i v_{i+1} w is a triangle. Hence w=u_x for at most two x, and at most one if triangle-free.
At least L-k colours are off the path and |V(H)|-k-1 vertices are. Triangle-free: L-k <= |V(H)|-k-1.
General: L-k <= 2(|V(H)|-k-1)+1. QED

**Proof of the Theorem.** Drop isolated vertices. *Cover.* For each v pick an integer a_v so that the colours at v are the
residues of a_v,...,a_v+d(v)-1 (d(v)<=t; if d(v)=t any a_v works). Vertices of G^ are pairs (v,m), m in Z, with
I(v,m)=[a_v+mt, a_v+mt+d(v)-1]. For fixed v these are disjoint, and an integer C lies in one of them iff C mod t occurs at v.
For each edge uv of colour c and each integer C = c mod t, join the unique (u,m), (v,m') whose intervals contain C and give the
edge colour C. Then (v,m) sees each colour of I(v,m) exactly once, the projection to G is a covering (so G^ is simple,
D(G^)=D, and G^ is triangle-free if G is), and every integer is used as a colour.
*Strip.* For N>=1 let H be the edges of G^ with colour in [1,Nt], with their end vertices. Colours at each vertex are still
consecutive. For fixed v at most N+1 of the intervals I(v,m) meet [1,Nt], so |V(H)| <= n(N+1). H is finite; let its components
be H_i, using L_i colours; Sum L_i >= Nt.
(i) By (a), Nt <= Sum(|V(H_i)|-1) <= n(N+1)-1. So t <= n+(n-1)/N for every N; N -> infinity gives t <= n.
(ii) By (b), k_i >= 1+(L_i-1)/(D-1), so L_i <= 2|V(H_i)|-2-(L_i-1)/(D-1), i.e. L_i*D/(D-1) <= 2|V(H_i)|-2+1/(D-1) < 2|V(H_i)|.
Summing, Nt*D/(D-1) <= 2n(N+1); divide by N and let N -> infinity: t <= 2n(D-1)/D. QED

Sharpness: (i) cycles. (ii) K_3 (3 colours) and K_6 (9 colours); 2n(D-1)/D is also attained by cycles.
Simplicity is needed: two vertices joined by 3 parallel edges use 3 > 2 colours.
Checks: check.py (exhaustive backtracking, connected graphs n<=6; every lemma claim asserted on cover strips),
cyc.py, cycsym.py (SAT, separate code): no triangle-free graph with t=n+1 for n=6,7,8; none with t=2n-2 for n=5..8;
Rotationally symmetric searches (up to 24 colours) also found no violation; larger cases timed out.
