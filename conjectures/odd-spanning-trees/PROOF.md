# Referee report and complete proof: Problem 6.1 of arXiv:2612.42630

## 1. Verdict

**The proof is correct. The answer to Problem 6.1 is YES.** Every step was checked by hand. No false step was found. Two justifications were
incomplete (G1, G2), five places were too terse or loosely worded (G3–G7); all are repaired in the proof in section 6.
The result is conditional on Theorems 2.2 and 2.4 of the preprint (v1, unrefereed). I read the proof of 2.4 and found no error, and
checked its statement exhaustively for orders 8 and 10. I did not referee the proof of 2.2 line by line; its statement at n=10 is covered by the exhaustive
n=10 check below.

## 2. Source check (PDF text of arXiv:2612.42630)

* **Problem 6.1.** "Let G be a connected graph of even order n ≥ 10 such that d_G(u)+d_G(v) ≥ n−2 for every pair of nonadjacent vertices u, v.
  If G has no OST, must G be bipartite with both parts of even cardinality or have a bridge whose deletion leaves two components of even order?" Matches.
* **Theorem 2.2.** n ≥ 10 even, δ(G) ≥ n/2−1. G has an OST unless G is isomorphic to a member of F_n, where
  F_n = {2K_{n/2}, B_{n/2}} ∪ {K_{n/2,n/2}−M : M a matching} for n ≡ 0 (mod 4), and F_n = {2K_{n/2}, K_{n/2−1,n/2+1}} for n ≡ 2 (mod 4).
  B_{n/2} is 2K_{n/2} plus one edge. The connected members are all of the two exceptional types, as the proof says.
* **Theorem 2.4.** n ≥ 2 even, δ(G) ≥ n/2, xy ∈ E(G). G has an OST containing xy unless (i) 4|n and G ≅ K_{n/2,n/2}, or
  (ii) n ≡ 2 (mod 4) and G−{xy} ≅ K_{n/2,n/2}. Quoted correctly.

## 3. Step-by-step findings

| Step | Finding |
|---|---|
| (1) degree bounds | valid |
| sx=1, sy=0 | valid (the bridge is xa) |
| sx=sy=1, both subcases | valid |
| sy=0, sx≥2 | valid; **G3**: say that aa' is added if absent |
| sy=1, q~X, 0/1/2 bad vertices | valid; **G4**: the facts used about bad vertices were asserted without reasons |
| sy=1, q not adjacent to X | valid |
| 2≤sy≤sx≤s/2−2 | **G1 (gap, repaired)**: "Z nonempty" does not exclude exception (ii), whose two special vertices have only s/2−2 non-neighbours. One needs \|Z\| ≥ 3; in fact \|Z\| ≥ 4 |
| (2), common neighbours, sx=sy | valid |
| pairing Z, acyclicity | valid; **G5**: reason added |
| ee; oo with zeta=0; oo with zeta≥2 | valid |
| eo, P=X | valid; needs sy≥2 (true) for b1 |
| eo, P=Y | valid; **G6**: Y independent, needed in the last line, was not stated |
| eo, P=Y, some b in Y∖U, t≥1 | valid but vacuous; **V1**: replaced by a two-line contradiction |
| Claim M, (3), d_R(u)≤1 | valid ("an S-edge ab" means an edge between a in S and b in R) |
| Lemma B, r=2 | valid; needs sx,sy≥3 in the odd case, which holds by the triangle condition |
| r≥4, R0 nonempty | valid; **G7**: s=2 is allowed when m(v0)=1, and causes no trouble |
| r≥4, R0 empty | valid; **G2 (gap, repaired)**: the exceptions of T2.4 must be tested for G[S] and, for s=8, separately for S+aa' |

## 4. Attempts to break it (my own code, not the author's)

OST test: xy lies in an OST iff V can be reached from {x,y} by repeatedly adding two outside vertices with a common neighbour inside. This is exact.

* All connected graphs of order 10 satisfying the hypothesis (1,461,141 up to isomorphism): exactly 3 have no OST, namely 1 bipartite and 2 with a bridge.
  0 counterexamples; every graph with all edges in triangles has an OST (910,113 graphs).
* Order 8 (3,044 graphs): exactly one counterexample, consistent with the paper's G' (Remark 2.3), so the checker detects failures and n ≥ 10 is needed.
* Theorem 2.4: all graphs with δ≥n/2 for n=8 (424) and n=10 (108,376), every edge: no discrepancy.
* Random samples (not exhaustive, with repeats), n=12: 3,937,093 graphs; n=14: 1,942,413 graphs. 0 counterexamples; 159,803 without an OST, all of the listed types.
* Step checker, n=10,12,14,16: follows the proof on random graphs, makes every "choose" at random, asserts the intermediate facts and validates every
  tree. No assertion failed. Every branch of Lemma A and of the r=2 nonadjacent case of Lemma B was hit at least once, some rarely, except the tree for P=Y, Y∖U nonempty, t≥1; that case is in fact impossible (V1). Branches that end by
  citing T2.2 or T2.4 had only the hypotheses checked. The r≥4 part of Lemma B is a proof by contradiction and was checked by hand only.

## 5. Novelty (searched 2026-12-30)

**No existing solution of Problem 6.1 was found.** This is a limited search; the source paper is only four days old, so parallel work is likely.

* Closest: github 2217173240/chen-zhang-li-odd-spanning-trees-lean4 (public commits dated 2026-12-30) answers **Problem 6.3** of the same paper, not 6.1.
* github Matthew-Eucaristo/math-problems lists Problem 6.1 as an open lead (docs/leads.json, M7), with no solution there. rainwangphy/aftd-platform has Lean definitions of
  "odd spanning tree", "even bridge" and "even bipartite" from this paper; no theorem using them was found in it. Both groups may be working on it.
* ishanpakuwal/open-math-proofs (full text search of a clone), hexagonmath.org/2612.09657 and Matthew-Eucaristo `ore-odd-tree` concern Wang–Wu's Question 4.2 (degree sum ≥ n+1), a different, stronger hypothesis.
* lean4human / trureturing: hits only for Zheng–Wu questions on line graphs and complements.
* Known earlier: Liu–Wu, degree sum ≥ n+1 gives an OST (quoted in arXiv:2503.17676). It does not reach n−2.
* Not fully checked: mathdb.com returned 403 on search and paper pages; worldresearchstate.com showed a registry page with no hit, but its search filter may not have applied;
  isitsolved.com was blocked; the trureturing repository was searched only through web and GitHub search. No arXiv listing scan was made.

## 6. Complete corrected proof

**Theorem.** Let G be connected of even order n ≥ 10 with d(u)+d(v) ≥ n−2 for all nonadjacent u,v. If G has no OST, then G is bipartite with both parts
even, or G has a bridge whose deletion leaves two components of even order. (Conversely such graphs have no OST, by parity.)

T2.2 and T2.4 denote the theorems quoted in section 2.

### Notation

Fix distinct x,y. S=V∖{x,y}, s=n−2≥8 (even). X=N(x)∩S, Y=N(y)∩S, Z=S∖(X∪Y), D=X∪Y, sx=|X|, sy=|Y|, ζ=|Z|. For u in S, N_S(u)=N(u)∩S,
d_S(u)=|N_S(u)|, and m(u)=s−1−d_S(u) is the number of vertices of S that u misses. Trees are given by parent maps. "u takes v" means that the parent of v
becomes u. In a tree rooted at a vertex or at the edge xy, a non-root vertex has odd degree iff it has an even number of children; the same holds for x
and y when the root is the edge xy.

### Lemma A. If some edge xy lies in no triangle, the theorem holds.

X and Y are disjoint; let sx≥sy. Comparing u in X or Z with y, and u in Y with x, the hypothesis gives

(1) m(u) ≤ sy+1 for u in X; m(u) ≤ sx+1 for u in Y; m(u) ≤ sy for u in Z.

As G is connected, sx≥1.

**A1. sx=1, sy=0.** Let X={a}. Then xa is a bridge with sides {x,y} and the other n−2 vertices, both even.

**A2. sx=sy=1.** X={a}, Y={b}; m(a),m(b)≤2 and other m≤1. Put O=S∖{a,b}, |O|=s−2≥6. Hang x at a and y at b; xy is not used.
*a~b.* Each vertex of O misses at most one of a,b. At most 4 vertices of O miss one of them, so at least 2 are adjacent to both. Use the edge ab and give
each vertex of O to a or b so that both receive an odd number; this is possible as |O| is even and one vertex can be switched. Then a and b have degree
2+odd. OST.
*a≁b.* Each of a,b misses at most one vertex of O, so some c in O is adjacent to both. c misses at most one vertex u0, and u0 (missing c) is adjacent
to a and b. Take the path a–c–b, a leaf p at a (p=u0 if u0 exists, otherwise any neighbour of a in O∖{c}), a leaf q≠p,c at b, and the remaining s−5 vertices at c.
Degrees: a and b have 3, c has s−3, odd. OST.

**A3. sy=0, sx≥2.** By (1) m≤1 on S. Take a≠a' in X and let H be G[S], with the edge aa' added if absent. δ(H)≥s−2≥s/2. In either exception of T2.4 at least
s−2 vertices miss s/2−1≥3 vertices, impossible. So H has an OST containing aa'. Replace aa' by the path a–x–a' and add xy: x has degree 3, y has degree 1, the
other degrees are unchanged. OST of G. Call this construction (*).

**A4. sy=1, sx≥2.** Y={q}; m≤2 on X, m≤1 on Z. If N_S(q) is empty, xy is a bridge with side {y,q}, even. Otherwise root at xy and give x the children
a,a' in X (chosen below); y is a leaf. All other vertices of S will be placed so that every number of children is even.

*q has a neighbour a in X.* Let a' be any other vertex of X and put q at a. Call u in S∖{a,a',q} bad if it misses both a and a'. As m(a)≤2, at most 2 are bad.
A bad vertex has m≥2, so it lies in X and misses exactly a and a'. A vertex adjacent to both a and a' is flexible.
– No bad vertex: s−3≥5 vertices other than q remain, at most 4 of them miss a or a', so one is flexible. Give all of them to a or a'. The total with q
is s−2, even, and the flexible vertex fixes the parity. OST.
– One bad vertex c: c is adjacent to all of S∖{a,a',c}, and each of a,a' misses at most one further vertex. W=S∖{a,a',q,c} has at least 4 vertices, none bad.
A vertex of W misses at most 2, so it has a neighbour in W; choose adjacent h,c' in W. h takes c and c'. W∖{c'} (including h) has at least 3 vertices, each
adjacent to a or a', at most 2 not flexible. With q the number still to be placed at a,a' is s−4, even; fix parity by a flexible vertex. OST.
– Two bad vertices c1,c2: a and a' miss only these, so every other vertex is flexible. Take h in S∖{a,a',q,c1,c2} (at least 3 vertices); h is adjacent to c1 and c2 and
takes them. The remaining s−4 vertices, with q at a, are placed with correct parity. OST.

*q has no neighbour in X.* Then q~p for some p in Z. Take any a≠a' in X; each misses q and at most one more vertex. No vertex u≠q of S∖{a,a'} misses both a and a': if u is in X it
would miss q,a,a', and if u is in Z then m(u)≤1. Since m(p)≤1, p has a neighbour e not in {a,a',q}. p takes q and e. The other s−4≥4 vertices of S∖{a,a'}
(p included) are adjacent to a or a', at most 2 of them not to both; place them with correct parity. OST.

**A5. 2≤sy≤sx≤s/2−2.** By (1) m≤s/2−1 on S, so δ(G[S])≥s/2. ζ≥s−2(s/2−2)=4 and each vertex of Z misses at most sy≤s/2−2 vertices. In (i) every vertex misses
s/2−1, and in (ii) all but two vertices do; both are impossible as |Z|≥4. This holds also after adding aa' for a,a' in X. Hence (*) applies. OST.

**A6. sy≥2, sx≥s/2−1.** From (1):

(2) d_S(u) ≥ ζ+sx−2 on X; ≥ ζ+sy−2 on Y; ≥ ζ+sx−1 on Z. Hence each z in Z has at least sx neighbours in D.

If sx=sy, then ζ=s−2sx≤2 and ζ is even. If ζ=2, then sx=s/2−1, and by (2) every degree in G is at least sx+1=n/2−1 (x and y have degree sx+1); T2.2 finishes. So assume **sx>sy or
ζ=0**. If sx>sy, then any z in Z has at least sx−sy≥1 neighbours in X, and any two vertices of Z have at least 2sx−(sx+sy)=sx−sy≥1 common neighbours in D.

Start from the double star with root edge xy, X the children of x and Y the children of y. "Pair the rest" means: split the unplaced vertices of Z (an even number) into pairs and
hang each pair on a common neighbour in D. They are leaves, so no cycle arises, and parities of child counts do not change. We must make x and y keep evenly many children.

**A6a. sx, sy even.** ζ is even. Pair the rest. OST.

**A6b. sx, sy odd (so ≥3), ζ even.** If some u in D has neighbours p in X and q in Y, then u takes p,q; pair the rest. OST. Assume from now on:

(3) no vertex of D has both an X-neighbour and a Y-neighbour.

*ζ=0.* If X and Y are independent, G is bipartite with parts X∪{y} and Y∪{x}, both even.
Suppose X contains an edge. Let I be the set of vertices of X with an X-neighbour. By (3) they have no Y-neighbour, so by (2) each has at least sx−2 neighbours, all in I;
|I|≥sx−1. If I=X there is no X–Y edge, and xy is a bridge with side X∪{x}, even. Otherwise X∖I={a0}. a0 has no X-neighbour and d_S(a0)≥sx−2≥1, so a0~b for some b in Y.
By (3) b has no Y-neighbour, and I has no Y-neighbours, so N_S(b)={a0}; by (2) sy−2≤1, sy=3. For i in I, a0≁i, d(a0)≤1+3 and d(i)≤1+(sx−2). The sum is at most sx+3=s=n−2, so
equality holds and a0 is adjacent to all of Y. By (3) every vertex of Y then has only a0 as S-neighbour, hence degree 2, and Y is independent. Two vertices of Y are nonadjacent with degree sum 4<n−2,
a contradiction.
Suppose Y contains an edge. Let J be the set of vertices of Y with a Y-neighbour; likewise |J|≥sy−1. If J=Y, xy is a bridge with side Y∪{y}, even. Otherwise Y∖J={b0}, b0 has an X-neighbour a,
and N_S(a)={b0}; by (2) sx−2≤1, so sy≤sx≤3 and s≤6, a contradiction.

*ζ≥2.* Now sx≥sy+2, so each z has at least 2 X-neighbours and any two vertices of Z have at least 2 common neighbours in D.
If some z~q with q in Y: take z'≠z in Z, a common neighbour u≠q of z,z' in D, and p≠u in N(z)∩X. u takes z,z'; z takes p,q; pair the rest. OST.
Otherwise N(z)∩D=X for all z (it is contained in X and has at least sx elements). Each z misses all of Y, and m(z)≤sy, so Z is a clique. If a in X is adjacent to b in Y: take z≠z' in Z and p in X∖{a}; a takes b,z; z takes z',p; pair the
rest. OST. Otherwise there are no X–Y and no Y–Z edges, and xy is a bridge with side Y∪{y}, even.

**A6c. Exactly one of sx, sy odd.** ζ is odd, so sx>sy. Let P be the one of X,Y of odd size and U the set of vertices of D with a neighbour in Z; |U|≥sx. If some u in U, u~z in Z, has a
neighbour p in P: u takes z,p; pair the rest (ζ−1). OST. So assume:

(4) no vertex of U has a neighbour in P.

*P=X* (sx≥3 odd, sy≥2 even). Some a in X lies in U. By (4) N_S(a)⊆Z∪Y, so ζ+sx−2≤ζ+sy; with sy<sx and parity, sy=sx−1. If a in X∖U, then a has no neighbour in Z, and none in U by (4), so
d_S(a)≤|D∖U|−1≤sy−1=sx−2<ζ+sx−2, contradicting (2). So X⊆U, X is independent by (4), and as m(a)≤sy+1=sx, each a in X misses at most one vertex of Y∪Z. A vertex of U∩Y is missed by all of X (4), so |U∩Y|≤1.
– U∩Y={b0}: let z~b0, z in Z. X is adjacent to all of Z and Y∖{b0}. Take a≠p in X and b1 in Y∖{b0}. a takes z,b1; z takes b0,p; pair the rest. x has sx−1 and y has sy−2 children. OST.
– U=X: then N(z)∩D=X for all z, and m(z)≤sy makes Z a clique. If ζ≥3: take a≠p in X and z1,z2,z3 in Z; a takes z1,z2; z1 takes z3,p; pair the rest. OST. If ζ=1, Z={z}: if Y is independent, G is bipartite with
parts X∪{y} and Y∪{x,z}, both even. Otherwise let b~b' in Y. If both had at most one X-neighbour there would be at least 2(sx−1) missing pairs between X and Y, but there are at most sx; as sx≥3 this fails.
Say b has X-neighbours a≠p. a takes z,b; b takes b',p. OST.

*P=Y* (sy≥3 odd, sx≥4 even). By (4) no vertex of U has a Y-neighbour.
– Some b in Y∖U: N_S(b)⊆D∖(U∪{b}), so ζ+sy−2≤sx+sy−|U|−1≤sy−1. Hence ζ=1, Z={z}, and |U|=sx. Let t=|U∩Y|≤sy−1≤sx−2. If t=0, then U=X, there are no X–Y and no Y–Z edges, and xy is a bridge with side
Y∪{y}, even. If t≥1, let q in U∩Y. By (4) q≁b, and q has no neighbour in Y or in X∩U, so N_S(q)⊆{z}∪(X∖U)
and d(q)≤2+t (as |X∖U|=t), while d(b)≤1+(sy−1)=sy. Then 2+t+sy≥n−2=sx+sy+1 gives t≥sx−1, a contradiction. So t≥1 does not occur.
– Y⊆U: then Y is independent by (4). Choose z~q, z in Z, q in Y. z has at least sx−sy≥1 X-neighbours. If it has two, u≠p': N_S(u)⊆Z∪X, so by (2) u has at least sx−2≥2 X-neighbours; choose p≠p'. u takes z,p; z takes q,p'; pair the rest. x has sx−2 and y has sy−1 children. OST.
Otherwise z has exactly one X-neighbour u, and 1+sy≥sx gives sy=sx−1 and z adjacent to all of Y. If some q' in Y has an X-neighbour p≠u: take q'' in Y∖{q'}; q' takes z,p; z takes u,q''; pair the rest. OST. Otherwise the
X-neighbours of Y are among {u}; but u in U has no Y-neighbour (4), and Y is independent, so N_S(b)⊆Z for b in Y. Then ζ≥ζ+sy−2, a contradiction as sy≥3. ∎

### Lemma B. If every edge of G lies in a triangle, G has an OST.

Suppose not. Let T be an odd subtree with the maximum number of vertices (K2 is one), S=V(T), R=V∖S, s=|S|, r=|R|; both even, s,r≥2. (S, s and m are redefined here.) Attaching two vertices of R as leaves to one u in S would
enlarge T, so d_R(u)≤1 for u in S. The same argument applies to any odd tree with vertex set S. For v in R let s_v=|N_S(v)|; Σ s_v≤s. Let m(u) for u in S, m(v) for v in R, count missed vertices inside S and inside R respectively. For nonadjacent u in S and v in R the
hypothesis reads (s−1−m(u)+d_R(u))+(s_v+r−1−m(v))≥s+r−2, that is

(5) m(u)+m(v) ≤ s_v+d_R(u).

If b in R has a neighbour a in S, the third vertex a' of a triangle on ab lies in S, as d_R(a)≤1. So b~a,a' and a~a'; in particular s_b≥2. Call aa' a base of b.

**Claim M.** If aa' is a base of b and G[S] has an OST containing aa', then b has no neighbour in R. *Proof.* If b~v in R, replace aa' by ab and ba' and add bv. The degrees of a,a' are unchanged, b has degree 3 and v degree 1. This is an odd tree on s+2
vertices, a contradiction.

**B1. r=2, R={x,y}.** Here s=n−2≥8. If x~y, a triangle on xy has its third vertex in S with two neighbours in R, impossible. So x≁y and s_x+s_y≥n−2=s; hence S is the disjoint union of X=N(x) and Y=N(y), of sizes sx, sy of equal parity. A triangle on xa
(a in X) shows that every a in X has an X-neighbour; similarly for Y. So sx,sy≥2. By connectivity there are a in X, b in Y with a~b. Comparing a vertex of X with y: it has at least sx−1 neighbours in S; similarly at least sy−1 for Y. Let T0 consist of the stars at x and y and the edge ab.
*Even.* In T0 exactly x,y,a,b have even degree. Take p in N(a)∩X and q in N(b)∩Y; a takes p, b takes q. OST.
*Odd.* Then sx,sy≥3 and only a,b have even degree in T0. The third vertex c of a triangle on ab is in X∪Y; by symmetry let c in X. If a has an X-neighbour p≠c: a takes p, b takes c; x loses two leaves. OST. So N(a)∩X={c}, and by the same argument with a and
c exchanged (c~b, and a is the third vertex) N(c)∩X={a}. If b' in N(a)∩Y, b'≠b, and b has a Y-neighbour q≠b': a takes b', b takes q. OST. So N(b)∩Y={b'} for every such b' (b has some Y-neighbour), and |N(a)∩Y|≤2. Thus sx−1≤d_S(a)≤3 and sx=3, X={a,c,e}.
e has no X-neighbour, a contradiction.

**B2. r≥4, R0={v in R : s_v=0} nonempty.** For v0 in R0, (5) gives m(v0)+m(u)≤d_R(u)≤1 for all u in S.
If m(v0)=1 for some v0 in R0, then G[S] is complete, and every edge of it lies in a spanning star with s−1 (odd) edges, an OST of G[S] (also for s=2). By Claim M no b in R∖R0 has a neighbour in R. So R0 has no neighbours outside R0, contradicting connectivity.
If m(v0)=0 for all v0 in R0, then R0 is complete to the rest of R. By connectivity there is b in R∖R0, with base aa'. The star at some v0 in R0 with leaves R∖{v0}, plus ba and ba', is an odd tree of order r+2. So s≥r+2≥6. On S, m(u)≤1, so δ(G[S])≥s−2≥s/2; the exceptions of T2.4 need s−2 vertices missing
s/2−1≥2, impossible. So aa' is in an OST of G[S], and b~v0 contradicts Claim M.

**B3. r≥4, R0 empty.** All s_v≥2, so s≥2r≥8. Let v1,v2 have the two smallest values, s_{v1}≤s_{v2}. Then s_{v1}≤s/r≤s/4 and s_{v2}≤(s−s_{v1})/(r−1)≤(s−2)/3. Let u in S. If u≁v1, (5) gives m(u)≤s/4+1. If u~v1, then d_R(u)=1, so u≁v2 and m(u)≤(s−2)/3+1. Both bounds are at most
s/2−1 because s≥8, so δ(G[S])≥s/2.
*G[S] with some edge is an exception of T2.4.* Then some vertex misses s/2−1 vertices. For s≥10 both bounds are strictly below s/2−1. So s=8, r=4, and as Σ s_v≤8, all s_v=2 and d_R(u)=1 for all u in S. As 4|8, G[S]=K_{4,4}. For v in R take u in S with u≁v: (5) gives
3+m(v)≤3, so m(v)=0 and R is complete. Each base has one vertex in each part of K_{4,4}. Take b≠b' in R, and let a,a' be their neighbours in one fixed part; a≠a' as d_R=1. H=G[S]+aa' has 17 edges and δ(H)≥4, and 4|8, so it is not an exception, and H has an OST containing aa'. Replace aa' by the path a–b–b'–a' and hang one of the
two other vertices of R on each of b,b'. b and b' have degree 3. This is an OST of G, a contradiction.
*Otherwise* every edge of G[S] is in an OST of G[S]. By Claim M no b in R has a neighbour in R. So R is independent, and for v≠v' in R s_v+s_{v'}≥n−2=s+r−2>s≥Σ s_v, a contradiction. ∎

**Proof of the theorem.** If some edge lies in no triangle use Lemma A; otherwise Lemma B gives an OST. ∎

