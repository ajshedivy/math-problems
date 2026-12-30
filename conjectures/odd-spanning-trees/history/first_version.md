# Problem 6.1 of arXiv:2612.42630 (Chen, Zhang, Li): answer YES

OST = spanning tree with all degrees odd.

**Theorem.** G connected, n >= 10 even, d(u)+d(v) >= n-2 for all nonadjacent u,v. If G has no OST then G is
bipartite with both parts even, or G has a bridge whose deletion leaves two even components. (The converse is the known parity remark.)

**Used from arXiv:2612.42630.**
T2.2: n>=10 even, min degree >= n/2-1, no OST => G in an explicit list; its connected members are all of the two exceptional types.
T2.4: n even, min degree >= n/2 => every edge xy is in an OST unless (i) 4|n, G=K_{n/2,n/2}, or (ii) n=2 mod 4, G-xy=K_{n/2,n/2}.

**Notation.** x,y two vertices, S=V-{x,y}, s=n-2>=8. X=N(x)∩S, Y=N(y)∩S, Z=S-X-Y, zeta=|Z|, D=X∪Y, sx=|X|, sy=|Y|.
m(u) = number of non-neighbours of u in S (other than u). "u takes v": v is made a child of u (v leaves its old parent).
A tree is given by a parent map; a vertex has odd degree iff its number of children is even (the root edge xy counts once at each of x,y).

## Lemma A. If some edge xy has no common neighbour, the theorem holds.
X,Y disjoint; let sx>=sy. The degree condition against y resp. x gives
  m(u)<=sy+1 (u in X),  m(u)<=sx+1 (u in Y),  m(u)<=sy (u in Z).   (1)

**sx=1, sy=0.** xy's component {x,y} hangs on a bridge: exception.

**sx=sy=1**, X={a},Y={b}. m(a),m(b)<=2, other m<=1. x is a leaf at a, y a leaf at b (xy unused).
If a~b: every other vertex is adjacent to a or b, at least 2 of the s-2>=6 to both; split them oddly/oddly. OST.
If a!~b: pick c~a,b (exists: s-2>=6, at most 2 excluded). c misses at most one u0. Take path a-c-b, one leaf p~a at a (p=u0 if u0 exists), one leaf at b, the other s-5 (odd) at c. OST.

**sy=0, sx>=2.** m<=1 on S. For a,a' in X, S+aa' has an OST through aa' by T2.4 (min degree >= s-2 rules out exceptions). Replace aa' by ax,xa' and add xy. OST. (*)

**sy=1, sx>=2**, Y={q}. m<=2 on X, <=1 on Z. If q has no neighbour in S, xy is a bridge with side {y,q}: exception. Otherwise x gets children a,a' in X (and leaf y); a,a' need evenly many children.
- q~a in X. Take any other a' in X. Put q at a. A vertex != q missing both a,a' is "bad"; at most 2 are bad.
  No bad: >=5 others, at most 4 not adjacent to both, so one is flexible and parity can be fixed.
  One bad c: c~everything else; a,a' miss at most one more each. Choose adjacent h,c' among the >=4 others; h takes c,c'. Of the remaining >=3 one is flexible.
  Two bad c1,c2: another h (adjacent to both) takes them; everything else is flexible.
- q has no neighbour in X: q~p in Z. Vertices of X miss q and at most one more, so for a,a' in X there is no bad vertex. p takes q and another neighbour e (p misses at most 1). The remaining s-4>=4 vertices are adjacent to a or a', at most 2 not to both. OST.

**2<=sy<=sx<=s/2-2.** By (1) G[S] has min degree >= s/2; Z is nonempty with m<=s/2-2, so no exception of T2.4 occurs; use (*).

**sy>=2, sx>=s/2-1.** (1) gives S-degrees: >= zeta+sx-2 on X, >= zeta+sy-2 on Y, >= zeta+sx-1 on Z; so each z has >= sx neighbours in D. (2)
If sx>sy, any two z's have >= sx-sy common neighbours in D. If sx=sy then zeta is 0 or 2; if it is 2 then min degree of G >= n/2-1, and T2.2 finishes. So assume sx>sy or zeta=0.
Start from the double star (x: y,X; y: x,Y). We need X and Y to retain evenly many leaves and Z absorbed. "Pair Z": attach the z's not otherwise used, in pairs, to common neighbours in D (always possible when their number is even; hubs may themselves have been moved, no cycle arises).

*(ee) sx,sy even.* Pair Z. OST.

*(oo) sx,sy odd* (so >=3), zeta even.
If some u in D has neighbours p in X, q in Y: u takes p,q; pair Z. OST. So assume none.
 zeta=0: If X,Y are independent, G is bipartite with parts X+y, Y+x, both even. Suppose X has an edge; I={a in X with an X-neighbour}, no Y-neighbours, |I|>=sx-1. If I=X, xy is a bridge with side X+x even. Else X-I={a0}, a0 has a neighbour b in Y, and N_S(b)={a0}, so sy-2<=1, sy=3. a0 is nonadjacent to I, so (1+3)+(sx-1) >= s = sx+3 is tight: a0~all Y and Y independent with degrees 2; two of them have degree sum 4<s. Contradiction. Suppose Y has an edge; J likewise, |J|>=sy-1; J=Y gives the bridge; else Y-J={b0} has a neighbour a in X with N_S(a)={b0}, so sx<=3, s<=6, contradiction.
 zeta>=2, so sx>=sy+2, each z has >=2 X-neighbours, any z,z' have >=2 common D-neighbours. If some z~q in Y: choose z' and a common neighbour u of z,z' with u!=q, and p in N_X(z)-u; u takes z,z'; z takes p,q; pair rest. OST. Otherwise N_D(z)=X for all z, and m(z)<=sy forces Z to be a clique. If a in X, b in Y adjacent: a takes b,z; z takes z' and p in X-a; pair rest. OST. Otherwise no edges X-Y or Z-Y: xy is a bridge with side Y+y even.

*(eo) exactly one of sx,sy odd*, zeta odd. P = the odd one of X,Y; U=N_D(Z), |U|>=sx. If u in U, u~z, u has a neighbour p in P: u takes z,p; pair rest. OST. So no vertex of U has a P-neighbour.
 **P=X.** z has an X-neighbour a in U; N_S(a) ⊆ Z∪Y gives sy>=sx-2, so sy=sx-1. If a in X-U: its S-neighbours lie in D-U-a, at most sy-1 = sx-2 < zeta+sx-2, impossible. So X⊆U, X independent, and each a in X misses at most one vertex of Y∪Z. A vertex of U∩Y is missed by all of X, so |U∩Y|<=1.
  U∩Y={b0}, z~b0: X~all of Z and Y-b0. a takes z,b1 (b1 in Y-b0); z takes b0,p (p in X-a); pair rest. OST.
  U=X: N_D(z)=X, m(z)<=sy so Z clique. zeta>=3: a takes z1,z2; z1 takes z3,p; pair rest. OST. zeta=1: if Y independent, G is bipartite with parts X+y, Y+x+z, both even. If b~b' in Y, one of them, say b, has two X-neighbours a,p (else 2(sx-1)<=sx, but sx>=3); a takes z,b; b takes b',p. OST.
 **P=Y** (sy>=3 odd, sx>=4 even). Vertices of U have no Y-neighbours.
  Some b in Y-U: N_S(b) ⊆ D-U-b, so zeta+sy-2 <= sx+sy-|U|-1 <= sy-1; hence zeta=1, |U|=sx. t=|U∩Y|<=sy-1<=sx-2. t=0: U=X, no edges X-Y, Z-Y: bridge with side Y+y even. t>=1: z~q in Y∩U, and |X∩U|>=2: u,p' there. u has S-degree >=sx-1 with neighbours in {z}∪X, so an X-neighbour p!=p'. u takes z,p; z takes q,p'. OST.
  Y⊆U: some z~q in Y. If z has two X-neighbours u,p': u has >=sx-2>=2 X-neighbours; same tree, pair rest. OST. Otherwise z has exactly one X-neighbour u, sy=sx-1 and z~all Y. If some q' in Y has an X-neighbour p!=u: q' takes z,p; z takes u and q''in Y-q'; pair rest. OST. Otherwise (u has no Y-neighbour) N_S(b)⊆Z for b in Y, so zeta>=zeta+sy-2, impossible. QED Lemma A.

## Lemma B. If every edge of G lies in a triangle, G has an OST.
Suppose not. Let T be a maximum odd subtree, S=V(T), R=V-S, s,r their sizes (even, r>=2). Two new leaves cannot be attached, so each u in S has at most one neighbour in R: d_R(u)<=1. All degrees are >=2.
m(u), m(v) = non-neighbours inside S resp. R; s_v=|N_S(v)| for v in R; sum of s_v <= s.
For nonadjacent u in S, v in R: m(u)+m(v) <= s_v+d_R(u). (3)
If s_b>0, b in R, a triangle on an S-edge ab has its third vertex a' in S: b~a,a', a~a'. So s_b>=2.
**Claim M.** If G[S] has an OST through such an edge aa', then b has no neighbour in R. (Else replace aa' by ba,ba' and add bv: odd tree on s+2 vertices.)

**r=2, R={x,y}.** x~y is impossible (triangle would give d_R=2). x!~y: s_x+s_y>=n-2=s, so S is the disjoint union of X=N(x), Y=N(y); same parity; connected gives a~b, a in X, b in Y. Triangles on xa, yb give X-neighbours of a and Y-neighbours of b. For a in X, d(a)>=n-2-s_y, so S-degree >= sx-1; similarly for Y.
 Even: a~p in X, b~q in Y. Stars at x and y joined by ab, a takes p, b takes q. OST.
 Odd (>=3): triangle on ab, say c in X (else swap roles). If a has an X-neighbour p!=c: a takes p, b takes c. OST. So N_X(a)={c}, and symmetrically N_X(c)={a}. If b' in N_Y(a)-b and b has a Y-neighbour q!=b': a takes b', b takes q. OST. So N_Y(b)={b'} for each such b', whence |N_Y(a)|<=2 and sx-1<=3, sx=3, X={a,c,e}. e has no X-neighbour, so xe is in no triangle. Contradiction.

**r>=4.** R0={v in R: s_v=0}.
 *R0 nonempty.* For v0 in R0, (3): m(v0)+m(u)<=d_R(u)<=1 for all u in S. If m(v0)=1 for some v0, then S is complete, every aa' is in a spanning odd star, and by Claim M every b in R-R0 is isolated in R; so R0 is not connected to the rest. Contradiction. If m(v0)=0 for all v0 in R0: take b in R-R0 (exists), b~v0. The star at v0 on R plus ba,ba' is odd of order r+2, so s>=r+2>=6. m(u)<=1 on S, so by T2.4 (exceptions would need m>=2) aa' is in an OST of G[S], contradicting Claim M.
 *R0 empty.* All s_v>=2, s>=2r>=8. Let v1,v2 have the smallest s_v. If u!~v1, m(u)<=s/r+1<=s/4+1; otherwise m(u)<=s_{v2}+1<=(s-2)/3+1. Both <=s/2-1, so T2.4 applies to G[S].
  Exceptions need vertices with m=s/2-1, possible only for s=8 (s=10 needs 4<=3.67; larger s worse). s=8 is 0 mod 4: G[S]=K_{4,4}, r=4, all s_v=2, and (3) gives m(v)=0, R=K_4. Each b has one neighbour in each part of K_{4,4}; take b!=b' with neighbours a!=a' in the same part. S+aa' has an OST through aa' (T2.4); replace aa' by a-b-b'-a' and hang one of the other two R-vertices on each of b,b'. OST.
  Otherwise Claim M makes R independent; then for v,v' in R, s_v+s_v'>=n-2=s+r-2>s. Contradiction. QED.

Lemmas A and B prove the theorem.
