# Referee report on ../PROOF.md (arXiv:2612.46824v1, posted 29 Dec 2026)

## Definitions confirmed from the paper
- "H is 𝓗-free if for any F∈𝓗, H contains no copy of F as a subhypergraph": NOT induced.
- P_k: h_i∩h_{i+1}=v_i, h_i∩h_j=∅ iff |i-j|>=2. C_3: three edges meeting pairwise in three distinct points.
- H*_r: H* (12 points, 9 edges) with r-3 new points appended to each edge; 9r-15 points, 9 edges.
- P4'': P4 = x1x2x3, x3x4x5, x5x6x7, x7x8x9 plus x3x10x11.
- Conj 5.1: "For n>=5r-4, ex_r^lin(n,{C3,P5}) <= 3n/(3r-5). Equality iff ... union of disjoint H*_r". (r not restricted; r=3 is Theorem 2.1.)
- Conj 5.2: "For n>=11, ex_3^lin(n,{C3,P4''}) <= 3n/4. Equality iff ... union of disjoint H*."

## Disproofs: both CORRECT
ref_check.py (own vertex-embedding search, positive controls included) confirms r=4,5,6 grids and GQ(2,2). Hand arguments also correct.
Slicker for GQ(2,2): in P4'' the edges e1,e2,e5 are all three lines on x3; e4 misses all three, contradicting the GQ axiom.

## Theorem B: CORRECT, every line checked, no gap.

## Theorem C: CORRECT. The cited-theorem proof is valid; a citation-free proof is given below.
Brandstädt's theorem as restated by its author (WG 2002 Thm 2; TCS 2005 Thm 11): "Prime (P5,diamond)-free graphs are matched co-bipartite or a
thin spider or an enhanced bipartite chain graph or have at most 9 vertices." Original DAM text was not accessible to the referee.
Matched co-bipartite: two cliques, sizes equal or differing by one, matching between, at most one unmatched vertex. Thin spider: clique C, stable S,
|C|=|S| or |S|+1, matching. Enhanced bipartite chain: complement of co-bipartite chain C1,C2 plus a,b,c with N(a)=C1∪C2, N(b)=C1, N(c)=C2 (a,c optional).
All cases are handled. Without a the last class has no triangle. prime.py re-enumerates primes on <=9 vertices (3,3,5,2 surviving on 6,7,8,9
vertices, as in primes.out); LP minimum of supply strictly exceeds demand in all (closest: 3 vs 1 and 4 vs 2).
Small wording repair in step 4: a vertex with m_Q=1 in a size-2 clique can have m_L>1 if its neighbour is blown up; harmless, since only
triangle vertices (module size 1) and leaves attached to them are used.
Equality analysis correct.

## Citation-free proof of the key claim (referee)
Claim: H connected linear r-graph, r>=4, {C3,P5}-free, with a point of degree >=3 => X(H)=sum_p(deg p-2)<0.
~ means "intersecting lines". Facts: no induced P5 in ~; pairwise intersecting triples are concurrent, so (D) two lines meeting have all common
neighbours through their common point. m(a)=number of points of degree >=2 on a.

Reduction. Minimal counterexample: X(H)>=0. Deleting a changes X by r-2m(a). If m(a)<=1 then X(H-a)>0, impossible (components without a point of
degree>=3 have X<=0; smaller ones by minimality). So m(a)>=2 for all a.
Discharging. Each degree-1 point gives charge 1, split equally among the points of degree>=3 on its line. Show every p of degree d>=3 receives > d-2.

Fix p, lines a_1..a_d. N_i = lines meeting a_i off p; nonempty (m>=2), pairwise disjoint; lines of N_i through different points of a_i are disjoint.
k_i = number of points≠p of degree>=2 on a_i; a_i has r-1-k_i degree-1 points. A line outside N_i∪{a_i} not through y∈a_i meets at most one line of N_i at y.
F1. e,f,g in three different N's: the number of meeting pairs is not 1. (e~f only: f,e,a_i,a_k,g is a P5.)
F2. If h misses all a_i and h~f∈N_j, then h meets every e∈N_i, i≠j, with e≁f. (else h,f,a_j,a_i,e.)
Classes: components of the graph "different N's and disjoint" on N=∪N_i. A class meeting >=3 parts is "complete": members in different parts are
disjoint (F1 and shortest paths). Members of different classes in different parts meet.
(*) If d=3 and some |N_i|=1, p receives r-2>=2>1 from a_i. Done.

Case 1, one class. All of N in different parts disjoint. e∈N has m>=2, so meets some h off all a_i; by F2 h meets all of N; by (D) N is an
independent set, so |N|<=r, and p is the only degree>=3 point on its lines. p receives d(r-1)-|N| >= d(r-1)-r > d-2.

Case 2, three classes C,D,E with e∈C∩N_1, f∈D∩N_2, g∈E∩N_3 (relabelled). They are concurrent at z; C∩N_1={e} etc. (another member would also pass
through z and meet a_1). So N_1⊂{e}∪D∪E, etc.
 d>=4: any u∈N_4 meets two of e,f,g so passes through z; it is alone in N_4 and lies in a fourth class; then every |N_i|=1, p receives d(r-2)>d-2.
 d=3: by (*) all |N_i|>=2. If C meets all three parts: say x∈D∩N_1 (or E, symmetric), v∈C∩N_2, v'∈C∩N_3. x≁f, x≁e, v≁f (else a second line of the same
 N passes through z), so e,f,v',x,v is a P5. Likewise for D,E. So each class meets <=2 parts, the off-diagonal memberships form a derangement, and
 the uniqueness argument gives |N_i|=2 for all i. By (II) p receives >= 3(r-3)/2 > 1.
Otherwise (König) all classes are covered by a class and a part, or by two classes.

Case 3, class C plus part 1: every other class is a single line u∈N_1 meeting all N_j, j>=2. By (D) N_j (j>=2) is independent, so p is the only
degree>=3 point on a_j, j>=2. If C is complete, or two such u exist (then N_2,N_3 are disjoint by (D)), sum_{j>=2}k_j<=r-1, and p receives
>=(d-1)(r-1)-(r-1)=(d-2)(r-1)>d-2. Remaining: d=3, C∩N_1=∅, one u: |N_1|=1, (*).

Case 4, exactly two classes C,D, each meeting >=2 parts (supports S_C,S_D, union [d]). C_i=C∩N_i is independent by (D), c_i=|C_i|; same for D.
 4a. C not complete: S_C={i,j}, x∈C_i meets x'∈C_j. All D-members outside parts i,j meet both, so by (D) meet each other: one per part. d=3: |N_k|=1, (*).
   d>=4: they lie in two parts and all meet, so S_D has 2 parts and D is disconnected as a class: contradiction. Same with C,D swapped.
 4b. Both complete, neither support contains the other: a D-line in a part outside S_C gives sum c<=r-1, and sum d<=r-1. So sum k<=2(r-1), and by (II)
   p receives >=(d-2)(r-1)/2>d-2.
 4c. Both complete, S_D⊆S_C=[d], |S_D|=m>=2. Call i∈S_D good if some c_i≁d_i. Two good i,j: c_i,d_j,c_k,d_i,c_j is a P5 (k any third part). So at most one good
   index; for bad i, c_i=d_i=1, k_i=1, and a_i gives p >=(r-2)/2>=1. If m=d: total >=d-1. If s=d-m>=1: on the lines outside S_D p is the only degree>=3
   point, and a line of D_i meets all C_j, j≠i, so sum_{l∉S_D}c_l<=r-m; these lines give >=s(r-1)-(r-m)=(s-1)(r-1)+(m-1).
   Total >=3(s-1)+2(m-1) > (s-1)+(m-1)=d-2.

(II) No line has three points of degree>=3. Suppose a=a_1 has p,q,s. K_q,K_s = lines of N_1 through q,s, each >=2.
 Case 1: impossible, N independent. Case 2: d>=4 has |N_1|=1; d=3: D∩N_1, E∩N_1 are independent and miss e, so K_q={x,w},K_s={x',w'} with x,x'∈D,
 w,w'∈E, and w,x,g,x',w' is a P5. Case 3, a in the special part: at most one u in each K; if c,c'∈K_q∩C, C is complete, c needs an h off all a_i, F2 gives
 h~c' too, contradicting (D). So K_q={u,c},K_s={u',c'}, and c,u,g,u',c' (g∈N_2) is a P5. a not special: some u meets two lines of K_q, contradicts (D).
 Case 4: K_q={x,w},K_s={x',w'}, x,x'∈C, w,w'∈D; g∈C∩N_j, j≠1, meets w,w' hence misses x,x': x,w,g,w',x' is a P5. QED

Test: discharge_test.py checks (II) and "receives > d-2" on all 35 connected (P5,diamond)-free graphs with a triangle and m>=2 on <=9 vertices and 958
blow-ups of the primes on 6-9 vertices: no failure (minimum surplus 1). This is a sanity test, not part of the proof.
