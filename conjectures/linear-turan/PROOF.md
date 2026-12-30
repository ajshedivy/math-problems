# Conjectures 5.1 and 5.2 of arXiv:2612.46824v1 are false; corrected sharp bounds

Definitions as in the paper: linear r-graph; P_k linear path (nonconsecutive edges disjoint); C_3 = three edges
meeting pairwise in three distinct points; P_4'' = P_4 (e1..e4) plus e5={x3,x10,x11}, where x3=e1∩e2.

## A. Conjecture 5.1 (ex_r^lin(n,{C3,P5}) <= 3n/(3r-5) for n>=5r-4): false for every r>=4
Grid G_r: points [r]x[r], edges the r rows and r columns. Linear, r^2 points, 2r edges.
Triangle: two of three edges are parallel, hence disjoint. P_4: consecutive edges alternate row/column, so e1 and e4
are a row and a column and meet; so no P_4, a fortiori no P_5.
r^2 >= 5r-4 iff (r-1)(r-4)>=0. 2r > 3r^2/(3r-5) iff 3r>10. So violated at n=r^2 for all r>=4 (r=4: 8 edges, bound 48/7).
Disjoint copies violate it for infinitely many n. (r=3 is the paper's theorem and is unaffected.)

## B. Conjecture 5.2 (ex_3^lin(n,{C3,P4''}) <= 3n/4 for n>=11): false
GQ(2,2): points = 2-subsets of [6], triples = perfect matchings of K6. 15 points, 15 triples, bound 45/4.
Theorem B. ex_3^lin(n,{C3,P4''}) <= n for all n, equality iff the system is a disjoint union of GQ(2,2)'s (so 15|n).
Proof. Take a component H, a point x of degree d>=3 with lines a1..ad. Let y in a1\{x}, e3≠a1 a line on y, z in e3\{y},
e4≠e3 a line on z. No triangle => e3 misses a2..ad, x not in e4, e4 misses a1, and e4 meets at most one a_i.
If i,j>=2 are distinct and e4 misses both, then (a_i,a1,e3,e4)+a_j is a P4''. So e4 meets at least d-2 of a2..ad: d-2<=1.
 (i) If H has a point x with d>=4, every such z has degree 1. So the edges are a1..ad and m further ones, each with 2 private points:
     d+m edges on 1+2d+2m points, density <1/2.
 (ii) Otherwise all degrees <=3 and 3e = sum of degrees <= 3v.
Equality: 3-regular, triangle-free. The two lines ≠e3 through z each meet a2∪a3, so (no triangle) one meets a2, the other a3.
Hence every line on a point at distance 2 from x meets N(x); by connectedness every point is within distance 2, and every line not on x
meets exactly one line on x. That is GQ(2,2), which is unique. Conversely in GQ(2,2) the two lines ≠e3 on z meet a2 and a3
respectively, so no P4''. QED

## C. Correct bound replacing 5.1
Theorem C. For r>=4, ex_r^lin(n,{C3,P5}) <= 2n/r, with equality whenever r^2 | n. Equality iff each component is G_r or
(r even) the 5r/2-edge system whose intersection graph is C5 with each vertex blown up to r/2 independent vertices.
USES A CITED THEOREM (Brandstädt, DAM 138 (2004) 13-27): prime (P5,diamond)-free graphs are matched co-bipartite, thin spiders,
enhanced bipartite chain graphs, or have <=9 vertices. (Quoted from secondary sources; consistent with our enumeration to 11 vertices.)
Proof. The bound says average degree <=2. No isolated points wlog, H connected. L = intersection graph on the edges.
C3-free => triangles of L come from pencils, so L is diamond-free, maximal cliques = points of degree >=2. P5-free => L has no induced P5.
m(v) = number of maximal cliques at v (<=r). X(L) = sum_{|C|>=3}(|C|-2) - sum_v (r-m(v)) = sum_p (deg p -2). Need X<=0.
If L is triangle-free X = -sum(r-m) <=0, equality iff L is r-regular.
Claim: L connected with a triangle => X<0. Take a minimal L (fewest vertices) with a triangle and X>=0.
 1. No vertex a has m(a)=1: L-a is connected, and X(L)-X(L-a) <= 1-(r-1) < 0 if a's clique has size >=3, = -(r-1)+1 < 0 if size 2;
    so X(L-a)>0, impossible for triangle-free L-a and for smaller L-a with a triangle.
 2. Complement of L disconnected: diamond-free forces L complete, K1 + disjoint cliques, or complete bipartite: m=1 vertex or no triangle.
 3. Otherwise L is a prime Q with vertices replaced by modules. A module containing an edge has a clique as neighbourhood, and
    (diamond-free) its vertices have m=1: excluded by 1. So modules are independent sets; a vertex of Q in a triangle has module size 1.
 4. Q matched co-bipartite: cliques of size s>=3, perfectly matched (else m=1): demand 2(s-2) < supply 2s(r-2).
    Thin spider: leaves have m=1. Enhanced bipartite chain: the only triangle is abc and a has m=1.
    |Q|<=9: primes.out lists all with a triangle and no triangle-vertex of m=1. lp.py: min over real blow-up sizes s>=1 and r>=4
    of sum_v(r-m_v) strictly exceeds the demand in every case (each s_v(r-m_v) >= r-m_v). QED
Equality: L connected, triangle-free, P5-free, r-regular. Bipartite: 2K2-free, so a chain graph, regular => K_{r,r}. Non-bipartite: contains an
induced C5; every other vertex has exactly two (nonadjacent) neighbours on it, no vertex is farther, and L is a complete blow-up of C5;
regular => all classes r/2.

## Checks
check1.py (backtracking), check2.py (all k-subsets + isomorphism; GQ from the symplectic form): both counterexamples confirmed.
enum52.py: all connected {C3,P4''}-free systems with <=13 edges satisfy e<=v (also: 10 edges on 13 points already beats 3n/4).
enum_L.py: r=3 recovers the paper's theorem (X=3 only at a unique 9-edge system, checked to 11 edges); r=4,5: X<0 in every case to 14 edges.
primes.py/primes.out, lp.py/lp.out: finite part of Theorem C.
