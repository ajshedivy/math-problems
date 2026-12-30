# Question 7.2 of R. Sanyal, "Unconditional Lattices" (arXiv:2612.45590v1, 28 Dec 2026): answer NO for every d >= 4

**Scope.** This reads the question for given involutions. Whether some other choice of automorphisms always works is not settled here. Others published the answer for d = 4 first; see [../README.md](../README.md).

Quoted: "Question 7.2. Let L be an unconditional lattice of rank d+1 that is Cohen-Macaulay over some field.
Does every nonempty subset of [d] occur as the support of an element of L?"  (The paper proves yes for d <= 3.)

Theorem. For every d >= 4 there is an unconditional lattice L of rank d+1, Cohen-Macaulay over every field,
in which {1,2,3} is not the support of any element.

## Step 1: a small unconditional lattice M (not CM)
For i in [d] fix a partition [d]\{i} = A_i u B_i. For a finite set S let C(S) be the poset of nonzero vectors in
{0,+,-}^S, u <= v iff v agrees with u on supp(u) (proper faces of the cross-polytope; C(empty)=empty).
For i in [d], e=+-1 let P(i,e) = C(A_i) (+) {m} (+) C(B_i) (ordinal sum, C(A_i) at the bottom).
M = {0,1} u disjoint union of the 2d posets P(i,e), different pieces incomparable.
s_i maps P(i,e) to P(i,-e) identically; for j != i, s_j flips coordinate j in P(i,e).
* Lattice: in a piece, two elements of C(A_i) have join in C(A_i) or m; two of C(B_i) have join in C(B_i) or 1; meets dually
  (C(S) with 0,1 added is a lattice). Elements in different pieces have join 1, meet 0.
* Supports: a in C(A_i) or C(B_i) has support {i} u supp(a); m has support {i}. An element of P(i,e) is fixed by s_I iff
  i not in I and I misses supp(a), iff it is fixed by every s_j, j in I. So Fix(s_I)=M_I.
* Rank: maximal chains of M have |A_i|+1+|B_i| = d proper elements. For I != [d], M_I is 0,1 and the pieces with i not in I,
  with A_i, B_i replaced by A_i\I, B_i\I, so all maximal chains have d-|I| proper elements. M_[d]={0,1}.
So M is unconditional of rank d+1. For d >= 3 choose A_1={2}, A_2={3}, A_3={1} (so 3 in B_1, 1 in B_2, 2 in B_3), A_i arbitrary for i>3.
A support {1,2,3} would need i in {1,2,3} with [3]\{i} inside A_i or B_i: impossible.
* Topology: an open interval (x,y) of M other than (0,1) lies in one piece and is an ordinal sum of C(.)-intervals and possibly the
  point m, i.e. a join of spheres and points; it is spherical of dimension rk y - rk x - 2, and so are all its intervals. Proper part of M:
  2d contractible (cone point m) pieces, so its reduced homology is concentrated in degree 0.

## Step 2: a free factor Z
G=<s_1..s_d>=(Z/2)^d. Z = simplicial complex G*G*...*G (d copies of the discrete set G), with empty face; G acts by translation on
each copy. Z has rank d, all links are joins of discrete sets, hence spherical; every nonempty face has trivial stabilizer.

## Step 3: L
L = {(f,z): f in M\{1}, z in Z, rk f + |z| <= d} u {1}, componentwise order, diagonal G-action.
* Lattice: componentwise meets exist (the set is a down-set of a product of meet-semilattices), and 1 is added: finite meet-semilattice with 1.
* Graded of rank d+1: rank function rk f+|z|; if rk f+|z| < d then |z| < d and z can be enlarged, so maximal elements have rank d.
* Unconditional: if I nonempty and s_I fixes (f,z) then z=empty (free action), so Fix(s_I)=Fix_M(s_I)=M_I (f <-> (f,empty)), which is
  also L_I, graded of rank d+1-|I|. (rk f <= d always, so all of M\{1} is present.)
* Supports: (f,empty) has the support of f in M; (f,z), z nonempty, has support [d]. As d >= 4, {1,2,3} != [d] is missing.
* CM over any field K. Let Q=(M\{1}) x Z, q=(f,z).
  (a) Intervals (q,q'), q' != 1: [q,q'] is a product of a lower-bounded interval [f,f'] of M (f' != 1; CM by Step 1) and a Boolean lattice, so CM.
  (b) Intervals (q,1). Q_{>q} is homeomorphic (Quillen/Walker) to the join of M_{>f} (proper part, 1 removed) and Z_{>z}=link of z.
      dim Z_{>z} = d-|z|-1, spherical. For f != 0, M_{>f} is spherical of dimension d-rk f-1; for f=0 its reduced homology is only in degree 0.
      So the join has zero reduced homology below degree 2d-rk f-|z|-1 >= d - rk q (f != 0; since rk f <= d, with value 2d - rk q - 1 >= d-rk q),
      respectively below degree 0+(d-|z|-1)+1 = d-rk q (f=0). In both cases H~_j(Q_{>q})=0 for j < d-rk q-1.
      Pass from L_{>q}\{1} = {q'>q, rk q' <= d} to Q_{>q} by adding the elements q' of rank > d in increasing rank. Each addition glues a cone over
      (q,q'), spherical of dimension rk q'-rk q-2 >= d-rk q-1 by (a), so H~_j is unchanged for j < d-rk q-1. Hence the proper part of [q,1]_L,
      of dimension d-rk q-1, has reduced homology only in its top degree.
  (a),(b) are the definition of CM.  QED

Remark. Every I != [d] such that no i in I has I\{i} inside A_i or B_i is missing. For random partitions and large d this is most I != [d] with |I| >= c log d. (Corrected 30 Dec: an earlier version said every such I, which is false.)
Remark. This does not answer Question 7.1 (|L| >= 3^d+1): these L are far larger than 3^d+1.

## Computer check
Separate smaller explicit example for d=4: L1402.txt (1402 elements; q72b.py). Same idea, but Z = V1*V2*V3*V4 with |V1|=|V2|=|V3|=4, |V4|=2 and
"rank sum <= d" replaced by disjointness of colour sets. check.py (Python, mod 2 and 3) and verify.cpp (independent C++, reads only
the cover relations and four permutations, mod 1000003) both confirm: lattice, Def. 1.3, CM of all intervals, no element of support {1,2,3}.
CM mod p implies CM over Q. family.py checks Step 1 for d=3,4,5.
