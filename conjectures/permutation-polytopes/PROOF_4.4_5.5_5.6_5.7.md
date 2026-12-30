# Four open items of "On permutation polytopes" (Baumeister, Haase, Nill, Paffenholz, Adv. Math. 222 (2009), arXiv:0709.1615)

Found and written by AI, 30 Dec 2026. Not reviewed by a human.

| Item | Published statement | Answer |
|---|---|---|
| Conjecture 4.4 | "There are no four-dimensional faces of permutation polytopes having the combinatorial type of Q_1 or Q_2 (see Table 2)." | **True** (section 2) |
| Question 5.5 | Is there a centrally symmetric face of a permutation polytope that is not composable as products or free sums of lower dimensional centrally symmetric faces? | **Yes**, the 6-dimensional demicube (section 3) |
| Conjecture 5.6 | "The free sum of centrally symmetric faces of permutation polytopes can be combinatorially realized" as a face of a permutation polytope. | **True**, even up to affine equivalence (section 4) |
| Conjecture 5.7 | "Let F be a face of a permutation polytope. Then the wedge over a face F' of F can be combinatorially realized as a face of a permutation polytope, if (or only if) the complement of F' in F is a face of F." | "only if" **true** (section 5), "if" **false** (section 6): F = Birkhoff polytope B_3, F' a suitable triangle |

Wording as returned by a page reader, not checked against the printed journal version. "Complement of F' in F" means the set of vertices of F not in F'
(the paper's Remark 4.5 uses the same property).

## 0. Notation
G <= Sym(n); g in G is also its permutation matrix; h_{ij} = 1 iff h(i) = j. P(G) = conv(G). "Vertex" of a face means element of G in it.

## 1. Three lemmas

**Lemma 1 (known; Cor. 3.4 of the paper).** The smallest face S(x,y) of P(G) containing x, y in G has vertex set {h in G : h(i) in {x(i),y(i)} for all i}.
It is centrally symmetric, x and y are antipodes, and its vertices are x z_I in G, where z_I is the product of a set I of nontrivial cycles of x^{-1}y; the antipode of x z_I is x z_{I^c}.
Proof. The set {h : h_{ij} = 0 whenever j is not x(i) or y(i)} is a face containing x and y. Put g = x^{-1}y. If h is in it, k = x^{-1}h satisfies k(i) in {i,g(i)}.
If k(i) = g(i) != i then k(g(i)) != g(i), so k(g(i)) = g(g(i)); hence k is a product of cycles of g. Then h' = x k^{-1} g is in G (cycles commute), it is the complementary product,
and h + h' = x + y as matrices. So h lies in every face containing (x+y)/2, i.e. in S(x,y). []

**Lemma 2 (separation).** Let F be a face of P(G), [y,z] an edge of F and x another vertex of F. Then there is a point i with x(i) not in {y(i),z(i)}.
Consequently, for j = x(i), the vertex sets K = {h in F : h(i) = j} and F \ K are both faces of F, x in K, y and z not in K.
Proof. F is a face of P(G), so [y,z] is also an edge of P(G) and S(y,z) = {y,z}. If there were no such i, then x in S(y,z) = {y,z} by Lemma 1. K and its complement are the faces where the 0/1 coordinate h_{ij} is 1 and 0. []

**Lemma 3.** If F is a centrally symmetric face of P(G), dim F >= 1, e in F, then with g the antipode of e and z_1,...,z_k the nontrivial cycles of g,
the vertices of F are the z^x := prod z_c^{x_c} with x in X(F) := {x in {0,1}^k : z^x in G}, x -> z^x extends to an affine isomorphism conv X(F) -> F, and
X(F) = L cap {0,1}^k, where L is the Z-span of X(F). Also 0 and (1,...,1) are in X(F).
Proof. The centre (e+g)/2 is an interior point of F, so F = S(e,g), and Lemma 1 gives the vertices. The matrix of z^x is affine and injective in x.
The map Z^k -> Sym(n), x -> z^x, is a homomorphism; it maps X(F), hence L, into G. So a 0/1 vector in L is in X(F). []
(Any face can be moved so that it contains e: left multiplication by a permutation matrix is linear and maps P(G) to itself.)

## 2. Conjecture 4.4 is true
Facets (read from the authors' TeX file, whose numbering we use; they give the f-vectors printed in Table 2): 
Q_1: 01234, 12345, 0125, 1356, 0136, 0156, 0256, 2456, 0246, 3456, 0346. 
Q_2: 012345, 2456, 1356, 1256, 0126, 0137, 0167, 0267, 0247, 0347, 2467, 1367, 3567, 4567, 3457.

All ways of splitting the vertex set into two complementary nonempty faces:
Q_1: 012|3456, 01234|56, 0125|346, 013|2456, 0136|245, 024|1356, 0246|135, 0346|125, 056|1234, 06|12345.
Q_2: 012345|67, 0126|3457, 0137|2456, 0247|1356, 0347|1256.

Q_1: {1,6} is an edge (= 1356 cap 0136 cap 0156). In each of the ten splittings, vertex 3 is in the same part as 1 or as 6. This contradicts Lemma 2 with x = 3.
Q_2: {0,6} is an edge (= 0126 cap 0167 cap 0267). In each of the five splittings, vertex 1 is in the same part as 0 or as 6. Contradiction with x = 1. []

With Theorem 4.3 of the paper (21 candidate types, 19 realised) this completes the list of combinatorial types of 4-dimensional faces of permutation polytopes: exactly 19.
(That sentence relies on the paper's theorem, which was not re-proved here.)
The list of splittings is a finite computation from the facet lists: check_faces.py (exact arithmetic).

## 3. Question 5.5: yes
Let G <= S_12 be the group of all products of an even number of (1 2),(3 4),...,(11 12); G = Z_2^5. P(G) is affinely D = conv{w in {0,1}^6 : |w| even}, dimension 6, 32 vertices, centrally symmetric because (1,...,1) is even.
D is not a product A x B with dim A, dim B >= 1: the facet of D cut off at an odd word is a 5-simplex. Facets of A x B are A' x B or A x B'. A product of two polytopes of positive dimension is not a simplex, so A' (or B') is a point, A (or B) is a segment, the other factor is a simplex of dimension 5, and D would have 12 vertices.
D is not a free sum A + B with dim A, dim B >= 1: in a free sum every vertex of A is joined by an edge to every vertex of B, so the graph of non-edges is disconnected.
In D, two even words at distance 4 are not joined by an edge (by Lemma 1 their smallest face has 8 vertices), and the words of weight 4 generate the group of even words of length 6 (e.g. 111100 + 110110 = 001010), so the graph of non-edges is connected. []

## 4. Conjecture 5.6 is true
**Theorem.** If F_1, F_2 are centrally symmetric faces of permutation polytopes, the free sum of F_1 and F_2 (centres identified) is affinely equivalent to a face of a permutation polytope P(H), H abelian.
Proof. If one of them is a point there is nothing to do. By Lemma 3 let X_1 in {0,1}^k, X_2 in {0,1}^l be the vertex sets, L_1, L_2 their Z-spans, X_i = L_i cap cube, all-ones in X_i.
Let N = 2kl with coordinates (c,d,+), (c,d,-), c <= k, d <= l. Put
  p(x)_{cd+} = p(x)_{cd-} = x_c  (x in X_1),    q(y)_{cd+} = y_d, q(y)_{cd-} = 1 - y_d  (y in X_2).
Let B be the Z-span of V = p(X_1) u q(X_2) in Z^N.

*Claim: B cap {0,1}^N = V.* An element w of B has w_{cd+} = u_c + v_d and w_{cd-} = u_c + b - v_d with u in L_1, v in L_2, b in Z. Put X_c = 2u_c + b - 1, Y_d = 2v_d - b.
Then 2w_{cd+} - 1 = X_c + Y_d and 2w_{cd-} - 1 = X_c - Y_d. If w is 0/1, both are +-1, so for every (c,d) either X_c = +-1, Y_d = 0 or X_c = 0, Y_d = +-1.
If some Y_d != 0 then all X_c = 0 and then all Y_d = +-1. Otherwise all Y_d = 0 and all X_c = +-1.
 - Y = 0: b = 2v_d is even, x := u + (b/2)(1,...,1) is in L_1, and w_{cd+} = w_{cd-} = x_c. So x is 0/1, x in X_1, w = p(x).
 - X = 0: b is odd, s := (1-b)/2 = u_c, y := v + s(1,...,1) is in L_2, w_{cd+} = y_d, w_{cd-} = s + b - v_d = 1 - s - v_d = 1 - y_d. So y in X_2, w = q(y). 

*The group.* Z^N/B = T + Z^r with T finite. Choose M = |T| m >= 3 with m larger than every absolute value of a free coordinate of the class of a 0/1 vector.
Let zeta_1,...,zeta_N be disjoint cycles of length M and H = {prod zeta_a^{w_a} : w in B}. If w is 0/1 and prod zeta_a^{w_a} in H, then w in B + M Z^N, so its class lies in M(T + Z^r) = 0 + M Z^r, hence is 0 by the choice of m, so w in B and w in V.
Let zeta = prod zeta_a. The face {h : h_{ij} = 0 unless j in {i, zeta(i)}} of P(H) has as vertices exactly the elements of H with all exponents 0 or 1, that is V, and it is affinely conv V.

*It is the free sum.* The affine map R^k x R^l -> R^N, (X,Y) -> ((X_c + Y_d + 1)/2, (X_c - Y_d + 1)/2) is injective. It sends (2x-1, 0) to p(x) and (0, 2y-1) to q(y). So conv V is an affine image of conv((2X_1 - 1) x 0 u 0 x (2X_2 - 1)), the free sum of F_1 and F_2 at their centres. []

## 5. Conjecture 5.7, "only if" is true
Let W be a face of some P(G) combinatorially equivalent to the wedge over the face F' of F, F' not empty, F' != F (otherwise trivial: the whole vertex set and the empty set count as faces). W has facets B, T (bottom, top), each combinatorially F, B cap T = F', and every vertex of W is in B u T.
A vertex u of F outside F' has two copies u_0 in B \ T and u_1 in T \ B. Besides faces inside B or T, the faces of W are the wedges over E cap F' of E, for faces E of F.

**Lemma 4.** z := u_0^{-1}u_1 is the same for all vertices u in F \ F', and all u_0 agree on J := supp(z).
Proof. Let u != u' and let E be the smallest face of F containing both. The smallest face S of W containing u_0 and u'_1 is the wedge over E cap F' of E. By Lemma 1 it is centrally symmetric.
S cap B and S cap T are facets of S; the antipode of a point of a facet is not in that facet. A vertex v in E cap F' lies in both, so its antipode would be a vertex of W outside B u T, impossible. So E cap F' is empty and S is combinatorially the prism over E.
The antipodal map sends S cap B to a facet disjoint from it, which is S cap T. It is a combinatorial automorphism sending u_0 to u'_1. The only neighbour of u_0 in S cap T is u_1 and the only neighbour of u'_1 in S cap B is u'_0, so u_1 and u'_0 are antipodes.
By Lemma 1, u_1 = u_0 z_I, u'_0 = u_0 z_{I^c}, u'_1 = u_0 z_I z_{I^c}. So u'_0^{-1}u'_1 = z_I = u_0^{-1}u_1, and u'_0 agrees with u_0 on supp(z_I). []

Put delta = u_1 - u_0 (matrix difference). By Lemma 4 delta does not depend on u: it only involves the rows in J, where all u_0 agree and all u_1 = u_0 z agree.

Let K be the smallest face of W containing all u_0, u in F \ F'. K is in B. Suppose K has a vertex v in F'. All matrices in K have entry 1 at (j, u_0(j)), j in J, so v = u_0 on J, v z in G and vz - v = delta.
The barycentre p of the u_0 is a positive convex combination of all vertices v_1,...,v_m of K. The same argument gives v_i z in G, v_i z = v_i + delta. Now p + delta is the barycentre of the u_1, a point of W, and is a positive combination of the v_i z. So all v_i z lie in W.
Let beta be an affine function, zero on B and positive on W \ B. Its linear part satisfies beta(delta) = beta(u_1) - beta(u_0) > 0, so beta(vz) > 0, vz is not in B, vz = u_1 for some u in F \ F', and v = u_1 - delta = u_0. This contradicts v in F'.
So the vertices of K are exactly the u_0, and F \ F' is the vertex set of a face of B = F. []

## 6. Conjecture 5.7, "if" is false
Let F = B_3 = P(S_3), with even elements a_1,a_2,a_3 and odd elements b_1,b_2,b_3. It is 4-dimensional with six vertices and a_1+a_2+a_3 = b_1+b_2+b_3; a set of vertices is a proper face iff it contains neither {a_1,a_2,a_3} nor {b_1,b_2,b_3}.
Let F' = {a_1,a_2,b_3}. Then F' and its complement {b_1,b_2,a_3} are both faces. F' is not a facet. Wedges over such faces are in scope: the paper itself forms one in its Theorem 4.3.

**Theorem.** The wedge over F' of B_3 (dimension 5, 9 vertices, 11 facets) is not combinatorially equivalent to a face of any permutation polytope.
Proof. Suppose W is one. By Lemma 4 delta = u_1 - u_0 is the same for the three vertices outside F'. Let beta be affine, zero on B, positive on W \ B. On T, beta is 0 on the three vertices of F' and takes one value t = beta(u_0) + beta(delta) = beta(delta) > 0 (linear part) on the other three.
T is combinatorially B_3. Name its vertices a_1,a_2,b_3 (in F'), b_1,b_2,a_3. Six points spanning dimension 4 have one affine dependence, and since {a_1,a_2,a_3}, {b_1,b_2,b_3} are the minimal non-faces it is
  A_1 a_1 + A_2 a_2 + A_3 a_3 = C_1 b_1 + C_2 b_2 + C_3 b_3, all coefficients > 0, both sums 1.
Applying beta/t: A_3 = C_1 + C_2, hence C_3 = A_1 + A_2.
{a_1,a_3} is an edge of T. By Lemma 2 there is a point i with j := b_3(i) not in {a_1(i), a_3(i)}. Compare the entry (i,j) in the dependence: on the right it is at least C_3, on the left at most A_2. So C_3 <= A_2 < A_1 + A_2 = C_3, a contradiction. []

## 7. Machine checks
- A separate AI session listed all permutation groups of order 4 to 36 on at most 8 points with polytope dimension at most 9 and found no wedge that contradicts section 5.
- check_faces.py (exact rational arithmetic, facet lists only). For a combinatorial type it enumerates every space of functions spanned by 0/1 indicator functions of complementary face pairs that has the right dimension, and tests whether it gives the right face lattice and satisfies Lemma 2. Any face of a permutation polytope passes. Q_1, Q_2 and wedge(B_3,F') have no passing space. Controls that are known to be faces (B_3, octahedron, wedge over a facet of the octahedron) pass. For the wedge this does not use section 6.
- check_freesum.py: builds the group of section 4 for seven pairs (up to 16 cycles) and confirms by going through all 0/1 vectors that the face has exactly the expected vertices; checks the two facts used in section 3.
- Not machine checked: Lemma 4 and section 5 in general; section 4 in general.
- check_wedge_onlyif.py: for all faces F' of square, octahedron, prism, square pyramid (all) and B_3 (one per symmetry class) the necessary test passes exactly when the complement is a face, except F' = {0,1,3} in B_3, the counterexample. "Passes" is necessary, not proof of realisability.
