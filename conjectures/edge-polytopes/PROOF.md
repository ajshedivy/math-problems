# Edge polytopes of connected graphs: Ehrhart roots far to the right of the strip -D <= Re <= D-1

**Source.** T. Matsui, A. Higashitani, Y. Nagazawa, H. Ohsugi, T. Hibi, *Roots of Ehrhart polynomials arising from graphs*, J. Algebraic Combin. 34 (2011) 721-749,
arXiv:1003.5444. Conjecture 0.1 there (Beck, De Loera, Develin, Pfeifle, Stanley 2005): "All roots alpha of Ehrhart polynomials of lattice D-polytopes satisfy
-D <= Re(alpha) <= D-1." The paper tests it for edge polytopes P_G and reports that it holds for all connected simple graphs with at most 9 vertices, with all roots in the left half
plane. Question 1.1: "For any d and any connected simple graph G of order d, is i(P_G, m) always a stable polynomial?" (Wording read through a page-reading tool.)

**What was known.** The conjecture for ALL lattice polytopes was refuted by Higashitani (2012) and by Ohsugi-Shibata (2012, smooth Fano). Question 1.1 was answered negatively in
the public repository github.com/lluiseriksson/edge-polytope-stability-disproof (roots with arbitrarily large real part; its README does not compare them with D). A further public item,
pull request 2731 of github.com/1337isnot1337/solved-conjectures ("Prove the edge-polytope Ehrhart counterexamples in Lean"), could not be opened;
that repository's own history and proof files show that its edge-polytope item is about negative coefficients (Ferroni-Higashitani Conjecture 4.9(i)), not about roots.
So the negative answer to Question 1.1 is NOT first. What we did not find anywhere: the strip itself fails for edge polytopes, with roots of order D^2.
**Fair wording.** The strip bound, known to fail for general lattice polytopes, also fails for edge polytopes of connected simple graphs, with real parts of order D^2. This does not
disprove a conjecture about edge polytopes, because the source poses none about the strip there. We found no earlier answer. Issue 1076 of github.com/lizaixi01/paper-audit-desk, an automated check of the source paper, does not mention the strip.
**Closest earlier work.** Matsui et al., *Ehrhart series for connected simple graphs*, arXiv:1102.4804. Its Theorem 3.3, Fact 4.1 and Lemma 4.5 already contain
the product formula over blocks, the numerators for cycles and the Rodriguez-Villegas argument, so Theorem A(b) below is not new in substance. Its Proposition 4.6 proves that the strip HOLDS for
bipartite polygon trees (even cycles glued along edges). That does not contradict Theorem 1: a theta graph is a polygon tree only if one of its paths is a single edge.

## General theorem (even subdivisions of any graph)

G: connected loopless multigraph, n vertices, m >= 1 edges, g = m-n+1, r = n-1. G_{2k}: every edge replaced by a path with 2k edges (simple, connected, bipartite). D = dim P = n+m(2k-1)-2, so D+1 = 2km-g.
f_i = number of forests of G with i edges; h_G(X) = sum_i f_i X^i (1-X)^{r-i} = X^r T_G(1/X,1), the h-polynomial of the independence complex of the graphic matroid.

**Theorem A.** (a) h*(P_{G_{2k}}; q) = (1+q+...+q^{k-1})^g h_G(q^k).
(b) If G is a cactus (every block a single edge or a cycle), all roots of E for every k are -1,...,-(D-s) or lie on Re = -(D+1-s)/2, s = deg h*; the strip holds.
(c) If G is not a cactus, then there is c > 0 depending on G such that for all large k, E has a root with real part > c k^2, hence > D-1. So the strip bound fails for all sufficiently fine even subdivisions
of every non-cactus graph. More precisely, for each root X0 of h_G, X0 != 1, and L = -log X0 != 0 (any branch), E has roots z_k with z_k/k^2 -> 2m/L.

*Proof of (a).* As in Theorem 1 below, a lattice point x of the cone is x = sum y_e(e_a+e_b), y integral >= 0 (total unimodularity). On the path of edge e of G (orient e) the inner coordinates determine y up to
w(1,-1,...,1,-1), total unchanged. Normalise: minimum over odd places 0; let U_e >= 0 be the minimum over even places; w_e runs over 0..U_e. The coordinates of x at the vertices of G are
const + sum_e w_e a_e, a_e = (unit vector of the tail) - (unit vector of the head). So for given normalised y the number of x is the number of distinct vectors sum w_e a_e, 0 <= w_e <= U_e, which by total
unimodularity is the number of lattice points of the zonotope sum [0,U_e a_e], i.e. sum over forests F of prod_{e in F} U_e (Stanley). With A, C as in Theorem 1,
sum E(t)q^t = sum_F A^{m-|F|} C^{|F|} = (1-q)^{-2km} sum_F (1-Q)^{m-|F|} Q^{|F|} = (1-Q)^g h_G(Q)/(1-q)^{2km}, Q = q^k. Multiply by (1-q)^{2km-g}.

*Proof of (b).* h_G is multiplicative over blocks: 1 for a bridge, 1+X+...+X^{l-1} for a cycle of length l (l >= 2). So all roots of h* have modulus 1; the claim is the theorem of Rodriguez-Villegas
(*On the zeros of certain polynomials*, Proc. AMS 2002). Here 1 <= s <= D or h* = 1, and all these real parts lie in [-D, 0).

*Proof of (c).* Let (1-X)^g h_G(X) = sum c_j X^j (degree <= m). As in Theorem 1(b) with M = 2km-1: M! t^{-M} exp(-2m^2/tau) E(k^2 tau) -> (1-X)^g h_G(X), X = exp(-2m/tau), uniformly on compact
subsets of C\{0}; Hurwitz gives the last sentence. It remains to find a root X0 of h_G with |X0| < 1 that is not a non-negative real; then with the principal branch Re L = log(1/|X0|) > 0 and
Re 2m/L = 2m Re L/|L|^2 > 0. h_G has coefficients >= 0 (matroid complexes are shellable) and h_G(0) = 1, so it has no root in [0,infinity). Drop the bridges (factor 1): h_G is the product over the other
blocks B, with leading coefficient prod T_B(0,1). The product of the moduli of the roots is 1/prod T_B(0,1), so it suffices that T_B(0,1) >= 1 for every bridgeless B and >= 2 for a 2-connected B that is not a cycle.
 First claim: induction on edges; if all edges are loops, T(0,1) = 1; else for a non-loop e (not a bridge) T(B) = T(B-e)+T(B/e) >= T(B/e) >= 1, as B/e is bridgeless and T(0,1) >= 0 always.
 Second claim: take the last ear P of an ear decomposition of B, B' = B minus P, 2-connected or a cycle. While P has >= 2 edges, deleting one edge e of P makes the others bridges, so T(B-e;0,1) = 0 and
 T(B) = T(B/e). When P is a single edge e, B-e = B' and B/e are bridgeless, so T(B) = T(B')+T(B/e) >= 2. QED

**Theorem B (any path lengths near 2k).** Let G be as above and c >= 0 fixed. Replace each edge e by a path of length l_e with |l_e - 2k| <= c so that the result G' is bipartite. If G is not a cactus, then for
all large k the Ehrhart polynomial of P_{G'} has a root with real part > c' k^2 (c' > 0 depending on G), hence > D-1; the limit points of (roots)/k^2 are the same as in Theorem A(c).

*Proof.* Let o_e, v_e be the numbers of odd and even places on the path of e; o_e = v_e = l_e/2, or o_e = v_e+1. Normalise y on each path as before (minimum over odd places 0, minimum U_e >= 0 over even places, shift
0 <= w_e <= U_e). The total is sum|y| + sum_{l_e odd} w_e. At the vertices of G the shift contributes sum w_e a_e with a_e = u-v (l_e even) or u+v (l_e odd). Colour G' with two colours and change the sign of the
coordinates of one colour: every a_e becomes +-(u-v), because the ends of e have equal colours exactly when l_e is even. So the a_e are the columns of an oriented incidence matrix of G, totally unimodular.
 Fix real costs h_e, generic, so that no signed cycle sum of h vanishes. For a lattice point z = sum w_e a_e of the zonotope the linear program "minimise sum h_e w_e, sum w_e a_e = z, 0 <= w <= U" has a unique optimum
(two optima would differ by an integer circulation of cost 0 that splits into residual cycles, each of cost exactly 0), and it is integral. An integral w is this optimum iff no directed cycle of negative cost is
residual, i.e. iff every signed cycle of negative cost has an edge e used forward with w_e = U_e or backward with w_e = 0. So lattice points x correspond bijectively to pairs (normalised y, integral w with this
property), and the property depends only on the pattern sigma_e in {U_e = 0; w_e = 0 < U_e; w_e = U_e > 0; 0 < w_e < U_e}. Let S be the set of allowed patterns; it depends only on G, h and the orientation.
 Summing q^{|y|} (times q^{w_e} if l_e is odd) over one path for each of the four cases gives, over the denominator (1-q)^{l_e}, writing o,v for o_e,v_e:
    (1-q^o)(1-q^v),   q^v (1-q^o),   q^o (1-q^v),   q^{o+v}.
(Even: sum over U of q^{vU} times 1, 1, 1, U-1, times (1-q^o)(1-q^v). Odd: the shift w = U gives q^{vU+U} = q^{oU}; and sum_{1<=w<U} q^{vU+w} = sum_w q^w q^{v(w+1)}/(1-q^v) = q^{v+o}/((1-q^v)(1-q^o)).)
Hence sum E(t) q^t = N(q)/(1-q)^{sum l_e}, N = sum_{sigma in S} prod_e (these numerators): a bounded number of terms, bounded integer coefficients independent of k, exponents jk+O(1). The computation of Theorem 1(b) with
M = sum l_e - 1 = 2km+O(1) gives M! t^{-M} exp(-M^2/(2t)) E(k^2 tau) -> N_0(X), X = exp(-2m/tau), where N_0 arises from N by replacing q^{jk+O(1)} by X^j. For l_e = 2k for all e, Theorem A(a) gives
N(q) = (1-Q)^g h_G(Q) with Q = q^k for every k, so N_0(X) = (1-X)^g h_G(X). The rest is as in Theorem A(c); D = n + sum(l_e - 1) - 2 = O(k). QED

check_mixed.py builds N from the patterns and compares it with direct lattice counts for seven (G, lengths), and finds two roots with real part > D-1 by Routh for four mixed examples (e.g. G = K4, lengths
19,20,19,19,20,19, D = 112).

For k = 1, (a) is not new: it is the known statement that the h*-vector of the edge (root) polytope of a connected bipartite graph is its interior polynomial (Kalman-Postnikov, arXiv:1602.04449),
and that the interior polynomial of a graph viewed as a hypergraph is X^r T_G(1/X,1) (Kalman). We found no statement for k >= 2, but searched only titles, abstracts and search excerpts.

Theorem 1 is the case G = two vertices with m parallel edges, h_G = 1+(m-1)X. check_subdivision.py compares (a) with direct lattice counts for seven (G,k), and finds by Routh: G = K4, k = 10, D = 116:
two roots with real part > 115. (K4 minus an edge: positive real parts from k = 4 on, but no root > D-1 yet for k <= 14, D <= 137; the statement is for large k.)

## The simplest case (subdivisions of K_{2,m})

S(m,k), m >= 3, k >= 1: two vertices u, v joined by m internally disjoint paths with 2k edges each. For k = 1 this is K_{2,m}. Connected, simple, bipartite, planar; for m = 3 a theta graph.
Its edge polytope has dimension D = |V|-2 = m(2k-1).

**Theorem 1.** (a) h*(q) = (1+q+...+q^{k-1})^{m-1} (1+(m-1)q^k), i.e. sum_t E(t) q^t = (1-q^k)^{m-1} (1+(m-1)q^k) / (1-q)^{2km}.
(b) For fixed m and k -> infinity E has a root z_k with z_k/k^2 -> 2m/(log(m-1) + i pi), so
    Re z_k ~ kappa_m D^2,   kappa_m = log(m-1) / ( 2m (log(m-1)^2 + pi^2) ) > 0      (kappa_3 = 0.0112, kappa_4 = 0.0124).
So the strip -D <= Re <= D-1 fails for edge polytopes, already for theta graphs, and the real part can be of order D^2. By Braun (*Norm bounds for Ehrhart polynomial roots*,
arXiv:math/0602464, Thm 1) all Ehrhart roots lie in the disc with centre -1/2 and radius D(D-1/2), so the order D^2 is best possible.
(c) Exact cases (check_edge.py, Routh's algorithm in rational arithmetic): S(4,14), 110 vertices, D = 108: exactly two roots with real part > 107; S(3,20), D = 117: two with real part > 116;
S(5,3), D = 25: two with positive real part.
(d) For m = 3 and M = 6k-1: E(t) = C(t+M,M) - 3 C(t+4k-1,M) + 2 C(t+3k-1,M). EdgeRoot.lean (Lean 4, no sorry, axioms propext, Classical.choice, Quot.sound; algebraic closedness of C is
a hypothesis) proves that this explicit polynomial for k = 20 has a root with real part > 116 = D-1. That it is the Ehrhart polynomial is proved by hand here, not in Lean.

*Proof of (a).* The graph is bipartite, so its incidence matrix is totally unimodular: an integral x lies in tP iff x = sum y_e(e_a+e_b) with integers y_e >= 0, sum y_e = t.
On path i number the edges e_1,...,e_{2k} from u to v. The values of x at the 2k-1 inner vertices fix y on the path up to adding w(1,-1,...,1,-1), which does not change the total |y|.
Normalise y^i so that its minimum over odd-numbered edges is 0. Feasible means that the minimum U_i over even-numbered edges is >= 0, and then w runs over 0..U_i. Now x_u, the sum of the first
edge values, is a constant plus W = sum w_i, and x_v, the sum of the last ones, is a constant minus W. So the lattice points of the cone correspond bijectively to
(normalised y^1,...,y^m; W) with 0 <= W <= sum U_i, and t = sum |y^i|. Hence sum_t E(t) q^t = sum q^{sum|y^i|} (1 + sum U_i) = A^m + m A^{m-1} C with
A = sum q^{|y|} = (1-q^k)/(1-q)^{2k}   (vectors >= 0 with a zero among the k odd places),
C = sum U q^{|y|} = sum_{U>=0} U q^{kU} * ((1-q^k)/(1-q)^k)^2 = q^k/(1-q)^{2k}   (y = z + U on the even places, z with a zero among the odd and a zero among the even places).
So the series is (1-q^k)^{m-1} (1-q^k+m q^k)/(1-q)^{2km}. Multiply by (1-q)^{D+1}, D+1 = 2km-(m-1).

*Proof of (b).* Let M = 2km-1 and (1-X)^{m-1}(1+(m-1)X) = sum_j c_j X^j. By (a), E(t) = sum_{j=0}^{m} c_j C(t-jk+M, M). Let t = k^2 tau, tau in a compact subset of C\{0}. Then
C(t-jk+M,M) M!/t^M = prod_{l=1}^{M} (1+(l-jk)/t); as l-jk = O(k), M = O(k), |t| ~ k^2, the logarithm is (M(M+1)/2 - jkM)/t + O(1/k) -> (2m^2 - 2mj)/tau uniformly.
With X = exp(-2m/tau):   M! t^{-M} exp(-2m^2/tau) E(k^2 tau) -> (1-X)^{m-1} (1+(m-1)X), uniformly on compact subsets of C\{0}.
The limit is analytic, not identically 0, and vanishes at tau* = 2m/(log(m-1)+i pi), where X = -1/(m-1). By Hurwitz' theorem E(k^2 tau) has a zero converging to tau*.
Re tau* = 2m log(m-1)/(log(m-1)^2+pi^2) > 0 for m >= 3, and k^2 ~ D^2/(4m^2). QED

## Variant: odd path lengths

Theta(m,k), m >= 3, k >= 2: two vertices u, v joined by m internally disjoint paths with 2k-1 edges each. Connected, simple, bipartite, planar; for m = 3 a theta graph.
Its edge polytope has dimension D = |V|-2 = 2m(k-1).

**Theorem 1'.** (a) sum_t E(t) q^t = [ 1 - sum_{j=2}^{m} (-1)^j C(m,j) q^{(k-1)j+1} (1+q+...+q^{j-2}) ] / (1-q)^{(2k-1)m}.
(b) For fixed m and k -> infinity E has a root z_k with z_k/k^2 -> 2m/(log(m-1) + i pi), so
    Re z_k ~ kappa_m D^2,   kappa_m = log(m-1) / ( 2m (log(m-1)^2 + pi^2) ) > 0      (kappa_3 = 0.0112, kappa_4 = 0.0124).
So the strip -D <= Re <= D-1 fails for edge polytopes, already for theta graphs, and the real part can be of order D^2. By Braun (*Norm bounds for Ehrhart polynomial roots*,
arXiv:math/0602464, Thm 1) all Ehrhart roots lie in the disc with centre -1/2 and radius D(D-1/2), so the order D^2 is best possible.
(c) Exact cases (check_edge.py, Routh's algorithm in rational arithmetic): Theta(4,14), D = 104, has exactly two roots with real part > 103; Theta(3,20), D = 114, two with real part > 113;
Theta(4,4), D = 24, two with positive real part.
Independent check: the h*-vectors of Theta(3..6,2) and Theta(3,3) equal the interior polynomials computed from hypertrees.
For m = 3 and M = 6k-4:  E(t) = C(t+M,M) - 3 C(t+4k-3,M) + C(t+3k-2,M) + C(t+3k-3,M).

*Proof of (a).* The graph is bipartite, so its incidence matrix is totally unimodular: an integral x lies in tP iff x = sum y_e(e_a+e_b) with integers y_e >= 0, sum y_e = t.
On path i number the edges e_1,...,e_{2k-1} from u to v; k are odd-numbered, k-1 even-numbered. The values of x at the 2k-2 inner vertices fix y on the path up to adding
w(1,-1,1,...,-1,1). Normalise y^i so that its minimum over odd edges is 0. Feasible means: the minimum U_i over even edges is >= 0, and then w runs over 0..U_i. Now x_u and x_v are the sums of
the first and of the last edge values, each a constant plus W = sum w_i. So the lattice points of the cone correspond bijectively to
(normalised y^1,...,y^m; W) with 0 <= W <= sum U_i, and t = sum |y^i| + W because w adds k-(k-1) = 1 to the total. Put
A = sum q^{|y|} = (1-q^k)/(1-q)^{2k-1}   (vectors >= 0 with a zero among the k odd places),
B = sum q^{|y|+U} = (1-q^{k-1})/(1-q)^{2k-1}   (y -> y+U(1,-1,...,1) is a bijection onto the vectors >= 0 with a zero among the k-1 even places; inverse: subtract the minimum over odd places).
Hence sum E(t) q^t = (A^m - q B^m)/(1-q) = [ (1-q^k)^m - q(1-q^{k-1})^m ] / (1-q)^{(2k-1)m+1}. The numerator is sum_j (-1)^j C(m,j) q^{(k-1)j} (q^j - q); the bracket is 1-q for j = 0,
0 for j = 1 and -(1-q) q (1+...+q^{j-2}) for j >= 2. Divide by 1-q.

*Proof of (b).* Let M = (2k-1)m-1. By (a), E(t) = sum of finitely many terms (number and coefficients independent of k) c C(t-s+M, M) with s = jk + O(1). Let t = k^2 tau, tau in a compact
subset of C\{0}. Then C(t-s+M,M) M!/t^M = prod_{l=1}^{M} (1+(l-s)/t); as l-s = O(k), M = O(k), |t| ~ k^2, the logarithm is (M(M+1)/2 - sM)/t + O(1/k) -> (2m^2 - 2mj)/tau uniformly.
With X = exp(-2m/tau),
    M! t^{-M} exp(-2m^2/tau) E(k^2 tau) -> 1 - sum_{j>=2} (-1)^j C(m,j)(j-1) X^j = (1-X)^{m-1} (1+(m-1)X)
(use sum_{j>=0} (-1)^j C(m,j)(j-1)X^j = -mX(1-X)^{m-1} - (1-X)^m, whose j=0 term is -1 and j=1 term 0). The limit is analytic, not identically 0, and vanishes at tau* = 2m/(log(m-1)+i pi), where
X = -1/(m-1). By Hurwitz' theorem E(k^2 tau) has a zero converging to tau*. Re tau* = 2m log(m-1)/(log(m-1)^2+pi^2) > 0 for m >= 3, and k^2 ~ D^2/(4m^2). QED

## Second family (not bipartite; smaller examples)

**Theorem 2.** For c >= 1, m >= 3 let H(c,m) be the graph made of m disjoint odd cycles of length 2c+1 and one more vertex (hub) joined to one vertex of each cycle. Its edge polytope has
dimension D = m(2c+1). For fixed m and c -> infinity its Ehrhart polynomial has a root z_c with
    z_c / (c+1)^2 -> 2m / (log(m-1) + i pi),   so   Re z_c ~ kappa_m D^2,  kappa_m = log(m-1) / (2m (log(m-1)^2 + pi^2)) > 0.
In particular Re z_c > D-1 for all large c: the strip bound fails for edge polytopes of connected simple graphs. (kappa_3 = 0.0112, kappa_4 = 0.0124.)
Explicit case: H(12,4), 101 vertices, D = 100: exactly two roots with real part > 99 (exact Routh computation, check_edge.py; numerically Re = 107.39).
The order D^2 is the largest possible for any lattice polytope, by Braun's bound quoted above.

### Step 1. The Ehrhart series
H is connected and not bipartite, so dim P = (number of vertices) - 1 = D. A point x of Z^V lies in tP iff x = sum_e y_e (e_u+e_v) with real y_e >= 0 and |x| := sum x_v = 2t.
*One cycle.* Let e_1,...,e_{2c+1} be its edges in order, starting and ending at the vertex a joined to the hub, and let w be the weight of the hub edge. For given x on the cycle and w = 0 there is
a unique solution; Y_j = 2y(e_j) are integers of the same parity, every such Y occurs for exactly one integral x, and |x| = sum Y_j. For general w the solution is
2y(e_j) = Y_j - w for j odd (c+1 edges, "minus"), Y_j + w for j even (c edges, "plus"). So w is feasible iff L <= w <= U, L = max(0, -min_plus Y), U = min_minus Y.
Call x admissible if L <= U. At the hub: sum of the w's = x_hub. So x is in the cone iff every cycle part is admissible and sum L_i <= x_hub <= sum U_i. Put q = z^2, k = c+1,
A = sum z^{|x|+L}, B = sum z^{|x|+U} over admissible x in Z^{2c+1}.
- A: let Y' be the solution for w = L; Y' >= 0, all of one parity, sum Y' = sum Y - L, so |x|+L = sum Y' + 2L. The pairs (Y',L) that occur: L = 0 and any such Y'; or L >= 1 and min_plus Y' = 0
  (then all Y' are even). Hence A = [ (1+z^{2c+1}) + (1-q^c) q/(1-q) ] / (1-q)^{2c+1} = (1 - q^k + z^{2c+1}(1-q)) / (1-q)^{2k}.
- B: let Y' be the solution for w = U; then min_minus Y' = 0, all Y' even, U >= 0 arbitrary, |x|+U = sum Y' + 2U. Hence B = (1-q^k)/(1-q)^{2k}.
Summing over x_hub: sum_x z^{|x|} = (A^m - z B^m)/(1-z), and sum_t E(t) q^t is its part with even powers of z. Write a = 1-q^k, b = z^{2c+1}(1-q). The numerator over (1-q)^{2km+1} is
(1+z)((a+b)^m - z a^m); a is even and b is odd in z. Even part:
    sum_t E(t) q^t = [ sum_j C(m,j) a^{m-j} (1-q)^j q^{jc + ceil(j/2)} - q a^m ] / (1-q)^{2km+1}.
Terms j = 0, 1 and the last one together: (1-q^k)^{m-1} (1 + (m-1) q^k) / (1-q)^{2km}. The terms j >= 2 are
    C(m,j) (1-q^k)^{m-j} q^{jc+ceil(j/2)} / (1-q)^{2km+1-j}.                                                   (1)
(As a check, h* = (1-q)[k]^m + sum_{j>=1} C(m,j) [k]^{m-j} q^{jc+ceil(j/2)}, [k] = 1+q+...+q^{k-1}; compared with direct lattice point counts for (c,m) = (1,3), (2,2), where the counts for
t <= 5 determine h*, and (2,3) for t <= 4.)

### Step 2. Scaling t = k^2 tau
E(t) is a fixed (independent of k) linear combination of binomials C(t-s+M, M) with s = ik + O(1), 0 <= i <= m, and M = 2km-1-r, r >= 0 fixed; r = 0 exactly for the main part. For tau in a compact
subset of C\{0}: C(t-s+M,M) M!/t^M = prod_{l=1}^{M} (1 + (l-s)/t), and since |l-s| = O(k), M = O(k), |t| ~ k^2, its logarithm is
(M(M+1)/2 - sM)/t + O(k^3/k^4) -> (2m^2 - 2mi)/tau, uniformly. Also (t^M/M!) / (t^N/N!) = O(k^r/k^{2r}) -> 0 for r >= 1, where N = 2km-1. With X = exp(-2m/tau):
    N! t^{-N} exp(-2m^2/tau) E(k^2 tau)  ->  (1-X)^{m-1} (1 + (m-1) X)      uniformly on compact subsets of C\{0}.
The limit is not identically zero and vanishes at tau* = 2m/(log(m-1) + i pi), where X = -1/(m-1). By Hurwitz' theorem E(k^2 tau) has a zero tending to tau*.
Re tau* = 2m log(m-1)/(log(m-1)^2+pi^2) > 0 for m >= 3, and D = m(2k-1) ~ 2mk gives k^2 ~ D^2/(4m^2) and the stated kappa_m. As Re z_c grows like D^2, it exceeds D-1 for large c. QED

**Exact small cases** (check_edge.py, Routh's algorithm in rational arithmetic): H(1,5) and H(2,3), 16 vertices: two roots with positive real part; H(12,4), D=100: two roots with Re > 99;
H(10,5), D=105: two with Re > 104; H(18,3), D=111: two with Re > 110. No claim that D = 100 is the smallest dimension.
