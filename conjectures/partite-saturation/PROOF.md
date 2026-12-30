# Conjectures 13 and 24 of Girão–Kittipassorn–Popielarz ("Partite saturation of complete graphs") are false

Source: A. Girão, T. Kittipassorn, K. Popielarz, SIAM J. Discrete Math. 33 (2019) 2346–2359, arXiv 1708.01607.

* β_i(k,r) is "the minimum number of vertices in a K_r-free k-partite graph such that the subgraph induced by any k−i parts contains a K_{r−1}" (parts may be empty).
* Conjecture 13: "β_2(k,r) = 4r − k − 2 for 2 ≤ r < k < 2r − 1." (The paper proves ≤.)
* α(k,r): least number of edges between X and its complement, over K_r-partite-saturated k-partite graphs containing an independent set X with one vertex in each part. (sat(n,k,r) = α(k,r) n + o(n), Theorem 1 of the paper.)
* Conjecture 24: "α(k,r) = (k−1)(4r−k−6) for 5 < r < k < 2r−4."

Call G **(k,r,N)-good** if it is k-partite on N vertices, K_r-free, and keeps a K_{r−1} after deletion of any two parts. So β_2(k,r) = min N.

## Results
**Theorem 1.** For 2 ≤ r < k < 2r−1, β_2(k,r) = 4r−k−2 holds exactly when k = 2r−2 or (k,r) ∈ {(5,4),(6,5)}. For all other pairs β_2(k,r) ≤ 4r−k−3. (The "less than" half is proved in Lean, PS.lean.)

**Theorem 2.** α(k,r) < (k−1)(4r−k−6) for every pair with 5 < r < k < 2r−4. So Conjecture 24 fails at every point of its range. First case: α(7,6) ≤ 60 < 66.

**Theorem 3.** β_2(k,r) = 2r for k = 2r−2 (r ≥ 3) and for k = 2r−3 (r ≥ 5).

**Theorem 4.** β_2(k,k−1) ≤ (5k−7)/2 for every odd k ≥ 7, so β_2(r,r−1) ≤ (5/2 + o(1)) r (the conjecture says 3r−6). So in the dichotomy of the paper's Proposition 20 (either β_2(r,r−1) = 3r−6 for all r ≥ 3, or β_2(r,r−1) ≤ (c+o(1)) r with c < 3) the second case holds.

## Lemma A (Lemma 21 of the paper, for general k)
If G_i is (k_i,r_i,N_i)-good, k_i ≥ 2, r_i ≥ 1 (i=1,2), there is a (k_1+k_2, r_1+r_2+1, N_1+N_2+6)-good graph.

Proof. Let A_i ≠ B_i be two parts of G_i. Add x_i, y_i to A_i and z_i to B_i. Join G_1 completely to G_2; join each new vertex to all old vertices outside its own part; among new vertices take the edges x1z1, x2z2, y1y2, y1z2, z1y2, z1z2. These join different parts and form a 4-cycle y1y2z1z2 with pendant edges at z1, z2, so no triangle.
*Clique number.* A clique has ≤ r_i−1 vertices in G_i and ≤ 2 new ones: ≤ r_1+r_2.
*Deletion of parts P,Q.* We need a clique of size r_1+r_2: K_{r_1−1} in G_1, K_{r_2−1} in G_2, and a new edge, where each clique also avoids the parts of the new edge's ends. 
 - P,Q in G_1: use x2z2, a clique of G_1 avoiding P,Q, a clique of G_2 avoiding A_2,B_2. Symmetric for G_2.
 - P in G_1, Q in G_2: choose u=y1 if P≠A_1, else z1; u'=y2 if Q≠A_2, else z2. uu' is an edge. Take a clique of G_1 avoiding P and the part of u, a clique of G_2 avoiding Q and the part of u'. ∎

The value 4r−k−2 is additive: 4(r_1+r_2+1)−(k_1+k_2)−2 = Σ(4r_i−k_i−2)+6. So if N_i = 4r_i−k_i−2−s_i, the new graph saves s_1+s_2.

Base graph (2,1,0): the empty graph with two empty parts (K_1-free, contains K_0). It saves 0. Lemma A with it gives (k,r,N) → (k+2, r+2, N+6), same saving.

## Lemma B
If G is (k,r,N)-good with r ≥ 2, k ≥ 3, there is a (k+2,r+1,N+2)-good graph. (Same saving: 4(r+1)−(k+2)−2 = 4r−k−2+2.)

Proof. Add edges between different parts as long as the graph stays K_r-free; it stays good. If all cross pairs were edges, take a K_{r−1} T avoiding the part of some vertex v (v exists as r ≥ 2); T+v is a K_r, contradiction. So there is a cross non-edge ab, and adding any such edge creates a K_r: there is a clique C of size r−2 in N(a)∩N(b). Now add the edge ab and new one-vertex parts {x},{y}, x joined to all old vertices except a, y to all old vertices except b, xy not an edge.
*Clique number.* Let Q be a clique. It has at most one of x,y. If x∈Q then a∉Q and Q−x is a clique of G: |Q| ≤ r. Same for y. If x,y∉Q then Q or Q−a is a clique of G: |Q| ≤ r.
*Deletion.* {x},{y}: C∪{a,b} has size r. {x} and old P: take a K_{r−1} of G avoiding P and the part of b, plus y. {y} and P: symmetric. Old P,Q: take a K_{r−1} K of G avoiding them; a,b are not both in K; add x if a∉K, else y. ∎

## Four explicit graphs (listed in partite.py and PS.lean)
(7,5,10), (7,6,14), (8,6,13), (8,7,17), each saving 1. For example the (7,6,14) graph: parts {0,1},{2,3},…,{12,13}; all cross pairs are edges except
0-10, 0-13, 1-2, 1-8, 2-8, 3-4, 3-12, 4-7, 5-9, 5-11, 6-9, 6-10, 7-13, 11-12.

## Proof of Theorem 1, failures
Put c = 2r−k; the range is c ≥ 2, r ≥ c+1. Lemma B keeps c and raises r by 1.
 - c=3, r ≥ 5: from (7,5,10). c=4, r ≥ 6: from (8,6,13).
 - c ≥ 5: the first pair on the line is (c+2,c+1). For (c+2,c+1) = (7,6), (8,7) use the explicit graphs; Lemma A with (2,1,0) goes from (c+2,c+1) to (c+4,c+3), so all c ≥ 5 are reached. Then Lemma B.
What is left: c=2; (5,4); (6,5).

## Theorem 3 and the pairs where the conjecture is right
**Lower bound: β_2(k,r) ≥ 2r when 2 ≤ r < k ≤ 2r−2.** Suppose a (k,r,N)-good graph has N ≤ 2r−1; add isolated vertices to some part to get N = 2r−1. Let H be its complement on all N vertices (parts are cliques of H). α(H) = r−1 (at most, as G is K_r-free) and H minus any two parts still has α = r−1. Delete edges of H as long as α(H) = r−1; both properties remain. Now H is α-critical with N = 2α(H)+1.
 - No isolated vertex z: it lies in every maximum independent set, so deleting its part lowers α.
 - By Hajnal's theorem, in an α-critical graph without isolated vertices every degree is ≤ N−2α+1 = 2. So each component is a K_2 or an odd cycle (paths of length ≥2 and even cycles are not α-critical).
 - No K_2 component {u,v}: deleting the parts of u and v lowers α.
 - N−2α is 1 for each odd cycle, so H is one cycle C_{2r−1}.
As there are at most 2r−2 parts, some part contains two vertices u,v. Removing them from the cycle leaves two (possibly empty) paths with 2r−3 vertices in total, one odd. Let w be the first vertex of the odd path. Deleting the parts of u and w leaves an induced subgraph of paths with even orders, 2r−4 vertices in total, so α ≤ r−2. Contradiction. ∎

With the upper bounds: c=2 gives 4r−k−2 = 2r, equality; c=3, r ≥5 gives 4r−k−3 = 2r. This is Theorem 3.

**(5,4) and (6,5).** Here k−2 = r−1, so no part is empty. partite_sat.py (SAT, all vectors of part sizes ≥1) finds no (5,4,8)- and no (6,5,11)-good graph (fewer vertices is covered, as one can add isolated vertices). So β_2(5,4)=9, β_2(6,5)=12. *This step is by computer (SAT solver answers, no proof certificates checked).* The same program gives β_2(7,6)=14 and β_2(8,6)=13.

## Theorem 2
The paper's Proposition 7: α(k,r) ≤ (k−1) β_2(k,r−1). (Add to a good (k,r−1) graph one vertex x_i in each part, joined to everything outside its part; X={x_i} independent; the graph is K_r-free, x_i x_j completes a K_r; then add edges among the other vertices until saturated. X has (k−1)β_2 edges to the rest.) For 5<r<k<2r−4, the pair (k,r−1) has 2(r−1)−k ≥ 3, k > (r−1)+1 and r−1 ≥ 5, so it is not on the list of exceptions in Theorem 1 and β_2(k,r−1) ≤ 4(r−1)−k−3 = 4r−k−7. ∎

## Theorem 4
Notation: work with H = the graph of non-edges between different parts, on k parts. A *transversal missing D* (D a set of parts) is a set with exactly one vertex in each part outside D and none in D. The graph is (k,k−1,N)-good iff (i) no transversal missing exactly one part is independent in H, and (ii) for any two parts X,Y some transversal missing {X,Y} is independent in H.

**Step operation.** Take distinct vertices W=(a,b,c,d,e) with ab, ac, bc, de ∈ H. Remove ab, ac, de. Add parts P={p1,p2}, Q={q1,q2,q3} and the edges a p1, a q1, p1 q1, b q2, c q2, d q3, q3 p2, p2 e. New marked vertices: W' = (c, b, q2, a, p1); c b, c q2, b q2, a p1 are edges of H'. So k → k+2, N → N+5 and the operation can be repeated.

**Transfer.** Let H* = H − {ab,ac,bc,de}, and for a set D of at most two parts let T(D) = the set of all S∩W, S a transversal missing D that is independent in H*. A trace is *bad* if it contains one of the pairs ab, ac, bc, de. H is good iff for |D|=1 all traces are bad and for |D|=2 some trace is not bad. Now H'* = H* + {a q1, p1 q1, d q3, q3 p2, p2 e}. (In H' the edges ab, ac, de are gone; bc, c q2, b q2, a p1 are the marked edges of W' and are removed.) So a transversal of H' is S plus at most one vertex p of P plus at most one vertex q of Q, and is independent in H'* iff S is independent in H* and: q=q1 ⇒ a∉S, p≠p1; q=q3 ⇒ d∉S, p≠p2; p=p2 ⇒ e∉S. Its new trace is read off from S∩W, p, q. So T'(D') is a function of T(D'∩old parts), and of whether P, Q ∈ D'. Therefore the *profile* (T(∅), {T(X)}, {T(X,Y)}) of H' is a function of the profile of H, and the profile decides goodness.

**Finite check.** partite_chain.py starts with an explicit graph with 17 parts and 39 vertices, computes its profile by exhaustive dynamic programming (no solver), checks that it is good, and iterates the transfer function. All profiles are good and profile number 12 equals profile number 6 (the start is number 0), so all graphs in the sequence are good: (17+2i, 16+2i, 39+5i) for all i ≥ 0. For k = 7, 9, 11, 13, 15 explicit graphs with 14, 19, 24, 29, 34 vertices are in partite.py. All have (5k−7)/2 vertices. ∎

For even k, Lemma A with the (3,2,3)-good graph gives β_2(k+3,k+2) ≤ β_2(k,k−1)+9, so the limit constant is ≤ 5/2 in general. Lower bound: β_2(k,k−1) ≥ 2(k−1) (above). The true constant in [2, 5/2] is open. 

Since β_2(k,r) does not increase with k (add empty parts), β_2(k,r) ≤ (5/2+o(1)) r for all k > r, and by Proposition 7 α(k,r) ≤ (5/2+o(1)) r (k−1) for all k ≥ r (the paper's lower bound is k(2r−4)).

*This proof is computer assisted, but the computation is small and exact. It is not formalized in Lean.*

## Checks
 - `partite.py R`: standalone, no solver. Checks the explicit graphs by brute force, builds a good graph by Lemmas A, B for every pair with r ≤ R, checks each by brute force, then builds the saturated graph of Theorem 2, checks that it is K_r-free, saturated, X independent, and counts the edges. Run with R=10: all pass.
 - `partite_chain.py`: Theorem 4. The transfer rule is also compared with a direct count for three steps; separately, a SAT-based test agreed with the profile and found the graphs with k = 19, 21, …, 37 good; deleting any single unmarked H-edge of the start graph destroys goodness.
 - PS.lean: `PS.conj13_false` (axioms propext, Classical.choice, Quot.sound; no sorry).
