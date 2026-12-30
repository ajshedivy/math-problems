# Counterexamples to Conjectures 5.1 and 5.2 of Baumeister-Haase-Nill-Paffenholz, "On permutation polytopes" (Adv. Math. 222 (2009); arXiv:0709.1615)

AI-produced; not reviewed by a human or by a second reader. Conjecture wording below is a close paraphrase (fetch tool would not return the sentences verbatim).

* 5.1: for every d-dim permutation polytope P there is G' <= S_{2d} with P(G') combinatorially equivalent (stronger form: lattice equivalent) to P.
* 5.2: every permutation representation rho of a finite group G, d = dim P(rho), has a stably equivalent permutation representation of degree n <= 2d.
Stably equivalent = same set of nontrivial irreducible constituents (their Thm 2.4). dim P(rho) = sum of chi(1)^2 over these (Thm 2.5).
In the paper 5.2 implies the weak form of 5.1. So B below refutes both; A is a short direct refutation of 5.2.

## Example
G = Z_2^s x Z_3^t, elements (x,y). For each pair (i,j) an orbit of size 6 on which G acts through (x_i,y_j) in Z_6. Degree 6st, faithful.
Characters: I = {u_i} u {+-v_j} u {u_i +- v_j}, so d = s+2t+2st. Smallest case s=5,t=2: |G|=288, d=29, 2d=58.

## A. Conjecture 5.2 fails
For abelian G, orbits are G/K with constituents K^perp. A representation stably equivalent to rho is a list of subgroups W_1,W_2,... of the dual
with union I0 = I u {0} (plus fixed points); degree = sum |W_k|. If W in I0 contains u_i+v_j then W = W_2 x W_3, W_2 in {0,u_1..u_s} contains u_i so W_2={0,u_i};
likewise W_3={0,+-v_j}. So W=<u_i+v_j>, order 6. These st subgroups are all needed: minimum degree is 6st.
6st > 2d iff (s-2)(t-1) > 2. For (5,2): 60 > 58. QED.

No linear bound holds: use primes p_1..p_k, G = prod Z_{p_i}^s, one orbit of size N=prod p_i for each of the s^k choices of one coordinate per prime.
Then d+1 = prod(1+s(p_i-1)), and the same argument gives minimum degree s^k N. With s=k the ratio is ~ prod p/(p-1) ~ e^gamma log p_k ~ e^gamma log log d.
Conversely for abelian G take one orbit for each nontrivial cyclic <chi> in I0: degree = sum_C |C| <= d max |C|/phi(|C|), and phi(|C|) <= d, so degree <= (e^gamma+o(1)) d log log d.
So for abelian groups the right order is e^gamma d log log d.

## B. Conjecture 5.1 fails (even the weak, combinatorial form)
Theorem. Let s,t>=2, s != 2t-1, P=P(G) as above. If P(G') is combinatorially equivalent to P, G' <= S_n, then n >= 6st. For (5,2): n >= 60 > 58.

X = {0,1}^s x {0,1,2}^t is the vertex set. V = affine functions restricted to X = span of functions of single pairs (x_i,y_j); dim V = d+1.
Call F (nonempty, proper) a *split* if F and X\F are both (vertex sets of) faces.

**Step 1 (splits).** Fixing y gives a face which is an s-cube; fixing x gives a face which is a product of t triangles. Complementary faces of a product of simplices are
separated by one coordinate. So f=1_F restricted to any x-fibre or y-fibre depends on at most one coordinate. Claim: f is one of
 (I) f = h_{x_i}(y_{j(x_i)}); (I') f = h_{y_j}(x_{i(y_j)}); (II) "CHSH": after flips and for binary partitions u(y_j), v(y_k), j != k:
   f = x_1, x_2, 1-x_2, 1-x_1 for (u,v) = (0,0),(1,0),(0,1),(1,1).
Proof. If only one x_i ever occurs in the functions f(.,y), we get (I). Otherwise say f(.,y)=x_1, f(.,y')=x_2 (after flips). For each rest r, f(01r,.) and f(10r,.) differ at y,y', so depend on
y_{j}, y_{j'} with y_j != y'_j, y_{j'} != y'_{j'}. If j != j', change coordinate j of y to y'_j: y''. Then f(01r,y'')=1. 
  Also f(10r,y'')=f(10r,y)=1, and both f(00r,.), f(11r,.) agree at y and y' (0 and 1). f(.,y'') is a one-coordinate function equal at 01r and 10r, so does not depend on x_1 or x_2, so f(00r,y'')=1.
  So f(00r,.) changes on moving y_j only, hence is a function of y_j only; but then f(00r,y')=f(00r,y'')=1, contradiction. So j=j', and with this y'': f(01r,y'')=1, f(10r,y'')=0, so f(.,y'') is x_2 or 1-x_1. If 1-x_1, then f(00r,y'')=1 and f(00r,y)=0, so f(00r,.) depends on y_j only and f(00r,y')=1, contradiction. So f(.,y'') = x_2. (Case 1-x_1 added 30 Dec; it was missing.)
Replace y' by y''; now y,y' differ only in y_j. So for all x with x_1 != x_2, f(x,.) depends on y_j only. If this holds for all x we get (I').
Otherwise some x=(aar) has f(x,.) depending on y_k, k != j; say a=0 (the case a=1 is symmetric). Take z = y with coordinate k changed, f(00r,z)=1. f(01r,z)=0, f(10r,z)=1, so f(.,z)=1-x_2.
Then for all x with x_1=x_2, f(x,y) != f(x,z), so f(x,.) depends on y_k only. For any w: f(.,w) agrees on {x_1 != x_2} with f(.,y[j:=w_j]), which equals x_1 on {x_1=x_2}, so is x_1 or x_2;
and agrees on {x_1=x_2} with f(.,y[k:=w_k]), which equals x_1 on {x_1 != x_2}, so is x_1 or 1-x_2. This is (II). QED

Densities |F|/|X| are multiples of 1/6. Density 1/6: F={x_i=a,y_j=b}.

**Step 2 (canonical splits).** For a split F let c(F) = dim V - dim V|_F = dim P - dim F, the dimension of {g in V: g=0 on F}. Write g on each slice of x_i (or y_j); slice differences are additive in the other variables. This gives:
 density 1/3: {y_j=b}: 2s+2; {x_i=a, y_j != b}: s+2t+1; {y_j=b(x_i)} with b(0)!=b(1): s+3; {x_i=0,y_j=b}u{x_i=1,y_k=b'}, j!=k: 4;
   {y_j=b,x_i=a}u{y_j=b',x_i'=a'} with b!=b', (i,a)!=(i',a'): s+3.
 density 1/2: {x_i=a}: 2t+1; (II): 1; all other types: 3 or s+2.
Coincidences with 2s+2 or 2t+1 occur only if s=1, t=1 or s=2t-1. (check3.py confirms these values at five (s,t).)
(The code check1.py computes the full table for (5,2),(4,2),(2,2),(2,3),(3,2); for (5,2), density 1/3: values 4, 8, 10, 12 with 12 attained exactly by the 6 sets {y_j=b}; density 1/2: 1,3,5,7 with 5 attained exactly by the 10 sets {x_i=a}.)
So if s,t>=2 and s != 2t-1, the families {y_j=b} and {x_i=a} are determined by the face lattice, and every combinatorial automorphism of P lies in A = (S_2 wr S_s) x (S_3 wr S_t) acting on X.

**Step 3 (G' is Z_2^s x Z_3^t).** Identify G' with X by the equivalence. Left and right multiplications are automorphisms of P(G'), so give commuting regular subgroups L,R of A = A_x x A_y.
Their projections L_x,R_x commute and are transitive on {0,1}^s, so both are regular there, of order 2^s. Likewise |L_y|=3^t. |L|=2^s 3^t, so L = L_x x L_y: G' = Q x N, |Q|=2^s, |N|=3^t.
Q acts (on the left) trivially on y and transitively on x-space; N trivially on x and transitively on y-space.
Let O be a nontrivial G'-orbit of the permutation representation, |O|=m, H a point stabilizer. {g: ga=b} is a split (x_{ab}=1 and x_{ab}=0 are faces) of density 1/m, so m in {2,3,6} by Step 1. H = H_2 x H_3 (coprime orders),
H_2 of index <=2 in Q, H_3 of index 1 or 3 in the 3-group N, so H is normal and G'/H is cyclic of order m. As G' is faithful, G' embeds in a product of Z_6's, so is abelian, and all constituents are characters of order 2, 3, 6.

**Step 4 (count).** d = c_2+c_3+c_6 (numbers of constituents of each order).
Order 2: its kernel K is a union of sets {g: ga=b}, b in a subset of O, so is a split; density 1/2; N-invariant, so depends on x only, so on one x_i: K={x_i=a}, a fixed by 1 in K. So c_2<=s.
Order 3: kernel is a Q-invariant split of density 1/3, so {y_j=b}; each kernel gives 2 characters. So c_3<=2t.
So c_6 >= 2st. Only orbits of size 6 have order-6 constituents, and each has exactly 2. So n >= 6st. QED

The degree/dimension ratio tends to 3 as s,t grow. Not shown: that no linear bound holds in 5.1.

## Checks
check1.py: lists every function meeting the fibre condition for five (s,t), all sampled ones lie in V (so are splits), codimension table, canonical families (they do coincide with others at s=2t-1, e.g. (3,2), as predicted).
check2.py (separate code; imports only the split list for the last item): builds the group on 60 points, exact rational dimension 29, all subgroups inside I0, exact cover minimum 60, nauty automorphism group of the vertex/split incidence for (5,2) has order 276480 = 2^5 5! (3!)^2 2! = |A|.
