# Three conjectures of Gasarch, Moriarty and Tumma on 2-colour Rado numbers

Source: W. Gasarch, R. Moriarty, N. Tumma, *New Upper and Lower Bounds on the Rado Numbers*, arXiv:1206.4885 (2012).
R(E) = least N such that every 2-colouring of [1,N] has a monochromatic solution of E (repeated values allowed, as in the source).

- Conj. 6.2: "R(x+a(x+y)=2aw)=a^2" (printed in Section 6.2, headed "4-Variable Conjecture", as an extension of x+ay=2az).
  As printed (3 variables, (a+1)x+ay=2aw): TRUE for a >= 3, false for a = 1 (R=4) and a = 2 (R=10).
  The heading suggests the intended equation may be x+a(y+z)=2aw (4 variables): TRUE for a >= 2, false only for a = 1 (R=4).
  So the conjecture holds for a >= 3 under either reading. **No earlier answer found.**
- Conj. 6.1: "R(x+qy=q^2z) = q^3/2 (q even), (q^3+q)/2 (q odd)". TRUE for q >= 2. NOT FIRST.
- Conj. 3.7: "R(x+ay=abz)=a^2 with a>=2b-1". FALSE. NOT FIRST.

"Not first": the README of github.com/continuable-intelligence/continuable-intelligence-mathematical-results (fetched raw 30 Dec 12:38 UTC,
entry "Two conjectures on two-colour Rado numbers of three-term equations") proves 6.1 and refutes 3.7 with the family a=mb, m>=2,
b>=m^2+m+1 (smallest x+14y=98z). It does not mention Conj. 6.2. Our 3.7 family (b odd, a=1 mod b) is different and our
x+13y=78z is smaller; least.py (SAT, pysat) shows it is the least counterexample by a (all a<=13, 2b-1<=a). A GitHub issue title (jaredec/todayinai #363) says the repository continuable-intelligence/
continuable-intelligence-mathematical-results proves 6.1 and refutes 3.7; its issue #205 is dated 27 Dec 2026.
Conj. 3.4 of the same paper was proved by Yao (per the survey cs.umd.edu/~gasarch/RADOSTUD/charlie-rado.pdf).

Checker: check.py (standard library, own backtracking search, no SAT solver); output in check.out.

## Theorem A (Conj. 6.2). For a >= 3, R((a+1)x + ay = 2aw) = a^2.

Lower bound. Colour v in [1,a^2-1] red iff a | v. In any solution a | (a+1)x, so a | x and x is red.
If y and w are red too, y=ay', w=aw', then (a+1)x = a^2(2w'-y'), so a^2 | x, impossible.

Upper bound. a = 3, 4: exhaustive search (check.py). Let a >= 5 and suppose c is a colouring of [1,a^2] with no
monochromatic solution. Write (x,y,w) for a solution, g(u) = c(au) for 1 <= u <= a, and ' for the other colour.

1. (au,(a+1)u,(a+1)u) is a solution, so c((a+1)u) = g(u)' for 1 <= u <= a-1.
2. If u,s in [1,a-1] have the same parity then g(u)=g(s). Put v=(u+s)/2. The solutions
   (au,(a+1)s,(a+1)v) and (as,(a+1)u,(a+1)v) have colours g(u),g(s)',g(v)' and g(s),g(u)',g(v)'.
   If g(u) != g(s), then g(v) equals one of them; g(v)=g(s) makes the first monochromatic, g(v)=g(u) the second.
3. g(a)=g(a-2). Solution (a^2,(a+1)(a-4),(a+1)(a-2)) has colours g(a), g(a-4)', g(a-2)', and g(a-4)=g(a-2) by 2.
4. So g depends only on parity: g(odd)=P, g(even)=Q. Solution (a^2, a(a-1), a^2) has colours g(a),g(a-1),g(a), so P != Q.
5. Solutions (2a,2a,2a+1) and (2a,4a,3a+1) begin with two numbers of colour Q (2,4 <= a), so c(2a+1)=c(3a+1)=P.
   But (a,3a+1,2a+1) is a solution, a(a+1)+a(3a+1)=2a(2a+1), and all three have colour P. Contradiction.
All numbers used are at most a^2, since 3a+1 <= a^2 and (a+1)(a-1) < a^2. QED

Corollary A' (4-variable reading). For a >= 2, R(x+a(y+z)=2aw) = a^2.
Lower bound: same colouring (a | x, and if y,z,w are red then a^2 | x). Upper bound: a >= 3, a monochromatic solution
(x,y,w) of (a+1)x+ay=2aw gives the monochromatic solution (x,y,z=x,w). a = 2: exhaustive on [1,4] (check.py). QED

## Theorem B (Conj. 6.1). For q >= 2, R(x+qy=q^2z) = N, N = q^3/2 (q even), (q^3+q)/2 (q odd).

Every solution has x=qu, u+y=qz. m = floor(q/2).

Lower bound on [1,N-1]. J = m-1 (q even), m (q odd). Blue: multiples of q not divisible by q^2, and the numbers qi+j
with 1<=i,j<=J. Red: the rest. Here u <= U with U=qm-1 (q even), qm+m (q odd).
All red: x red gives u=qj, 1<=j<=J. y=q(z-j) red gives y=q^2 i, z=qi+j, i>=1; y<=N-1 gives i<=J; so z is blue.
All blue: q does not divide u, so q does not divide y, so y=qi+j<=qJ+J with i,j<=J. If z=qi'+j' then
y>=q(q+1)-U; if q | z then y>=q^2-U. Both exceed qJ+J (q even: q^2-U=qm+1; q odd: q^2-U=qm+m+1). Contradiction.

Upper bound. q=2,3: exhaustive. Even q>=4: let B=qm-1, D=qm, E=qm+m, F=m+1, G=q^2(m-1), H=q(q-1)m. Solutions (x,y,z):
(q,B,m) (D,E,F) (G,q,m) (G,H,B) (H,m,m) (H,E,q) (N,D,q) (N,q,F) (N,N,E). Say m red; H blue. If q is red: B, G blue
and (G,H,B) is blue. If q is blue: E red, N blue, F red, D red, and (D,E,F) is red.
Odd q>=5: P=q(m+1), S=(q-1)m-1, T=(q-1)(m+1), F=m+1, G=q^2(m-1), K=q^2 m. Solutions:
(P,S,m) (P,T,F) (G,q,m) (K,K,T) (K,q,F) (K,P,q) (K,G,S) (N,m,F) (K,N,P) (N,T,q). Say K red; T blue. If q is red:
F, P blue and (P,T,F) is blue. If q is blue: N red, P blue, F red, m blue, S red, G red, and (K,G,S) is red. QED

## Theorem C (Conj. 3.7 fails). R(x+13y=78z) = 182, not 169 (a=13, b=6; check.py).
If b is odd, a = 1 mod b and a > b, then R(x+ay=abz) >= ab*ceil(b/4). For a=kb+1, b>=4k+1 odd, this exceeds a^2,
so no condition a >= Cb rescues the conjecture.

Proof. r=(b-1)/2, K=ceil(b/4)-1, U=b(K+1)-1, N=a(U+1)-1; then 2K<(b+1)/2. For y let rho(y) in {1..b}, rho = -y mod b.
Colour al red iff (l mod b) in {1..r}; colour other v blue iff rho(v)<=r. A solution is x=au, u+y=bz with u<=U, u=rho(y) mod b,
so c(x) is red iff rho(y)<=r. A monochromatic solution thus needs y with (y red iff rho(y)<=r). A non-multiple of a never
has this. For y=al, rho = -l mod b: l=1..r mod b is red with rho=b-l>r; l=r+1..b-1 is blue with rho=b-l<=r; so b | l,
l=bs, 1<=s<=K, y blue, rho=b. Then u=b+bi, 0<=i<=K-1, z=as+1+i, not a multiple of a as 1<=1+i<a, and
-z = -(s+1+i) mod b with 2<=s+1+i<=2K, so rho(z)>=b-2K>r and z is red. QED
