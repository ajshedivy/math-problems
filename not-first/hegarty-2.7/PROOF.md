# Hegarty's Conjecture 2.7 holds for every b >= 4 (so, with his Theorem 2.8, for every b >= 2)

AI-written proof; no human has reviewed it. Exact checker: check_heg.py. Lean proof of the Theorem (b >= 4, no sorry, standard axioms): Hegarty.lean.

**Source.** P. Hegarty, *Extremal subsets of {1,...,n} avoiding solutions to linear equations in three variables*,
Electron. J. Combin. 14 (2007) R74, arXiv:0706.2782. L_b is the equation x + by = b^2 z (b > 1) and
A_b = {u b^{3i} : u > 0, i >= 0, b does not divide u}.
> Conjecture 2.7. "For every n > 0 and every b >= 2 the set A_b ∩ [1,n] is an L_b-avoiding subset of [1,n] of maximum size.
> In particular λ_{0,L_b} = ρ_{L_b} = b^2/(b^2+b+1)."

Hegarty: "Frustratingly we have not been able to verify any of these assertions in general"; "We do have proofs of Conjecture 2.7 for b=2,3" (Theorem 2.8).
Solutions may repeat a number (x = y or y = z): Hegarty's own proof of Theorem 2.8 (b = 2) uses such solutions, e.g. x = 2y, z = y. (x = y = z is never a solution since 1+b != b^2.)

**Theorem.** Let b >= 4, n >= 1. Every L_b-avoiding S in [1,n] has |S| <= |A_b ∩ [1,n]|.

(A_b avoids L_b: let v(x) be the largest k with b^k | x. If x+by=b^2z in A_b then x = bu with u+y = bz, v(u) = 2 mod 3,
v(y) = 0 mod 3, so v(u) != v(y), v(u+y) = min(v(u),v(y)), and v(z) = min - 1 is 1 or 2 mod 3 (or z is not an integer); contradiction.)

## 1. Reduction to v <= 2
Notation: N0 = positive integers not divisible by b; f(x) = |N0 ∩ [1,x]| = x - floor(x/b). f is nondecreasing, f(x) - f(y) <= x - y for x >= y,
f(bx+y) = (b-1)x + f(y).

**Local lemma.** b >= 4, S in [1,n] avoids L_b, v <= 2 on S. Then |S| <= f(n).

It implies the theorem: for i >= 0 let S_i = {s/b^{3i} : s in S, 3i <= v(s) <= 3i+2}, inside [1, n/b^{3i}]. It avoids L_b (homogeneous),
so |S_i| <= f(floor(n/b^{3i})) = #{x <= n : v(x) = 3i}. Sum over i.

## 2. Set-up for the local lemma
m = floor(n/b), q = floor(m/b); n = bm + r, m = bq + t, 0 <= r,t <= b-1.
S1 = {u in N0 : bu in S} in [1,m]; Q = {s in N0 : b^2 s in S} in [1,q]; T = (N0 ∩ [1,n]) \ S.
|S| = f(n) - |T| + |S1| + |Q|, so we need

  (*) |T| >= |S1| + |Q|.

Consequences of avoiding L_b:
- (R1) z in S∩N0, u in S1, 1 <= bz-u <= n  =>  bz-u in T.  (x = bu, y = bz-u; y is in N0.)
- (R2) z in S∩N0  =>  (b-1)z not in S1.  (x = b(b-1)z, y = z.)
- (R3) s in Q  =>  (b+1)s in T.  (x = y = b^2 s, z = (b+1)s <= n.)
- (R4) if q >= 1, not all of: 1 in Q, 2 in S1, 2b-1 in S1.  (x = b^2, y = b(2b-1), z = 2b: b^2 + b^2(2b-1) = b^2·2b.)

If q = 0: Q is empty and m < b. If some Z in S∩[1,m]: u -> bZ-u maps S1 into T injectively (1 <= bZ-u <= bm <= n). Otherwise [1,m] is in T. So (*) holds.
From now on q >= 1. Let Z = max S∩N0∩[1,m] (Z = 0 if empty) and z' = min S∩N0∩[m+1,n] (z' = n+1 if empty). So N0 ∩ (Z,z') is in T.
Put δ = z'-m >= 1, C = min(bz'-n-1, m) = min(bδ-r-1, m) >= 0. (If z' = n+1 then C = m.)
If u in S1 and u > C then bz'-u is in T (R1), bz'-u >= bz'-m > z'. ("high images")

## 3. Case 1: Z > q and bZ - m > (b+1)q
u -> bZ-u (u in S1) has values in [bZ-m, bZ-1], inside [1,n]; s -> (b+1)s (s in Q) has values <= (b+1)q. Both injective, into T, disjoint ranges. (*) holds.

## 4. Case 2: Z <= q, or (b-1)Z <= C
Let w = min(Z, floor(C/(b-1))), W = N0∩[1,w]. By (R2), for z in W with z in S the number (b-1)z in N0∩[1,C] is missing from S1. So
|S1∩[1,C]| <= f(C) - |W∩S| and |T∩[1,Z]| >= |W| - |W∩S|. With N0∩(Z,z') and the high images (all disjoint):

  |T| - |S1| - |Q| >= D := f(z'-1) - f(Z) + f(w) - f(C) - f(q).

Two improvements by 1:
- (E1) if C >= 2b-1, then D+1 is a lower bound: by (R4) one of 1 (from Q), 2, 2b-1 (from S1∩[1,C]) is missing, and 2, 2b-1 are not multiples of b-1 (b >= 4), so this was not counted above.
- (E2) if q = 1, t = 0, δ = 1 then D+1 is a lower bound: z' = m+1 = b+1 <= n is in S, so 1 is not in Q by (R3) and Q is empty, while f(q) = 1.

**2a: (b-1)Z <= C.** w = Z, D = f(m+δ-1) - f(C) - f(q).

*δ >= q+1.* D >= f(m+q) - f(C) - f(q), C <= m. f(m+q) >= f(m)+f(q)-1, with equality only if t + (q mod b) >= b; otherwise D >= 0. In the equality case t >= 1 and
m >= 2b-1 (if q = 1 then t = b-1). If C < m then f(C) <= f(m)-1 since m in N0, so D >= 0. If C = m use (E1).

*δ <= q.* Put e = q-δ >= 0. f(C) <= f(bδ-1-r) = (b-1)δ - r. So
D >= (b-2)e + r + t - 1 + floor(q/b) - floor((t+δ-1)/b).
 - e >= 1: t+δ-1 <= q+b-3, so the last floor is <= floor(q/b)+1 and D >= 2e+t-2 >= 0.
 - e = 0, t >= 2: D >= t-2 >= 0. e = 0, t = 1: D >= 0. e = 0, t = 0: D >= r-1, fine if r >= 1. If r = 0: C = bq-1; for q >= 2 use (E1), for q = 1 use (E2).

**2b: Z <= q and (b-1)Z > C.** C < (b-1)q < m, so C = bδ-r-1, f(C) = (b-1)δ-r and bδ-r <= (b-1)Z <= (b-1)q; hence δ <= q. e = q-δ.
C-(b-1)(δ-1) = δ+b-2-r >= 0, so w >= δ-1; and w >= δ if r <= δ-1. f(m+δ-1) >= (b-1)q + f(δ-1). f(Z) <= f(q). So
D >= (b-1)e + r - (f(q)-f(δ-1)) - (f(q)-f(w)) >= (b-3)e + r - 2, and >= (b-3)e + r - 1 if w >= δ.
 - e >= 1: r = 0 gives w >= δ, D >= 0; r >= 1 gives D >= 0.
 - e = 0: r >= bq-(b-1)q = q. If q >= 2, D >= 0. If q = 1 (δ = 1, r >= 1): D >= -1; for t >= 1 the bound f(m+δ-1) = f(b+t) = b-1+t is better by at least 1, so D >= 0; for t = 0 use (E2).

## 5. Case 3: Z > q, bZ <= m+(b+1)q, (b-1)Z > C
Put c = C+1 <= (b-1)Z, h = max(0, bZ-z'). Let
I1 = N0∩[max(c,h+1), (b-1)Z-1], I2 = {z in N0 : h < (b-1)z < c}.

**Claim A: |T| - |S1| >= |I1| + |I2|.** Low images bZ-u, u in S1, u <= h: in T, in [z', bZ-1]. Middle: for u in N0, h < u < (b-1)Z the numbers bZ-u are distinct elements of N0∩(Z,z'), all in T.
High images bz'-u (u in S1, u >= c): at least bz'-m >= bZ, because b(m+1)-m >= m+(b+1)q, i.e. (b-2)m+b >= (b+1)q (true: (b-2)b >= b+1); also > z'. The three families and [1,Z) are disjoint.
Injection of S1 into T: u -> bZ-u if u < (b-1)Z, u -> bz'-u if u > (b-1)Z (then u >= c; u = (b-1)Z is excluded by R2). Unused elements of T:
 - for u in I1: bz'-u if u in S1, bZ-u if not;
 - for z in I2 (z < Z), u = (b-1)z < c: z itself if u in S1 (then z in T by R2), bZ-u if not.
These are distinct and unused. So Claim A holds.

**Claim B: |I1| + |I2| >= f(q)** (this gives (*)). 
Fact F: q+1 or more consecutive positive integers contain at least q+1-ceil((q+1)/b) = f(q) elements of N0. L consecutive ones contain at least L-ceil(L/b).

(i) *c <= h.* Then h = bZ-z' and I1 is N0 in an interval of z'-Z-1 integers. Z <= (m+(b+1)q)/b = 2q+(q+t)/b, so z'-Z-1 >= bq+t-2q-(q+t)/b >= (b-2-1/b)q >= 1.75q, an integer, hence >= q+1. Fact F.

(ii) *c > h.* Let L = (b-1)Z-c >= 0, the number of integers in [c,(b-1)Z-1]. If L >= q+1, Fact F. Let L <= q, l = floor(L/(b-1)), h' = floor(h/(b-1)), Z = q+k, k >= 1.
Then I2 = N0∩[h'+1, Z-1-l]. Also |I1| >= l, and |I1| >= l+1 if L >= 2. [L < b-1: l = 0, and L >= 2 consecutive integers contain one in N0. L >= b-1: |I1| >= (b-1)(L-1)/b, which is >= L/(b-1)+1 for b >= 5 (L >= 4) and for b = 4, L >= 5; for b = 4, L = 3, 4 directly 2 >= 2, 3 >= 2.]
 - h' = 0: |I2| = f(q+k-1-l) >= f(q)-l. Done.
 - h' >= 1. Then h = bZ-z' = bk-t-δ. From c <= m+1: (A) (b-1)k <= q+t+1+L. From c <= bδ-r: (B) bδ >= (b-1)(q+k)-L.
   *h' <= k-1:* otherwise h >= (b-1)k, k >= t+δ, bk >= bt+bδ >= bt+(b-2)q+(b-1)k, so k >= bt+(b-2)q; with (A), (b-1)k <= 2q+t+1, we get (b^2-3b)q+(b^2-b-1)t <= 1, false.
   *h' <= k-2:* |I2| >= f(q+k-1)-f(h')-l >= f(q)-l by Fact F. Done.
   *h' = k-1 (k >= 2):* |I2| >= f(q+k-1)-f(k-1)-l >= f(q)-1-l, and >= f(q)-l unless (q mod b)+((k-1) mod b) >= b. So L >= 2 is done. Let L <= 1 (l = 0) and suppose (q mod b)+((k-1) mod b) >= b.
   h >= (b-1)(k-1) gives δ <= k+b-1-t; with (B): (C) (b-1)q <= k+1+b(b-1-t). (A): (b-1)k <= q+t+2.
   Eliminating q: (b^2-2b)k <= b^2+b-1-t. If k >= 3 then 2b^2-7b+1 <= 0, false for b >= 4. So k = 2, hence q = b-1 mod b. (C): (b-1)q <= 3+b(b-1), q <= b+1, so q = b-1; (C) again: bt <= b+2, t <= 1.
   (A) with L: 2(b-1) <= b+t+L, i.e. b <= 2+t+L <= 4. So b = 4, t = L = 1, q = 3, Z = 5, I1 = {14}, |I1| = 1 = l+1. Done. ∎

## Consequence
For all b >= 2 the maximum is |A_b ∩ [1,n]| = f(n) + f(floor(n/b^3)) + f(floor(n/b^6)) + ..., so the maximal density is (1-1/b)/(1-1/b^3) = b^2/(b^2+b+1).
b = 2, 3 rest on Hegarty's Theorem 2.8, not re-proved here. The method fails for b = 3 (several steps use b >= 4).

## What was checked
- Hegarty.lean: the whole theorem for b >= 4 (statement `Hegarty.hegarty`: A_b ∩ [1,n] avoids L_b, and every L_b-avoiding S in [1,n] has |S| <= |A_b ∩ [1,n]|),
  Lean 4.38.0-rc2 + Mathlib, no sorry, axioms propext, Classical.choice, Quot.sound. The Lean proof follows Sections 1-5 (b = p+1; `core` = (*), `num2` = Case 2, `num3` = Case 3, `master` = the counting in Cases 2-3).
- check_heg.py ineq: all numeric case inequalities for b = 4,5,6, q <= 12. check_heg.py brute: the set claims on random maximal avoiding sets.
- exact MaxSAT maximum equals |A_b ∩ [1,n]| for b = 2..16 and n up to 800-3000.
- Not checked: b = 2, 3 (Hegarty's Theorem 2.8, not re-read). No literature claims a proof for b >= 4 as far as web searches on 30 Dec 2026 found.
