/-
Root of the Ehrhart polynomial of the edge polytope of S(3,20) (two vertices joined by three disjoint paths with 40 edges; D = 117)
with real part > D-1 = 116.
What is proved: the explicit polynomial P = 119! * E, with E(t) = C(t+119,119) - 3 C(t+79,119) + 2 C(t+59,119),
has a complex zero with real part > 116.  NOT formalised: that E is the Ehrhart polynomial (PROOF_EDGE.md, Theorem 1(a)).
The instance `IsAlgClosed C` is an explicit hypothesis only because the Mathlib file proving it is not compiled on this machine.
-/
import Mathlib.Analysis.Complex.Norm
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Tactic
import Mathlib.Analysis.Complex.Polynomial.Basic
open Polynomial
namespace EdgeRoot
/-- `119! * E(z)`, `E` the Ehrhart polynomial of the edge polytope of the graph `S(3,20)` (dimension 117) by formula (a). -/
noncomputable def P : ℂ[X] :=
  ((List.range 119).map fun i : ℕ => (X + C ((119:ℂ) - (i:ℂ)))).prod
  - 3 * ((List.range 119).map fun i : ℕ => (X + C ((79:ℂ) - (i:ℂ)))).prod
  + 2 * ((List.range 119).map fun i : ℕ => (X + C ((59:ℂ) - (i:ℂ)))).prod

/-- If all roots have real part `≤ c`, the polynomial cannot drop fast to the right of `c`. -/
lemma drop [IsAlgClosed ℂ] (p : ℂ[X]) (n : ℕ) (hn : p.natDegree ≤ n) (c : ℝ) (h : ∀ z ∈ p.roots, z.re ≤ c)
    (z0 z1 : ℂ) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hz : c < z0.re) (hd : ‖z0 - z1‖ ≤ (1 - q) * (z0.re - c)) :
    q ^ n * ‖p.eval z0‖ ≤ ‖p.eval z1‖ := by
  have hs := IsAlgClosed.splits p
  have e : ∀ z, p.eval z = p.leadingCoeff * (p.roots.map fun a => z - a).prod := by
    intro z
    conv_lhs => rw [hs.eq_prod_roots]
    simp [eval_mul, eval_multiset_prod, Multiset.map_map]
  have key : ∀ s : Multiset ℂ, (∀ z ∈ s, z.re ≤ c) →
      q ^ (Multiset.card s) * ‖(s.map fun a => z0 - a).prod‖ ≤ ‖(s.map fun a => z1 - a).prod‖ := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      intro hs
      have h1 := ih (fun z hz => hs z (Multiset.mem_cons_of_mem hz))
      have ha := hs a (Multiset.mem_cons_self a s)
      have h2 : z0.re - c ≤ ‖z0 - a‖ := by
        have := Complex.re_le_norm (z0 - a)
        simp only [Complex.sub_re] at this; linarith
      have h3 : q * ‖z0 - a‖ ≤ ‖z1 - a‖ := by
        have h4 : ‖z0 - a‖ ≤ ‖z0 - z1‖ + ‖z1 - a‖ := by
          have := norm_add_le (z0 - z1) (z1 - a); simpa using this
        nlinarith
      simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, norm_mul, pow_succ]
      calc _ = (q ^ (Multiset.card s) * ‖(s.map fun a => z0 - a).prod‖) * (q * ‖z0 - a‖) := by ring
        _ ≤ ‖(s.map fun a => z1 - a).prod‖ * ‖z1 - a‖ := by
            apply mul_le_mul h1 h3 (by positivity) (by positivity)
        _ = _ := by ring
  have hc : Multiset.card p.roots ≤ n := (card_roots' p).trans hn
  have k := key p.roots h
  rw [e z0, e z1, norm_mul, norm_mul]
  calc q ^ n * (‖p.leadingCoeff‖ * ‖(p.roots.map fun a => z0 - a).prod‖)
      ≤ q ^ (Multiset.card p.roots) * (‖p.leadingCoeff‖ * ‖(p.roots.map fun a => z0 - a).prod‖) := by
        apply mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hq0 hq1 hc) (by positivity)
    _ = ‖p.leadingCoeff‖ * (q ^ (Multiset.card p.roots) * ‖(p.roots.map fun a => z0 - a).prod‖) := by ring
    _ ≤ _ := by gcongr

/-- Gaussian integer product `∏_{i<n} (a - s i + b I)`, computed as a pair. -/
def gp (a b s : ℤ) : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | n+1 => let r := gp a b s n; let c := a - s * n; (r.1 * c - r.2 * b, r.1 * b + r.2 * c)

lemma gp_spec (a b s : ℤ) (n : ℕ) :
    (((gp a b s n).1 : ℂ) + (gp a b s n).2 * Complex.I) =
      ((List.range n).map fun i : ℕ => ((a:ℂ) - s * i + b * Complex.I)).prod := by
  induction n with
  | zero => simp [gp]
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.prod_append, ← ih]
    simp only [gp, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    push_cast
    linear_combination (-((gp a b s n).2 : ℂ) * b) * Complex.I_mul_I

/-- `s^119 * P((a + b I)/s)` as a pair of integers. -/
def val (a b s : ℤ) : ℤ × ℤ :=
  let A := gp (a + 119*s) b s 119; let B := gp (a + 79*s) b s 119
  let C := gp (a + 59*s) b s 119
  (A.1 - 3*B.1 + 2*C.1, A.2 - 3*B.2 + 2*C.2)

lemma scale (a b s k : ℤ) (hs : (s:ℂ) ≠ 0) :
    (s:ℂ)^119 * ((List.range 119).map fun i : ℕ => (((a:ℂ) + b * Complex.I)/s + ((k:ℂ) - i))).prod
      = ((gp (a + k*s) b s 119).1 : ℂ) + (gp (a + k*s) b s 119).2 * Complex.I := by
  rw [gp_spec]
  have : ∀ n : ℕ, (s:ℂ)^n * ((List.range n).map fun i : ℕ => (((a:ℂ) + b * Complex.I)/s + ((k:ℂ) - i))).prod
      = ((List.range n).map fun i : ℕ => (((a + k*s : ℤ):ℂ) - s * i + b * Complex.I)).prod := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.prod_append, List.map_append, List.prod_append, ← ih]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      push_cast
      field_simp
      ring
  exact this 119

lemma evalProd (k : ℂ) (z : ℂ) : (((List.range 119).map fun i : ℕ => (X + C (k - (i:ℂ)))).prod).eval z
    = ((List.range 119).map fun i : ℕ => (z + (k - (i:ℂ)))).prod := by
  rw [← coe_evalRingHom, map_list_prod, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  simp

lemma val_spec (a b s : ℤ) (hs : (s:ℂ) ≠ 0) :
    (s:ℂ)^119 * P.eval (((a:ℂ) + b * Complex.I)/s) = ((val a b s).1 : ℂ) + (val a b s).2 * Complex.I := by
  have h1 := scale a b s 119 hs
  have h2 := scale a b s 79 hs
  have h3 := scale a b s 59 hs
  have e : P.eval (((a:ℂ) + b * Complex.I)/s) =
     ((List.range 119).map fun i : ℕ => (((a:ℂ) + b * Complex.I)/s + (((119:ℤ):ℂ) - i))).prod
     - 3 * ((List.range 119).map fun i : ℕ => (((a:ℂ) + b * Complex.I)/s + (((79:ℤ):ℂ) - i))).prod
     + 2 * ((List.range 119).map fun i : ℕ => (((a:ℂ) + b * Complex.I)/s + (((59:ℤ):ℂ) - i))).prod := by
    unfold P
    have h3' : ((3:ℂ[X])).eval (((a:ℂ) + b * Complex.I)/s) = 3 := by simp
    have h2' : ((2:ℂ[X])).eval (((a:ℂ) + b * Complex.I)/s) = 2 := by simp
    rw [eval_add, eval_sub, eval_mul, eval_mul, h3', h2', evalProd, evalProd, evalProd]
    simp only [Int.cast_ofNat]
  rw [e]
  simp only [val]
  push_cast
  linear_combination h1 - 3 * h2 + 2 * h3

lemma normSq_val (a b s : ℤ) (hs : (s:ℂ) ≠ 0) :
    (‖(s:ℂ)^119‖ * ‖P.eval (((a:ℂ) + b * Complex.I)/s)‖)^2 = (((val a b s).1^2 + (val a b s).2^2 : ℤ) : ℝ) := by
  rw [← norm_mul, val_spec a b s hs, Complex.sq_norm, Complex.normSq_apply]
  simp
  ring

/-- the integer inequality -/
lemma num : (val 123247 720623 1000).1^2 + (val 123247 720623 1000).2^2 <
    ((val 123257 720623 1000).1^2 + (val 123257 720623 1000).2^2) / 100 := by
  decide +kernel

lemma prodDeg (k : ℂ) : (((List.range 119).map fun i : ℕ => (X + C (k - (i:ℂ)))).prod).natDegree ≤ 119 := by
  refine (natDegree_list_prod_le _).trans ?_
  rw [List.map_map]
  refine (List.sum_le_length_nsmul _ 1 ?_).trans (by simp)
  intro x hx
  obtain ⟨i, _, rfl⟩ := List.mem_map.1 hx
  exact (natDegree_X_add_C _).le

lemma P_deg : P.natDegree ≤ 119 := by
  unfold P
  refine (natDegree_add_le_of_degree_le ((natDegree_sub_le_iff_left ?_).2 ?_) ?_)
  · refine natDegree_mul_le.trans ?_
    have : (3:ℂ[X]).natDegree = 0 := natDegree_ofNat 3
    rw [this, zero_add]; exact prodDeg _
  · exact prodDeg _
  · refine natDegree_mul_le.trans ?_
    have : (2:ℂ[X]).natDegree = 0 := natDegree_ofNat 2
    rw [this, zero_add]; exact prodDeg _

lemma fin (w S A B : ℝ) (q : 1/2 ≤ w) (D : w * A ≤ B) (hS : 0 < S) (a0 : 0 ≤ A) (a1 : 0 ≤ B)
    (N : (S * B)^2 * 100 ≤ (S * A)^2) (P1 : 0 < (S * B)^2) : False := by
  have D2 : A ≤ 2 * B := by nlinarith
  have D3 : S * A ≤ 2 * (S * B) := by nlinarith
  have D4 := pow_le_pow_left₀ (mul_nonneg hS.le a0) D3 2
  nlinarith

/-- The Ehrhart polynomial has a root with real part `> 116 = D - 1`. -/
theorem root [IsAlgClosed ℂ] : ∃ z : ℂ, P.eval z = 0 ∧ 116 < z.re := by
  by_contra hcon
  push_neg at hcon
  set z0 : ℂ := (((123257:ℤ):ℂ) + ((720623:ℤ):ℂ) * Complex.I)/((1000:ℤ):ℂ) with h0
  set z1 : ℂ := (((123247:ℤ):ℂ) + ((720623:ℤ):ℂ) * Complex.I)/((1000:ℤ):ℂ) with h1
  have hs : ((1000:ℤ):ℂ) ≠ 0 := by norm_num
  have r0 : z0.re = 123257/1000 := by
    rw [h0, show ((1000:ℤ):ℂ) = ((1000:ℝ):ℂ) by norm_num, Complex.div_ofReal_re]; simp
  have d : z0 - z1 = ((1/100 : ℝ) : ℂ) := by
    rw [h0, h1]; push_cast; ring
  have D := drop P 119 P_deg 116 (fun z hz => hcon z (isRoot_of_mem_roots hz)) z0 z1 (998/1000)
    (by norm_num) (by norm_num) (by rw [r0]; norm_num)
    (by rw [d, Complex.norm_real, r0]; norm_num)
  have n0 := normSq_val 123257 720623 1000 hs
  have n1 := normSq_val 123247 720623 1000 hs
  rw [← h0] at n0
  rw [← h1] at n1
  have N : (((val 123247 720623 1000).1^2 + (val 123247 720623 1000).2^2 : ℤ):ℝ) * 100 ≤
      (((val 123257 720623 1000).1^2 + (val 123257 720623 1000).2^2 : ℤ):ℝ) := by
    have := num
    have h2 : ((val 123247 720623 1000).1^2 + (val 123247 720623 1000).2^2) * 100 ≤
      ((val 123257 720623 1000).1^2 + (val 123257 720623 1000).2^2) := by omega
    exact_mod_cast h2
  have P1 : 0 < ((val 123247 720623 1000).1^2 + (val 123247 720623 1000).2^2 : ℤ) := by decide +kernel
  have P1' : (0:ℝ) < (((val 123247 720623 1000).1^2 + (val 123247 720623 1000).2^2 : ℤ):ℝ) := by exact_mod_cast P1
  rw [← n0, ← n1] at N
  rw [← n1] at P1'
  have hS : 0 < ‖((1000:ℤ):ℂ)^119‖ := norm_pos_iff.2 (pow_ne_zero _ hs)
  have q : (1/2:ℝ) ≤ (998/1000)^119 := by norm_num
  generalize ((998:ℝ)/1000)^119 = w at D q
  generalize ‖((1000:ℤ):ℂ)^119‖ = S at hS N P1'
  have a0 : 0 ≤ ‖P.eval z0‖ := norm_nonneg _
  have a1 : 0 ≤ ‖P.eval z1‖ := norm_nonneg _
  generalize ‖P.eval z0‖ = A at *
  generalize ‖P.eval z1‖ = B at *
  exact fin w S A B q D hS a0 a1 N P1'

#print axioms root
end EdgeRoot
/-- Same statement with no algebraic-closedness hypothesis: Mathlib's instance is used. -/
theorem EdgeRoot.root_unconditional : ∃ z : ℂ, EdgeRoot.P.eval z = 0 ∧ 116 < z.re := EdgeRoot.root
#print axioms EdgeRoot.root_unconditional
