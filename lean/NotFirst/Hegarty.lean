import Mathlib.Data.Nat.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

/-!
# Hegarty's Conjecture 2.7 for all `b ≥ 4`

Source: P. Hegarty, *Extremal subsets of {1,...,n} avoiding solutions to linear equations in three
variables*, Electron. J. Combin. 14 (2007) R74, arXiv:0706.2782, Conjecture 2.7: for all `n` and
`b ≥ 2`, `A_b ∩ [1,n]`, `A_b = {u b^{3i} : b ∤ u}`, is a largest subset of `[1,n]` avoiding
`x + b y = b² z`.  Hegarty proved `b = 2, 3` (Theorem 2.8).  Here: every `b ≥ 4`.
Main theorem: `Hegarty.hegarty` (end of file).  The paper proof is in HEGARTY.md.  `b = p + 1`.
-/
namespace Hegarty
/-- number of `v ∈ [1,x]` not divisible by `p+1` -/
def f (p x : ℕ) : ℕ := x - x / (p+1)

lemma f_add_div (p x : ℕ) : f p x + x / (p+1) = x := by
  unfold f; have := Nat.div_le_self x (p+1); omega

lemma f_succ (p x : ℕ) : f p (x+1) = f p x + if (p+1) ∣ x+1 then 0 else 1 := by
  have h1 := f_add_div p x; have h2 := f_add_div p (x+1)
  rw [Nat.succ_div] at h2
  split_ifs at * <;> omega

lemma f_zero (p) : f p 0 = 0 := by simp [f]

lemma f_mono (p) {x y : ℕ} (h : x ≤ y) : f p x ≤ f p y := by
  induction y, h using Nat.le_induction with
  | base => exact le_rfl
  | succ y _ ih => rw [f_succ]; omega

lemma f_lip (p) {x y : ℕ} (h : x ≤ y) : f p y ≤ f p x + (y - x) := by
  induction y, h using Nat.le_induction with
  | base => simp
  | succ y _ ih => rw [f_succ]; split_ifs <;> omega

lemma f_mul_add (p x y : ℕ) : f p ((p+1)*x+y) = p*x + f p y := by
  have h1 := f_add_div p ((p+1)*x+y); have h2 := f_add_div p y
  rw [Nat.mul_add_div (by omega)] at h1
  have : (p+1)*x = p*x + x := by ring
  omega

lemma f_small (p) {y : ℕ} (h : y < p+1) : f p y = y := by
  have := f_add_div p y; rw [Nat.div_eq_of_lt h] at this; omega

lemma f_split (p x : ℕ) : f p x = p*(x/(p+1)) + x % (p+1) := by
  conv_lhs => rw [← Nat.div_add_mod x (p+1)]
  rw [f_mul_add, f_small p (Nat.mod_lt _ (by omega))]

/-- the sum rule, with the carry made explicit -/
lemma f_add (p x y : ℕ) : (x % (p+1) + y % (p+1) < p+1 ∧ f p (x+y) = f p x + f p y) ∨
    (p+1 ≤ x % (p+1) + y % (p+1) ∧ f p (x+y) + 1 = f p x + f p y) := by
  have h1 := f_add_div p x; have h2 := f_add_div p y; have h3 := f_add_div p (x+y)
  rw [Nat.add_div (by omega : 0 < p+1)] at h3
  split_ifs at h3 with h
  · right; exact ⟨h, by omega⟩
  · left; exact ⟨by omega, by omega⟩

/-- Fact F -/
lemma factF (p x q y : ℕ) (h : x + (q+1) ≤ y) : f p x + f p q ≤ f p y := by
  refine le_trans ?_ (f_mono p h)
  rw [← add_assoc, f_succ]
  rcases f_add p x q with ⟨_, h2⟩ | ⟨h1, h2⟩
  · omega
  · split_ifs with hd
    · exfalso
      have a1 := Nat.div_add_mod x (p+1); have a2 := Nat.div_add_mod q (p+1)
      have b1 := Nat.mod_lt x (show 0 < p+1 by omega); have b2 := Nat.mod_lt q (show 0 < p+1 by omega)
      have : (p+1) ∣ x % (p+1) + q % (p+1) + 1 := by
        have e : x + q + 1 = (p+1)*(x/(p+1) + q/(p+1)) + (x % (p+1) + q % (p+1) + 1) := by
          rw [mul_add]; omega
        rw [e] at hd
        exact (Nat.dvd_add_right (Dvd.intro _ rfl)).1 hd
      obtain ⟨k, hk⟩ := this
      rcases k with _ | _ | k
      · omega
      · omega
      · have : (p+1)*(k+1+1) = (p+1)*k + 2*(p+1) := by ring
        have : 0 ≤ (p+1)*k := Nat.zero_le _
        omega
    · omega

/-- Case 2 -/
lemma num2 {p q t r δ Z C w : ℕ} (hp : 3 ≤ p) (hq : 1 ≤ q) (ht : t ≤ p) (hr : r ≤ p) (hδ : 1 ≤ δ)
    (hC : C = min ((p+1)*δ - r - 1) ((p+1)*q+t)) (hw : w = min Z (C/p)) (h : Z ≤ q ∨ p*Z ≤ C) :
    f p Z + f p C + f p q ≤ f p ((p+1)*q+t+(δ-1)) + f p w +
      (if 2*p+1 ≤ C ∨ (q = 1 ∧ t = 0 ∧ δ = 1) then 1 else 0) := by
  have hbd : (p+1)*δ = p*δ + δ := by ring
  have hbq : (p+1)*q = p*q + q := by ring
  have hpd : p ≤ p*δ := Nat.le_mul_of_pos_right _ hδ
  have hpq : p ≤ p*q := Nat.le_mul_of_pos_right _ hq
  -- value of f at (p+1)δ - r - 1
  have hval : f p ((p+1)*δ - r - 1) + r = p*δ := by
    obtain ⟨d, rfl⟩ : ∃ d, δ = d+1 := ⟨δ-1, by omega⟩
    have : (p+1)*(d+1) - r - 1 = (p+1)*d + (p - r) := by
      have : (p+1)*(d+1) = (p+1)*d + (p+1) := by ring
      omega
    rw [this, f_mul_add, f_small p (by omega)]
    have : p*(d+1) = p*d+p := by ring
    omega
  have hC1 : f p C + r ≤ p*δ := by
    have := f_mono p (show C ≤ (p+1)*δ - r - 1 by rw [hC]; exact min_le_left _ _)
    omega
  by_cases h2a : p*Z ≤ C
  · -- 2a
    have : Z ≤ C/p := (Nat.le_div_iff_mul_le (by omega)).2 (by rw [mul_comm]; exact h2a)
    have hwZ : w = Z := by rw [hw]; exact min_eq_left this
    rw [hwZ]
    by_cases hdq : q+1 ≤ δ
    · have g1 := f_mono p (show ((p+1)*q+t) + q ≤ (p+1)*q+t+(δ-1) by omega)
      have hCm : C ≤ (p+1)*q+t := by rw [hC]; exact min_le_right _ _
      have g2 := f_mono p hCm
      rcases f_add p ((p+1)*q+t) q with ⟨_, e⟩ | ⟨e1, e⟩
      · omega
      · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (show t < p+1 by omega)] at e1
        have hqm := Nat.mod_lt q (show 0 < p+1 by omega)
        rcases hCm.lt_or_eq with hlt | heq
        · have g3 := f_mono p (show C ≤ (p+1)*q+(t-1) by omega)
          rw [f_mul_add, f_small p (show t-1 < p+1 by omega)] at g3
          have g4 : f p ((p+1)*q+t) = p*q+t := by rw [f_mul_add, f_small p (by omega)]
          omega
        · have : 2*p+1 ≤ C := by
            rw [heq]
            rcases Nat.lt_or_ge q 2 with h1 | h1
            · have : q = 1 := by omega
              subst this
              rw [Nat.mod_eq_of_lt (by omega)] at e1; omega
            · have := Nat.mul_le_mul_left (p+1) h1; omega
          rw [ite_eq_left (Or.inl this)]; omega
    · push Not at hdq
      obtain ⟨e, he⟩ : ∃ e, q = δ + e := ⟨q-δ, by omega⟩
      have hpe : p*q = p*δ + p*e := by rw [he]; ring
      rw [show (p+1)*q+t+(δ-1) = (p+1)*q+(t+(δ-1)) by ring, f_mul_add]
      rcases Nat.eq_zero_or_pos e with h0 | h1
      · have hdq' : δ = q := by omega
        subst hdq'
        obtain ⟨d, rfl⟩ : ∃ d, δ = d+1 := ⟨δ-1, by omega⟩
        simp only [Nat.add_sub_cancel]
        rcases Nat.eq_zero_or_pos t with t0 | t1
        · subst t0
          have g1 := f_lip p (show d ≤ d+1 by omega)
          rw [zero_add]
          rcases Nat.eq_zero_or_pos r with r0 | r1
          · subst r0
            rw [ite_eq_left]
            · omega
            · by_cases hd : d = 0
              · right; omega
              · left
                rw [hC]
                have : (p+1)*(d+1) = (p+1)*d + (p+1) := by ring
                have h3 : (p+1)*1 ≤ (p+1)*d := Nat.mul_le_mul_left _ (by omega)
                rw [le_min_iff]; constructor <;> omega
          · omega
        · have g1 := f_mono p (show d+1 ≤ t+d by omega)
          omega
      · have g1 : f p q ≤ f p (t+(δ-1)) + (e+1) := by
          have a := f_lip p (show δ-1 ≤ q by omega)
          have b := f_mono p (show δ-1 ≤ t+(δ-1) by omega)
          omega
        have : 3*e ≤ p*e := Nat.mul_le_mul_right _ hp
        omega
  · -- 2b
    have hZq : Z ≤ q := by rcases h with h | h; exact h; exact absurd h h2a
    push Not at h2a
    have hZq' : p*Z ≤ p*q := Nat.mul_le_mul_left _ hZq
    have hCe : C = (p+1)*δ - r - 1 := by
      rw [hC]; apply min_eq_left
      by_contra hc
      rw [min_eq_right (by omega)] at hC; omega
    have hdq : δ ≤ q := by
      by_contra hc
      have := Nat.mul_le_mul_left p (show q+1 ≤ δ by omega)
      have : p*(q+1) = p*q+p := by ring
      omega
    obtain ⟨e, he⟩ : ∃ e, q = δ + e := ⟨q-δ, by omega⟩
    have hpe : p*q = p*δ + p*e := by rw [he]; ring
    have w1 : δ-1 ≤ C/p := by
      rw [Nat.le_div_iff_mul_le (by omega)]
      have : (δ-1)*p + p = p*δ := by
        obtain ⟨d, rfl⟩ : ∃ d, δ = d+1 := ⟨δ-1, by omega⟩
        simp; ring
      omega
    have w1' : C/p ≤ Z := by
      apply le_of_lt; rw [Nat.div_lt_iff_lt_mul (by omega)]; rw [mul_comm]; exact h2a
    have hwe : w = C/p := by rw [hw]; exact min_eq_right w1'
    have g1 := f_lip p (show δ-1 ≤ q by omega)
    have g2 := f_lip p (show w ≤ q by omega)
    have g3 := f_mono p hZq
    have g4 : p*q + f p (δ-1) ≤ f p ((p+1)*q+t+(δ-1)) := by
      rw [← f_mul_add]; exact f_mono p (by omega)
    have h3e : 3*e ≤ p*e := Nat.mul_le_mul_right _ hp
    rcases Nat.eq_zero_or_pos e with h0 | h1
    · subst h0
      have hr' : q ≤ r := by omega
      rcases Nat.lt_or_ge q 2 with h4 | h4
      · have hq1 : q = 1 := by omega
        have hd1 : δ = 1 := by omega
        rcases Nat.eq_zero_or_pos t with t0 | t1
        · rw [ite_eq_left (Or.inr ⟨hq1, t0, hd1⟩)]; omega
        · have : f p ((p+1)*q+t+(δ-1)) = p*q + t := by
            rw [show (p+1)*q+t+(δ-1) = (p+1)*q+t by omega, f_mul_add, f_small p (by omega)]
          rw [this]
          have : f p (δ-1) = 0 := by rw [hd1]; simp [f]
          omega
      · omega
    · rcases Nat.eq_zero_or_pos r with r0 | r1
      · have w2 : δ ≤ C/p := by
          rw [Nat.le_div_iff_mul_le (by omega), mul_comm]; omega
        omega
      · omega

lemma f_refl (p Z h : ℕ) (hh : h + 1 ≤ (p+1)*Z) : f p ((p+1)*Z - 1 - h) + f p h = p*Z := by
  induction h with
  | zero =>
    obtain ⟨d, rfl⟩ : ∃ d, Z = d+1 := ⟨Z-1, by rcases Z with _ | Z <;> simp at *⟩
    have e : (p+1)*(d+1) - 1 - 0 = (p+1)*d + p := by
      have : (p+1)*(d+1) = (p+1)*d + (p+1) := by ring
      omega
    rw [e, f_mul_add, f_small p (by omega), f_zero]; ring
  | succ h ih =>
    have ih := ih (by omega)
    have e : (p+1)*Z - 1 - h = ((p+1)*Z - 1 - (h+1)) + 1 := by omega
    rw [e, f_succ] at ih
    rw [f_succ]
    have : (p+1) ∣ ((p+1)*Z - 1 - (h+1)) + 1 ↔ (p+1) ∣ h+1 := by
      have e2 : ((p+1)*Z - 1 - (h+1)) + 1 + (h+1) = (p+1)*Z := by omega
      have hd : (p+1) ∣ ((p+1)*Z - 1 - (h+1)) + 1 + (h+1) := by rw [e2]; exact Dvd.intro _ rfl
      exact ⟨fun H => (Nat.dvd_add_right H).1 hd, fun H => (Nat.dvd_add_left H).1 hd⟩
    simp only [this] at ih
    split_ifs at * <;> omega

lemma elim_k {p q t k : ℕ} (hp : 3 ≤ p) (h1 : p*k ≤ q+t+2) (h2 : p*q+(p+1)*t ≤ k+p*p+p+1) :
    k ≤ 2 := by
  by_contra hc
  have k3 : 3 ≤ k := by omega
  obtain ⟨j, rfl⟩ : ∃ j, k = j+3 := ⟨k-3, by omega⟩
  obtain ⟨i, rfl⟩ : ∃ i, p = i+3 := ⟨p-3, by omega⟩
  have b1 := Nat.mul_le_mul_left (i+3) h1
  ring_nf at b1 h2
  have : 0 ≤ i*j ∧ 0 ≤ i^2*j := ⟨Nat.zero_le _, Nat.zero_le _⟩
  nlinarith

/-- Case 3 -/
lemma num3 {p q t r δ k Z C h g z : ℕ} (hp : 3 ≤ p) (hq : 1 ≤ q) (ht : t ≤ p) (hδ : 1 ≤ δ)
    (hk : 1 ≤ k) (hZ : Z = q + k) (hz : z = (p+1)*q+t+δ)
    (hC1 : C ≤ (p+1)*δ - r - 1) (hC2 : C ≤ (p+1)*q+t) (hrd : r + 1 ≤ (p+1)*δ)
    (hZ1 : (p+1)*Z ≤ (p+1)*q+t+(p+2)*q) (hCZ : C < p*Z)
    (hh : (h = 0 ∧ (p+1)*Z ≤ z) ∨ h + z = (p+1)*Z) (hg : g = max C h) :
    f p Z + f p g + f p (h/p) + f p q ≤ f p (z-1) + f p h + f p (g/p) := by
  have eZ : (p+1)*Z = p*Z + Z := by ring
  have epZ : p*Z = p*q + p*k := by rw [hZ]; ring
  have epq : (p+1)*q = p*q + q := by ring
  have epq2 : (p+2)*q = p*q + 2*q := by ring
  have epd : (p+1)*δ = p*δ + δ := by ring
  have h3q : 3*q ≤ p*q := Nat.mul_le_mul_right _ hp
  have h3k : 3*k ≤ p*k := Nat.mul_le_mul_right _ hp
  have R1 := f_refl p Z Z (by omega)
  rw [show (p+1)*Z - 1 - Z = p*Z - 1 by omega] at R1
  have R2 : p*Z ≤ f p (z-1) + f p h := by
    rcases hh with ⟨h0, h1⟩ | h1
    · have a := f_refl p Z 0 (by omega)
      have b := f_mono p (show (p+1)*Z - 1 - 0 ≤ z-1 by omega)
      rw [h0]; omega
    · have a := f_refl p Z h (by omega)
      rw [show (p+1)*Z - 1 - h = z-1 by omega] at a
      omega
  suffices H : f p g + f p (h/p) + f p q ≤ f p (p*Z-1) + f p (g/p) by omega
  have hmono : f p (h/p) ≤ f p (g/p) :=
    f_mono p (Nat.div_le_div_right (by rw [hg]; exact le_max_right _ _))
  rcases Nat.lt_or_ge h C with hc | hc
  swap
  · -- (i)
    have hgh : g = h := by rw [hg]; exact max_eq_right hc
    have hhp : h = 0 ∨ h + z = (p+1)*Z := by tauto
    have : h + (q+1) ≤ p*Z - 1 := by
      rcases hhp with h0 | h1
      · omega
      · -- z - Z - 1 ≥ q + 1
        have h3Z : 3*Z ≤ p*Z := Nat.mul_le_mul_right _ hp
        rcases Nat.lt_or_ge p 4 with hp4 | hp4
        · have : p = 3 := by omega
          subst this; omega
        · -- (p+1) Z ≤ 2(p+1) q + q + t
          have : Z ≤ 2*q + (q+t)/(p+1) := by
            have : Z ≤ ((p+1)*(2*q) + (q+t))/(p+1) := by
              rw [Nat.le_div_iff_mul_le (by omega), mul_comm]
              have : (p+1)*(2*q) = 2*(p*q) + 2*q := by ring
              omega
            rwa [Nat.mul_add_div (by omega)] at this
          have h5 : (q+t)/(p+1) ≤ (q+t)/4 := Nat.div_le_div_left (by omega) (by omega)
          have h4q : 4*q ≤ p*q := Nat.mul_le_mul_right _ hp4
          omega
    have := factF p h q (p*Z-1) this
    rw [hgh]; rw [hgh] at hmono; omega
  · -- (ii)
    have hgC : g = C := by rw [hg]; exact max_eq_left hc.le
    subst hgC
    obtain ⟨L, hL⟩ : ∃ L, g + L = p*Z - 1 := ⟨p*Z-1-g, by omega⟩
    rcases Nat.lt_or_ge q L with hLq | hLq
    · have := factF p g q (p*Z-1) (by omega); omega
    have hl := Nat.div_add_mod L p
    have hl' := Nat.mod_lt L (show 0 < p by omega)
    set l := L/p with hldef
    set s := L % p
    have h3l : 3*l ≤ p*l := Nat.mul_le_mul_right _ hp
    have hlZ : l + 1 ≤ Z := by
      by_contra hc
      have := Nat.mul_le_mul_left p (show Z ≤ l by omega)
      omega
    have hgp : g/p = Z - 1 - l := by
      have e : g = p*(Z-1-l) + (p-1-s) := by
        obtain ⟨y, hy⟩ : ∃ y, Z = y + 1 + l := ⟨Z-1-l, by omega⟩
        have : p*Z = p*y + p + p*l := by rw [hy]; ring
        rw [show Z-1-l = y by omega]; omega
      rw [e, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega)]; omega
    have I1 : f p g + l + (if 2 ≤ L ∨ (p = 3 ∧ g = 13 ∧ L = 1) then 1 else 0) ≤ f p (p*Z-1) := by
      rw [← hL]
      by_cases hsp : p = 3 ∧ g = 13 ∧ L = 1
      · obtain ⟨p3, g3, L1⟩ := hsp
        have hl0 : l = 0 := by rw [hldef, p3, L1]
        rw [ite_eq_left (Or.inr ⟨p3, g3, L1⟩), hl0, p3, g3, L1]
        decide
      simp only [hsp, or_false]
      rcases Nat.eq_zero_or_pos l with hl0 | hl0
      · rw [hl0]
        split_ifs with h2
        · have := factF p g 1 (g+L) (by omega)
          rw [f_small p (show 1 < p+1 by omega)] at this; omega
        · have := f_mono p (show g ≤ g+L by omega); omega
      · have h1 : f p g + f p L ≤ f p (g+L) + 1 := by
          rcases f_add p g L with ⟨_, e⟩ | ⟨_, e⟩ <;> omega
        have h2 := f_add_div p L
        have h3 : L/(p+1) ≤ l := Nat.div_le_div_left (by omega) (by omega)
        split_ifs with h4
        · by_cases h5 : L = 3
          · have : L/(p+1) = 0 := Nat.div_eq_of_lt (by omega)
            omega
          · omega
        · omega
    have I2 := f_lip p (show Z-1-l ≤ Z-1 by omega)
    rw [hgp]
    suffices K : f p (h/p) + f p q ≤ f p (Z-1) + (if 2 ≤ L ∨ (p = 3 ∧ g = 13 ∧ L = 1) then 1 else 0) by omega
    have hhp := Nat.div_mul_le_self h p
    set h' := h/p with hh'
    rcases Nat.eq_zero_or_pos h' with h0 | h0
    · rw [h0, f_zero]
      have := f_mono p (show q ≤ Z-1 by omega); omega
    have hhpos : 1 ≤ h := by
      by_contra hc
      have : h = 0 := by omega
      rw [this] at hh'; simp at hh'; omega
    have hhe : h + z = (p+1)*Z := by
      rcases hh with ⟨h1, _⟩ | h1
      · omega
      · exact h1
    rcases Nat.lt_or_ge (h'+(q+1)) Z with h1 | h1
    · have := factF p h' q (Z-1) (by omega); omega
    have hk' : h' + 1 ≤ k := by
      by_contra hc
      have a := Nat.mul_le_mul_right p (show k ≤ h' by omega)
      have a' : k*p = p*k := by ring
      have b := Nat.mul_le_mul_left p (show t+δ ≤ k by omega)
      have b' : p*(t+δ) = p*t+p*δ := by ring
      have c := Nat.mul_le_mul_right t hp
      omega
    have hke : k = h'+1 := by omega
    rw [show Z-1 = h'+q by omega]
    rcases f_add p h' q with ⟨_, e⟩ | ⟨e1, e⟩
    · omega
    split_ifs with h2
    · omega
    exfalso
    push Not at h2
    have a1 : p*k ≤ q+t+1+L := by omega
    have a2 : p*k = h'*p + p := by rw [hke]; ring
    have a3 : t + δ ≤ k + p := by omega
    have a4 : p*q + p*k ≤ p*δ + δ + L := by omega
    have a5 : p*(t+δ) ≤ p*(k+p) := Nat.mul_le_mul_left _ a3
    have a7 : p*(t+δ) = p*t + p*δ := by ring
    have a8 : p*(k+p) = p*k + p*p := by ring
    have a9 : (p+1)*t = p*t + t := by ring
    have a6 : p*q + (p+1)*t ≤ k + p*p + p + L := by omega
    have hk2 : k = 2 := by
      have := elim_k hp (by omega : p*k ≤ q+t+2) (by omega : p*q+(p+1)*t ≤ k+p*p+p+1)
      omega
    have hh1 : h' = 1 := by omega
    rw [hh1, Nat.mod_eq_of_lt (show 1 < p+1 by omega)] at e1
    have hqm := Nat.mod_lt q (show 0 < p+1 by omega)
    have hqd := Nat.div_add_mod q (p+1)
    have hq0 : q/(p+1) = 0 := by
      by_contra hc
      have : (p+1)*1 ≤ (p+1)*(q/(p+1)) := Nat.mul_le_mul_left _ (Nat.pos_of_ne_zero hc)
      have c1 : p*(2*p+1) ≤ p*q := Nat.mul_le_mul_left _ (by omega)
      have c2 : p*(2*p+1) = 2*(p*p) + p := by ring
      have c3 : 3*p ≤ p*p := Nat.mul_le_mul_right _ hp
      omega
    rw [hq0] at hqd
    have hqp : q = p := by omega
    subst hqp
    have t1 : t ≤ 1 := by
      by_contra hc
      have : (q+1)*2 ≤ (q+1)*t := Nat.mul_le_mul_left _ (by omega)
      omega
    subst hk2
    have q3 : q = 3 := by omega
    subst q3
    have L1 : L = 1 := by omega
    have t1' : t = 1 := by omega
    exact h2.2 rfl (by omega) L1

open Finset

lemma card_N (p : ℕ) {x y : ℕ} (h : x ≤ y) :
    ((Ioc x y).filter (fun v => ¬ (p+1) ∣ v)).card + f p x = f p y := by
  induction y, h using Nat.le_induction with
  | base => simp
  | succ y hy ih =>
    rw [f_succ, ← Finset.insert_Ioc_right_eq_Ioc_add_one hy, Finset.filter_insert]
    by_cases h1 : (p+1) ∣ y+1
    · simp only [h1, not_true_eq_false, ite_false, ite_true]; omega
    · simp only [h1, not_false_eq_true, ite_false, ite_true]
      rw [Finset.card_insert_of_notMem (by simp)]; omega

/-- The counting inequality behind cases 2 and 3. -/
lemma master {p m n Z z C h w : ℕ} {S S1 T X : Finset ℕ} (hp : 3 ≤ p)
    (hS1 : ∀ u ∈ S1, 1 ≤ u ∧ u ≤ m ∧ ¬ (p+1) ∣ u)
    (hT : T = (Icc 1 n).filter (fun v => ¬ (p+1) ∣ v ∧ v ∉ S))
    (R1 : ∀ a ∈ S, ∀ u ∈ S1, ∀ y, y + u = (p+1)*a → 1 ≤ y → y ≤ n → y ∈ T)
    (hS : ∀ a ∈ S, 1 ≤ a ∧ a ≤ n)
    (hgap : ∀ v, ¬ (p+1) ∣ v → Z < v → v < z → v ∉ S) (hzn : z ≤ n+1) (hZz : Z < z)
    (hhigh : ∀ u, C < u → u ≤ m → z ∈ S ∧ (p+1)*z ≤ n + u)
    (hlow : h = 0 ∨ (Z ∈ S ∧ h + z = (p+1)*Z ∧ (p+1)*Z + m ≤ (p+1)*z ∧ (p+1)*Z ≤ n))
    (hmz : m < p*z) (hwZ : w ≤ Z) (hwg : p*w ≤ max C h) (hhw : h/p ≤ w)
    (hX : ∀ x ∈ X, h < x ∧ x ≤ max C h ∧ ¬ (p+1) ∣ x ∧ x ∉ S1 ∧ ¬ p ∣ x) :
    S1.card + f p (z-1) + f p h + f p w + X.card ≤
      T.card + f p (max C h) + f p Z + f p (h/p) := by
  set g := max C h with hg
  have ehg : h ≤ g := le_max_right _ _
  have eCg : C ≤ g := le_max_left _ _
  have ez : (p+1)*z = p*z + z := by ring
  -- pieces of S1
  have split1 : S1.card = (S1.filter (· ≤ h)).card + ((S1.filter (fun u => h < u ∧ u ≤ g)).card
      + (S1.filter (g < ·)).card) := by
    rw [← Finset.card_union_of_disjoint, ← Finset.card_union_of_disjoint]
    · congr 1; ext u; simp only [mem_union, mem_filter]
      constructor
      · intro hu
        rcases Nat.lt_or_ge h u with a | a
        · rcases Nat.lt_or_ge g u with b | b
          · exact Or.inr (Or.inr ⟨hu, b⟩)
          · exact Or.inr (Or.inl ⟨hu, a, b⟩)
        · exact Or.inl ⟨hu, a⟩
      · rintro (a | a | a) <;> exact a.1
    · rw [Finset.disjoint_left]; intro u; simp only [mem_union, mem_filter]
      rintro ⟨_, a⟩ (⟨_, b⟩ | ⟨_, b⟩) <;> omega
    · rw [Finset.disjoint_left]; intro u; simp only [mem_filter]
      rintro ⟨_, a⟩ ⟨_, b⟩; omega
  -- the middle part
  set W := (Ioc (h/p) w).filter (fun v => ¬ (p+1) ∣ v) with hW
  have hWc : W.card + f p (h/p) = f p w := card_N p hhw
  have cop : ∀ v, (p+1) ∣ p*v → (p+1) ∣ v := fun v hv =>
    (Nat.Coprime.dvd_of_dvd_mul_left (by simp) hv)
  have mid : (S1.filter (fun u => h < u ∧ u ≤ g)).card + ((W.filter (· ∈ S)).card + X.card)
      + f p h ≤ f p g := by
    rw [← card_N p ehg]
    apply Nat.add_le_add_right
    have e : (W.filter (· ∈ S)).card = ((W.filter (· ∈ S)).image (p * ·)).card := by
      rw [Finset.card_image_of_injective]
      intro a b hab; exact Nat.eq_of_mul_eq_mul_left (by omega) hab
    rw [e, ← Finset.card_union_of_disjoint, ← Finset.card_union_of_disjoint]
    · apply Finset.card_le_card
      intro u; simp only [mem_union, mem_filter, mem_image, mem_Ioc, hW]
      rintro (⟨a, b⟩ | ⟨v, ⟨⟨⟨a, b⟩, c⟩, _⟩, rfl⟩ | a)
      · exact ⟨b, (hS1 u a).2.2⟩
      · refine ⟨⟨?_, le_trans (Nat.mul_le_mul_left _ b) hwg⟩, fun hd => c (cop v hd)⟩
        rw [Nat.div_lt_iff_lt_mul (by omega)] at a; rw [mul_comm]; exact a
      · have := hX u a; exact ⟨⟨this.1, this.2.1⟩, this.2.2.1⟩
    · rw [Finset.disjoint_left]; intro u; simp only [mem_union, mem_filter, mem_image, hW]
      rintro ⟨a, _⟩ (⟨v, ⟨_, c⟩, rfl⟩ | b)
      · have hv := hS v c
        have := R1 v c _ a v (by ring) hv.1 hv.2
        rw [hT, mem_filter] at this; exact this.2.2 c
      · exact (hX u b).2.2.2.1 a
    · rw [Finset.disjoint_left]; intro u; simp only [mem_image]
      rintro ⟨v, _, rfl⟩ b
      exact (hX _ b).2.2.2.2 (Dvd.intro _ rfl)
  -- pieces of T
  have memS1 : ∀ u ∈ S1, u ≤ m := fun u hu => (hS1 u hu).2.1
  have T1 : (S1.filter (· ≤ h)).card ≤ (T.filter (fun v => z ≤ v ∧ v < (p+1)*Z)).card := by
    rcases hlow with h0 | ⟨a, b, c, d⟩
    · have : S1.filter (· ≤ h) = ∅ := by
        apply Finset.filter_eq_empty_iff.2; intro u hu; have := (hS1 u hu).1; omega
      rw [this]; simp
    · apply Finset.card_le_card_of_injOn (fun u => (p+1)*Z - u)
      · intro u hu
        simp only [coe_filter, Set.mem_ofPred_eq] at hu ⊢
        have h1 := (hS1 u hu.1).1
        have h2 := hu.2
        exact ⟨R1 Z a u hu.1 _ (by omega) (by omega) (by omega), by omega, by omega⟩
      · intro u hu v hv huv
        simp only [coe_filter, Set.mem_ofPred_eq] at hu hv huv
        omega
  have T2 : ((Ioc Z (z-1)).filter (fun v => ¬ (p+1) ∣ v)).card ≤
      (T.filter (fun v => Z < v ∧ v < z)).card := by
    apply Finset.card_le_card; intro v; simp only [mem_filter, mem_Ioc, hT, mem_Icc]
    rintro ⟨⟨a, b⟩, c⟩
    exact ⟨⟨⟨by omega, by omega⟩, c, hgap v c a (by omega)⟩, a, by omega⟩
  have T3 : (S1.filter (g < ·)).card ≤ (T.filter (fun v => z < v ∧ (h = 0 ∨ (p+1)*Z ≤ v))).card := by
    apply Finset.card_le_card_of_injOn (fun u => (p+1)*z - u)
    · intro u hu
      simp only [coe_filter, Set.mem_ofPred_eq] at hu ⊢
      have h1 := memS1 u hu.1
      obtain ⟨h2, h3⟩ := hhigh u (by omega) h1
      refine ⟨R1 z h2 u hu.1 _ (by omega) (by omega) (by omega), by omega, ?_⟩
      rcases hlow with h0 | ⟨a, b, c, d⟩
      · exact Or.inl h0
      · right; omega
    · intro u hu v hv huv
      simp only [coe_filter, Set.mem_ofPred_eq] at hu hv huv
      have h1 := memS1 u hu.1
      have h2 := memS1 v hv.1
      omega
  have T4 : (W.filter (· ∉ S)).card ≤ (T.filter (· ≤ Z)).card := by
    apply Finset.card_le_card; intro v; simp only [mem_filter, mem_Ioc, hT, mem_Icc, hW]
    rintro ⟨⟨⟨a, b⟩, c⟩, d⟩
    have := Nat.zero_le (h/p)
    exact ⟨⟨⟨by omega, by omega⟩, c, d⟩, by omega⟩
  have Tsum : (T.filter (· ≤ Z)).card + ((T.filter (fun v => Z < v ∧ v < z)).card +
      ((T.filter (fun v => z ≤ v ∧ v < (p+1)*Z)).card
      + (T.filter (fun v => z < v ∧ (h = 0 ∨ (p+1)*Z ≤ v))).card)) ≤ T.card + (if h = 0 then
        (T.filter (fun v => z ≤ v ∧ v < (p+1)*Z)).card else 0) := by
    by_cases h0 : h = 0
    · rw [ite_eq_left h0]
      have : (T.filter (· ≤ Z)).card + ((T.filter (fun v => Z < v ∧ v < z)).card +
         (T.filter (fun v => z < v ∧ (h = 0 ∨ (p+1)*Z ≤ v))).card) ≤ T.card := by
        rw [← Finset.card_union_of_disjoint, ← Finset.card_union_of_disjoint]
        · apply Finset.card_le_card; intro v; simp only [mem_union, mem_filter]; tauto
        · rw [Finset.disjoint_left]; intro u; simp only [mem_union, mem_filter]; omega
        · rw [Finset.disjoint_left]; intro u; simp only [mem_filter]; omega
      omega
    · rw [ite_eq_right h0, add_zero]
      rw [← Finset.card_union_of_disjoint, ← Finset.card_union_of_disjoint,
        ← Finset.card_union_of_disjoint]
      · apply Finset.card_le_card; intro v; simp only [mem_union, mem_filter]; tauto
      · rw [Finset.disjoint_left]; intro u; simp only [mem_union, mem_filter]; omega
      · rw [Finset.disjoint_left]; intro u; simp only [mem_union, mem_filter]; omega
      · rw [Finset.disjoint_left]; intro u; simp only [mem_filter]; omega
  have Wsplit : (W.filter (· ∈ S)).card + (W.filter (· ∉ S)).card = W.card :=
    Finset.card_filter_add_card_filter_not _
  have c2 := card_N p (show Z ≤ z-1 by omega)
  have T1' : (S1.filter (· ≤ h)).card + (if h = 0 then
        (T.filter (fun v => z ≤ v ∧ v < (p+1)*Z)).card else 0) ≤
        (T.filter (fun v => z ≤ v ∧ v < (p+1)*Z)).card := by
    split_ifs with h0
    · have : S1.filter (· ≤ h) = ∅ := by
        apply Finset.filter_eq_empty_iff.2; intro u hu; have := (hS1 u hu).1; omega
      rw [this]; simp
    · omega
  omega

lemma exZ (p m : ℕ) (S : Finset ℕ) : ∃ Z, Z ≤ m ∧ (Z = 0 ∨ Z ∈ S ∧ ¬ (p+1) ∣ Z) ∧
    ∀ v ∈ S, ¬ (p+1) ∣ v → v ≤ m → v ≤ Z := by
  by_cases hne : (S.filter (fun v => ¬ (p+1) ∣ v ∧ v ≤ m)).Nonempty
  · obtain ⟨Z, hZ, hmax⟩ := Finset.exists_max_image _ id hne
    simp only [mem_filter, id] at hZ hmax
    exact ⟨Z, hZ.2.2, Or.inr ⟨hZ.1, hZ.2.1⟩, fun v a b c => hmax v ⟨a, b, c⟩⟩
  · refine ⟨0, Nat.zero_le _, Or.inl rfl, fun v a b c => ?_⟩
    exact absurd ⟨v, by simp only [mem_filter]; exact ⟨a, b, c⟩⟩ hne

lemma exz (p : ℕ) {m n : ℕ} (hmn : m ≤ n) (S : Finset ℕ) (hS : ∀ a ∈ S, a ≤ n) :
    ∃ z, m < z ∧ z ≤ n+1 ∧ (z = n+1 ∨ z ∈ S) ∧ ∀ v ∈ S, ¬ (p+1) ∣ v → m < v → z ≤ v := by
  by_cases hne : (S.filter (fun v => ¬ (p+1) ∣ v ∧ m < v)).Nonempty
  · obtain ⟨Z, hZ, hmin⟩ := Finset.exists_min_image _ id hne
    simp only [mem_filter, id] at hZ hmin
    exact ⟨Z, hZ.2.2, by have := hS Z hZ.1; omega, Or.inr hZ.1, fun v a b c => hmin v ⟨a, b, c⟩⟩
  · refine ⟨n+1, by omega, le_rfl, Or.inl rfl, fun v a b c => ?_⟩
    exact absurd ⟨v, by simp only [mem_filter]; exact ⟨a, b, c⟩⟩ hne

/-- `|T| ≥ |S1| + |Q|`. -/
lemma core {p n m q t r : ℕ} {S S1 Q T : Finset ℕ} (hp : 3 ≤ p)
    (hn : n = (p+1)*m + r) (hm : m = (p+1)*q + t) (hr : r ≤ p) (ht : t ≤ p)
    (hS1 : ∀ u ∈ S1, 1 ≤ u ∧ u ≤ m ∧ ¬ (p+1) ∣ u)
    (hQ : ∀ u ∈ Q, 1 ≤ u ∧ u ≤ q ∧ ¬ (p+1) ∣ u)
    (hT : T = (Icc 1 n).filter (fun v => ¬ (p+1) ∣ v ∧ v ∉ S))
    (hS : ∀ a ∈ S, 1 ≤ a ∧ a ≤ n)
    (R1 : ∀ a ∈ S, ∀ u ∈ S1, ∀ y, y + u = (p+1)*a → 1 ≤ y → y ≤ n → y ∈ T)
    (R3 : ∀ s ∈ Q, (p+2)*s ∈ T)
    (R4 : 1 ∈ Q → 2 ∈ S1 → 2*p+1 ∈ S1 → False) :
    S1.card + Q.card ≤ T.card := by
  have hmn : m ≤ n := by rw [hn]; nlinarith
  have ebm : (p+1)*m = p*m + m := by ring
  have hmpos : 3*m ≤ p*m := Nat.mul_le_mul_right _ hp
  have epq : (p+1)*q = p*q + q := by ring
  have epq2 : (p+2)*q = p*q + 2*q := by ring
  have h3q : 3*q ≤ p*q := Nat.mul_le_mul_right _ hp
  obtain ⟨Z, hZm, hZ, hZmax⟩ := exZ p m S
  obtain ⟨z, hmz, hzn, hz, hzmin⟩ := exz p hmn S (fun a ha => (hS a ha).2)
  have epZ : (p+1)*Z = p*Z + Z := by ring
  have epz : (p+1)*z = p*z + z := by ring
  have hZm' : (p+1)*Z ≤ (p+1)*m := Nat.mul_le_mul_left _ hZm
  have h3z : 3*z ≤ p*z := Nat.mul_le_mul_right _ hp
  have hQc : Q.card ≤ f p q := by
    have := card_N p (Nat.zero_le q)
    rw [f_zero, add_zero] at this
    rw [← this]
    apply Finset.card_le_card; intro u hu
    have := hQ u hu
    simp only [mem_filter, mem_Ioc]; exact ⟨⟨by omega, this.2.1⟩, this.2.2⟩
  by_cases hc1 : Z ≠ 0 ∧ (p+2)*q + m < (p+1)*Z
  · -- Case 1
    obtain ⟨hZ0, hc⟩ := hc1
    have hZS : Z ∈ S := by rcases hZ with h | h; exact absurd h hZ0; exact h.1
    have e1 : (S1.image (fun u => (p+1)*Z - u)).card = S1.card := by
      apply Finset.card_image_of_injOn
      intro u hu v hv huv
      have h1 := hS1 u hu; have h2 := hS1 v hv
      simp only at huv; omega
    have e2 : (Q.image (fun s => (p+2)*s)).card = Q.card := by
      apply Finset.card_image_of_injective
      intro u v huv; exact Nat.eq_of_mul_eq_mul_left (by omega) huv
    rw [← e1, ← e2, ← Finset.card_union_of_disjoint]
    · apply Finset.card_le_card
      intro v; simp only [mem_union, mem_image]
      rintro (⟨u, hu, rfl⟩ | ⟨s, hs, rfl⟩)
      · have h1 := hS1 u hu
        exact R1 Z hZS u hu _ (by omega) (by omega) (by omega)
      · exact R3 s hs
    · rw [Finset.disjoint_left]; intro v; simp only [mem_image]
      rintro ⟨u, hu, rfl⟩ ⟨s, hs, h⟩
      have h1 := hS1 u hu
      have h2 := Nat.mul_le_mul_left (p+2) (hQ s hs).2.1
      omega
  have hgap : ∀ v, ¬ (p+1) ∣ v → Z < v → v < z → v ∉ S := by
    intro v a b c d
    rcases Nat.lt_or_ge m v with h | h
    · have := hzmin v d a h; omega
    · have := hZmax v d a h; omega
  rcases Nat.eq_zero_or_pos q with hq0 | hq
  · -- q = 0: `Z = 0`
    have hZ0 : Z = 0 := by
      by_contra h
      have hpZ : 3*Z ≤ p*Z := Nat.mul_le_mul_right _ hp
      have : (p+1)*1 ≤ (p+1)*Z := Nat.mul_le_mul_left _ (Nat.pos_of_ne_zero h)
      subst hq0
      apply hc1; refine ⟨h, ?_⟩; omega
    have : S1 ⊆ T := by
      intro u hu
      have h1 := hS1 u hu
      rw [hT]; simp only [mem_filter, mem_Icc]
      exact ⟨⟨h1.1, by omega⟩, h1.2.2, hgap u h1.2.2 (by omega) (by omega)⟩
    have := Finset.card_le_card this
    subst hq0; rw [f_zero] at hQc; omega
  -- set-up of cases 2, 3
  obtain ⟨δ, hδ⟩ : ∃ δ, z = m + δ := ⟨z - m, by omega⟩
  have hδ1 : 1 ≤ δ := by omega
  have ebz : (p+1)*z = (p+1)*m + (p+1)*δ := by rw [hδ]; ring
  have ebd : (p+1)*δ = p*δ + δ := by ring
  have hpd : p ≤ p*δ := Nat.le_mul_of_pos_right _ hδ1
  obtain ⟨C, hC⟩ : ∃ C, C = min ((p+1)*δ - r - 1) ((p+1)*q+t) := ⟨_, rfl⟩
  have hC1 : C ≤ (p+1)*δ - r - 1 := by rw [hC]; exact min_le_left _ _
  have hC2 : C ≤ (p+1)*q+t := by rw [hC]; exact min_le_right _ _
  have hCor : C = (p+1)*δ - r - 1 ∨ C = m := by
    rcases min_choice ((p+1)*δ - r - 1) ((p+1)*q+t) with h | h
    · left; rw [hC, h]
    · right; rw [hC, h, hm]
  have hhigh : ∀ u, C < u → u ≤ m → z ∈ S ∧ (p+1)*z ≤ n + u := by
    intro u h1 h2
    have h3 : (p+1)*z ≤ n + u := by omega
    refine ⟨?_, h3⟩
    rcases hz with h | h
    · exfalso
      have : (p+1)*z = p*z + z := by ring
      omega
    · exact h
  have hzm : m < p*z := by omega
  have hmem : ∀ x, 1 ≤ x → x ≤ 2*p+1 → x ≠ p+1 → ¬ (p+1) ∣ x := by
    rintro x h1 h2 h3 ⟨k, rfl⟩
    rcases k with _ | _ | k
    · omega
    · omega
    · have : (p+1)*(k+1+1) = (p+1)*k + 2*p+2 := by ring
      omega
  by_cases hc2 : Z ≤ q ∨ p*Z ≤ C
  · -- Case 2
    obtain ⟨w, hw⟩ : ∃ w, w = min Z (C/p) := ⟨_, rfl⟩
    have hw1 : w ≤ Z := by rw [hw]; exact min_le_left _ _
    have hw2 : p*w ≤ max C 0 := by
      have : w ≤ C/p := by rw [hw]; exact min_le_right _ _
      calc p*w ≤ p*(C/p) := Nat.mul_le_mul_left _ this
        _ ≤ C := Nat.mul_div_le _ _
        _ ≤ max C 0 := le_max_left _ _
    have M := fun X hX => master (h := 0) (X := X) hp hS1 hT R1 hS hgap hzn (by omega) hhigh
      (Or.inl rfl) hzm hw1 hw2 (by simp) hX
    simp only [Nat.zero_div, f_zero, add_zero, Nat.max_zero] at M
    have N := num2 (Z := Z) hp hq ht hr hδ1 hC hw hc2
    rw [show (p+1)*q+t+(δ-1) = z-1 by omega] at N
    have M0 := M ∅ (by simp)
    rw [Finset.card_empty] at M0
    by_cases hE : 2*p+1 ≤ C ∨ (q = 1 ∧ t = 0 ∧ δ = 1)
    · rw [ite_eq_left hE] at N
      by_cases h1Q : 1 ∈ Q
      · rcases hE with hE | ⟨q1, t1, d1⟩
        · -- a missing element among 2, 2p+1
          have key : ∃ x, (x = 2 ∨ x = 2*p+1) ∧ x ∉ S1 := by
            by_cases h2 : 2 ∈ S1
            · exact ⟨2*p+1, Or.inr rfl, fun h => R4 h1Q h2 h⟩
            · exact ⟨2, Or.inl rfl, h2⟩
          obtain ⟨x, hx, hxS⟩ := key
          have hxp : ¬ p ∣ x := by
            rcases hx with rfl | rfl
            · intro h; have := Nat.le_of_dvd (by omega) h; omega
            · intro h
              have := (Nat.dvd_add_right (show p ∣ 2*p from Dvd.intro_left _ rfl)).1 h
              have := Nat.le_of_dvd (by omega) this; omega
          have M1 := M {x} (by
            intro y hy; rw [Finset.mem_singleton] at hy; subst hy
            exact ⟨by omega, by omega, hmem _ (by omega) (by omega) (by omega), hxS, hxp⟩)
          rw [Finset.card_singleton] at M1
          omega
        · exfalso
          have h1 := R3 1 h1Q
          have hzS : z ∈ S := by
            rcases hz with h | h
            · subst q1; subst t1; omega
            · exact h
          have : (p+2)*1 = z := by subst q1; subst t1; subst d1; omega
          rw [this, hT, mem_filter] at h1
          exact h1.2.2 hzS
      · have : Q.card + 1 ≤ f p q := by
          have h1 : (insert 1 Q).card = Q.card + 1 := Finset.card_insert_of_notMem h1Q
          rw [← h1]
          have := card_N p (Nat.zero_le q)
          rw [f_zero, add_zero] at this
          rw [← this]
          apply Finset.card_le_card; intro u hu
          rw [Finset.mem_insert] at hu
          simp only [mem_filter, mem_Ioc]
          rcases hu with rfl | hu
          · exact ⟨⟨by omega, hq⟩, hmem 1 (by omega) (by omega) (by omega)⟩
          · have := hQ u hu
            exact ⟨⟨by omega, this.2.1⟩, this.2.2⟩
        omega
    · rw [ite_eq_right hE] at N; omega
  · -- Case 3
    push Not at hc2 hc1
    obtain ⟨hZq, hCZ⟩ := hc2
    have hZ0 : Z ≠ 0 := by omega
    have hZS : Z ∈ S := by rcases hZ with h | h; exact absurd h hZ0; exact h.1
    have hc1 := hc1 hZ0
    obtain ⟨k, hk⟩ : ∃ k, Z = q + k := ⟨Z-q, by omega⟩
    obtain ⟨h, hh⟩ : ∃ h, h = (p+1)*Z - z := ⟨_, rfl⟩
    have hpm : 3*m ≤ p*m := hmpos
    have hpm2 : p*((p+1)*q) ≤ p*m := Nat.mul_le_mul_left _ (by omega)
    have hpm3 : p*((p+1)*q) = p*(p*q) + p*q := by ring
    have hpm4 : 3*(p*q) ≤ p*(p*q) := Nat.mul_le_mul_right _ hp
    have hdisj : (p+1)*Z + m ≤ (p+1)*z := by omega
    have hhZ : h < p*Z := by omega
    have hgZ : max C h < p*Z := max_lt hCZ hhZ
    have hwZ : max C h / p ≤ Z := by
      apply le_of_lt; rw [Nat.div_lt_iff_lt_mul (by omega), mul_comm]; exact hgZ
    have M := master (h := h) (X := ∅) (w := max C h / p) hp hS1 hT R1 hS hgap hzn (by omega) hhigh
      (by
        rcases Nat.eq_zero_or_pos h with h0 | h0
        · exact Or.inl h0
        · exact Or.inr ⟨hZS, by omega, hdisj, by omega⟩) hzm hwZ
      (Nat.mul_div_le _ _) (Nat.div_le_div_right (le_max_right _ _)) (by simp)
    have N := num3 (r := r) (Z := Z) (C := C) (h := h) (z := z) hp hq ht hδ1 (by omega : 1 ≤ k) hk
      (by omega) hC1 hC2 (by omega) (by omega) hCZ (by omega) rfl
    rw [Finset.card_empty] at M
    omega

/-- `S` contains no solution of `x + b y = b² z` (repeated values count). -/
def Avoids (b : ℕ) (S : Set ℕ) : Prop := ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x + b*y ≠ b^2*z

/-- Hegarty's set `A_b = {u b^{3i} : u > 0, i ≥ 0, b ∤ u}`. -/
def A (b : ℕ) : Set ℕ := {x | ∃ u i, 0 < u ∧ ¬ b ∣ u ∧ x = u * b^(3*i)}

lemma local_lemma {p n : ℕ} {S : Finset ℕ} (hp : 3 ≤ p) (hS : S ⊆ Icc 1 n)
    (hav : Avoids (p+1) S) (h3 : ∀ x ∈ S, ¬ (p+1)^3 ∣ x) : S.card ≤ f p n := by
  have hS' : ∀ a ∈ S, 1 ≤ a ∧ a ≤ n := fun a ha => Finset.mem_Icc.1 (hS ha)
  set m := n/(p+1) with hm
  set q := m/(p+1) with hq
  have en := Nat.div_add_mod n (p+1)
  have em := Nat.div_add_mod m (p+1)
  have hr := Nat.mod_lt n (show 0 < p+1 by omega)
  have ht := Nat.mod_lt m (show 0 < p+1 by omega)
  set S1 := (Icc 1 m).filter (fun u => ¬ (p+1) ∣ u ∧ (p+1)*u ∈ S) with hS1
  set Q := (Icc 1 q).filter (fun u => ¬ (p+1) ∣ u ∧ (p+1)^2*u ∈ S) with hQ
  set T := (Icc 1 n).filter (fun v => ¬ (p+1) ∣ v ∧ v ∉ S) with hT
  have key : S1.card + Q.card ≤ T.card := by
    apply core (S := S) hp en.symm em.symm (by omega) (by omega) _ _ hT hS'
    · intro a ha u hu y hy h1 h2
      simp only [hS1, mem_filter, mem_Icc] at hu
      rw [hT]; simp only [mem_filter, mem_Icc]
      refine ⟨⟨h1, h2⟩, ?_, ?_⟩
      · intro hd
        exact hu.2.1 ((Nat.dvd_add_right hd).1 (hy ▸ Dvd.intro _ rfl))
      · intro hyS
        apply hav _ hu.2.2 y hyS a ha
        calc (p+1)*u + (p+1)*y = (p+1)*(y+u) := by ring
          _ = (p+1)^2*a := by rw [hy]; ring
    · intro s hs
      simp only [hQ, mem_filter, mem_Icc] at hs
      have hb := hS' _ hs.2.2
      rw [hT]; simp only [mem_filter, mem_Icc]
      have e : (p+2)*s ≤ (p+1)^2*s := Nat.mul_le_mul_right _ (by nlinarith)
      refine ⟨⟨by nlinarith [hs.1.1], by omega⟩, ?_, ?_⟩
      · intro hd
        apply hs.2.1
        have : (p+2)*s = (p+1)*s + s := by ring
        rw [this] at hd
        exact (Nat.dvd_add_right (Dvd.intro _ rfl)).1 hd
      · intro hz
        exact hav _ hs.2.2 _ hs.2.2 _ hz (by ring)
    · intro h1 h2 h3
      simp only [hQ, hS1, mem_filter, mem_Icc] at h1 h2 h3
      exact hav _ h1.2.2 _ h3.2.2 _ h2.2.2 (by ring)
    · intro u hu
      simp only [hS1, mem_filter, mem_Icc] at hu
      exact ⟨hu.1.1, hu.1.2, hu.2.1⟩
    · intro u hu
      simp only [hQ, mem_filter, mem_Icc] at hu
      exact ⟨hu.1.1, hu.1.2, hu.2.1⟩
  have c0 : (S.filter (fun v => ¬ (p+1) ∣ v)).card + T.card = f p n := by
    have := card_N p (Nat.zero_le n)
    rw [f_zero, add_zero] at this
    rw [← this, ← Finset.card_union_of_disjoint]
    · congr 1; ext v
      simp only [mem_union, mem_filter, mem_Ioc, hT, mem_Icc]
      constructor
      · rintro (⟨a, b⟩ | ⟨a, b, _⟩)
        · have := hS' v a; exact ⟨⟨by omega, this.2⟩, b⟩
        · exact ⟨⟨by omega, a.2⟩, b⟩
      · rintro ⟨a, b⟩
        by_cases hv : v ∈ S
        · exact Or.inl ⟨hv, b⟩
        · exact Or.inr ⟨⟨by omega, a.2⟩, b, hv⟩
    · rw [Finset.disjoint_left]; intro v; simp only [mem_filter, hT]
      rintro ⟨a, _⟩ ⟨_, _, c⟩; exact c a
  have cover : S ⊆ (S.filter (fun v => ¬ (p+1) ∣ v)) ∪ (S1.image ((p+1) * ·) ∪
      Q.image ((p+1)^2 * ·)) := by
    intro x hx
    have hb := hS' x hx
    simp only [mem_union, mem_filter, mem_image]
    by_cases h1 : (p+1) ∣ x
    · right
      obtain ⟨y, rfl⟩ := h1
      have hy1 : 1 ≤ y := by rcases Nat.eq_zero_or_pos y with h | h; · subst h; simp at hb
                             · exact h
      have hym : y ≤ m := by
        rw [hm, Nat.le_div_iff_mul_le (by omega), mul_comm]; exact hb.2
      by_cases h2 : (p+1) ∣ y
      · right
        obtain ⟨s, rfl⟩ := h2
        have hs1 : 1 ≤ s := by rcases Nat.eq_zero_or_pos s with h | h; · subst h; simp at hy1
                               · exact h
        refine ⟨s, ?_, by ring⟩
        simp only [hQ, mem_filter, mem_Icc]
        refine ⟨⟨hs1, ?_⟩, ?_, ?_⟩
        · rw [hq, Nat.le_div_iff_mul_le (by omega), mul_comm]; exact hym
        · rintro ⟨k, rfl⟩; exact h3 _ hx ⟨k, by ring⟩
        · have : (p+1)^2*s = (p+1)*((p+1)*s) := by ring
          rw [this]; exact hx
      · left
        refine ⟨y, ?_, rfl⟩
        simp only [hS1, mem_filter, mem_Icc]; exact ⟨⟨hy1, hym⟩, h2, hx⟩
    · exact Or.inl ⟨hx, h1⟩
  have c1 := Finset.card_le_card cover
  have c2 := Finset.card_union_le (S.filter (fun v => ¬ (p+1) ∣ v)) (S1.image ((p+1) * ·) ∪
      Q.image ((p+1)^2 * ·))
  have c3 := Finset.card_union_le (S1.image ((p+1) * ·)) (Q.image ((p+1)^2 * ·))
  have c4 := Finset.card_image_le (s := S1) (f := ((p+1) * ·))
  have c5 := Finset.card_image_le (s := Q) (f := ((p+1)^2 * ·))
  omega

lemma low_dvd {b u v w α β γ : ℕ} (hb : 0 < b) (h1 : α < β) (h2 : α < γ) :
    (u*b^α + v*b^β = w*b^γ → b ∣ u) ∧ (v*b^β + w*b^γ = u*b^α → b ∣ u) := by
  obtain ⟨i, rfl⟩ : ∃ i, β = α + 1 + i := ⟨β-α-1, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, γ = α + 1 + j := ⟨γ-α-1, by omega⟩
  have hp : 0 < b^α := Nat.pow_pos hb
  constructor
  · intro h
    have : u + b*(v*b^i) = b*(w*b^j) := by
      apply Nat.eq_of_mul_eq_mul_right hp
      calc (u + b*(v*b^i))*b^α = u*b^α + v*b^(α+1+i) := by ring
        _ = w*b^(α+1+j) := h
        _ = b*(w*b^j)*b^α := by ring
    exact (Nat.dvd_add_left (Dvd.intro _ rfl)).1 (this ▸ Dvd.intro _ rfl)
  · intro h
    have : b*(v*b^i + w*b^j) = u := by
      apply Nat.eq_of_mul_eq_mul_right hp
      calc b*(v*b^i + w*b^j)*b^α = v*b^(α+1+i) + w*b^(α+1+j) := by ring
        _ = u*b^α := h
    exact ⟨_, this.symm⟩

/-- `A_b` contains no solution. -/
theorem A_avoids {b : ℕ} (hb : 1 ≤ b) : Avoids b (A b) := by
  rintro _ ⟨u, i, _, hu, rfl⟩ _ ⟨v, j, _, hv, rfl⟩ _ ⟨w, k, _, hw, rfl⟩ h
  have e : u*b^(3*i) + v*b^(3*j+1) = w*b^(3*k+2) := by
    calc _ = u*b^(3*i) + b*(v*b^(3*j)) := by ring
      _ = _ := h
      _ = _ := by ring
  have hb' : 0 < b := hb
  by_cases c1 : 3*i < 3*j+1 ∧ 3*i < 3*k+2
  · exact hu ((low_dvd hb' c1.1 c1.2).1 e)
  by_cases c2 : 3*j+1 < 3*i ∧ 3*j+1 < 3*k+2
  · exact hv ((low_dvd hb' c2.1 c2.2).1 (by rw [add_comm]; exact e))
  · exact hw ((low_dvd hb' (show 3*k+2 < 3*i by omega) (show 3*k+2 < 3*j+1 by omega)).2 e)

open Classical in
/-- **Hegarty's Conjecture 2.7 for `b ≥ 4`**: `A_b ∩ [1,n]` is a largest subset of `[1,n]` without
solutions of `x + b y = b² z`. -/
theorem hegarty {b : ℕ} (hb : 4 ≤ b) (n : ℕ) :
    Avoids b ((Icc 1 n).filter (· ∈ A b) : Finset ℕ) ∧
    ∀ S ⊆ Icc 1 n, Avoids b (S : Set ℕ) → S.card ≤ ((Icc 1 n).filter (· ∈ A b)).card := by
  constructor
  · intro x hx y hy z hz
    simp only [coe_filter, Set.mem_ofPred_eq] at hx hy hz
    exact A_avoids (by omega) x hx.2 y hy.2 z hz.2
  obtain ⟨p, rfl⟩ : ∃ p, b = p+1 := ⟨b-1, by omega⟩
  have hB : 1 < (p+1)^3 := Nat.one_lt_pow (by omega) (by omega)
  have hB0 : 0 < (p+1)^3 := by omega
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro S hS hav
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0; have := Finset.card_le_card hS; simp at this; rw [this]; simp
    have ih := ih (n/(p+1)^3) (Nat.div_lt_self h0 hB)
    set B := (p+1)^3 with hBd
    -- the part of `S` not divisible by b³
    have l1 : (S.filter (fun v => ¬ B ∣ v)).card ≤ f p n := by
      apply local_lemma (by omega) (le_trans (Finset.filter_subset _ _) hS)
      · intro x hx y hy z hz
        simp only [coe_filter, Set.mem_ofPred_eq] at hx hy hz
        exact hav x hx.1 y hy.1 z hz.1
      · intro x hx; exact (Finset.mem_filter.1 hx).2
    set S' := (Icc 1 (n/B)).filter (fun v => B*v ∈ S) with hS'
    have l2 := ih S' (Finset.filter_subset _ _) (by
      intro x hx y hy z hz h
      simp only [hS', coe_filter, Set.mem_ofPred_eq] at hx hy hz
      apply hav _ hx.2 _ hy.2 _ hz.2
      calc B*x + (p+1)*(B*y) = B*(x + (p+1)*y) := by ring
        _ = (p+1)^2*(B*z) := by rw [h]; ring)
    have l3 : (S.filter (fun v => B ∣ v)).card ≤ S'.card := by
      rw [← Finset.card_image_of_injective S' (f := (B * ·))
        (fun a b h => Nat.eq_of_mul_eq_mul_left hB0 h)]
      apply Finset.card_le_card; intro x hx
      obtain ⟨hx, y, rfl⟩ := Finset.mem_filter.1 hx
      have := Finset.mem_Icc.1 (hS hx)
      refine Finset.mem_image.2 ⟨y, ?_, rfl⟩
      simp only [hS', mem_filter, mem_Icc]
      refine ⟨⟨?_, ?_⟩, hx⟩
      · rcases Nat.eq_zero_or_pos y with h | h
        · subst h; simp at this
        · exact h
      · rw [Nat.le_div_iff_mul_le hB0, mul_comm]; exact this.2
    have l4 : (S.filter (fun v => B ∣ v)).card + (S.filter (fun v => ¬ B ∣ v)).card = S.card :=
      Finset.card_filter_add_card_filter_not _
    -- the count of `A_b`
    have l5 : f p n + ((Icc 1 (n/B)).filter (· ∈ A (p+1))).card ≤
        ((Icc 1 n).filter (· ∈ A (p+1))).card := by
      have := card_N p (Nat.zero_le n)
      rw [f_zero, add_zero] at this
      rw [← this, ← Finset.card_image_of_injective ((Icc 1 (n/B)).filter (· ∈ A (p+1)))
        (f := (B * ·)) (fun a b h => Nat.eq_of_mul_eq_mul_left hB0 h),
        ← Finset.card_union_of_disjoint]
      · apply Finset.card_le_card; intro x
        simp only [mem_union, mem_filter, mem_image, mem_Ioc, mem_Icc]
        rintro (⟨⟨a, b⟩, c⟩ | ⟨y, ⟨⟨a, b⟩, u, i, hu0, hu, rfl⟩, rfl⟩)
        · exact ⟨⟨by omega, b⟩, x, 0, a, c, by simp⟩
        · refine ⟨⟨Nat.mul_pos hB0 a, ?_⟩, u, i+1, hu0, hu, by rw [hBd]; ring⟩
          rw [Nat.le_div_iff_mul_le hB0, mul_comm] at b; exact b
      · rw [Finset.disjoint_left]; intro x; simp only [mem_filter, mem_image]
        rintro ⟨_, a⟩ ⟨y, _, rfl⟩
        exact a (Dvd.dvd.mul_right (dvd_pow_self _ (by omega)) _)
    omega

end Hegarty
#print axioms Hegarty.hegarty
