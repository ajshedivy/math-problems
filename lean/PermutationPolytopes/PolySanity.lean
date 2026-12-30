import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.Tactic

/-!
# Conjecture 5.2 of "On permutation polytopes" is false

Source: B. Baumeister, C. Haase, B. Nill, A. Paffenholz, *On permutation polytopes*,
Adv. Math. 222 (2009), arXiv:0709.1615.  Conjecture 5.2 says: if `ρ` is a (faithful) permutation
representation of a finite group `G` and `d = dim P(ρ)`, then some permutation representation of
`G` on `n ≤ 2d` points is stably equivalent to `ρ`, that is, has the same non-trivial irreducible
constituents over `ℂ`.

Counterexample: `G = Z_2^s × Z_3^t` with one orbit of size 6 for each pair of coordinates. Here
`dim P(ρ) ≤ s + 2t + 2st`, but every stably equivalent representation needs at least `6st` points.
For `s = 5`, `t = 2` this is `60 > 58`.
-/

open Finset

namespace PermPoly

/-! ## Definitions -/

section defs
variable {G : Type} [Group G] {Ω : Type} [Fintype Ω] [DecidableEq Ω]

/-- The permutation matrix of `ρ g`. -/
def permMat (ρ : G →* Equiv.Perm Ω) (g : G) : Matrix Ω Ω ℝ :=
  fun a b => if ρ g b = a then 1 else 0

/-- The dimension of the permutation polytope `P(ρ)`, the convex hull of the matrices `permMat ρ g`:
the dimension of the affine hull of these matrices. -/
noncomputable def dimP (ρ : G →* Equiv.Perm Ω) : ℕ :=
  Module.finrank ℝ (vectorSpan ℝ (Set.range (permMat ρ)))

/-- A complex representation `σ` of `G` on `W` is irreducible. -/
def Irred {W : Type} [AddCommGroup W] [Module ℂ W] (σ : G →* (W →ₗ[ℂ] W)) : Prop :=
  Nontrivial W ∧ ∀ p : Submodule ℂ W, (∀ g, ∀ w ∈ p, σ g w ∈ p) → p = ⊥ ∨ p = ⊤

/-- `σ` occurs in the permutation representation on functions `Ω → ℂ`, `(g • f) a = f (ρ g⁻¹ a)`:
there is a non-zero `G`-equivariant linear map. For irreducible `σ` this says that `σ` is a
constituent. -/
def Occurs {W : Type} [AddCommGroup W] [Module ℂ W] (σ : G →* (W →ₗ[ℂ] W))
    (ρ : G →* Equiv.Perm Ω) : Prop :=
  ∃ T : W →ₗ[ℂ] (Ω → ℂ), T ≠ 0 ∧ ∀ g w a, T (σ g w) a = T w (ρ g⁻¹ a)

end defs

/-- Stable equivalence: the same non-trivial irreducible constituents. -/
def StablyEquiv {G : Type} [Group G] {Ω Ω' : Type} [Fintype Ω] [Fintype Ω']
    (ρ : G →* Equiv.Perm Ω) (ρ' : G →* Equiv.Perm Ω') : Prop :=
  ∀ (W : Type) [AddCommGroup W] [Module ℂ W] (σ : G →* (W →ₗ[ℂ] W)), Irred σ → (∃ g, σ g ≠ 1) →
    (Occurs σ ρ ↔ Occurs σ ρ')

/-! ## One-dimensional constituents -/

section chars
variable {G : Type} [CommGroup G] {Ω : Type} [Fintype Ω]

/-- the one-dimensional representation given by a character -/
noncomputable def ofChar (χ : G →* ℂ) : G →* (ℂ →ₗ[ℂ] ℂ) where
  toFun g := χ g • LinearMap.id
  map_one' := by ext; simp
  map_mul' a b := by ext; simp [mul_comm]

lemma ofChar_apply (χ : G →* ℂ) (g : G) (w : ℂ) : ofChar χ g w = χ g * w := by simp [ofChar]

lemma irred_ofChar (χ : G →* ℂ) : Irred (ofChar χ) := by
  refine ⟨inferInstance, fun p _ => ?_⟩
  by_cases h : ∃ w ∈ p, w ≠ 0
  · right
    obtain ⟨w, hw, h0⟩ := h
    rw [eq_top_iff]; intro z _
    have := p.smul_mem (z * w⁻¹) hw
    rwa [smul_eq_mul, mul_assoc, inv_mul_cancel₀ h0, mul_one] at this
  · left
    push Not at h
    rw [eq_bot_iff]; intro w hw; simpa using h w hw

/-- `χ` occurs in `ρ` iff it has a non-zero eigenfunction on the points -/
lemma occurs_ofChar (χ : G →* ℂ) (ρ : G →* Equiv.Perm Ω) :
    Occurs (ofChar χ) ρ ↔ ∃ f : Ω → ℂ, f ≠ 0 ∧ ∀ g a, f (ρ g⁻¹ a) = χ g * f a := by
  constructor
  · rintro ⟨T, hT, h⟩
    refine ⟨T 1, fun h0 => hT ?_, fun g a => ?_⟩
    · ext; simp [h0]
    · rw [← h g 1 a, ofChar_apply, mul_one, ← mul_one (χ g), ← smul_eq_mul, map_smul]; simp
  · rintro ⟨f, hf, h⟩
    refine ⟨LinearMap.toSpanSingleton ℂ _ f, fun h0 => hf ?_, fun g w a => ?_⟩
    · have := congrArg (fun L => L 1) h0; simpa using this
    · simp only [LinearMap.toSpanSingleton_apply, Pi.smul_apply, smul_eq_mul, ofChar_apply, h]; ring

/-- If the stabilizer of a point lies in the kernel of `χ` then `χ` occurs. -/
lemma occurs_of_stab (χ : G →* ℂ) (ρ : G →* Equiv.Perm Ω) (a : Ω)
    (h : ∀ g, ρ g a = a → χ g = 1) :
    ∃ f : Ω → ℂ, f ≠ 0 ∧ ∀ g b, f (ρ g⁻¹ b) = χ g * f b := by
  classical
  have key : ∀ g k, ρ g a = ρ k a → χ g = χ k := by
    intro g k hgk
    have h0 : ρ (k⁻¹ * g) a = a := by
      rw [map_mul, Equiv.Perm.mul_apply, hgk, ← Equiv.Perm.mul_apply, ← map_mul]; simp
    have h1 := h (k⁻¹ * g) h0
    have : χ g = χ k * χ (k⁻¹ * g) := by rw [← map_mul]; simp
    rw [this, h1, mul_one]
  refine ⟨fun b => if hb : ∃ g, ρ g a = b then χ (Classical.choose hb)⁻¹ else 0, fun h0 => ?_, ?_⟩
  · have h1 := congrFun h0 a
    have hb : ∃ g, ρ g a = a := ⟨1, by simp⟩
    simp only [hb, dite_true, Pi.zero_apply] at h1
    have h2 : χ (Classical.choose hb) * χ (Classical.choose hb)⁻¹ = 1 := by rw [← map_mul]; simp
    rw [h1, mul_zero] at h2; exact zero_ne_one h2
  · intro g b
    by_cases hb : ∃ k, ρ k a = b
    · have hb' : ∃ k, ρ k a = ρ g⁻¹ b := by
        obtain ⟨k, rfl⟩ := hb; exact ⟨g⁻¹ * k, by simp⟩
      simp only [hb, hb', dite_true]
      rw [← map_mul]
      have e1 := Classical.choose_spec hb
      have e2 := Classical.choose_spec hb'
      have e3 : χ (Classical.choose hb') = χ (g⁻¹ * Classical.choose hb) :=
        key _ _ (by rw [e2, map_mul, Equiv.Perm.mul_apply, e1])
      have inv : ∀ u v : G, χ u = χ v → χ u⁻¹ = χ v⁻¹ := by
        intro u v huv
        have h1 : χ u * χ u⁻¹ = 1 := by rw [← map_mul]; simp
        have h2 : χ v⁻¹ * χ v = 1 := by rw [← map_mul]; simp
        calc χ u⁻¹ = χ v⁻¹ * χ v * χ u⁻¹ := by rw [h2, one_mul]
          _ = χ v⁻¹ := by rw [mul_assoc, ← huv, h1, mul_one]
      rw [inv _ _ e3]; congr 1; simp [mul_comm]
    · have hb' : ¬ ∃ k, ρ k a = ρ g⁻¹ b := by
        rintro ⟨k, hk⟩; exact hb ⟨g * k, by simp [hk]⟩
      simp only [hb, hb', dite_false, mul_zero]

end chars

/-! ## Characters of `ZMod N` -/

/-- `a ↦ exp(2πi a / N)` -/
noncomputable def e (N : ℕ) (a : ZMod N) : ℂ := Complex.exp (2 * Real.pi * Complex.I / N) ^ a.val

lemma e_zero (N : ℕ) [NeZero N] : e N 0 = 1 := by simp [e]

lemma e_add (N : ℕ) [NeZero N] (a b : ZMod N) : e N (a + b) = e N a * e N b := by
  have h := (Complex.isPrimitiveRoot_exp N (NeZero.ne N)).pow_eq_one
  rw [e, e, e, ← pow_add, ZMod.val_add, ← pow_mod_orderOf, ← pow_mod_orderOf _ (a.val + b.val)]
  rw [← (Complex.isPrimitiveRoot_exp N (NeZero.ne N)).eq_orderOf, Nat.mod_mod]

lemma e_eq_one (N : ℕ) [NeZero N] {a : ZMod N} (h : e N a = 1) : a = 0 := by
  have := ((Complex.isPrimitiveRoot_exp N (NeZero.ne N)).pow_eq_one_iff_dvd _).1 h
  exact (ZMod.val_eq_zero a).1 (Nat.eq_zero_of_dvd_of_lt this (ZMod.val_lt a))

/-! ## The example -/

section example_
variable (s t : ℕ)

/-- the group `Z_2^s × Z_3^t`, written multiplicatively -/
abbrev G := Multiplicative ((Fin s → ZMod 2) × (Fin t → ZMod 3))

/-- the `6st` points -/
abbrev Pt := (Fin s × Fin t) × (ZMod 2 × ZMod 3)

variable {s t}

/-- `(x, y)` sends the point `((i, j), (c, d))` to `((i, j), (x i + c, y j + d))`. -/
def rho : G s t →* Equiv.Perm (Pt s t) where
  toFun g :=
    { toFun := fun p => (p.1, (g.toAdd.1 p.1.1 + p.2.1, g.toAdd.2 p.1.2 + p.2.2))
      invFun := fun p => (p.1, (-g.toAdd.1 p.1.1 + p.2.1, -g.toAdd.2 p.1.2 + p.2.2))
      left_inv := fun p =>
        Prod.ext rfl (Prod.ext (neg_add_cancel_left _ _) (neg_add_cancel_left _ _))
      right_inv := fun p =>
        Prod.ext rfl (Prod.ext (add_neg_cancel_left _ _) (add_neg_cancel_left _ _)) }
  map_one' := by ext p <;> simp
  map_mul' a b := by ext p <;> simp [add_assoc]

lemma rho_apply (g : G s t) (p : Pt s t) :
    rho g p = (p.1, (g.toAdd.1 p.1.1 + p.2.1, g.toAdd.2 p.1.2 + p.2.2)) := rfl

/-- the character `(x, y) ↦ (-1)^{x_i} ω^{y_j}` -/
noncomputable def chi (i : Fin s) (j : Fin t) : G s t →* ℂ where
  toFun g := e 2 (g.toAdd.1 i) * e 3 (g.toAdd.2 j)
  map_one' := by simp [e_zero]
  map_mul' a b := by simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, Pi.add_apply, e_add]; ring

lemma chi_apply (i : Fin s) (j : Fin t) (g : G s t) :
    chi i j g = e 2 (g.toAdd.1 i) * e 3 (g.toAdd.2 j) := rfl

lemma e23 {a : ZMod 2} {b : ZMod 3} (h : e 2 a * e 3 b = 1) : a = 0 ∧ b = 0 := by
  have h2 : e 3 (b + b) = 1 := by
    have : e 2 (a + a) * e 3 (b + b) = 1 := by
      rw [e_add, e_add]; linear_combination (e 2 a * e 3 b + 1) * h
    rwa [(by decide : ∀ a : ZMod 2, a + a = 0) a, e_zero, one_mul] at this
  have hb : b = 0 := (by decide : ∀ b : ZMod 3, b + b = 0 → b = 0) b (e_eq_one 3 h2)
  subst hb
  rw [e_zero, mul_one] at h
  exact ⟨e_eq_one 2 h, rfl⟩

/-- the element with `x_i = c`, `y_j = d` and all other coordinates 0 -/
def el (i : Fin s) (j : Fin t) (c : ZMod 2) (d : ZMod 3) : G s t :=
  Multiplicative.ofAdd (Pi.single i c, Pi.single j d)

lemma chi_occurs (i : Fin s) (j : Fin t) : Occurs (ofChar (chi i j)) (rho (s := s) (t := t)) := by
  rw [occurs_ofChar]
  refine occurs_of_stab _ _ ((i, j), (0, 0)) fun g hg => ?_
  simp only [rho_apply, Prod.mk.injEq, add_zero, true_and] at hg
  rw [chi_apply, hg.1, hg.2, e_zero, e_zero, one_mul]

/-- the product of two different characters `chi` does not occur in `rho` -/
lemma mul_not_occurs {i k : Fin s} {j l : Fin t} (h : (i, j) ≠ (k, l)) :
    ¬ Occurs (ofChar (chi i j * chi k l)) (rho (s := s) (t := t)) := by
  rw [occurs_ofChar]
  rintro ⟨f, hf, hh⟩
  obtain ⟨p, hp⟩ := Function.ne_iff.1 hf
  have fixed : ∀ g : G s t, g.toAdd.1 p.1.1 = 0 → g.toAdd.2 p.1.2 = 0 →
      (chi i j * chi k l) g = 1 := by
    intro g h1 h2
    have h3 : rho g⁻¹ p = p := by rw [rho_apply]; simp [h1, h2]
    have h4 := hh g p
    rw [h3] at h4
    exact (mul_right_cancel₀ hp (by rw [one_mul]; exact h4)).symm
  by_cases hik : i = k
  · subst hik
    have hjl : j ≠ l := fun hh => h (by rw [hh])
    -- an index among j, l different from that of p
    have : ∃ m, m ≠ p.1.2 ∧ (m = j ∨ m = l) := by
      by_cases hj : j = p.1.2
      · exact ⟨l, fun hl => hjl (hj.trans hl.symm), .inr rfl⟩
      · exact ⟨j, hj, .inl rfl⟩
    obtain ⟨m, hm, hm'⟩ := this
    have h5 := fixed (Multiplicative.ofAdd (0, Pi.single m 1)) (by simp) (by simp [hm.symm])
    have h6 : e 3 1 = 1 := by
      rcases hm' with rfl | rfl
      · simpa [chi_apply, e_zero, hjl.symm, Pi.single_apply, hjl] using h5
      · simpa [chi_apply, e_zero, hjl.symm, Pi.single_apply, hjl] using h5
    exact absurd (e_eq_one 3 h6) (by decide)
  · have : ∃ m, m ≠ p.1.1 ∧ (m = i ∨ m = k) := by
      by_cases hj : i = p.1.1
      · exact ⟨k, fun hl => hik (hj.trans hl.symm), .inr rfl⟩
      · exact ⟨i, hj, .inl rfl⟩
    obtain ⟨m, hm, hm'⟩ := this
    have h5 := fixed (Multiplicative.ofAdd (Pi.single m 1, 0)) (by simp [hm.symm]) (by simp)
    have h6 : e 2 1 = 1 := by
      rcases hm' with rfl | rfl
      · simpa [chi_apply, e_zero, Ne.symm hik, Pi.single_apply, hik] using h5
      · simpa [chi_apply, e_zero, Ne.symm hik, Pi.single_apply, hik] using h5
    exact absurd (e_eq_one 2 h6) (by decide)

lemma ofChar_ne_one {χ : G s t →* ℂ} (g : G s t) (h : χ g ≠ 1) : ∃ g, ofChar χ g ≠ 1 :=
  ⟨g, fun h0 => h (by have := congrArg (fun L => L 1) h0; simpa [ofChar] using this)⟩

/-- **Lower bound.** Every permutation representation stably equivalent to `rho` has at least `6st`
points. -/
theorem lower_bound {Ω : Type} [Fintype Ω] (ρ' : G s t →* Equiv.Perm Ω)
    (h : StablyEquiv (rho (s := s) (t := t)) ρ') : 6 * (s * t) ≤ Fintype.card Ω := by
  classical
  -- a point `a i j` on which an eigenfunction for `chi i j` does not vanish
  have h1 : ∀ q : Fin s × Fin t, ∃ a : Ω, ∀ g, ρ' g a = a → chi q.1 q.2 g = 1 := by
    intro q
    have hne : ∃ g, ofChar (chi q.1 q.2) g ≠ 1 := by
      refine ofChar_ne_one (el q.1 q.2 1 0) fun h0 => ?_
      have := (e23 h0).1
      simp [el] at this
    obtain ⟨f, hf, hh⟩ := (occurs_ofChar _ _).1
      ((h ℂ _ (irred_ofChar _) hne).1 (chi_occurs q.1 q.2))
    obtain ⟨a, ha⟩ := Function.ne_iff.1 hf
    refine ⟨a, fun g hg => ?_⟩
    have h3 : ρ' g⁻¹ a = a := by rw [map_inv, Equiv.Perm.inv_eq_iff_eq]; exact hg.symm
    have h4 := hh g a
    rw [h3] at h4
    exact (mul_right_cancel₀ ha (by rw [one_mul]; exact h4)).symm
  choose a ha using h1
  have comm : ∀ g k x, ρ' g (ρ' k x) = ρ' k (ρ' g x) := fun g k x => by
    rw [← Equiv.Perm.mul_apply, ← map_mul, mul_comm, map_mul, Equiv.Perm.mul_apply]
  -- different pairs give different orbits
  have h2 : ∀ q q' k, ρ' k (a q) = a q' → q = q' := by
    intro q q' k hk
    by_contra hqq
    have hocc : ∃ f : Ω → ℂ, f ≠ 0 ∧ ∀ g b, f (ρ' g⁻¹ b) =
        (chi q.1 q.2 * chi q'.1 q'.2) g * f b := by
      refine occurs_of_stab _ _ (a q) fun g hg => ?_
      rw [_root_.mul_apply, ha q g hg, one_mul]
      exact ha q' g (by rw [← hk, comm, hg])
    have hne : ∃ g, ofChar (chi q.1 q.2 * chi q'.1 q'.2) g ≠ 1 := by
      by_contra hall
      push Not at hall
      refine mul_not_occurs (i := q.1) (j := q.2) (k := q'.1) (l := q'.2) hqq ?_
      rw [occurs_ofChar]
      refine ⟨fun _ => 1, fun h0 => ?_, fun g _ => ?_⟩
      · have := congrFun h0 (q, (0, 0)); simp at this
      · have := congrArg (fun L => L 1) (hall g)
        simpa [ofChar] using this.symm
    exact mul_not_occurs hqq ((h ℂ _ (irred_ofChar _) hne).2 ((occurs_ofChar _ _).2 hocc))
  have inj : Function.Injective fun p : Pt s t => ρ' (el p.1.1 p.1.2 p.2.1 p.2.2) (a p.1) := by
    rintro ⟨q, c, d⟩ ⟨q', c', d'⟩ hE
    dsimp only at hE
    have h3 : ρ' ((el q'.1 q'.2 c' d')⁻¹ * el q.1 q.2 c d) (a q) = a q' := by
      rw [map_mul, Equiv.Perm.mul_apply, hE, ← Equiv.Perm.mul_apply, ← map_mul]; simp
    obtain rfl := h2 q q' _ h3
    have h4 := ha q _ h3
    have h5 := e23 h4
    simp only [el, toAdd_mul, toAdd_inv, toAdd_ofAdd, Prod.fst_add, Prod.snd_add, Prod.fst_neg,
      Prod.snd_neg, Pi.add_apply, Pi.neg_apply, Pi.single_eq_same] at h5
    rw [neg_add_eq_zero, neg_add_eq_zero] at h5
    rw [h5.1, h5.2]
  have := Fintype.card_le_of_injective _ inj
  simp only [Fintype.card_prod, Fintype.card_fin, ZMod.card] at this
  omega

/-! ### Upper bound for the dimension -/

/-- index set for the `s + 2t + 2st` non-constant functions of `g` that occur as matrix entries -/
abbrev K (s t : ℕ) := Fin s ⊕ (Fin t × Fin 2) ⊕ ((Fin s × Fin t) × Fin 2)

def al (p : ZMod 2) : ℝ := if p = 1 then 1 else -1
def be (m : Fin 2) (q : ZMod 3) : ℝ := if q = (m.val + 1 : ℕ) then 1 else if q = 0 then -1 else 0
def dx (x : ZMod 2) : ℝ := if x = 1 then 1 else 0
def dy (m : Fin 2) (y : ZMod 3) : ℝ := if y = (m.val + 1 : ℕ) then 1 else 0
def z2 (p : ZMod 2) : ℝ := if p = 0 then 1 else 0
def z3 (p : ZMod 3) : ℝ := if p = 0 then 1 else 0

lemma split2 (x p : ZMod 2) : (if x = p then (1 : ℝ) else 0) = z2 p + dx x * al p := by
  have : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases this x with rfl | rfl <;> rcases this p with rfl | rfl <;> norm_num [z2, dx, al]

lemma split3 (y q : ZMod 3) : (if y = q then (1 : ℝ) else 0) =
    z3 q + ∑ m, dy m y * be m q := by
  have h : ∀ x : ZMod 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
  have h1 : (1 : ZMod 3) ≠ 0 := by decide
  have h2 : (2 : ZMod 3) ≠ 0 := by decide
  have h3 : (2 : ZMod 3) ≠ 1 := by decide
  rw [Fin.sum_univ_two]
  rcases h y with rfl | rfl | rfl <;> rcases h q with rfl | rfl | rfl <;>
    simp [z3, dy, be, h1, h2, h3, h1.symm, h2.symm, h3.symm]

/-- the linear map that rebuilds a permutation matrix, up to a constant, from the functions in `K` -/
noncomputable def T : (K s t → ℝ) →ₗ[ℝ] Matrix (Pt s t) (Pt s t) ℝ where
  toFun v := Matrix.of fun a b => if b.1 = a.1 then
      v (.inl a.1.1) * (al (a.2.1 - b.2.1) * z3 (a.2.2 - b.2.2))
      + ∑ m, v (.inr (.inl (a.1.2, m))) * (z2 (a.2.1 - b.2.1) * be m (a.2.2 - b.2.2))
      + ∑ m, v (.inr (.inr (a.1, m))) * (al (a.2.1 - b.2.1) * be m (a.2.2 - b.2.2)) else 0
  map_add' v w := by
    ext a b
    by_cases h : b.1 = a.1
    · simp only [h, ite_true, Matrix.add_apply, Matrix.of_apply, Pi.add_apply, add_mul, sum_add_distrib]; ring
    · simp [h]
  map_smul' r v := by
    ext a b
    by_cases h : b.1 = a.1
    · simp only [h, ite_true, Matrix.smul_apply, Matrix.of_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
        mul_add, mul_sum, mul_assoc]
    · simp [h]

/-- the functions of `g` -/
def Phi (g : G s t) : K s t → ℝ
  | .inl i => dx (g.toAdd.1 i)
  | .inr (.inl (j, m)) => dy m (g.toAdd.2 j)
  | .inr (.inr ((i, j), m)) => dx (g.toAdd.1 i) * dy m (g.toAdd.2 j)

lemma permMat_eq (g : G s t) : permMat rho g =
    (Matrix.of fun a b => if b.1 = a.1 then z2 (a.2.1 - b.2.1) * z3 (a.2.2 - b.2.2) else 0) + T (Phi g) := by
  ext ⟨q, c, d⟩ ⟨q', c', d'⟩
  simp only [permMat, Matrix.add_apply, Matrix.of_apply, T, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases h : q' = q
  · subst h
    have e1 : (if rho g (q', (c', d')) = ((q', (c, d)) : Pt s t)
        then (1 : ℝ) else 0) = (if g.toAdd.1 q'.1 = c - c' then (1 : ℝ) else 0) *
          (if g.toAdd.2 q'.2 = d - d' then (1 : ℝ) else 0) := by
      simp only [rho_apply, Prod.mk.injEq, true_and, eq_sub_iff_add_eq]
      split_ifs <;> simp_all
    rw [e1, split2, split3]
    simp only [ite_true, Phi, Fin.sum_univ_two]
    ring
  · simp [rho_apply, h]

/-- **Upper bound.** `dim P(rho) ≤ s + 2t + 2st`. (Equality holds, but is not needed.) -/
theorem dim_le : dimP (rho (s := s) (t := t)) ≤ s + 2 * t + 2 * (s * t) := by
  have h1 : vectorSpan ℝ (Set.range (permMat (rho (s := s) (t := t)))) ≤ LinearMap.range T := by
    rw [vectorSpan, Submodule.span_le]
    rintro _ ⟨_, ⟨g, rfl⟩, _, ⟨k, rfl⟩, rfl⟩
    refine ⟨Phi g - Phi k, ?_⟩
    rw [map_sub]
    simp only [permMat_eq, vsub_eq_sub, add_sub_add_left_eq_sub]
  calc dimP rho ≤ Module.finrank ℝ (LinearMap.range (T (s := s) (t := t))) :=
        Submodule.finrank_mono h1
    _ ≤ Module.finrank ℝ (K s t → ℝ) := LinearMap.finrank_range_le _
    _ = s + 2 * t + 2 * (s * t) := by
        rw [Module.finrank_fintype_fun_eq_card]
        simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; ring

end example_

/-! ### Renumbering the points changes nothing -/

section renumber
variable {G : Type} [Group G] {Ω Ω' : Type} [Fintype Ω] [Fintype Ω']

lemma StablyEquiv.trans {Ω'' : Type} [Fintype Ω''] {ρ : G →* Equiv.Perm Ω}
    {ρ' : G →* Equiv.Perm Ω'} {ρ'' : G →* Equiv.Perm Ω''} (h : StablyEquiv ρ ρ')
    (h' : StablyEquiv ρ' ρ'') : StablyEquiv ρ ρ'' :=
  fun W _ _ σ a b => (h W σ a b).trans (h' W σ a b)

lemma stably_congr (u : Ω ≃ Ω') (ρ : G →* Equiv.Perm Ω) :
    StablyEquiv ρ (u.permCongrHom.toMonoidHom.comp ρ) := by
  intro W _ _ σ _ _
  constructor
  · rintro ⟨T, hT, h⟩
    refine ⟨(LinearMap.funLeft ℂ ℂ u.symm).comp T, fun h0 => hT ?_, fun g w a => ?_⟩
    · ext w a
      have := congrFun (congrArg (fun L => L w) h0) (u a)
      simpa [LinearMap.funLeft_apply] using this
    · simp only [LinearMap.comp_apply, LinearMap.funLeft_apply, h]
      simp [Equiv.permCongrHom]
  · rintro ⟨T, hT, h⟩
    refine ⟨(LinearMap.funLeft ℂ ℂ u).comp T, fun h0 => hT ?_, fun g w a => ?_⟩
    · ext w a
      have := congrFun (congrArg (fun L => L w) h0) (u.symm a)
      simpa [LinearMap.funLeft_apply] using this
    · simp only [LinearMap.comp_apply, LinearMap.funLeft_apply, h]
      simp [Equiv.permCongrHom]

lemma dim_congr [DecidableEq Ω] [DecidableEq Ω'] (u : Ω ≃ Ω') (ρ : G →* Equiv.Perm Ω) :
    dimP (u.permCongrHom.toMonoidHom.comp ρ) = dimP ρ := by
  let L : Matrix Ω Ω ℝ ≃ₗ[ℝ] Matrix Ω' Ω' ℝ := Matrix.reindexLinearEquiv ℝ ℝ u u
  have h1 : permMat (u.permCongrHom.toMonoidHom.comp ρ) = L ∘ permMat ρ := by
    funext g; ext a b
    simp [permMat, L, Equiv.permCongrHom, ← Equiv.eq_symm_apply]
  have h2 : vectorSpan ℝ (Set.range (permMat (u.permCongrHom.toMonoidHom.comp ρ))) =
      (vectorSpan ℝ (Set.range (permMat ρ))).map L.toLinearMap := by
    rw [h1, Set.range_comp, vectorSpan, vectorSpan, Submodule.map_span]
    congr 1
    ext M; constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨x - y, ⟨x, hx, y, hy, rfl⟩, map_sub L x y⟩
    · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
      exact ⟨L x, ⟨x, hx, rfl⟩, L y, ⟨y, hy, rfl⟩, (map_sub L x y).symm⟩
  rw [dimP, dimP, h2]
  exact LinearEquiv.finrank_map_eq L _

end renumber

/-- The example acts faithfully as soon as there is at least one index of each kind. -/
lemma rho_injective {s t : ℕ} (i₀ : Fin s) (j₀ : Fin t) :
    Function.Injective (rho (s := s) (t := t)) := by
  intro g k h
  have h1 : ∀ i j, g.toAdd.1 i = k.toAdd.1 i ∧ g.toAdd.2 j = k.toAdd.2 j := by
    intro i j
    have h2 := congrArg (fun p : Equiv.Perm (Pt s t) => p ((i, j), (0, 0))) h
    simpa [rho_apply] using h2
  apply Multiplicative.toAdd.injective
  exact Prod.ext (funext fun i => (h1 i j₀).1) (funext fun j => (h1 i₀ j).2)

/-- **Conjecture 5.2 is false**, with `ρ` faithful as the paper requires. (`ρ'` is not required to
be faithful, which only makes the refutation stronger.) -/
theorem conjecture_5_2_false :
    ¬ ∀ (G : Type) [Group G] [Finite G] (m : ℕ) (ρ : G →* Equiv.Perm (Fin m)),
      Function.Injective ρ →
      ∃ n : ℕ, n ≤ 2 * dimP ρ ∧ ∃ ρ' : G →* Equiv.Perm (Fin n), StablyEquiv ρ ρ' := by
  intro H
  let u : Pt 5 2 ≃ Fin (Fintype.card (Pt 5 2)) := Fintype.equivFin _
  have inj : Function.Injective (u.permCongrHom.toMonoidHom.comp (rho (s := 5) (t := 2))) :=
    u.permCongrHom.injective.comp (rho_injective 0 0)
  obtain ⟨n, hn, ρ', h⟩ := H (G 5 2) _ (u.permCongrHom.toMonoidHom.comp rho) inj
  have h1 := lower_bound ρ' ((stably_congr u rho).trans h)
  rw [dim_congr] at hn
  have h2 := dim_le (s := 5) (t := 2)
  rw [Fintype.card_fin] at h1
  omega


/-! ## Conjecture 5.1

Conjecture 5.1 says that for every permutation polytope `P(G)` of dimension `d` there is a permutation
group on at most `2d` points whose permutation polytope is combinatorially equivalent to `P(G)`. -/

section comb
variable {Ω : Type} [Fintype Ω]

/-- The value of the linear functional with coefficients `c` at the permutation matrix of `g`. -/
def val (c : Ω → Ω → ℝ) (g : Equiv.Perm Ω) : ℝ := ∑ i, c i (g i)

/-- `S` is the vertex set of a face of the permutation polytope `P(G)`: the vertices at which some
valid linear inequality is tight. -/
def IsFace (G : Subgroup (Equiv.Perm Ω)) (S : Set (Equiv.Perm Ω)) : Prop :=
  ∃ (c : Ω → Ω → ℝ) (M : ℝ), (∀ g ∈ G, val c g ≤ M) ∧ S = {g | g ∈ G ∧ val c g = M}

/-- `P(G)` and `P(G')` are combinatorially equivalent: a bijection of the vertices preserves faces. -/
def CombEquiv {Ω' : Type} [Fintype Ω'] (G : Subgroup (Equiv.Perm Ω))
    (G' : Subgroup (Equiv.Perm Ω')) : Prop :=
  ∃ φ : G ≃ G', ∀ A : Set G, IsFace G (Subtype.val '' A) ↔ IsFace G' (Subtype.val '' (φ '' A))

/-- `k` agrees at every point with `g` or `h` -/
def Btw (g h k : Equiv.Perm Ω) : Prop := ∀ p, k p = g p ∨ k p = h p

lemma whole (G : Subgroup (Equiv.Perm Ω)) (P : Ω → Ω → Prop) :
    IsFace G {g | g ∈ G ∧ ∀ i, P i (g i)} := by
  classical
  refine ⟨fun i j => if P i j then 0 else -1, 0, ?_, ?_⟩
  · exact fun g _ => sum_nonpos fun i _ => by dsimp only; split_ifs <;> norm_num
  · ext g
    simp only [Set.mem_ofPred_eq, val]
    refine and_congr_right fun _ => ?_
    rw [sum_eq_zero_iff_of_nonpos fun i _ => by split_ifs <;> norm_num]
    constructor
    · intro h i _; rw [ite_eq_left (h i)]
    · intro h i
      by_contra h3
      have := h i (mem_univ _)
      rw [ite_eq_right h3] at this; norm_num at this

lemma opp_apply {x y v : Equiv.Perm Ω} (h : Btw x y v) (i) :
    (v i = x i ∧ (x * v⁻¹ * y) i = y i) ∨ (v i = y i ∧ (x * v⁻¹ * y) i = x i) := by
  by_cases h1 : v i = y i
  · exact .inr ⟨h1, by simp [Equiv.Perm.mul_apply, ← h1]⟩
  · have h2 := (h i).resolve_right h1
    refine .inl ⟨h2, ?_⟩
    simp only [Equiv.Perm.mul_apply]
    have hp : v (v⁻¹ (y i)) = y i := by simp
    rcases h (v⁻¹ (y i)) with h3 | h3
    · rw [← h3, hp]
    · rw [hp] at h3
      have h4 := y.injective h3
      exact absurd (by rw [← hp, ← h4]) h1

/-- the smallest face containing `g` and `h` consists of the `k` in `G` between them -/
lemma btw_iff {G : Subgroup (Equiv.Perm Ω)} {g h k : Equiv.Perm Ω} (hg : g ∈ G) (hh : h ∈ G)
    (hk : k ∈ G) : Btw g h k ↔ ∀ S, IsFace G S → g ∈ S → h ∈ S → k ∈ S := by
  constructor
  · rintro hb S ⟨c, M, hM, rfl⟩ ⟨-, h1⟩ ⟨-, h2⟩
    have h3 : val c k + val c (g * k⁻¹ * h) = val c g + val c h := by
      simp only [val, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rcases opp_apply hb i with ⟨h4, h5⟩ | ⟨h4, h5⟩ <;> rw [h4, h5]
      ring
    have h4 := hM _ hk
    have h5 := hM _ (G.mul_mem (G.mul_mem hg (G.inv_mem hk)) hh)
    exact ⟨hk, by linarith⟩
  · intro H
    exact (H _ (whole G fun p q => q = g p ∨ q = h p) ⟨hg, fun _ => .inl rfl⟩ ⟨hh, fun _ => .inr rfl⟩).2

lemma btw_transfer {Ω' : Type} [Fintype Ω'] {G : Subgroup (Equiv.Perm Ω)}
    {G' : Subgroup (Equiv.Perm Ω')} (φ : G ≃ G')
    (hφ : ∀ A : Set G, IsFace G (Subtype.val '' A) ↔ IsFace G' (Subtype.val '' (φ '' A))) (g h k : G) :
    Btw (g : Equiv.Perm Ω) h k ↔ Btw (φ g : Equiv.Perm Ω') (φ h) (φ k) := by
  rw [btw_iff g.2 h.2 k.2, btw_iff (φ g).2 (φ h).2 (φ k).2]
  have im : ∀ {Ω : Type} [Fintype Ω] {G : Subgroup (Equiv.Perm Ω)} {S : Set (Equiv.Perm Ω)},
      IsFace G S → ∃ A : Set G, S = Subtype.val '' A := by
    rintro Ω _ G S ⟨c, M, -, rfl⟩
    exact ⟨{g | val c g = M}, by ext g; simp [and_comm]⟩
  constructor
  · intro H S hS h1 h2
    obtain ⟨A, rfl⟩ := im hS
    have h3 := H (Subtype.val '' (φ ⁻¹' A)) ((hφ _).2 (by rwa [φ.image_preimage]))
      ⟨g, by simpa using h1, rfl⟩ ⟨h, by simpa using h2, rfl⟩
    simpa using h3
  · intro H S hS h1 h2
    obtain ⟨A, rfl⟩ := im hS
    have h3 := H _ ((hφ _).1 hS) (by simpa using h1) (by simpa using h2)
    simpa using h3

end comb

/-! ### The vertices of the example -/

/-- the vertices of the example: `(x, y)` with `x ∈ Z_2^5`, `y ∈ Z_3^2` -/
abbrev X := (Fin 5 → ZMod 2) × (Fin 2 → ZMod 3)

/-- `z` lies on the smallest face containing `x` and `y` -/
def B (x y z : X) : Prop := ∀ i j, (z.1 i = x.1 i ∧ z.2 j = x.2 j) ∨ (z.1 i = y.1 i ∧ z.2 j = y.2 j)

lemma btw_rho (x y z : X) : Btw (rho (Multiplicative.ofAdd x)) (rho (Multiplicative.ofAdd y))
    (rho (Multiplicative.ofAdd z)) ↔ B x y z := by
  constructor
  · intro h i j
    have := h ((i, j), (0, 0))
    simpa [rho_apply] using this
  · rintro h ⟨⟨i, j⟩, c, d⟩
    have := h i j
    simpa [rho_apply] using this

lemma B_add (w x y z : X) : B (x + w) (y + w) (z + w) ↔ B x y z := by simp [B]

/-- if both parts of `x` and `y` differ then `x y` is an edge -/
lemma B_edge {x y z : X} (h : B x y z) (h1 : x.1 ≠ y.1) (h2 : x.2 ≠ y.2) : z = x ∨ z = y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h1
  obtain ⟨j, hj⟩ := Function.ne_iff.1 h2
  rcases h i j with h3 | h3
  · left
    refine Prod.ext (funext fun k => ?_) (funext fun l => ?_)
    · rcases h k j with h4 | h4
      · exact h4.1
      · exact absurd (h3.2.symm.trans h4.2) hj
    · rcases h i l with h4 | h4
      · exact h4.2
      · exact absurd (h3.1.symm.trans h4.1) hi
  · right
    refine Prod.ext (funext fun k => ?_) (funext fun l => ?_)
    · rcases h k j with h4 | h4
      · exact absurd (h4.2.symm.trans h3.2) hj
      · exact h4.1
    · rcases h i l with h4 | h4
      · exact absurd (h4.1.symm.trans h3.1) hi
      · exact h4.2

/-- the smallest face containing `x` and `y` has a chain of length 3 -/
def Big (x y : X) : Prop := ∃ a b, B x y b ∧ B x b a ∧ a ≠ x ∧ a ≠ b ∧ b ≠ y

lemma big_snd {x y : X} (h : Big x y) : x.2 = y.2 := by
  obtain ⟨a, b, h1, h2, hax, hab, hby⟩ := h
  by_contra hne
  have hbx : b ≠ x := by
    rintro rfl
    exact hax (Prod.ext (funext fun i => (h2 i 0).elim (·.1) (·.1)) (funext fun j => (h2 0 j).elim (·.2) (·.2)))
  by_cases h3 : x.1 = y.1
  · have b1 : b.1 = x.1 := funext fun i => (h1 i 0).elim (·.1) (fun h => h.1.trans (by rw [h3]))
    have a1 : a.1 = x.1 := funext fun i => (h2 i 0).elim (·.1) (fun h => h.1.trans (by rw [b1]))
    have b2 : ∀ j, b.2 j = x.2 j ∨ b.2 j = y.2 j := fun j => (h1 0 j).imp (·.2) (·.2)
    have a2 : ∀ j, a.2 j = x.2 j ∨ a.2 j = b.2 j := fun j => (h2 0 j).imp (·.2) (·.2)
    have k1 : ¬ (a.2 0 = x.2 0 ∧ a.2 1 = x.2 1) := fun h => hax (Prod.ext a1 (by
      ext j; fin_cases j; exacts [h.1, h.2]))
    have k2 : ¬ (a.2 0 = b.2 0 ∧ a.2 1 = b.2 1) := fun h => hab (Prod.ext (a1.trans b1.symm) (by
      ext j; fin_cases j; exacts [h.1, h.2]))
    have k3 : ¬ (b.2 0 = y.2 0 ∧ b.2 1 = y.2 1) := fun h => hby (Prod.ext (b1.trans h3) (by
      ext j; fin_cases j; exacts [h.1, h.2]))
    have a20 := a2 0; have a21 := a2 1; have b20 := b2 0; have b21 := b2 1
    rcases a20 with h | h <;> rcases a21 with h' | h' <;> rcases b20 with g | g <;>
      rcases b21 with g' | g' <;> simp_all
  · exact (B_edge h1 h3 hne).elim hbx hby

lemma z2_ne {a b c : ZMod 2} (h1 : a ≠ c) (h2 : b ≠ c) : a = b := by
  revert a b c; decide

lemma big_of {x y : X} (h2 : x.2 = y.2) (h : 2 < (univ.filter fun i => x.1 i ≠ y.1 i).card) :
    Big x y := by
  obtain ⟨i, j, k, hi, hj, hk, hij, hik, hjk⟩ := two_lt_card_iff.1 h
  simp only [mem_filter, mem_univ, true_and] at hi hj hk
  refine ⟨(Function.update x.1 i (y.1 i), x.2),
    (Function.update (Function.update x.1 i (y.1 i)) j (y.1 j), x.2), ?_, ?_, ?_, ?_, ?_⟩
  · intro p q
    dsimp only
    by_cases h3 : p = j
    · subst h3; right; simp [h2]
    · by_cases h4 : p = i
      · subst h4; right; simp [h3, h2]
      · left; simp [h3, h4]
  · intro p q
    dsimp only
    by_cases h4 : p = i
    · subst h4; right; simp [hij]
    · left; simp [h4]
  · intro h; have := congrFun (congrArg Prod.fst h) i; simp at this; exact hi this.symm
  · intro h; have := congrFun (congrArg Prod.fst h) j
    simp [hij.symm] at this; exact hj this
  · intro h; have := congrFun (congrArg Prod.fst h) k
    simp [hik.symm, hjk.symm] at this; exact hk this

/-- having the same `y` can be read off from the faces -/
lemma snd_iff (x y : X) : x.2 = y.2 ↔ Big x y ∨ ∃ w, Big x w ∧ Big w y := by
  constructor
  · intro h
    rcases (by decide +kernel : ∀ d : Fin 5 → ZMod 2, 2 < (univ.filter fun i => d i ≠ 0).card ∨
      2 < (univ.filter fun i => d i + 1 ≠ 0).card) (x.1 - y.1) with h1 | h1
    · exact .inl (big_of h (by simpa [sub_eq_zero] using h1))
    · right
      refine ⟨(x.1 + 1, x.2), big_of rfl (by simp), big_of h ?_⟩
      have e : ∀ i, (x.1 + 1) i ≠ y.1 i ↔ (x.1 - y.1) i + 1 ≠ 0 := fun i =>
        (by decide : ∀ a b : ZMod 2, a + 1 ≠ b ↔ a - b + 1 ≠ 0) _ _
      simp only [e]; exact h1
  · rintro (h | ⟨w, h1, h2⟩)
    · exact big_snd h
    · exact (big_snd h1).trans (big_snd h2)

/-- `x y` is not an edge, and `x`, `y` differ in the second part -/
def Diag (x y : X) : Prop := x.2 ≠ y.2 ∧ ∃ a, B x y a ∧ a ≠ x ∧ a ≠ y

/-- having the same `x` can be read off from the faces -/
lemma fst_iff (x y : X) : x.1 = y.1 ↔ ∃ w, Diag x w ∧ Diag w y := by
  constructor
  · intro h
    have third : ∀ a b : ZMod 3, ∃ c, a ≠ c ∧ c ≠ b := by decide
    choose c hc1 hc2 using fun j => third (x.2 j) (y.2 j)
    have key : ∀ u v : X, u.1 = v.1 → (∀ j, u.2 j ≠ v.2 j) → Diag u v := by
      intro u v h1 h2
      refine ⟨fun h => h2 0 (congrFun h 0), (u.1, Function.update u.2 0 (v.2 0)), fun i j => ?_, ?_, ?_⟩
      · dsimp only
        by_cases h3 : j = 0
        · subst h3; right; simp [h1]
        · left; simp [h3]
      · intro h; have := congrFun (congrArg Prod.snd h) 0; simp at this; exact h2 0 this.symm
      · intro h; have := congrFun (congrArg Prod.snd h) 1; simp at this; exact h2 1 this
    exact ⟨(x.1, c), key _ _ rfl hc1, key _ _ h hc2⟩
  · rintro ⟨w, h1, h2⟩
    have key : ∀ u v : X, Diag u v → u.1 = v.1 := by
      rintro u v ⟨h, a, h1, h2, h3⟩
      by_contra h4
      exact (B_edge h1 h4 h).elim h2 h3
    exact (key _ _ h1).trans (key _ _ h2)

/-- a bijection preserving `B` preserves both parts -/
lemma parts (T : X ≃ X) (hT : ∀ x y z, B (T x) (T y) (T z) ↔ B x y z) (x y : X) :
    (x.2 = y.2 → (T x).2 = (T y).2) ∧ (x.1 = y.1 → (T x).1 = (T y).1) := by
  have big : ∀ x y, Big x y → Big (T x) (T y) := by
    rintro x y ⟨a, b, h1, h2, h3, h4, h5⟩
    exact ⟨T a, T b, (hT _ _ _).2 h1, (hT _ _ _).2 h2, T.injective.ne h3, T.injective.ne h4,
      T.injective.ne h5⟩
  have s : ∀ x y, x.2 = y.2 → (T x).2 = (T y).2 := by
    intro x y h
    rw [snd_iff] at h ⊢
    exact h.imp (big _ _) fun ⟨w, h1, h2⟩ => ⟨T w, big _ _ h1, big _ _ h2⟩
  have T' : ∀ x y z, B (T.symm x) (T.symm y) (T.symm z) ↔ B x y z := fun x y z => by
    rw [← hT]; simp
  have big' : ∀ x y, Big x y → Big (T.symm x) (T.symm y) := by
    rintro x y ⟨a, b, h1, h2, h3, h4, h5⟩
    exact ⟨T.symm a, T.symm b, (T' _ _ _).2 h1, (T' _ _ _).2 h2, T.symm.injective.ne h3,
      T.symm.injective.ne h4, T.symm.injective.ne h5⟩
  have s' : ∀ x y, x.2 = y.2 → (T.symm x).2 = (T.symm y).2 := by
    intro x y h
    rw [snd_iff] at h ⊢
    exact h.imp (big' _ _) fun ⟨w, h1, h2⟩ => ⟨T.symm w, big' _ _ h1, big' _ _ h2⟩
  have diag : ∀ x y, Diag x y → Diag (T x) (T y) := by
    rintro x y ⟨h, a, h1, h2, h3⟩
    exact ⟨fun h' => h (by simpa using s' _ _ h'), T a, (hT _ _ _).2 h1, T.injective.ne h2,
      T.injective.ne h3⟩
  refine ⟨s x y, fun h => ?_⟩
  rw [fst_iff] at h ⊢
  obtain ⟨w, h1, h2⟩ := h
  exact ⟨T w, diag _ _ h1, diag _ _ h2⟩

/-! ### Every group with this combinatorial type needs 60 points -/

theorem sixty {Ω : Type} [Fintype Ω] [DecidableEq Ω] (G : Subgroup (Equiv.Perm Ω)) (ψ : X ≃ G)
    (h1 : ψ 0 = 1) (hB : ∀ x y z, Btw (ψ x : Equiv.Perm Ω) (ψ y) (ψ z) ↔ B x y z) :
    60 ≤ Fintype.card Ω := by
  -- left and right multiplication preserve the two parts
  have hL : ∀ (g : G) x y, (x.2 = y.2 → (ψ.symm (g * ψ x)).2 = (ψ.symm (g * ψ y)).2) ∧
      (x.1 = y.1 → (ψ.symm (g * ψ x)).1 = (ψ.symm (g * ψ y)).1) := by
    intro g
    refine parts ((ψ.trans (Equiv.mulLeft g)).trans ψ.symm) fun x y z => ?_
    rw [← hB, ← hB]
    simp [Btw, Equiv.Perm.mul_apply]
  have hR : ∀ (g : G) x y, (x.2 = y.2 → (ψ.symm (ψ x * g)).2 = (ψ.symm (ψ y * g)).2) ∧
      (x.1 = y.1 → (ψ.symm (ψ x * g)).1 = (ψ.symm (ψ y * g)).1) := by
    intro g
    refine parts ((ψ.trans (Equiv.mulRight g)).trans ψ.symm) fun x y z => ?_
    rw [← hB, ← hB]
    simp only [Btw, Equiv.trans_apply, Equiv.coe_mulRight, Equiv.apply_symm_apply, Subgroup.coe_mul,
      Equiv.Perm.mul_apply]
    exact ⟨fun h p => by simpa using h ((g : Equiv.Perm Ω)⁻¹ p), fun h p => h _⟩
  have h1' : ψ.symm 1 = 0 := by rw [← h1]; simp
  -- `Q` and `N`
  let Q : Subgroup G :=
    { carrier := {g | (ψ.symm g).2 = 0}
      one_mem' := by simp [h1']
      mul_mem' := by
        intro a b ha hb
        have := (hL a (ψ.symm b) 0).1 (by rw [hb]; rfl)
        rw [h1, mul_one, Equiv.apply_symm_apply] at this
        exact this.trans ha
      inv_mem' := by
        intro a ha
        have := (hL a⁻¹ 0 (ψ.symm a)).1 (by rw [ha]; rfl)
        rw [h1, mul_one, Equiv.apply_symm_apply, inv_mul_cancel, h1'] at this
        exact this }
  let N : Subgroup G :=
    { carrier := {g | (ψ.symm g).1 = 0}
      one_mem' := by simp [h1']
      mul_mem' := by
        intro a b ha hb
        have := (hL a (ψ.symm b) 0).2 (by rw [hb]; rfl)
        rw [h1, mul_one, Equiv.apply_symm_apply] at this
        exact this.trans ha
      inv_mem' := by
        intro a ha
        have := (hL a⁻¹ 0 (ψ.symm a)).2 (by rw [ha]; rfl)
        rw [h1, mul_one, Equiv.apply_symm_apply, inv_mul_cancel, h1'] at this
        exact this }
  have conj2 : ∀ g a : G, (ψ.symm a).2 = 0 → (ψ.symm (g * a * g⁻¹)).2 = 0 := by
    intro g a ha
    have e1 := (hL g (ψ.symm a) 0).1 (by rw [ha]; rfl)
    have e2 := (hR g⁻¹ _ _).1 e1
    simpa [h1, h1'] using e2
  have conj1 : ∀ g a : G, (ψ.symm a).1 = 0 → (ψ.symm (g * a * g⁻¹)).1 = 0 := by
    intro g a ha
    have e1 := (hL g (ψ.symm a) 0).2 (by rw [ha]; rfl)
    have e2 := (hR g⁻¹ _ _).2 e1
    simpa [h1, h1'] using e2
  have nQ : Q.Normal := ⟨fun a ha g => conj2 g a ha⟩
  have nN : N.Normal := ⟨fun a ha g => conj1 g a ha⟩
  have hQN : Disjoint Q N := by
    rw [Subgroup.disjoint_def]
    intro g h2 h3
    have : ψ.symm g = 0 := Prod.ext h3 h2
    rw [← ψ.apply_symm_apply g, this, h1]
  have hcomm : ∀ a ∈ Q, ∀ b ∈ N, a * b = b * a := fun a ha b hb =>
    Subgroup.commute_of_normal_of_disjoint Q N nQ nN hQN a b ha hb
  have cN : Nat.card N = 9 := by
    let f : N ≃ (Fin 2 → ZMod 3) :=
      { toFun := fun g => (ψ.symm g.1).2
        invFun := fun y => ⟨ψ (0, y), by change (ψ.symm (ψ (0, y))).1 = 0; simp⟩
        left_inv := fun g => by
          apply Subtype.ext
          have : ((0 : Fin 5 → ZMod 2), (ψ.symm g.1).2) = ψ.symm g.1 := Prod.ext g.2.symm rfl
          simp only [this, Equiv.apply_symm_apply]
        right_inv := fun y => by simp }
    rw [Nat.card_congr f, Nat.card_eq_fintype_card]; rfl
  -- opposite vertices: disjoint supports
  have disj : ∀ c u u' w : X, B 0 c u → (∀ z, (∀ x, B 0 c x → B z u x) → z = u') → B 0 u' w →
      ∀ p, (ψ u : Equiv.Perm Ω) p ≠ p → (ψ w : Equiv.Perm Ω) p = p := by
    intro c u u' w hu hu' hw p hp
    have hb : Btw (1 : Equiv.Perm Ω) (ψ c) (ψ u) := by
      have := (hB 0 c u).2 hu; rwa [h1] at this
    have ha := opp_apply hb
    let r : G := 1 * (ψ u)⁻¹ * ψ c
    have hr : (r : Equiv.Perm Ω) = 1 * (ψ u : Equiv.Perm Ω)⁻¹ * ψ c := rfl
    have hru : ψ.symm r = u' := by
      apply hu'
      intro x hx
      rw [← hB, Equiv.apply_symm_apply]
      intro q
      have h3 := (hB 0 c x).2 hx q
      rw [h1] at h3
      rw [hr]
      rcases ha q with ⟨h4, h5⟩ | ⟨h4, h5⟩ <;> rw [h4, h5]
      · exact h3.symm
      · exact h3
    have h3 := (hB 0 u' w).2 hw p
    rw [h1, ← hru, Equiv.apply_symm_apply, hr] at h3
    have h4 : (1 * (ψ u : Equiv.Perm Ω)⁻¹ * ψ c) p = p := by
      rcases ha p with ⟨h4, -⟩ | ⟨-, h5⟩
      · exact absurd h4 hp
      · exact h5
    rw [h4] at h3
    exact h3.elim id id
  let q : Fin 5 → G := fun i => ψ (Pi.single i 1, 0)
  let ν : Fin 2 → G := fun a => ψ (0, Pi.single a 1)
  have qQ : ∀ i, q i ∈ Q := fun i => by change (ψ.symm (ψ _)).2 = 0; simp
  have νN : ∀ a, ν a ∈ N := fun a => by change (ψ.symm (ψ _)).1 = 0; simp
  have z2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  have allQ : ∀ x : Fin 5 → ZMod 2, B 0 (1, 0) (x, 0) := fun x i j =>
    (z2 (x i)).imp (fun h => ⟨h, rfl⟩) (fun h => ⟨h, rfl⟩)
  have dq : ∀ i k, i ≠ k → ∀ p, (q i : Equiv.Perm Ω) p ≠ p → (q k : Equiv.Perm Ω) p = p := by
    intro i k hik
    refine disj (1, 0) (Pi.single i 1, 0) (1 - Pi.single i 1, 0) (Pi.single k 1, 0) (allQ _) ?_ ?_
    · intro z hz
      refine Prod.ext (funext fun l => ?_) (funext fun j => ?_)
      · -- take `x` different from `u` at `l`
        have h3 := hz ((Pi.single i 1 : Fin 5 → ZMod 2) + 1, 0) (allQ _) l 0
        have h4 : ((Pi.single i 1 : Fin 5 → ZMod 2) + 1) l ≠ (Pi.single i 1 : Fin 5 → ZMod 2) l := by
          simp
        have h5 := (h3.resolve_right fun h => h4 h.1).1
        rw [← h5]
        exact (by decide : ∀ a : ZMod 2, a + 1 = 1 - a) _
      · have h3 := hz ((Pi.single i 1 : Fin 5 → ZMod 2) + 1, 0) (allQ _) i j
        have h4 : ((Pi.single i 1 : Fin 5 → ZMod 2) + 1) i ≠ (Pi.single i 1 : Fin 5 → ZMod 2) i := by
          simp
        exact (h3.resolve_right fun h => h4 h.1).2.symm
    · intro l j
      by_cases h : l = k
      · subst h; right; simp [hik]
      · left; simp [h]
  have dν : ∀ a b, a ≠ b → ∀ p, (ν a : Equiv.Perm Ω) p ≠ p → (ν b : Equiv.Perm Ω) p = p := by
    intro a b hab
    have hall : ∀ y : Fin 2 → ZMod 3, (∀ j, y j = 0 ∨ y j = 1) → B 0 (0, 1) (0, y) := fun y hy i j =>
      (hy j).imp (fun h => ⟨rfl, h⟩) (fun h => ⟨rfl, h⟩)
    have hs : ∀ (c : Fin 2) j, (Pi.single c 1 : Fin 2 → ZMod 3) j = 0 ∨
        (Pi.single c 1 : Fin 2 → ZMod 3) j = 1 := by decide
    have hc : ∀ j, (Pi.single b 1 : Fin 2 → ZMod 3) j ≠ (Pi.single a 1 : Fin 2 → ZMod 3) j := by
      revert a b; decide
    refine disj (0, 1) (0, Pi.single a 1) (0, Pi.single b 1) (0, Pi.single b 1) (hall _ (hs a)) ?_ ?_
    · intro z hz
      have h3 := fun i j => (hz (0, Pi.single b 1) (hall _ (hs b)) i j).resolve_right fun h => hc j h.2
      exact Prod.ext (funext fun i => (h3 i 0).1.symm) (funext fun j => (h3 0 j).2.symm)
    · exact fun i j => .inr ⟨rfl, rfl⟩
  have q2 : ∀ i, q i * q i = 1 := by
    intro i
    have h3 : (ψ.symm (q i * q i)).2 = 0 := Q.mul_mem (qQ i) (qQ i)
    have h4 := (hB _ _ _).2 (allQ (ψ.symm (q i * q i)).1)
    have h5 : ((ψ.symm (q i * q i)).1, (0 : Fin 2 → ZMod 3)) = ψ.symm (q i * q i) := Prod.ext rfl h3.symm
    rw [h5, Equiv.apply_symm_apply, h1] at h4
    have h6 := (hB _ _ _).2 (allQ (Pi.single i 1))
    rw [h1] at h6
    apply Subtype.ext; ext p
    by_cases h7 : (q i : Equiv.Perm Ω) p = p
    · simp [Equiv.Perm.mul_apply, h7]
    · have h8 := (h6 p).resolve_left h7
      have h9 := h4 p
      rw [← h8] at h9
      rcases h9 with h9 | h9
      · exact h9
      · rw [Subgroup.coe_mul, Equiv.Perm.mul_apply] at h9
        exact absurd ((q i : Equiv.Perm Ω).injective h9) h7
  have ν9 : ∀ a, ν a ^ 9 = 1 := by
    intro a
    have : (⟨ν a, νN a⟩ : N) ^ Nat.card N = 1 := pow_card_eq_one'
    rw [cN] at this
    simpa using congrArg Subtype.val this
  -- the points moved by both `q i` and `ν a`
  let P : Fin 5 × Fin 2 → Finset Ω := fun s => univ.filter fun p =>
    (q s.1 : Equiv.Perm Ω) p ≠ p ∧ (ν s.2 : Equiv.Perm Ω) p ≠ p
  have hP : ∀ s p, p ∈ P s ↔ (q s.1 : Equiv.Perm Ω) p ≠ p ∧ (ν s.2 : Equiv.Perm Ω) p ≠ p := by
    intro s p; simp [P]
  have hdis : ∀ s s', s ≠ s' → Disjoint (P s) (P s') := by
    intro s s' hss
    rw [Finset.disjoint_left]
    intro p hp hp'
    rw [hP] at hp hp'
    by_cases h3 : s.1 = s'.1
    · exact hp'.2 (dν _ _ (fun h4 => hss (Prod.ext h3 h4)) p hp.2)
    · exact hp'.1 (dq _ _ h3 p hp.1)
  have hne : ∀ s, (P s).Nonempty := by
    intro s
    by_contra h3
    rw [Finset.not_nonempty_iff_eq_empty] at h3
    have h4 : ∀ p, (q s.1 : Equiv.Perm Ω) p = p ∨ (ν s.2 : Equiv.Perm Ω) p = p := by
      intro p
      by_contra h5
      push Not at h5
      have := (hP s p).2 h5; rw [h3] at this; simp at this
    let z := ψ.symm (q s.1 * ν s.2)
    have hz : (ψ z : Equiv.Perm Ω) = (q s.1 : Equiv.Perm Ω) * ν s.2 := by simp [z]
    have b1 : B 0 z (Pi.single s.1 1, 0) := by
      rw [← hB, h1, hz]
      intro p
      rcases h4 p with h | h
      · left; exact h
      · right; rw [Equiv.Perm.mul_apply, h]
    have b2 : B 0 z (0, Pi.single s.2 1) := by
      rw [← hB, h1, hz]
      intro p
      by_cases h : (ν s.2 : Equiv.Perm Ω) p = p
      · left; exact h
      · right
        rw [Equiv.Perm.mul_apply]
        exact ((h4 _).resolve_right fun h' => h ((ν s.2 : Equiv.Perm Ω).injective h')).symm
    have n1 : (Pi.single s.1 1 : Fin 5 → ZMod 2) s.1 ≠ 0 := by simp
    have n2 : (Pi.single s.2 1 : Fin 2 → ZMod 3) s.2 ≠ 0 := by simp
    have e1 := (b1 s.1 s.2).resolve_left fun h => n1 h.1
    have e2 := (b2 s.1 s.2).resolve_left fun h => n2 h.2
    exact n1 (e1.1.trans e2.1.symm)
  have hsix : ∀ s, 6 ≤ (P s).card := by
    intro s
    have hc : ∀ p, (q s.1 : Equiv.Perm Ω) ((ν s.2 : Equiv.Perm Ω) p) =
        (ν s.2 : Equiv.Perm Ω) ((q s.1 : Equiv.Perm Ω) p) := by
      intro p
      have := congrArg (fun g : G => (g : Equiv.Perm Ω) p) (hcomm _ (qQ s.1) _ (νN s.2))
      simpa [Equiv.Perm.mul_apply] using this
    have iq : ∀ p, p ∈ P s ↔ (q s.1 : Equiv.Perm Ω) p ∈ P s := by
      intro p
      rw [hP, hP, ← hc]
      simp
    have iν : ∀ p, p ∈ P s ↔ (ν s.2 : Equiv.Perm Ω) p ∈ P s := by
      intro p
      rw [hP, hP, hc]
      simp
    have d2 : 2 ∣ (P s).card := by
      let f : Equiv.Perm {p // p ∈ P s} := (q s.1 : Equiv.Perm Ω).subtypePerm fun p => (iq p).symm
      have hf : f ^ 2 ^ 1 = 1 := by
        ext ⟨p, hp⟩
        have := congrArg (fun g : G => (g : Equiv.Perm Ω) p) (q2 s.1)
        exact this
      have h3 := Equiv.Perm.card_fixedPoints_modEq (p := 2) (n := 1) (f := f) (by rw [← Equiv.Perm.coe_pow, hf]; rfl)
      have h4 : Fintype.card (Function.fixedPoints f) = 0 := by
        rw [Fintype.card_eq_zero_iff]
        refine ⟨fun ⟨⟨p, hp⟩, h⟩ => ((hP s p).1 hp).1 ?_⟩
        simpa [f] using congrArg Subtype.val h
      rw [h4, Fintype.card_coe] at h3
      exact (Nat.modEq_zero_iff_dvd).1 h3
    have d3 : 3 ∣ (P s).card := by
      let f : Equiv.Perm {p // p ∈ P s} := (ν s.2 : Equiv.Perm Ω).subtypePerm fun p => (iν p).symm
      have hf : f ^ 3 ^ 2 = 1 := by
        ext ⟨p, hp⟩
        have := congrArg (fun g : G => (g : Equiv.Perm Ω) p) (ν9 s.2)
        simpa [f, Equiv.Perm.subtypePerm_pow] using this
      have h3 := Equiv.Perm.card_fixedPoints_modEq (p := 3) (n := 2) (f := f) (by rw [← Equiv.Perm.coe_pow, hf]; rfl)
      have h4 : Fintype.card (Function.fixedPoints f) = 0 := by
        rw [Fintype.card_eq_zero_iff]
        refine ⟨fun ⟨⟨p, hp⟩, h⟩ => ((hP s p).1 hp).2 ?_⟩
        simpa [f] using congrArg Subtype.val h
      rw [h4, Fintype.card_coe] at h3
      exact (Nat.modEq_zero_iff_dvd).1 h3
    have h3 := (hne s).card_pos
    omega
  calc 60 = ∑ _s : Fin 5 × Fin 2, 6 := by simp
    _ ≤ ∑ s, (P s).card := sum_le_sum fun s _ => hsix s
    _ = (univ.biUnion P).card := (card_biUnion fun s _ s' _ h => hdis s s' h).symm
    _ ≤ Fintype.card Ω := card_le_univ _

/-- The dimension of `P(G)`: the dimension of the affine hull of the permutation matrices. -/
noncomputable def dimG {Ω : Type} [Fintype Ω] [DecidableEq Ω] (G : Subgroup (Equiv.Perm Ω)) : ℕ :=
  dimP G.subtype

/-- **Conjecture 5.1 is false**: there is a permutation group `G` such that no permutation group on at
most `2 dim P(G)` points has a permutation polytope combinatorially equivalent to `P(G)`. -/
theorem conjecture_5_1_false :
    ¬ ∀ (Ω : Type) [Fintype Ω] [DecidableEq Ω] (G : Subgroup (Equiv.Perm Ω)),
      ∃ n : ℕ, n ≤ 2 * dimG G ∧ ∃ G' : Subgroup (Equiv.Perm (Fin n)), CombEquiv G G' := by
  intro H
  obtain ⟨n, hn, G', φ, hφ⟩ := H (Pt 5 2) (rho (s := 5) (t := 2)).range
  have hd : dimG (rho (s := 5) (t := 2)).range = dimP (rho (s := 5) (t := 2)) := by
    have : Set.range (permMat (rho (s := 5) (t := 2)).range.subtype) =
        Set.range (permMat (rho (s := 5) (t := 2))) := by
      ext M; constructor
      · rintro ⟨⟨_, g, rfl⟩, rfl⟩; exact ⟨g, rfl⟩
      · rintro ⟨g, rfl⟩; exact ⟨⟨_, g, rfl⟩, rfl⟩
    unfold dimG dimP
    rw [this]
  have h2 := dim_le (s := 5) (t := 2)
  let ρ' : X ≃ (rho (s := 5) (t := 2)).range :=
    (Multiplicative.ofAdd (α := X)).trans (MonoidHom.ofInjective (rho_injective (s := 5) (t := 2) 0 0)).toEquiv
  have hρ : ∀ x, (ρ' x : Equiv.Perm (Pt 5 2)) = rho (Multiplicative.ofAdd x) := fun _ => rfl
  let w := ρ'.symm (φ.symm 1)
  let ψ : X ≃ G' := ((Equiv.addRight w).trans ρ').trans φ
  have h60 := sixty G' ψ (by simp [ψ, w]) (by
    intro x y z
    change Btw (φ (ρ' (x + w)) : Equiv.Perm (Fin n)) (φ (ρ' (y + w))) (φ (ρ' (z + w))) ↔ _
    rw [← btw_transfer φ hφ, hρ, hρ, hρ, btw_rho, B_add])
  rw [Fintype.card_fin] at h60
  omega



/-- the relation is satisfiable: every group is equivalent to itself -/
theorem sanity_refl {Ω : Type} [Fintype Ω] (G : Subgroup (Equiv.Perm Ω)) : CombEquiv G G :=
  ⟨Equiv.refl _, fun A => by simp⟩
/-- every single vertex is a face -/
theorem sanity_vertex {Ω : Type} [Fintype Ω] (G : Subgroup (Equiv.Perm Ω)) (g : Equiv.Perm Ω) (hg : g ∈ G) :
    IsFace G {g} := by
  have := whole G fun i j => j = g i
  convert this using 1
  ext h; simp only [Set.mem_singleton_iff, Set.mem_setOf_eq]
  exact ⟨fun e => by subst e; exact ⟨hg, fun _ => rfl⟩, fun e => Equiv.ext e.2⟩
/-- the literal wording: no subgroup of the symmetric group on exactly 2d points either is implied by the bound for n <= 2d -/
theorem sanity_exact : ∃ (Ω : Type) (_ : Fintype Ω) (_ : DecidableEq Ω) (G : Subgroup (Equiv.Perm Ω)),
    ¬ ∃ G' : Subgroup (Equiv.Perm (Fin (2 * dimG G))), CombEquiv G G' := by
  by_contra h; push Not at h
  exact conjecture_5_1_false fun Ω _ _ G => ⟨_, le_rfl, h Ω _ _ G⟩
end PermPoly
#print axioms PermPoly.sanity_refl
#print axioms PermPoly.sanity_vertex
#print axioms PermPoly.sanity_exact
