import Mathlib.GroupTheory.Perm.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic

/-!
# Conjecture 5.6 of "On permutation polytopes" is true

Source: B. Baumeister, C. Haase, B. Nill, A. Paffenholz, *On permutation polytopes*, Adv. Math. 222
(2009), arXiv:0709.1615, Conjecture 5.6: the free sum of centrally symmetric faces of permutation
polytopes can be combinatorially realized as a face of a permutation polytope.

We prove more: the free sum is affinely equivalent to such a face (`free_sum`).
-/

open Finset

namespace FreeSum

section defs
variable {Ω : Type} [Fintype Ω] [DecidableEq Ω]

/-- the permutation matrix of `g` -/
def mat (g : Equiv.Perm Ω) : Ω → Ω → ℝ := fun i j => if g i = j then 1 else 0

/-- The value of the linear functional with coefficient matrix `c` at the permutation matrix of `g`. -/
def val (c : Ω → Ω → ℝ) (g : Equiv.Perm Ω) : ℝ := ∑ i, c i (g i)

/-- `S` is the vertex set of a face of the permutation polytope `P(G) = conv {mat g | g ∈ G}`:
the vertices at which some valid linear inequality is tight. -/
def IsFace (G : Subgroup (Equiv.Perm Ω)) (S : Set (Equiv.Perm Ω)) : Prop :=
  ∃ (c : Ω → Ω → ℝ) (M : ℝ), (∀ g ∈ G, val c g ≤ M) ∧ S = {g | g ∈ G ∧ val c g = M}

/-- The polytope with vertices `mat g`, `g ∈ S`, is centrally symmetric with centre `z`. -/
def CentrallySymmetric (S : Set (Equiv.Perm Ω)) (z : Ω → Ω → ℝ) : Prop :=
  ∀ g ∈ S, ∃ g' ∈ S, mat g + mat g' = (2 : ℝ) • z

end defs

section one
variable {Ω : Type} [Fintype Ω] [DecidableEq Ω]

lemma val_eq (c : Ω → Ω → ℝ) (g) : val c g = ∑ i, ∑ j, c i j * mat g i j := by simp [val, mat]

lemma opposite {x y v : Equiv.Perm Ω} (h : ∀ i, v i = x i ∨ v i = y i) :
    mat v + mat (x * v⁻¹ * y) = mat x + mat y := by
  ext i j
  have : (v i = x i ∧ (x * v⁻¹ * y) i = y i) ∨ (v i = y i ∧ (x * v⁻¹ * y) i = x i) := by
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
  simp only [Pi.add_apply, mat]
  rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
  ring

lemma between {x y v v' : Equiv.Perm Ω} (h : mat v + mat v' = mat x + mat y) (i) :
    v i = x i ∨ v i = y i := by
  by_contra hno
  push Not at hno
  have := congrFun (congrFun h i) (v i)
  simp only [Pi.add_apply, mat, ite_true, ite_eq_right hno.1.symm, ite_eq_right hno.2.symm] at this
  split_ifs at this <;> norm_num at this

/-- A centrally symmetric face consists of the group elements that lie pointwise between two
opposite vertices `e`, `e'`. -/
lemma describe {G : Subgroup (Equiv.Perm Ω)} {F : Set (Equiv.Perm Ω)} {z} (hF : IsFace G F)
    (hz : CentrallySymmetric F z) (hn : F.Nontrivial) :
    ∃ e e' : Equiv.Perm Ω, e ∈ G ∧ e' ∈ G ∧ (∃ c, e c ≠ e' c) ∧ mat e + mat e' = (2 : ℝ) • z ∧
      ∀ h, h ∈ F ↔ h ∈ G ∧ ∀ i, h i = e i ∨ h i = e' i := by
  obtain ⟨c, M, hM, rfl⟩ := hF
  obtain ⟨e, he, f, hf, hef⟩ := hn
  obtain ⟨e', he', hee⟩ := hz e he
  have key : ∀ h, h ∈ {g | g ∈ G ∧ val c g = M} ↔ h ∈ G ∧ ∀ i, h i = e i ∨ h i = e' i := by
    intro h
    constructor
    · intro hh
      obtain ⟨h', -, h2⟩ := hz h hh
      exact ⟨hh.1, between (h2.trans hee.symm)⟩
    · rintro ⟨hG, hi⟩
      have h1 := opposite hi
      have h2 := hM _ (G.mul_mem (G.mul_mem he.1 (G.inv_mem hG)) he'.1)
      have h3 := hM _ hG
      have h4 : val c h + val c (e * h⁻¹ * e') = val c e + val c e' := by
        simp only [val_eq, ← sum_add_distrib, ← mul_add]
        refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
        have := congrFun (congrFun h1 i) j
        simp only [Pi.add_apply] at this
        rw [this]
      rw [he.2, he'.2] at h4
      exact ⟨hG, by linarith⟩
  refine ⟨e, e', he.1, he'.1, ?_, hee, key⟩
  by_contra hno
  push Not at hno
  apply hef
  ext i
  rcases ((key f).1 hf).2 i with h | h
  · rw [h]
  · rw [h, hno]

/-- The integer vectors `u`, constant on the cycles of `g`, for which `i ↦ g ^ (u i) i` is in `G`. -/
def Lat (G : Subgroup (Equiv.Perm Ω)) (g : Equiv.Perm Ω) : AddSubgroup (Ω → ℤ) :=
  have inv : ∀ u : Ω → ℤ, (∀ i, u (g i) = u i) → ∀ (m : ℤ) i, u ((g ^ m) i) = u i := by
    intro u hu m
    induction m using Int.induction_on with
    | zero => simp
    | succ k ih => intro i; rw [zpow_add_one, Equiv.Perm.mul_apply, ih, hu]
    | pred k ih =>
      intro i
      rw [zpow_sub_one, Equiv.Perm.mul_apply, ih, ← hu (g⁻¹ i)]; simp
  { carrier := {u | (∀ i, u (g i) = u i) ∧ ∃ k ∈ G, ∀ i, k i = (g ^ (u i)) i}
    zero_mem' := ⟨fun _ => rfl, 1, G.one_mem, fun i => by simp⟩
    add_mem' := by
      rintro u v ⟨hu, k, hk, h1⟩ ⟨hv, l, hl, h2⟩
      refine ⟨fun i => by simp [hu, hv], k * l, G.mul_mem hk hl, fun i => ?_⟩
      rw [Equiv.Perm.mul_apply, h1, h2, inv u hu, Pi.add_apply, zpow_add, Equiv.Perm.mul_apply]
    neg_mem' := by
      rintro u ⟨hu, k, hk, h1⟩
      refine ⟨fun i => by simp [hu], k⁻¹, G.inv_mem hk, fun i => ?_⟩
      rw [Equiv.Perm.inv_eq_iff_eq, h1, Pi.neg_apply, inv u hu, ← Equiv.Perm.mul_apply, ← zpow_add]
      simp }

variable {G : Subgroup (Equiv.Perm Ω)} {e e' : Equiv.Perm Ω}

lemma const_mem (he : e ∈ G) (he' : e' ∈ G) (m : ℤ) : (fun _ => m) ∈ Lat G (e⁻¹ * e') :=
  ⟨fun _ => rfl, (e⁻¹ * e') ^ m, G.zpow_mem (G.mul_mem (G.inv_mem he) he') m, fun _ => rfl⟩

/-- a vertex gives a 0/1 vector in the lattice -/
lemma of_vertex (he : e ∈ G) {h : Equiv.Perm Ω} (hG : h ∈ G)
    (hi : ∀ i, h i = e i ∨ h i = e' i) :
    ∃ x ∈ Lat G (e⁻¹ * e'), ∀ i, e i ≠ e' i → x i = if h i = e' i then 1 else 0 := by
  set k := e⁻¹ * h with hk
  set g := e⁻¹ * e' with hg
  have hki : ∀ i, k i = i ∨ k i = g i := by
    intro i
    rcases hi i with h1 | h1
    · left; simp [hk, Equiv.Perm.mul_apply, h1]
    · right; simp [hk, hg, Equiv.Perm.mul_apply, h1]
  have hfix : ∀ i, k (g i) = g i ↔ k i = i := by
    intro i
    constructor
    · intro h1
      rcases hki i with h2 | h2
      · exact h2
      · have h3 := k.injective (h1.trans h2.symm); rw [h2, h3]
    · intro h1
      obtain ⟨j, hj⟩ := k.surjective (g i)
      rcases hki j with h2 | h2
      · rw [h2] at hj; subst hj; exact h2
      · have h3 := g.injective (h2.symm.trans hj)
        subst h3
        rw [h1] at h2; rw [← h2, h1]
  refine ⟨fun i => if k i = i then 0 else 1, ⟨fun i => ?_, k, G.mul_mem (G.inv_mem he) hG, fun i => ?_⟩,
    fun i hne => ?_⟩
  · simp only [hfix]
  · by_cases h1 : k i = i
    · simp [h1]
    · simp only [ite_eq_right h1, zpow_one]; exact (hki i).resolve_left h1
  · have : k i = i ↔ h i = e i := by
      rw [hk, Equiv.Perm.mul_apply, Equiv.Perm.inv_eq_iff_eq]
    simp only [this]
    rcases hi i with h1 | h1
    · rw [ite_eq_left h1, ite_eq_right (by rw [h1]; exact hne)]
    · rw [ite_eq_right (by rw [h1]; exact hne.symm), ite_eq_left h1]

/-- a lattice vector that is 0/1 modulo `K` gives a vertex -/
lemma to_vertex (he : e ∈ G) {K : ℤ} (hK : (orderOf (e⁻¹ * e') : ℤ) ∣ K) {x : Ω → ℤ}
    (hx : x ∈ Lat G (e⁻¹ * e')) (h01 : ∀ i, e i ≠ e' i → K ∣ x i ∨ K ∣ x i - 1) :
    ∃ h ∈ G, (∀ i, h i = e i ∨ h i = e' i) ∧
      ∀ i, e i ≠ e' i → (K ∣ x i → h i ≠ e' i) ∧ (K ∣ x i - 1 → h i = e' i) := by
  obtain ⟨-, k, hk, h1⟩ := hx
  have a0 : ∀ i, K ∣ x i → (e * k) i = e i := by
    intro i h
    rw [Equiv.Perm.mul_apply, h1, orderOf_dvd_iff_zpow_eq_one.1 (hK.trans h)]; simp
  have a1 : ∀ i, K ∣ x i - 1 → (e * k) i = e' i := by
    intro i h
    have h2 := orderOf_dvd_iff_zpow_eq_one.1 (hK.trans h)
    have h3 : (e⁻¹ * e') ^ x i = e⁻¹ * e' := by
      rw [zpow_sub_one, mul_inv_eq_one] at h2; exact h2
    rw [Equiv.Perm.mul_apply, h1, h3]; simp [Equiv.Perm.mul_apply]
  refine ⟨e * k, G.mul_mem he hk, fun i => ?_, fun i hne => ⟨fun h => ?_, a1 i⟩⟩
  · by_cases hne : e i = e' i
    · left
      have : (e⁻¹ * e') i = i := by
        rw [Equiv.Perm.mul_apply, Equiv.Perm.inv_eq_iff_eq]; exact hne.symm
      rw [Equiv.Perm.mul_apply, h1, Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self this]
    · exact (h01 i hne).imp (a0 i) (a1 i)
  · rw [a0 i h]; exact hne

end one

/-! ### The group for the free sum -/

/-- translation by `w i` in the `i`-th copy of `ZMod M` -/
def tr {I : Type} {M : ℕ} (w : I → ZMod M) : Equiv.Perm (I × ZMod M) where
  toFun p := (p.1, p.2 + w p.1)
  invFun p := (p.1, p.2 - w p.1)
  left_inv p := by simp
  right_inv p := by simp

lemma tr_apply {I : Type} {M : ℕ} (w : I → ZMod M) (p) : tr w p = (p.1, p.2 + w p.1) := rfl
lemma tr_mul {I : Type} {M : ℕ} (w w' : I → ZMod M) : tr w * tr w' = tr (w + w') := by
  ext p
  · simp [tr_apply, Equiv.Perm.mul_apply]
  · simp only [tr_apply, Equiv.Perm.mul_apply, Pi.add_apply]; ring
lemma tr_zero {I : Type} {M : ℕ} : tr (0 : I → ZMod M) = 1 := by
  ext p <;> simp [tr_apply]

lemma entry_aux {Ω : Type} [DecidableEq Ω] {a b h : Ω} (j : Ω) (hab : a ≠ b) (hh : h = a ∨ h = b) :
    (if j = b then (1 : ℝ) else if j = a then -1 else 0) *
      ((if h = b then 1 else 0) - ((if a = b then 1 else 0) + 1) / 2) =
    (if h = j then 1 else 0) - ((if a = j then 1 else 0) + (if b = j then 1 else 0)) / 2 := by
  rcases hh with rfl | rfl
  · by_cases j1 : j = h
    · subst j1; simp [hab, hab.symm] <;> norm_num
    · by_cases j2 : j = b
      · subst j2; simp [hab] <;> norm_num
      · simp [j1, j2, Ne.symm j1, Ne.symm j2]
  · by_cases j1 : j = h
    · subst j1; simp [hab] <;> norm_num
    · by_cases j2 : j = a
      · subst j2; simp [hab, hab.symm] <;> norm_num
      · simp [j1, j2, Ne.symm j1, Ne.symm j2]

section two
variable {Ω₁ Ω₂ : Type} [Fintype Ω₁] [DecidableEq Ω₁] [Fintype Ω₂] [DecidableEq Ω₂]
variable (e₁ e₁' : Equiv.Perm Ω₁) (e₂ e₂' : Equiv.Perm Ω₂)

/-- one cycle for every moved point of each kind and every sign -/
abbrev Ix := {i // e₁ i ≠ e₁' i} × {i // e₂ i ≠ e₂' i} × Bool

variable {e₁ e₁' e₂ e₂'}

/-- `u_c + v_d` for the sign `+`, `u_c + b - v_d` for the sign `-` -/
def W (u : Ω₁ → ℤ) (v : Ω₂ → ℤ) (b : ℤ) (i : Ix e₁ e₁' e₂ e₂') : ℤ :=
  if i.2.2 then u i.1 + v i.2.1 else u i.1 + b - v i.2.1

def Hgrp (L₁ : AddSubgroup (Ω₁ → ℤ)) (L₂ : AddSubgroup (Ω₂ → ℤ)) (M : ℕ) :
    Subgroup (Equiv.Perm (Ix e₁ e₁' e₂ e₂' × ZMod M)) where
  carrier := {σ | ∃ u ∈ L₁, ∃ v ∈ L₂, ∃ b : ℤ, σ = tr fun i => (W u v b i : ZMod M)}
  one_mem' := ⟨0, L₁.zero_mem, 0, L₂.zero_mem, 0, by
    rw [← tr_zero]; congr 1; ext i; simp [W]⟩
  mul_mem' := by
    rintro _ _ ⟨u, hu, v, hv, b, rfl⟩ ⟨u', hu', v', hv', b', rfl⟩
    refine ⟨u + u', L₁.add_mem hu hu', v + v', L₂.add_mem hv hv', b + b', ?_⟩
    rw [tr_mul]; congr 1; ext i
    simp only [W, Pi.add_apply]; split_ifs <;> push_cast <;> ring
  inv_mem' := by
    rintro _ ⟨u, hu, v, hv, b, rfl⟩
    refine ⟨-u, L₁.neg_mem hu, -v, L₂.neg_mem hv, -b, ?_⟩
    rw [inv_eq_iff_mul_eq_one, tr_mul, ← tr_zero]; congr 1; ext i
    simp only [W, Pi.add_apply, Pi.neg_apply, Pi.zero_apply]; split_ifs <;> push_cast <;> ring

/-- the exponent vector of a vertex of the first face -/
def xv (M : ℕ) (h : Equiv.Perm Ω₁) (i : Ix e₁ e₁' e₂ e₂') : ZMod M := if h i.1 = e₁' i.1 then 1 else 0
/-- the exponent vector of a vertex of the second face -/
def yv (M : ℕ) (h : Equiv.Perm Ω₂) (i : Ix e₁ e₁' e₂ e₂') : ZMod M :=
  if i.2.2 then (if h i.2.1 = e₂' i.2.1 then 1 else 0) else (if h i.2.1 = e₂' i.2.1 then 0 else 1)

/-- The vertices of the face of `P(H)` cut out by "each cycle is moved by 0 or 1". -/
lemma face_H {I : Type} [Fintype I] [DecidableEq I] {M : ℕ} [NeZero M]
    (H : Subgroup (Equiv.Perm (I × ZMod M))) :
    IsFace H {σ | σ ∈ H ∧ ∀ p, σ p = p ∨ σ p = (p.1, p.2 + 1)} := by
  refine ⟨fun p q => if q = p ∨ q = (p.1, p.2 + 1) then 0 else -1, 0, fun g _ => ?_, ?_⟩
  · exact sum_nonpos fun i _ => by dsimp only; split_ifs <;> norm_num
  · ext g
    simp only [Set.mem_ofPred_eq, val]
    refine and_congr_right fun _ => ?_
    rw [sum_eq_zero_iff_of_nonpos fun i _ => by split_ifs <;> norm_num]
    constructor
    · intro h p _; rw [ite_eq_left (h p)]
    · intro h p
      by_contra h3
      have := h p (mem_univ _)
      rw [ite_eq_right h3] at this; norm_num at this

/-- the vertices of the free sum of the polytopes with vertices `mat g - z` -/
def freeSumVertices (F₁ : Set (Equiv.Perm Ω₁)) (z₁ : Ω₁ → Ω₁ → ℝ) (F₂ : Set (Equiv.Perm Ω₂))
    (z₂ : Ω₂ → Ω₂ → ℝ) : Set ((Ω₁ → Ω₁ → ℝ) × (Ω₂ → Ω₂ → ℝ)) :=
  (fun g => (mat g - z₁, 0)) '' F₁ ∪ (fun g => (0, mat g - z₂)) '' F₂

/-- **Conjecture 5.6 is true.** Let `F₁`, `F₂` be centrally symmetric faces, not single points, of
permutation polytopes, with centres `z₁`, `z₂`. Then there is a face `S` of a permutation polytope
`P(H)` and an affine map `p ↦ T p + w`, injective on the linear span of the free sum of `F₁` and `F₂`
(it has the linear left inverse `T'` there), that maps the vertices of the free sum onto those of `S`. -/
theorem free_sum (G₁ : Subgroup (Equiv.Perm Ω₁)) (G₂ : Subgroup (Equiv.Perm Ω₂))
    (F₁ : Set (Equiv.Perm Ω₁)) (F₂ : Set (Equiv.Perm Ω₂)) (z₁ : Ω₁ → Ω₁ → ℝ) (z₂ : Ω₂ → Ω₂ → ℝ)
    (h₁ : IsFace G₁ F₁) (h₂ : IsFace G₂ F₂) (c₁ : CentrallySymmetric F₁ z₁)
    (c₂ : CentrallySymmetric F₂ z₂) (n₁ : F₁.Nontrivial) (n₂ : F₂.Nontrivial) :
    ∃ (Ω : Type) (_ : Fintype Ω) (_ : DecidableEq Ω) (H : Subgroup (Equiv.Perm Ω))
      (S : Set (Equiv.Perm Ω)) (T : (Ω₁ → Ω₁ → ℝ) × (Ω₂ → Ω₂ → ℝ) →ₗ[ℝ] (Ω → Ω → ℝ))
      (T' : (Ω → Ω → ℝ) →ₗ[ℝ] (Ω₁ → Ω₁ → ℝ) × (Ω₂ → Ω₂ → ℝ)) (w : Ω → Ω → ℝ),
      IsFace H S ∧ mat '' S = (fun p => T p + w) '' freeSumVertices F₁ z₁ F₂ z₂ ∧
      ∀ p ∈ Submodule.span ℝ (freeSumVertices F₁ z₁ F₂ z₂), T' (T p) = p := by
  obtain ⟨e₁, e₁', he₁, he₁', ⟨i₁, hi₁⟩, hz₁, hF₁⟩ := describe h₁ c₁ n₁
  obtain ⟨e₂, e₂', he₂, he₂', ⟨i₂, hi₂⟩, hz₂, hF₂⟩ := describe h₂ c₂ n₂
  let K : ℕ := orderOf (e₁⁻¹ * e₁') * orderOf (e₂⁻¹ * e₂')
  have K1 : ((orderOf (e₁⁻¹ * e₁') : ℕ) : ℤ) ∣ (K : ℤ) := by exact_mod_cast Dvd.intro _ rfl
  have K2 : ((orderOf (e₂⁻¹ * e₂') : ℕ) : ℤ) ∣ (K : ℤ) := by exact_mod_cast Dvd.intro_left _ rfl
  have K0 : 0 < K := Nat.mul_pos (orderOf_pos _) (orderOf_pos _)
  have K3 : 2 ≤ K := by
    have h1 : orderOf (e₁⁻¹ * e₁') ≠ 1 := by
      rw [Ne, orderOf_eq_one_iff, inv_mul_eq_one]; rintro rfl; exact hi₁ rfl
    have h2 := orderOf_pos (e₁⁻¹ * e₁')
    calc 2 ≤ orderOf (e₁⁻¹ * e₁') := by omega
      _ ≤ K := Nat.le_mul_of_pos_right _ (orderOf_pos _)
  let M : ℕ := 2 * K
  have : NeZero M := ⟨by omega⟩
  have : Fact (1 < M) := ⟨by omega⟩
  let I := Ix e₁ e₁' e₂ e₂'
  let H : Subgroup (Equiv.Perm (I × ZMod M)) := Hgrp (Lat G₁ (e₁⁻¹ * e₁')) (Lat G₂ (e₂⁻¹ * e₂')) M
  let S : Set (Equiv.Perm (I × ZMod M)) := {σ | σ ∈ H ∧ ∀ p, σ p = p ∨ σ p = (p.1, p.2 + 1)}
  -- the vertices of the face
  have mem1 : ∀ h ∈ F₁, tr (xv M h) ∈ S := by
    intro h hh
    obtain ⟨hG, hb⟩ := (hF₁ h).1 hh
    obtain ⟨x, hx, hx'⟩ := of_vertex he₁ hG hb
    refine ⟨⟨x, hx, 0, AddSubgroup.zero_mem _, 0, ?_⟩, fun p => ?_⟩
    · congr 1; ext i
      have := hx' i.1 i.1.2
      simp only [xv, W, Pi.zero_apply, add_zero, sub_zero, ite_self, this]
      split_ifs <;> simp
    · rw [tr_apply, xv]; split_ifs
      · right; rfl
      · left; rw [add_zero]
  have mem2 : ∀ h ∈ F₂, tr (yv M h) ∈ S := by
    intro h hh
    obtain ⟨hG, hb⟩ := (hF₂ h).1 hh
    obtain ⟨x, hx, hx'⟩ := of_vertex he₂ hG hb
    refine ⟨⟨0, AddSubgroup.zero_mem _, x, hx, 1, ?_⟩, fun p => ?_⟩
    · congr 1; ext i
      have := hx' i.2.1 i.2.1.2
      simp only [yv, W, Pi.zero_apply, zero_add, this]
      split_ifs <;> simp
    · rw [tr_apply, yv]; split_ifs
      · right; rfl
      · left; rw [add_zero]
      · left; rw [add_zero]
      · right; rfl
  have mem3 : ∀ σ ∈ S, (∃ h ∈ F₁, σ = tr (xv M h)) ∨ ∃ h ∈ F₂, σ = tr (yv M h) := by
    rintro _ ⟨⟨u, hu, v, hv, b, rfl⟩, hp⟩
    have h01 : ∀ i : I, (∃ q : ℤ, W u v b i = 2 * ((K : ℤ) * q)) ∨
        ∃ q : ℤ, W u v b i = 2 * ((K : ℤ) * q) + 1 := by
      intro i
      rcases hp (i, 0) with h | h
      · left
        have h1 := congrArg Prod.snd h
        simp only [tr_apply, zero_add] at h1
        obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h1
        exact ⟨q, by rw [hq]; push_cast [M]; ring⟩
      · right
        have h1 := congrArg Prod.snd h
        simp only [tr_apply, zero_add] at h1
        have h2 : ((W u v b i - 1 : ℤ) : ZMod M) = 0 := by push_cast; rw [h1, sub_self]
        obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h2
        exact ⟨q, by rw [← sub_eq_iff_eq_add, hq]; push_cast [M]; ring⟩
    have hc : ∀ (q : ℤ), ((2 * ((K : ℤ) * q) : ℤ) : ZMod M) = 0 := by
      intro q
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; exact ⟨q, by push_cast [M]; ring⟩
    have hKn : ∀ q : ℤ, ∃ r : ℤ, (K : ℤ) * q = r := fun q => ⟨_, rfl⟩
    rcases Int.even_or_odd' b with ⟨b', hb | hb⟩
    · left
      have hx : u + (fun _ => b') ∈ Lat G₁ (e₁⁻¹ * e₁') :=
        AddSubgroup.add_mem _ hu (const_mem he₁ he₁' b')
      have key : ∀ (c : {i // e₁ i ≠ e₁' i}) (d : {i // e₂ i ≠ e₂' i}),
          ((K : ℤ) ∣ u c + b' ∧ ((W u v b (c, d, true) : ℤ) : ZMod M) = 0 ∧
            ((W u v b (c, d, false) : ℤ) : ZMod M) = 0) ∨
          ((K : ℤ) ∣ u c + b' - 1 ∧ ((W u v b (c, d, true) : ℤ) : ZMod M) = 1 ∧
            ((W u v b (c, d, false) : ℤ) : ZMod M) = 1) := by
        intro c d
        have hs : W u v b (c, d, true) + W u v b (c, d, false) = 2 * (u c + b') := by
          simp only [W, ite_true, Bool.false_eq_true, ite_false, hb]; ring
        rcases h01 (c, d, true) with ⟨q, hq⟩ | ⟨q, hq⟩ <;>
          rcases h01 (c, d, false) with ⟨r, hr⟩ | ⟨r, hr⟩
        · left; refine ⟨⟨q + r, ?_⟩, by rw [hq, hc], by rw [hr, hc]⟩
          rw [mul_add]; omega
        · omega
        · omega
        · right; refine ⟨⟨q + r, ?_⟩, by rw [hq, Int.cast_add, hc]; simp, by rw [hr, Int.cast_add, hc]; simp⟩
          rw [mul_add]; omega
      obtain ⟨h, hG, hb1, hb2⟩ := to_vertex he₁ K1 hx fun i hi =>
        (key ⟨i, hi⟩ ⟨i₂, hi₂⟩).imp (fun h => h.1) (fun h => h.1)
      refine ⟨h, (hF₁ h).2 ⟨hG, hb1⟩, ?_⟩
      congr 1; ext ⟨c, d, s⟩
      rcases key c d with ⟨k1, k2, k3⟩ | ⟨k1, k2, k3⟩
      · rw [xv, ite_eq_right ((hb2 c c.2).1 k1)]; cases s <;> assumption
      · rw [xv, ite_eq_left ((hb2 c c.2).2 k1)]; cases s <;> assumption
    · right
      have hx : v + (fun _ => -b') ∈ Lat G₂ (e₂⁻¹ * e₂') :=
        AddSubgroup.add_mem _ hv (const_mem he₂ he₂' (-b'))
      have key : ∀ (c : {i // e₁ i ≠ e₁' i}) (d : {i // e₂ i ≠ e₂' i}),
          ((K : ℤ) ∣ v d + -b' ∧ ((W u v b (c, d, true) : ℤ) : ZMod M) = 0 ∧
            ((W u v b (c, d, false) : ℤ) : ZMod M) = 1) ∨
          ((K : ℤ) ∣ v d + -b' - 1 ∧ ((W u v b (c, d, true) : ℤ) : ZMod M) = 1 ∧
            ((W u v b (c, d, false) : ℤ) : ZMod M) = 0) := by
        intro c d
        have hs : W u v b (c, d, true) - W u v b (c, d, false) = 2 * (v d + -b') - 1 := by
          simp only [W, ite_true, Bool.false_eq_true, ite_false, hb]; ring
        rcases h01 (c, d, true) with ⟨q, hq⟩ | ⟨q, hq⟩ <;>
          rcases h01 (c, d, false) with ⟨r, hr⟩ | ⟨r, hr⟩
        · omega
        · left; refine ⟨⟨q - r, ?_⟩, by rw [hq, hc], by rw [hr, Int.cast_add, hc]; simp⟩
          rw [mul_sub]; omega
        · right; refine ⟨⟨q - r, ?_⟩, by rw [hq, Int.cast_add, hc]; simp, by rw [hr, hc]⟩
          rw [mul_sub]; omega
        · omega
      obtain ⟨h, hG, hb1, hb2⟩ := to_vertex he₂ K2 hx fun i hi =>
        (key ⟨i₁, hi₁⟩ ⟨i, hi⟩).imp (fun h => h.1) (fun h => h.1)
      refine ⟨h, (hF₂ h).2 ⟨hG, hb1⟩, ?_⟩
      congr 1; ext ⟨c, d, s⟩
      rcases key c d with ⟨k1, k2, k3⟩ | ⟨k1, k2, k3⟩
      · have := (hb2 d d.2).1 k1
        cases s
        · simpa [yv, this] using k3
        · simpa [yv, this] using k2
      · have := (hb2 d d.2).2 k1
        cases s
        · simpa [yv, this] using k3
        · simpa [yv, this] using k2
  -- the affine map
  let T : (Ω₁ → Ω₁ → ℝ) × (Ω₂ → Ω₂ → ℝ) →ₗ[ℝ] (I × ZMod M → I × ZMod M → ℝ) :=
    { toFun := fun A p q => (if q = (p.1, p.2 + 1) then 1 else if q = p then -1 else 0) *
        (A.1 p.1.1 (e₁' p.1.1) + (if p.1.2.2 then 1 else -1) * A.2 p.1.2.1 (e₂' p.1.2.1))
      map_add' := by intro A B; ext p q; simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]; ring
      map_smul' := by
        intro r A; ext p q
        simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  let w : I × ZMod M → I × ZMod M → ℝ := fun p q => if q = (p.1, p.2 + 1) ∨ q = p then 1 / 2 else 0
  let c₀ : {i // e₁ i ≠ e₁' i} := ⟨i₁, hi₁⟩
  let d₀ : {i // e₂ i ≠ e₂' i} := ⟨i₂, hi₂⟩
  let D : (I × ZMod M → I × ZMod M → ℝ) → I → ℝ := fun B i => B (i, 0) (i, 0 + 1)
  let T' : (I × ZMod M → I × ZMod M → ℝ) →ₗ[ℝ] (Ω₁ → Ω₁ → ℝ) × (Ω₂ → Ω₂ → ℝ) :=
    { toFun := fun B =>
        (fun i j => if h : e₁ i ≠ e₁' i then (if j = e₁' i then 1 else if j = e₁ i then -1 else 0) *
            ((D B (⟨i, h⟩, d₀, true) + D B (⟨i, h⟩, d₀, false)) / 2) else 0,
         fun i j => if h : e₂ i ≠ e₂' i then (if j = e₂' i then 1 else if j = e₂ i then -1 else 0) *
            ((D B (c₀, ⟨i, h⟩, true) - D B (c₀, ⟨i, h⟩, false)) / 2) else 0)
      map_add' := by
        intro A B; ext i j
        · simp only [D, Prod.fst_add, Pi.add_apply]; split_ifs <;> ring
        · simp only [D, Prod.snd_add, Pi.add_apply]; split_ifs <;> ring
      map_smul' := by
        intro r A; ext i j
        · simp only [D, Prod.smul_fst, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
          split_ifs <;> ring
        · simp only [D, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
          split_ifs <;> ring }
  have ent1 : ∀ i j, z₁ i j = ((if e₁ i = j then 1 else 0) + (if e₁' i = j then 1 else 0)) / 2 := by
    intro i j
    have := congrFun (congrFun hz₁ i) j
    simp only [Pi.add_apply, mat, Pi.smul_apply, smul_eq_mul] at this
    linarith
  have ent2 : ∀ i j, z₂ i j = ((if e₂ i = j then 1 else 0) + (if e₂' i = j then 1 else 0)) / 2 := by
    intro i j
    have := congrFun (congrFun hz₂ i) j
    simp only [Pi.add_apply, mat, Pi.smul_apply, smul_eq_mul] at this
    linarith
  have ne1 : ∀ a : ZMod M, a + 1 ≠ a := by simp
  -- images of the vertices
  have im1 : ∀ h ∈ F₁, T (mat h - z₁, 0) + w = mat (tr (xv M h)) := by
    intro h _
    ext ⟨i, a⟩ q
    have hne := i.1.2
    have hz : z₁ i.1 (e₁' i.1) = 1 / 2 := by rw [ent1, ite_eq_right hne]; norm_num
    simp only [T, w, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.sub_apply, Pi.zero_apply, hz,
      mat, tr_apply, xv]
    by_cases hh : h i.1 = e₁' i.1
    · simp only [hh, ite_true]
      by_cases q1 : q = (i, a + 1)
      · subst q1; norm_num
      · by_cases q2 : q = (i, a)
        · subst q2; norm_num
        · simp [q1, q2, Ne.symm q1]
    · simp only [hh, ite_false, add_zero]
      by_cases q1 : q = (i, a + 1)
      · subst q1; norm_num
      · by_cases q2 : q = (i, a)
        · subst q2; norm_num
        · simp [q1, q2, Ne.symm q2]
  have im2 : ∀ h ∈ F₂, T (0, mat h - z₂) + w = mat (tr (yv M h)) := by
    intro h _
    ext ⟨⟨c, d, s⟩, a⟩ q
    have hne := d.2
    have hz : z₂ d (e₂' d) = 1 / 2 := by rw [ent2, ite_eq_right hne]; norm_num
    simp only [T, w, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.sub_apply, Pi.zero_apply, hz,
      mat, tr_apply, yv]
    by_cases q1 : q = ((c, d, s), a + 1)
    · subst q1
      by_cases hh : h d = e₂' d <;> cases s <;> simp [hh] <;> norm_num
    · by_cases q2 : q = ((c, d, s), a)
      · subst q2
        by_cases hh : h d = e₂' d <;> cases s <;> simp [hh] <;> norm_num
      · by_cases hh : h d = e₂' d <;> cases s <;> simp [hh, q1, q2, Ne.symm q1, Ne.symm q2]
  refine ⟨I × ZMod M, inferInstance, inferInstance, H, S, T, T', w, face_H H, ?_, ?_⟩
  · ext B
    constructor
    · rintro ⟨σ, hσ, rfl⟩
      rcases mem3 σ hσ with ⟨h, hh, rfl⟩ | ⟨h, hh, rfl⟩
      · exact ⟨_, .inl ⟨h, hh, rfl⟩, im1 h hh⟩
      · exact ⟨_, .inr ⟨h, hh, rfl⟩, im2 h hh⟩
    · rintro ⟨_, ⟨h, hh, rfl⟩ | ⟨h, hh, rfl⟩, rfl⟩
      · exact ⟨_, mem1 h hh, (im1 h hh).symm⟩
      · exact ⟨_, mem2 h hh, (im2 h hh).symm⟩
  · intro p hp
    have hE : Set.EqOn (T'.comp T)
        (LinearMap.id : (Ω₁ → Ω₁ → ℝ) × (Ω₂ → Ω₂ → ℝ) →ₗ[ℝ] _)
        (Submodule.span ℝ (freeSumVertices F₁ z₁ F₂ z₂) : Set _) := by
      apply LinearMap.eqOn_span'
      rintro _ (⟨h, hh, rfl⟩ | ⟨h, hh, rfl⟩)
      · obtain ⟨-, hb⟩ := (hF₁ h).1 hh
        ext i j
        · simp only [T, T', D, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply,
            Pi.zero_apply, eq_self, ite_true, Bool.false_eq_true, ite_false, LinearMap.id_apply, ent1, mat]
          by_cases hne : e₁ i = e₁' i
          · have : h i = e₁ i := (hb i).elim id fun h' => h'.trans hne.symm
            simp [hne, this]
          · rw [dite_eq_left hne]
            linear_combination entry_aux j hne (hb i)
        · simp [T, T', D]
      · obtain ⟨-, hb⟩ := (hF₂ h).1 hh
        ext i j
        · simp [T, T', D]
        · simp only [T, T', D, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply,
            Pi.zero_apply, eq_self, ite_true, Bool.false_eq_true, ite_false, LinearMap.id_apply, ent2, mat]
          by_cases hne : e₂ i = e₂' i
          · have : h i = e₂ i := (hb i).elim id fun h' => h'.trans hne.symm
            simp [hne, this]
          · rw [dite_eq_left hne]
            linear_combination entry_aux j hne (hb i)
    exact hE hp

end two



/-- the hypotheses of `free_sum` are satisfiable: the segment P(S_2) -/
theorem sanity_segment : ∃ (F : Set (Equiv.Perm (Fin 2))) (z : Fin 2 → Fin 2 → ℝ),
    IsFace ⊤ F ∧ CentrallySymmetric F z ∧ F.Nontrivial := by
  refine ⟨Set.univ, fun _ _ => 1/2, ⟨fun _ _ => 0, 0, fun g _ => by simp [val], by ext g; simp [val]⟩, ?_,
    ⟨1, trivial, Equiv.swap 0 1, trivial, by decide⟩⟩
  intro g _
  refine ⟨g * Equiv.swap 0 1, trivial, ?_⟩
  have h : ∀ (g : Equiv.Perm (Fin 2)) (i j : Fin 2), (g i = j ∧ (g * Equiv.swap 0 1 : Equiv.Perm (Fin 2)) i ≠ j) ∨
      (g i ≠ j ∧ (g * Equiv.swap 0 1 : Equiv.Perm (Fin 2)) i = j) := by decide
  ext i j
  simp only [Pi.add_apply, mat, Pi.smul_apply, smul_eq_mul]
  rcases h g i j with ⟨a, b⟩ | ⟨a, b⟩
  · rw [if_pos a, if_neg b]; norm_num
  · rw [if_neg a, if_pos b]; norm_num
end FreeSum
#print axioms FreeSum.sanity_segment
