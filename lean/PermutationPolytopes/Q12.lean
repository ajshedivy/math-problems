import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic

/-!
# Conjecture 4.4 of "On permutation polytopes" is true

Source: B. Baumeister, C. Haase, B. Nill, A. Paffenholz, *On permutation polytopes*, Adv. Math. 222
(2009), arXiv:0709.1615, Conjecture 4.4: no four-dimensional face of a permutation polytope has the
combinatorial type of `Q₁` or `Q₂` (Table 2 of the paper).

A polytope is described by its vertices; a face by the set of vertices on it.
-/

open Finset

namespace PermFaces

variable {n : ℕ}

/-- The value of the linear functional with coefficient matrix `c` at the permutation matrix of `g`. -/
def val (c : Fin n → Fin n → ℝ) (g : Equiv.Perm (Fin n)) : ℝ := ∑ i, c i (g i)

/-- `S` is the vertex set of a face (possibly empty or everything) of the permutation polytope `P(G)`:
the vertices at which some valid linear inequality is tight. -/
def IsFace (G : Subgroup (Equiv.Perm (Fin n))) (S : Set (Equiv.Perm (Fin n))) : Prop :=
  ∃ (c : Fin n → Fin n → ℝ) (M : ℝ), (∀ g ∈ G, val c g ≤ M) ∧ S = {g | g ∈ G ∧ val c g = M}

/-- In a polytope with vertices `Fin m` and the given facets, `A` is the vertex set of a face iff it
contains every vertex that lies on all facets containing `A`. (For `A = univ` this holds too.) -/
def Closed {m : ℕ} (facets : List (Finset (Fin m))) (A : Finset (Fin m)) : Prop :=
  ∀ v, (∀ F ∈ facets, A ⊆ F → v ∈ F) → v ∈ A
instance {m : ℕ} (facets : List (Finset (Fin m))) (A) : Decidable (Closed facets A) := by
  unfold Closed; infer_instance

/-- Some permutation polytope has a face with the combinatorial type given by the facet list. -/
def Realizable {m : ℕ} (facets : List (Finset (Fin m))) : Prop :=
  ∃ (n : ℕ) (G : Subgroup (Equiv.Perm (Fin n))) (φ : Fin m → Equiv.Perm (Fin n)),
    Function.Injective φ ∧ ∀ A : Finset (Fin m), IsFace G (φ '' A) ↔ Closed facets A

/-- If `{y, z}` is an edge and `x` agrees at every point with `y` or `z`, then `x` is `y` or `z`. -/
lemma edge {G : Subgroup (Equiv.Perm (Fin n))} {x y z : Equiv.Perm (Fin n)} (hx : x ∈ G)
    (hy : y ∈ G) (hz : z ∈ G) (hE : IsFace G {y, z}) (h : ∀ i, x i = y i ∨ x i = z i) :
    x = y ∨ x = z := by
  obtain ⟨c, M, hM, hS⟩ := hE
  have vy : val c y = M := (hS ▸ (by simp : y ∈ ({y, z} : Set _)) : y ∈ {g | _}).2
  have vz : val c z = M := (hS ▸ (by simp : z ∈ ({y, z} : Set _)) : z ∈ {g | _}).2
  have hx' : y * x⁻¹ * z ∈ G := G.mul_mem (G.mul_mem hy (G.inv_mem hx)) hz
  have key : ∀ i, c i (x i) + c i ((y * x⁻¹ * z) i) = c i (y i) + c i (z i) := by
    intro i
    by_cases h1 : x i = z i
    · have : (y * x⁻¹ * z) i = y i := by simp [Equiv.Perm.mul_apply, ← h1]
      rw [this, h1, add_comm]
    · have h2 := (h i).resolve_right h1
      have : (y * x⁻¹ * z) i = z i := by
        simp only [Equiv.Perm.mul_apply]
        have hp : x (x⁻¹ (z i)) = z i := by simp
        rcases h (x⁻¹ (z i)) with h3 | h3
        · rw [← h3, hp]
        · rw [hp] at h3
          have h4 := z.injective h3
          exact absurd (by rw [← hp, ← h4]) h1
      rw [this, h2]
  have hsum : val c x + val c (y * x⁻¹ * z) = val c y + val c z := by
    simp only [val, ← sum_add_distrib]; exact sum_congr rfl fun i _ => key i
  have := hM _ hx'
  have := hM _ hx
  have hxS : x ∈ ({y, z} : Set (Equiv.Perm (Fin n))) := by
    rw [hS]; exact ⟨hx, by linarith⟩
  simpa using hxS

/-- the coordinate `(i, j)` as a functional -/
def co (i j : Fin n) : Fin n → Fin n → ℝ := fun a b => if a = i ∧ b = j then 1 else 0
lemma val_co (i j : Fin n) (g : Equiv.Perm (Fin n)) : val (co i j) g = if g i = j then 1 else 0 := by
  rw [val, sum_eq_single i]
  · simp [co]
  · intro b _ hb; simp [co, hb]
  · simp
lemma val_add (c d : Fin n → Fin n → ℝ) (g) : val (fun a b => c a b + d a b) g = val c g + val d g := by
  simp [val, sum_add_distrib]
lemma val_sub (c d : Fin n → Fin n → ℝ) (g) : val (fun a b => c a b - d a b) g = val c g - val d g := by
  simp [val, sum_sub_distrib]

/-- Separation: if `p q` is an edge and `r` another vertex, some split of the vertices into two
complementary faces separates `r` from `p` and `q`. -/
theorem separation {m : ℕ} {facets : List (Finset (Fin m))} (hR : Realizable facets)
    {p q r : Fin m} (hpq : Closed facets {p, q}) (hu : Closed facets univ) (hp : r ≠ p) (hq : r ≠ q) :
    ∃ K : Finset (Fin m), Closed facets K ∧ Closed facets Kᶜ ∧ r ∈ K ∧ p ∉ K ∧ q ∉ K := by
  classical
  obtain ⟨n, G, φ, hφ, hF⟩ := hR
  obtain ⟨c, M, hM, hS⟩ := (hF univ).2 hu
  have mem : ∀ g, (∃ v, φ v = g) ↔ g ∈ G ∧ val c g = M := by
    intro g
    have := Set.ext_iff.1 hS g
    simpa using this
  have inG : ∀ v, φ v ∈ G := fun v => ((mem _).1 ⟨v, rfl⟩).1
  have hE : IsFace G {φ p, φ q} := by
    have := (hF {p, q}).2 hpq
    simpa [Set.image_insert_eq] using this
  have hsep : ∃ i, φ r i ≠ φ p i ∧ φ r i ≠ φ q i := by
    by_contra hno
    push Not at hno
    have := edge (inG r) (inG p) (inG q) hE fun i => by
      by_cases h : φ r i = φ p i
      · exact .inl h
      · exact .inr (hno i h)
    rcases this with h | h
    · exact hp (hφ h)
    · exact hq (hφ h)
  obtain ⟨i, hi1, hi2⟩ := hsep
  refine ⟨univ.filter fun v => φ v i = φ r i, (hF _).1 ?_, (hF _).1 ?_, by simp, by simpa using hi1.symm,
    by simpa using hi2.symm⟩
  · refine ⟨fun a b => c a b + co i (φ r i) a b, M + 1, fun g hg => ?_, ?_⟩
    · rw [val_add, val_co]; have := hM g hg; split_ifs <;> linarith
    · ext g
      simp only [Set.mem_image, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, val_add, val_co]
      constructor
      · rintro ⟨v, hv, rfl⟩
        have := (mem _).1 ⟨v, rfl⟩
        exact ⟨this.1, by rw [this.2, ite_eq_left hv]⟩
      · rintro ⟨hg, hv⟩
        have h1 := hM g hg
        by_cases h2 : g i = φ r i
        · rw [ite_eq_left h2] at hv
          obtain ⟨v, rfl⟩ := (mem g).2 ⟨hg, by linarith⟩
          exact ⟨v, h2, rfl⟩
        · rw [ite_eq_right h2] at hv; exfalso; linarith
  · refine ⟨fun a b => c a b - co i (φ r i) a b, M, fun g hg => ?_, ?_⟩
    · rw [val_sub, val_co]; have := hM g hg; split_ifs <;> linarith
    · ext g
      simp only [Set.mem_image, coe_compl, coe_filter, mem_univ, true_and, Set.mem_compl_iff,
        Set.mem_ofPred_eq, val_sub, val_co]
      constructor
      · rintro ⟨v, hv, rfl⟩
        have := (mem _).1 ⟨v, rfl⟩
        exact ⟨this.1, by rw [this.2, ite_eq_right hv, sub_zero]⟩
      · rintro ⟨hg, hv⟩
        have h1 := hM g hg
        by_cases h2 : g i = φ r i
        · rw [ite_eq_left h2] at hv; exfalso; linarith
        · rw [ite_eq_right h2] at hv
          obtain ⟨v, rfl⟩ := (mem g).2 ⟨hg, by linarith⟩
          exact ⟨v, h2, rfl⟩

/-- the facets of `Q₁` -/
def Q1 : List (Finset (Fin 7)) := [{0,1,2,3,4}, {1,2,3,4,5}, {0,1,2,5}, {1,3,5,6}, {0,1,3,6}, {0,1,5,6},
  {0,2,5,6}, {2,4,5,6}, {0,2,4,6}, {3,4,5,6}, {0,3,4,6}]

/-- the facets of `Q₂` -/
def Q2 : List (Finset (Fin 8)) := [{0,1,2,3,4,5}, {2,4,5,6}, {1,3,5,6}, {1,2,5,6}, {0,1,2,6}, {0,1,3,7},
  {0,1,6,7}, {0,2,6,7}, {0,2,4,7}, {0,3,4,7}, {2,4,6,7}, {1,3,6,7}, {3,5,6,7}, {4,5,6,7}, {3,4,5,7}]

theorem Q1_not_realizable : ¬ Realizable Q1 := by
  intro h
  obtain ⟨K, h1, h2, h3, h4, h5⟩ := separation h (p := 1) (q := 6) (r := 3) (by decide +kernel)
    (by decide +kernel) (by decide) (by decide)
  exact (by decide +kernel : ∀ K : Finset (Fin 7), ¬ (3 ∈ K ∧ 1 ∉ K ∧ 6 ∉ K ∧ Closed Q1 K ∧
    Closed Q1 Kᶜ)) K ⟨h3, h4, h5, h1, h2⟩

theorem Q2_not_realizable : ¬ Realizable Q2 := by
  intro h
  obtain ⟨K, h1, h2, h3, h4, h5⟩ := separation h (p := 0) (q := 6) (r := 1) (by decide +kernel)
    (by decide +kernel) (by decide) (by decide)
  exact (by decide +kernel : ∀ K : Finset (Fin 8), ¬ (1 ∈ K ∧ 0 ∉ K ∧ 6 ∉ K ∧ Closed Q2 K ∧
    Closed Q2 Kᶜ)) K ⟨h3, h4, h5, h1, h2⟩

/-- The definition is not empty: a segment is realizable. -/
theorem segment_realizable : Realizable ([{0}, {1}] : List (Finset (Fin 2))) := by
  have hall : ∀ g : Equiv.Perm (Fin 2), g = 1 ∨ g = Equiv.swap 0 1 := by decide
  have h01 : (Equiv.swap 0 1 : Equiv.Perm (Fin 2)) 0 = 1 := by decide
  refine ⟨2, ⊤, ![1, Equiv.swap 0 1], by decide, fun A => ?_⟩
  refine iff_of_true ?_ ((by decide : ∀ A : Finset (Fin 2), Closed [{0}, {1}] A) A)
  -- the functional 1_{0 ∈ A} h₀₀ + 1_{1 ∈ A} h₀₁ takes the value 1 exactly on A
  refine ⟨fun a b => if a = 0 ∧ b ∈ A then 1 else 0, 1, fun g _ => ?_, ?_⟩
  · rw [val, Fin.sum_univ_two]; simp only [true_and, one_ne_zero, false_and, ite_false, add_zero]
    split_ifs <;> norm_num
  · ext g
    simp only [Set.mem_image, SetLike.mem_coe, Set.mem_ofPred_eq, val, Fin.sum_univ_two, true_and,
      one_ne_zero, false_and, ite_false, add_zero, Subgroup.mem_top]
    constructor
    · rintro ⟨v, hv, rfl⟩
      fin_cases v
      · have : (0 : Fin 2) ∈ A := by simpa using hv
        simp [this]
      · have : (1 : Fin 2) ∈ A := by simpa using hv
        simp [h01, this]
    · intro h
      have hg : g 0 ∈ A := by by_contra hn; simp [hn] at h
      rcases hall g with rfl | rfl
      · exact ⟨0, by simpa using hg, rfl⟩
      · exact ⟨1, by simpa [h01] using hg, rfl⟩

end PermFaces

#print axioms PermFaces.segment_realizable
#print axioms PermFaces.Q1_not_realizable
#print axioms PermFaces.Q2_not_realizable
