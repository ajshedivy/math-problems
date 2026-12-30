module

public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Tactic

@[expose] public section

/-!
# The "if" half of Conjecture 5.7 of "On permutation polytopes" is false

Source: B. Baumeister, C. Haase, B. Nill, A. Paffenholz, *On permutation polytopes*, Adv. Math. 222
(2009), arXiv:0709.1615, Conjecture 5.7: "Let F be a face of a permutation polytope. Then the wedge
over a face F' of F can be combinatorially realized as a face of a permutation polytope, if (or only
if) the complement of F' in F is a face of F."

Counterexample to "if": `F` is the Birkhoff polytope `B₃` and `F'` is a triangle whose complement is
also a triangle. The definitions are those of `Q12.lean`.
-/

open Finset

namespace WedgeIf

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

/-! ### Permutation matrices and linear functionals -/

/-- the permutation matrix of `g` -/
def mat (g : Equiv.Perm (Fin n)) : Fin n → Fin n → ℝ := fun i j => if g i = j then 1 else 0

/-- the linear functional with coefficient matrix `c` -/
def L (c : Fin n → Fin n → ℝ) : (Fin n → Fin n → ℝ) →ₗ[ℝ] ℝ where
  toFun x := ∑ i, ∑ j, c i j * x i j
  map_add' x y := by simp [mul_add, sum_add_distrib]
  map_smul' r x := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum, mul_left_comm]

lemma L_mat (c : Fin n → Fin n → ℝ) (g) : L c (mat g) = val c g := by
  simp [L, mat, val]

lemma exists_coeff (f : (Fin n → Fin n → ℝ) →ₗ[ℝ] ℝ) :
    ∃ c : Fin n → Fin n → ℝ, ∀ g, val c g = f (mat g) := by
  classical
  refine ⟨fun i j => f (Pi.single i (Pi.single j 1)), fun g => ?_⟩
  rw [val, ← map_sum]
  congr 1
  ext a b
  rw [Finset.sum_apply, Finset.sum_apply, sum_eq_single a]
  · simp [mat, Pi.single_apply, eq_comm]
  · intro i _ hi; simp [hi.symm]
  · simp

/-- a face of a face is a face -/
lemma face_of_face {G : Subgroup (Equiv.Perm (Fin n))} {T S : Set (Equiv.Perm (Fin n))}
    (hT : IsFace G T) (c : Fin n → Fin n → ℝ) (M : ℝ) (h1 : ∀ g ∈ T, val c g ≤ M)
    (hS : S = {g | g ∈ T ∧ val c g = M}) : IsFace G S := by
  obtain ⟨d, N, hN, hT⟩ := hT
  obtain ⟨K, hK⟩ := (Set.finite_range fun g : Equiv.Perm (Fin n) =>
    (val c g - M + 1) / (N - val d g)).bddAbove
  have e : ∀ g, val (fun a b => K * d a b + c a b) g = K * val d g + val c g := by
    intro g; simp [val, sum_add_distrib, mul_sum]
  have h2 : ∀ g ∈ G, val d g ≠ N → K * val d g + val c g < K * N + M := by
    intro g hg hne
    have h3 : 0 < N - val d g := sub_pos.2 (lt_of_le_of_ne (hN g hg) hne)
    have h4 := hK ⟨g, rfl⟩
    dsimp only at h4
    rw [div_le_iff₀ h3] at h4
    linarith
  refine ⟨fun a b => K * d a b + c a b, K * N + M, fun g hg => ?_, ?_⟩
  · rw [e]
    by_cases h : val d g = N
    · have := h1 g (by rw [hT]; exact ⟨hg, h⟩)
      rw [h]; linarith
    · exact (h2 g hg h).le
  · rw [hS]; ext g
    simp only [hT, Set.mem_ofPred_eq, e]
    constructor
    · rintro ⟨⟨hg, h⟩, h'⟩; exact ⟨hg, by rw [h, h']⟩
    · rintro ⟨hg, h⟩
      by_cases h' : val d g = N
      · exact ⟨⟨hg, h'⟩, by rw [h'] at h; linarith⟩
      · exact absurd h (h2 g hg h').ne

/-- If no linear functional is constant on `a 0, a 1, a 2` and strictly smaller on `b 0, b 1, b 2`,
then an affine combination of the `a i` is a convex combination of the `b j`. -/
lemma dependence (a b : Fin 3 → (Fin n → Fin n → ℝ))
    (h : ¬ ∃ (f : (Fin n → Fin n → ℝ) →ₗ[ℝ] ℝ) (M : ℝ), (∀ i, f (a i) = M) ∧ ∀ j, f (b j) < M) :
    ∃ α β : Fin 3 → ℝ, (∀ j, 0 ≤ β j) ∧ ∑ j, β j = 1 ∧ ∑ i, α i = 1 ∧
      ∑ i, α i • a i = ∑ j, β j • b j := by
  let B : (Fin 3 → ℝ) →ₗ[ℝ] (Fin n → Fin n → ℝ) := Fintype.linearCombination ℝ b
  have hB : ∀ β, B β = ∑ j, β j • b j := fun β => Fintype.linearCombination_apply ℝ b β
  let W := Submodule.span ℝ {a 1 - a 0, a 2 - a 0}
  let s := B '' stdSimplex ℝ (Fin 3)
  let t := (fun x => x - a 0) ⁻¹' (W : Set (Fin n → Fin n → ℝ))
  have hs1 : Convex ℝ s := (convex_stdSimplex ℝ (Fin 3)).linear_image B
  have hs2 : IsCompact s := (isCompact_stdSimplex ℝ (Fin 3)).image B.continuous_of_finiteDimensional
  have ht1 : Convex ℝ t := by
    intro x hx y hy p q _ _ hpq
    change x - a 0 ∈ W at hx; change y - a 0 ∈ W at hy; change p • x + q • y - a 0 ∈ W
    have : p • x + q • y - a 0 = p • (x - a 0) + q • (y - a 0) := by
      have : a 0 = (p + q) • a 0 := by rw [hpq, one_smul]
      rw [smul_sub, smul_sub]; nth_rw 1 [this]; rw [add_smul]; abel
    rw [this]; exact W.add_mem (W.smul_mem _ hx) (W.smul_mem _ hy)
  have ht2 : IsClosed t := W.isClosed_of_finiteDimensional.preimage (by fun_prop)
  by_cases hd : Disjoint s t
  · exfalso
    obtain ⟨f, u, v, hu, huv, hv⟩ := geometric_hahn_banach_compact_closed hs1 hs2 ht1 ht2 hd
    have hc : ∀ w ∈ W, f w = 0 := by
      intro w hw
      by_contra h0
      have h1 := hv (a 0 + ((v - f (a 0)) / f w) • w) (by
        change a 0 + _ - a 0 ∈ W; rw [add_sub_cancel_left]; exact W.smul_mem _ hw)
      rw [map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ h0] at h1
      linarith
    have h0 := hv (a 0) (by change a 0 - a 0 ∈ W; rw [sub_self]; exact W.zero_mem)
    refine h ⟨f.toLinearMap, f (a 0), fun i => ?_, fun j => ?_⟩
    · fin_cases i
      · rfl
      · have := hc (a 1 - a 0) (Submodule.subset_span (by simp))
        rw [map_sub] at this; exact sub_eq_zero.1 this
      · have := hc (a 2 - a 0) (Submodule.subset_span (by simp))
        rw [map_sub] at this; exact sub_eq_zero.1 this
    · have := hu (b j) ⟨Pi.single j 1, single_mem_stdSimplex ℝ j, by
        rw [hB, sum_eq_single j] <;> simp +contextual [Pi.single_apply]⟩
      change f (b j) < _
      linarith
  · obtain ⟨x, ⟨β, hβ, rfl⟩, hx⟩ := Set.not_disjoint_iff.1 hd
    obtain ⟨p, q, hpq⟩ := Submodule.mem_span_pair.1 (show B β - a 0 ∈ W from hx)
    refine ⟨![1 - p - q, p, q], β, hβ.1, hβ.2, by simp [Fin.sum_univ_three]; ring, ?_⟩
    rw [← hB, Fin.sum_univ_three]
    have : B β = p • (a 1 - a 0) + q • (a 2 - a 0) + a 0 := by rw [hpq]; abel
    rw [this]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val]
    simp only [sub_smul, smul_sub, one_smul]; abel

/-- If `v` agrees at each point with `x` or `y`, then `x v⁻¹ y` is the opposite vertex. -/
lemma opposite {x y v : Equiv.Perm (Fin n)} (h : ∀ i, v i = x i ∨ v i = y i) :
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

/-! ### Consequences of a realization -/

section real
variable {m : ℕ} {facets : List (Finset (Fin m))} {G : Subgroup (Equiv.Perm (Fin n))}
  {φ : Fin m → Equiv.Perm (Fin n)}

lemma mem_G (hF : ∀ A : Finset (Fin m), IsFace G (φ '' A) ↔ Closed facets A) (v) : φ v ∈ G := by
  obtain ⟨c, M, -, hS⟩ := (hF univ).2 fun _ _ => mem_univ _
  have : φ v ∈ φ '' ((univ : Finset (Fin m)) : Set (Fin m)) := ⟨v, by simp, rfl⟩
  rw [hS] at this; exact this.1

/-- a face gives a linear functional that is maximal exactly on it -/
lemma functional (hφ : Function.Injective φ)
    (hF : ∀ A : Finset (Fin m), IsFace G (φ '' A) ↔ Closed facets A) {A} (hA : Closed facets A) :
    ∃ (f : (Fin n → Fin n → ℝ) →ₗ[ℝ] ℝ) (M : ℝ), (∀ v ∈ A, f (mat (φ v)) = M) ∧
      ∀ v ∉ A, f (mat (φ v)) < M := by
  obtain ⟨c, M, hM, hS⟩ := (hF A).2 hA
  refine ⟨L c, M, fun v hv => ?_, fun v hv => ?_⟩
  · rw [L_mat]
    have : φ v ∈ φ '' (A : Set (Fin m)) := ⟨v, hv, rfl⟩
    rw [hS] at this; exact this.2
  · rw [L_mat]
    refine lt_of_le_of_ne (hM _ (mem_G hF v)) fun h => hv ?_
    have : φ v ∈ φ '' (A : Set (Fin m)) := by rw [hS]; exact ⟨mem_G hF v, h⟩
    obtain ⟨w, hw, h⟩ := this
    rwa [← hφ h]

/-- the vertices with entry different from `j` in row `i` form a face -/
lemma coord_face (hφ : Function.Injective φ)
    (hF : ∀ A : Finset (Fin m), IsFace G (φ '' A) ↔ Closed facets A) (i j : Fin n) :
    Closed facets (univ.filter fun v => φ v i ≠ j) := by
  rw [← hF]
  refine face_of_face ((hF univ).2 fun _ _ => mem_univ _) (fun a b => -co i j a b) 0 ?_ ?_
  · intro g _
    have : val (fun a b => -co i j a b) g = -val (co i j) g := by simp [val]
    rw [this, val_co]; split_ifs <;> norm_num
  · ext g
    have : val (fun a b => -co i j a b) g = -val (co i j) g := by simp [val]
    simp only [this, val_co, Set.mem_image, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq,
      coe_univ, Set.mem_univ]
    constructor
    · rintro ⟨v, hv, rfl⟩; exact ⟨⟨v, rfl⟩, by rw [ite_eq_right hv, neg_zero]⟩
    · rintro ⟨⟨v, rfl⟩, h⟩
      exact ⟨v, fun h' => by rw [ite_eq_left h'] at h; norm_num at h, rfl⟩

/-- separation of a vertex `r` from an edge or, more generally, from a set whose closure misses it -/
lemma sep_point (hφ : Function.Injective φ)
    (hF : ∀ A : Finset (Fin m), IsFace G (φ '' A) ↔ Closed facets A) {p q r : Fin m}
    (hpq : Closed facets {p, q}) (hp : r ≠ p) (hq : r ≠ q) :
    ∃ i, φ p i ≠ φ r i ∧ φ q i ≠ φ r i := by
  by_contra hno
  push Not at hno
  have hE : IsFace G {φ p, φ q} := by
    have := (hF {p, q}).2 hpq
    simpa [Set.image_insert_eq] using this
  rcases edge (mem_G hF r) (mem_G hF p) (mem_G hF q) hE fun i => by
      by_cases h : φ p i = φ r i
      · exact .inl h.symm
      · exact .inr (hno i h).symm with h | h
  · exact hp (hφ h)
  · exact hq (hφ h)

/-- a face with four vertices in which `p, s` and `q, r` are opposite is a parallelogram -/
lemma square (hφ : Function.Injective φ)
    (hF : ∀ A : Finset (Fin m), IsFace G (φ '' A) ↔ Closed facets A) {p q r s : Fin m}
    (hS : Closed facets {p, q, r, s}) (hpq : p ≠ q) (hqs : q ≠ s)
    (hcl : ∀ F ∈ facets, p ∈ F → s ∈ F → q ∈ F) :
    mat (φ q) + mat (φ r) = mat (φ p) + mat (φ s) := by
  have h1 : ∀ i, φ q i = φ p i ∨ φ q i = φ s i := by
    intro i
    by_contra hno
    push Not at hno
    have := coord_face hφ hF i (φ q i) q fun F hFm hsub =>
      hcl F hFm (hsub (by simpa using hno.1.symm)) (hsub (by simpa using hno.2.symm))
    simp at this
  have h2 := opposite h1
  obtain ⟨c, M, hM, hE⟩ := (hF _).2 hS
  have inS : ∀ v ∈ ({p, q, r, s} : Finset (Fin m)), val c (φ v) = M := by
    intro v hv
    have : φ v ∈ φ '' (({p, q, r, s} : Finset (Fin m)) : Set (Fin m)) := ⟨v, hv, rfl⟩
    rw [hE] at this; exact this.2
  have h3 : φ p * (φ q)⁻¹ * φ s ∈ φ '' (({p, q, r, s} : Finset (Fin m)) : Set (Fin m)) := by
    rw [hE]
    refine ⟨G.mul_mem (G.mul_mem (mem_G hF p) (G.inv_mem (mem_G hF q))) (mem_G hF s), ?_⟩
    have := congrArg (L c) h2
    rw [map_add, map_add, L_mat, L_mat, L_mat, L_mat, inS p (by simp), inS q (by simp),
      inS s (by simp)] at this
    linarith
  obtain ⟨w, hw, h4⟩ := h3
  rw [← h4] at h2
  simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · exfalso; apply hqs; apply hφ
    have : (φ q)⁻¹ * φ s = 1 := by
      have : φ w * ((φ q)⁻¹ * φ s) = φ w * 1 := by rw [← mul_assoc, ← h4, mul_one]
      exact mul_left_cancel this
    exact inv_mul_eq_one.1 this
  · exfalso; apply hpq; apply hφ
    ext i
    have h5 := congrFun (congrFun h2 i) (φ w i)
    simp only [Pi.add_apply, mat, ite_true] at h5
    by_cases h6 : φ p i = φ w i
    · rw [h6]
    · rw [ite_eq_right h6] at h5; split_ifs at h5 <;> norm_num at h5
  · exact h2
  · exfalso; apply hpq; apply hφ
    have : φ p * (φ q)⁻¹ = 1 := mul_right_cancel (b := φ w) (by rw [← h4, one_mul])
    exact mul_inv_eq_one.1 this

end real

/-! ### The Birkhoff polytope `B₃` and its wedge -/

/-- The vertices of `B₃`: `0, 1, 5` are the even permutations, `2, 3, 4` the odd ones. -/
def b3 : Fin 6 → Equiv.Perm (Fin 3) :=
  ![1, finRotate 3, Equiv.swap 0 1, Equiv.swap 1 2, Equiv.swap 0 2, (finRotate 3)⁻¹]

/-- The nine facets of `B₃`: leave out one even and one odd permutation. -/
def B3 : List (Finset (Fin 6)) :=
  [{1,5,3,4}, {1,5,2,4}, {1,5,2,3}, {0,5,3,4}, {0,5,2,4}, {0,5,2,3}, {0,1,3,4}, {0,1,2,4}, {0,1,2,3}]

/-- The wedge over `F' = {0, 1, 2}` has the vertices of `F'` once (`0, 1, 2`) and the others twice:
`3, 4, 5` at the bottom and `6, 7, 8` at the top. `down` sends each to the vertex of `B₃` below it. -/
def down : Fin 9 → Fin 6 := ![0, 1, 2, 3, 4, 5, 3, 4, 5]

/-- Facets of the wedge: bottom, top, and the part over each facet of `B₃`. -/
def wedgeB3 : List (Finset (Fin 9)) :=
  {0,1,2,3,4,5} :: {0,1,2,6,7,8} :: B3.map fun E => univ.filter fun v => down v ∈ E

theorem wedge_not_realizable : ¬ Realizable wedgeB3 := by
  rintro ⟨n, G, φ, hφ, hF⟩
  -- the three parallel vertical edges
  have sq1 := square hφ hF (p := 3) (q := 6) (r := 4) (s := 7) (by decide +kernel) (by decide)
    (by decide) (by decide +kernel)
  have sq2 := square hφ hF (p := 3) (q := 6) (r := 5) (s := 8) (by decide +kernel) (by decide)
    (by decide) (by decide +kernel)
  -- the affine dependence in the top copy of `B₃`
  obtain ⟨α, β, hβ, hβ1, hα1, hrel⟩ := dependence (fun i => mat (φ (![0, 1, 8] i)))
    (fun j => mat (φ (![6, 7, 2] j))) (by
      rintro ⟨f, M, h1, h2⟩
      obtain ⟨c, hc⟩ := exists_coeff f
      refine (by decide +kernel : ¬ Closed wedgeB3 {0, 1, 8}) ((hF _).1 ?_)
      have e0 := h1 0; have e1 := h1 1; have e2 := h1 2
      have g0 := h2 0; have g1 := h2 1; have g2 := h2 2
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at e0 e1 e2 g0 g1 g2
      rw [← hc] at e0 e1 e2 g0 g1 g2
      refine face_of_face ((hF {0,1,2,6,7,8}).2 (by decide +kernel)) c M ?_ ?_
      · rintro _ ⟨v, hv, rfl⟩
        simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> linarith
      · ext g; constructor
        · rintro ⟨v, hv, rfl⟩
          simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl
          · exact ⟨⟨0, by simp, rfl⟩, e0⟩
          · exact ⟨⟨1, by simp, rfl⟩, e1⟩
          · exact ⟨⟨8, by simp, rfl⟩, e2⟩
        · rintro ⟨⟨v, hv, rfl⟩, h⟩
          simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨0, by simp, rfl⟩
          · exact ⟨1, by simp, rfl⟩
          · linarith
          · linarith
          · linarith
          · exact ⟨8, by simp, rfl⟩)
  have rel : ∀ f : (Fin n → Fin n → ℝ) →ₗ[ℝ] ℝ,
      α 0 * f (mat (φ 0)) + α 1 * f (mat (φ 1)) + α 2 * f (mat (φ 8)) =
      β 0 * f (mat (φ 6)) + β 1 * f (mat (φ 7)) + β 2 * f (mat (φ 2)) := by
    intro f
    have := congrArg f hrel
    simpa [Fin.sum_univ_three, map_add, map_smul] using this
  rw [Fin.sum_univ_three] at hβ1 hα1
  have b0 := hβ 0; have b1 := hβ 1; have b2 := hβ 2
  -- `α 0 > 0` and `α 1 > 0`, since `{1, 8}` and `{0, 8}` are edges
  have strict : ∀ x y z M : ℝ, x < M → y < M → z < M → β 0 * x + β 1 * y + β 2 * z < M := by
    intro x y z M hx hy hz
    have hb : 0 < β 0 ∨ 0 < β 1 ∨ 0 < β 2 := by
      by_contra h; push Not at h; linarith [h.1, h.2.1, h.2.2]
    have k0 := mul_nonneg b0 (sub_pos.2 hx).le
    have k1 := mul_nonneg b1 (sub_pos.2 hy).le
    have k2 := mul_nonneg b2 (sub_pos.2 hz).le
    have : M = (β 0 + β 1 + β 2) * M := by rw [hβ1, one_mul]
    rcases hb with h | h | h
    · have := mul_pos h (sub_pos.2 hx); nlinarith
    · have := mul_pos h (sub_pos.2 hy); nlinarith
    · have := mul_pos h (sub_pos.2 hz); nlinarith
  have a0 : 0 < α 0 := by
    obtain ⟨f, M, h1, h2⟩ := functional hφ hF (A := {1, 8}) (by decide +kernel)
    have := strict _ _ _ M (h2 6 (by decide)) (h2 7 (by decide)) (h2 2 (by decide))
    rw [← rel f, h1 1 (by simp), h1 8 (by simp)] at this
    have h3 := h2 0 (by decide)
    by_contra h0
    push Not at h0
    have h4 := mul_nonneg_of_nonpos_of_nonpos h0 (sub_neg.2 h3).le
    have h5 : (α 0 + α 1 + α 2) * M = M := by rw [hα1, one_mul]
    linarith
  have a1 : 0 < α 1 := by
    obtain ⟨f, M, h1, h2⟩ := functional hφ hF (A := {0, 8}) (by decide +kernel)
    have := strict _ _ _ M (h2 6 (by decide)) (h2 7 (by decide)) (h2 2 (by decide))
    rw [← rel f, h1 0 (by simp), h1 8 (by simp)] at this
    have h3 := h2 1 (by decide)
    by_contra h0
    push Not at h0
    have h4 := mul_nonneg_of_nonpos_of_nonpos h0 (sub_neg.2 h3).le
    have h5 : (α 0 + α 1 + α 2) * M = M := by rw [hα1, one_mul]
    linarith
  -- the height over the bottom facet
  have key : α 2 = β 0 + β 1 := by
    obtain ⟨f, M, h1, h2⟩ := functional hφ hF (A := {0,1,2,3,4,5}) (by decide +kernel)
    have s1 := congrArg f sq1
    have s2 := congrArg f sq2
    have h3 := rel f
    have h4 := h2 6 (by decide)
    simp only [map_add] at s1 s2
    rw [h1 3 (by simp), h1 4 (by simp)] at s1
    rw [h1 3 (by simp), h1 5 (by simp)] at s2
    have e7 : f (mat (φ 7)) = f (mat (φ 6)) := by linarith
    have e8 : f (mat (φ 8)) = f (mat (φ 6)) := by linarith
    rw [h1 0 (by simp), h1 1 (by simp), h1 2 (by simp), e7, e8] at h3
    have h5 : (α 2 - (β 0 + β 1)) * (f (mat (φ 6)) - M) = 0 := by
      linear_combination h3 + M * hβ1 - M * hα1
    rcases mul_eq_zero.1 h5 with h | h
    · linarith
    · linarith
  -- a matrix entry separating `2` from the edge `{0, 8}`
  obtain ⟨i, hi1, hi2⟩ := sep_point hφ hF (p := 0) (q := 8) (r := 2) (by decide +kernel)
    (by decide) (by decide)
  have h3 := rel (L (co i (φ 2 i)))
  simp only [L_mat, val_co, ite_eq_right hi1, ite_eq_right hi2, ite_true] at h3
  split_ifs at h3 <;> nlinarith

/-- The faces of `B₃`, the polytope of the symmetric group on three points, are given by `B3`. -/
theorem b3_faces (A : Finset (Fin 6)) :
    IsFace (⊤ : Subgroup (Equiv.Perm (Fin 3))) (b3 '' A) ↔ Closed B3 A := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · by_contra hA
    obtain ⟨h1, v, hv⟩ := (by decide +kernel : ∀ A : Finset (Fin 6), ¬ Closed B3 A →
      ((0 ∈ A ∧ 1 ∈ A ∧ 5 ∈ A) ∨ (2 ∈ A ∧ 3 ∈ A ∧ 4 ∈ A)) ∧ ∃ v, v ∉ A) A hA
    obtain ⟨c, M, hM, hS⟩ := h
    have inj : Function.Injective b3 := by decide +kernel
    have m1 : ∀ v, val c (b3 v) ≤ M := fun v => hM _ (Subgroup.mem_top _)
    have m2 : ∀ v, v ∈ A ↔ val c (b3 v) = M := by
      intro v
      constructor
      · intro hv
        have : b3 v ∈ b3 '' (A : Set (Fin 6)) := ⟨v, hv, rfl⟩
        rw [hS] at this; exact this.2
      · intro hv
        have : b3 v ∈ b3 '' (A : Set (Fin 6)) := by rw [hS]; exact ⟨Subgroup.mem_top _, hv⟩
        obtain ⟨w, hw, h⟩ := this
        rwa [← inj h]
    have e : val c (b3 0) + val c (b3 1) + val c (b3 5) =
        val c (b3 2) + val c (b3 3) + val c (b3 4) := by
      have t : ∀ v i, b3 v i = (![![0,1,2], ![1,2,0], ![1,0,2], ![0,2,1], ![2,1,0], ![2,0,1]] :
        Fin 6 → Fin 3 → Fin 3) v i := by decide +kernel
      simp only [val, Fin.sum_univ_three, t]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    have m0 := m1 0; have m1' := m1 1; have m2' := m1 2; have m3 := m1 3; have m4 := m1 4
    have m5 := m1 5
    refine hv ((m2 v).2 ?_)
    simp only [m2] at h1
    have all : ∀ w, val c (b3 w) = M := by
      rcases h1 with ⟨x, y, z⟩ | ⟨x, y, z⟩ <;> intro w <;> fin_cases w <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith
    exact all v
  · refine ⟨fun i j => if ∃ w ∈ A, b3 w i = j then 0 else -1, 0, fun g _ => ?_, ?_⟩
    · exact sum_nonpos fun i _ => by dsimp only; split_ifs <;> norm_num
    · ext g
      simp only [Set.mem_image, SetLike.mem_coe, Set.mem_ofPred_eq, Subgroup.mem_top, true_and, val]
      rw [sum_eq_zero_iff_of_nonpos fun i _ => by split_ifs <;> norm_num]
      constructor
      · rintro ⟨v, hv, rfl⟩ i _
        rw [ite_eq_left ⟨v, hv, rfl⟩]
      · intro h1
        have h2 : ∀ i, ∃ w ∈ A, b3 w i = g i := by
          intro i
          by_contra h3
          have := h1 i (mem_univ _)
          rw [ite_eq_right h3] at this; norm_num at this
        obtain ⟨v, rfl⟩ := (by decide +kernel : ∀ g, ∃ v, b3 v = g) g
        exact ⟨v, (by decide +kernel : ∀ A : Finset (Fin 6), Closed B3 A → ∀ v,
          (∀ i, ∃ w ∈ A, b3 w i = b3 v i) → v ∈ A) A h v h2, rfl⟩

/-- `B₃`, the polytope of the symmetric group on three points, has the combinatorial type `B3`. -/
theorem B3_realizable : Realizable B3 := ⟨3, ⊤, b3, by decide +kernel, b3_faces⟩

/-- **The "if" half of Conjecture 5.7 is false.** `B₃` is a permutation polytope, `{0, 1, 2}` and its
complement are faces of it, but the wedge over `{0, 1, 2}` is not a face of a permutation polytope. -/
theorem conjecture_5_7_if_false :
    Realizable B3 ∧ Closed B3 {0, 1, 2} ∧ Closed B3 ({0, 1, 2} : Finset (Fin 6))ᶜ ∧
      ¬ Realizable wedgeB3 :=
  ⟨B3_realizable, by decide +kernel, by decide +kernel, wedge_not_realizable⟩

end WedgeIf

