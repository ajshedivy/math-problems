module

public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.Topology.Instances.Matrix
public import PermutationPolytopes.Defs
public import PermutationPolytopes.Geometry
public import PermutationPolytopes.Facets
public import PermutationPolytopes.FreeSum
public import PermutationPolytopes.WedgeOnlyIf
public import PermutationPolytopes.WedgeIf

@[expose] public section

/-!
# Which polytopes are faces of permutation polytopes? The proofs

The definitions and statements are those of `PermutationPolytopes/Faces/Challenge.lean`; the first
three definitions are in `PermutationPolytopes/Defs.lean`. The main arguments are in the files
`Facets.lean` (4.4), `FreeSum.lean` (5.6), `WedgeOnlyIf.lean` and `WedgeIf.lean` (5.7) of
`PermutationPolytopes/`. They work with sets of vertices in place of faces, and with a list of the faces
of a wedge in place of the wedge. This file translates, and proves that the list is right.
-/

namespace PermPolytope

/-! ### Polytopes and their faces -/

/-- The face lattice of a polytope with vertices `0, ..., m - 1` and the given facets. A set `A` of
vertices is the vertex set of a face exactly when it is everything or an intersection of facets, that
is, when it contains every vertex that lies on all the facets containing `A`. -/
abbrev FacesOfFacets {m : ℕ} (facets : List (Finset (Fin m))) : Type :=
  {A : Finset (Fin m) // ∀ v, (∀ F ∈ facets, A ⊆ F → v ∈ F) → v ∈ A}

/-- The facets of `Q₁`, a four-dimensional polytope with 7 vertices and 11 facets. -/
def Q₁ : List (Finset (Fin 7)) :=
  [{0,1,2,3,4}, {1,2,3,4,5}, {0,1,2,5}, {1,3,5,6}, {0,1,3,6}, {0,1,5,6}, {0,2,5,6}, {2,4,5,6},
    {0,2,4,6}, {3,4,5,6}, {0,3,4,6}]

/-- The facets of `Q₂`, a four-dimensional polytope with 8 vertices and 15 facets. -/
def Q₂ : List (Finset (Fin 8)) :=
  [{0,1,2,3,4,5}, {2,4,5,6}, {1,3,5,6}, {1,2,5,6}, {0,1,2,6}, {0,1,3,7}, {0,1,6,7}, {0,2,6,7},
    {0,2,4,7}, {0,3,4,7}, {2,4,6,7}, {1,3,6,7}, {3,5,6,7}, {4,5,6,7}, {3,4,5,7}]

/-- `F` is centrally symmetric with center `z`: the reflection in `z` maps `F` to itself. -/
def CentrallySymmetric {E : Type*} [AddCommGroup E] [Module ℝ E] (F : Set E) (z : E) : Prop :=
  ∀ x ∈ F, (2 : ℝ) • z - x ∈ F

/-- The free sum of the centrally symmetric polytopes `F₁` and `F₂` with centers `z₁` and `z₂`: move
the centers to the origin, put the two polytopes into complementary subspaces, and take the convex
hull. -/
def freeSum {E₁ E₂ : Type*} [AddCommGroup E₁] [Module ℝ E₁] [AddCommGroup E₂] [Module ℝ E₂]
    (F₁ : Set E₁) (z₁ : E₁) (F₂ : Set E₂) (z₂ : E₂) : Set (E₁ × E₂) :=
  convexHull ℝ ((fun x => (x - z₁, 0)) '' F₁ ∪ (fun x => (0, x - z₂)) '' F₂)

/-- The wedge `{(x, y) : x ∈ F, 0 ≤ y ≤ h x}`, where `h` is an affine function that is nonnegative on
the polytope `F`. If `F'` is the face `{x ∈ F : h x = 0}` of `F`, this is a wedge over the face `F'`
of `F`. -/
def wedge {E : Type*} [AddCommGroup E] [Module ℝ E] (F : Set E) (h : E →ᵃ[ℝ] ℝ) : Set (E × ℝ) :=
  {q | q.1 ∈ F ∧ 0 ≤ q.2 ∧ q.2 ≤ h q.1}

/-- The complement in `F` of its face `{x ∈ F : h x = 0}`, in the sense of polytopes: the convex hull
of the vertices of `F` that are not on that face. -/
def complement {E : Type*} [AddCommGroup E] [Module ℝ E] (F : Set E) (h : E →ᵃ[ℝ] ℝ) : Set E :=
  convexHull ℝ {x ∈ F.extremePoints ℝ | h x ≠ 0}

/-! ### Facet lists -/

/-- The vertex sets of faces, as sets. -/
def closedSets {m : ℕ} (facets : List (Finset (Fin m))) : Set (Set (Fin m)) :=
  {A | ∃ B : Finset (Fin m), PermFaces.Closed facets B ∧ (B : Set (Fin m)) = A}

noncomputable def closedIso {m : ℕ} (facets : List (Finset (Fin m))) :
    FacesOfFacets facets ≃o closedSets facets :=
  RelIso.ofSurjective
    (OrderEmbedding.ofMapLEIff
      (fun A => (⟨(A.1 : Set (Fin m)), A.1, A.2, rfl⟩ : closedSets facets))
      (fun _ _ => Finset.coe_subset))
    (by rintro ⟨_, B, hB, rfl⟩; exact ⟨⟨B, hB⟩, rfl⟩)

lemma not_face {m : ℕ} {facets : List (Finset (Fin m))} (hs : ∀ v, PermFaces.Closed facets {v})
    (h0 : PermFaces.Closed facets ∅) (hN : ¬ PermFaces.Realizable facets) {n : ℕ}
    {G : Subgroup (Equiv.Perm (Fin n))} {F : Set (Matrix (Fin n) (Fin n) ℝ)}
    (hF : IsExposed ℝ (permPolytope G) F) : IsEmpty (Faces F ≃o FacesOfFacets facets) := by
  refine ⟨fun e => hN ?_⟩
  obtain ⟨e'⟩ := comb_verts hF
  obtain ⟨φ, hφ⟩ := exists_equiv (P := closedSets facets) (Q := VF (pts (verts G F)))
    (fun v => ⟨{v}, hs v, by simp⟩) ⟨∅, h0, by simp⟩ (singleton_mem _) (empty_mem _)
    ((closedIso facets).symm.trans (e.symm.trans e'))
  refine ⟨n, G, fun v => (φ v).1, Subtype.val_injective.comp φ.injective, fun A => ?_⟩
  have h1 : PermFaces.Closed facets A ↔ (A : Set (Fin m)) ∈ closedSets facets :=
    ⟨fun h => ⟨A, h, rfl⟩, fun ⟨B, hB, h⟩ => Finset.coe_injective h ▸ hB⟩
  rw [h1, hφ, sub_face (verts_face hF), Set.image_image]
  exact Iff.rfl

/-! ### Free sums -/

lemma mat_eq {Ω : Type} [Fintype Ω] [DecidableEq Ω] (g : Equiv.Perm Ω) :
    (FreeSum.mat g : Matrix Ω Ω ℝ) = g.permMatrix ℝ := by
  ext i j; rw [perm_apply]; rfl

lemma symm_verts {Ω : Type} [Fintype Ω] [DecidableEq Ω] {S : Set (Equiv.Perm Ω)}
    {z : Matrix Ω Ω ℝ} (hz : CentrallySymmetric (convexHull ℝ (Set.range (pts S))) z) :
    FreeSum.CentrallySymmetric S z := by
  intro g hg
  have hx : g.permMatrix ℝ ∈ (convexHull ℝ (Set.range (pts S))).extremePoints ℝ := by
    rw [extreme_eq]; exact ⟨⟨g, hg⟩, rfl⟩
  have hy : (2 : ℝ) • z - g.permMatrix ℝ ∈ (convexHull ℝ (Set.range (pts S))).extremePoints ℝ := by
    rw [mem_extremePoints] at hx ⊢
    refine ⟨hz _ hx.1, fun x₁ h₁ x₂ h₂ ⟨a, b, ha, hb, hab, h⟩ => ?_⟩
    have h3 := hx.2 _ (hz _ h₁) _ (hz _ h₂) ⟨a, b, ha, hb, hab, by
      have : a • ((2 : ℝ) • z - x₁) + b • ((2 : ℝ) • z - x₂) =
          (a + b) • ((2 : ℝ) • z) - (a • x₁ + b • x₂) := by module
      rw [this, h, hab, one_smul, sub_sub_cancel]⟩
    exact ⟨by rw [← h3.1, sub_sub_cancel], by rw [← h3.2, sub_sub_cancel]⟩
  rw [extreme_eq] at hy
  obtain ⟨g', h'⟩ := hy
  refine ⟨g'.1, g'.2, ?_⟩
  change (FreeSum.mat g + FreeSum.mat g'.1 : Matrix Ω Ω ℝ) = (2 : ℝ) • z
  rw [mat_eq, mat_eq]
  change _ + pts S g' = _
  rw [h', add_sub_cancel]

lemma nontrivial_verts {Ω : Type} [Fintype Ω] [DecidableEq Ω] {S : Set (Equiv.Perm Ω)}
    (h : (convexHull ℝ (Set.range (pts S))).Nontrivial) : S.Nontrivial := by
  by_contra hS
  rw [Set.not_nontrivial_iff] at hS
  rcases hS.eq_empty_or_singleton with rfl | ⟨g, rfl⟩
  · rw [Set.range_eq_empty, convexHull_empty] at h
    exact Set.not_nontrivial_empty h
  · have : Set.range (pts {g}) = {g.permMatrix ℝ} := by
      ext M; constructor
      · rintro ⟨⟨g', hg'⟩, rfl⟩
        obtain rfl : g' = g := hg'
        rfl
      · rintro rfl; exact ⟨⟨g, rfl⟩, rfl⟩
    rw [this, convexHull_singleton] at h
    exact Set.not_nontrivial_singleton h

lemma freeSum_eq {Ω₁ Ω₂ : Type} [Fintype Ω₁] [DecidableEq Ω₁] [Fintype Ω₂] [DecidableEq Ω₂]
    (S₁ : Set (Equiv.Perm Ω₁)) (z₁ : Matrix Ω₁ Ω₁ ℝ) (S₂ : Set (Equiv.Perm Ω₂))
    (z₂ : Matrix Ω₂ Ω₂ ℝ) :
    freeSum (convexHull ℝ (Set.range (pts S₁))) z₁ (convexHull ℝ (Set.range (pts S₂))) z₂ =
      convexHull ℝ (FreeSum.freeSumVertices S₁ z₁ S₂ z₂ :
        Set (Matrix Ω₁ Ω₁ ℝ × Matrix Ω₂ Ω₂ ℝ)) := by
  have hv : (FreeSum.freeSumVertices S₁ z₁ S₂ z₂ : Set (Matrix Ω₁ Ω₁ ℝ × Matrix Ω₂ Ω₂ ℝ)) =
      (fun x => (x - z₁, 0)) '' Set.range (pts S₁) ∪ (fun x => (0, x - z₂)) '' Set.range (pts S₂) := by
    unfold FreeSum.freeSumVertices
    congr 1
    · ext q; constructor
      · rintro ⟨g, hg, rfl⟩; exact ⟨_, ⟨⟨g, hg⟩, rfl⟩, by rw [pts, ← mat_eq]; rfl⟩
      · rintro ⟨_, ⟨g, rfl⟩, rfl⟩; exact ⟨g.1, g.2, by rw [pts, ← mat_eq]; rfl⟩
    · ext q; constructor
      · rintro ⟨g, hg, rfl⟩; exact ⟨_, ⟨⟨g, hg⟩, rfl⟩, by rw [pts, ← mat_eq]; rfl⟩
      · rintro ⟨_, ⟨g, rfl⟩, rfl⟩; exact ⟨g.1, g.2, by rw [pts, ← mat_eq]; rfl⟩
  rw [hv, freeSum]
  let f₁ : Matrix Ω₁ Ω₁ ℝ →ᵃ[ℝ] Matrix Ω₁ Ω₁ ℝ × Matrix Ω₂ Ω₂ ℝ :=
    (LinearMap.inl ℝ _ _).toAffineMap + AffineMap.const ℝ _ (-z₁, 0)
  let f₂ : Matrix Ω₂ Ω₂ ℝ →ᵃ[ℝ] Matrix Ω₁ Ω₁ ℝ × Matrix Ω₂ Ω₂ ℝ :=
    (LinearMap.inr ℝ _ _).toAffineMap + AffineMap.const ℝ _ (0, -z₂)
  have e₁ : (fun x : Matrix Ω₁ Ω₁ ℝ => (x - z₁, (0 : Matrix Ω₂ Ω₂ ℝ))) = f₁ := by
    ext1 x; simp [f₁, sub_eq_add_neg]
  have e₂ : (fun x : Matrix Ω₂ Ω₂ ℝ => ((0 : Matrix Ω₁ Ω₁ ℝ), x - z₂)) = f₂ := by
    ext1 x; simp [f₂, sub_eq_add_neg]
  rw [e₁, e₂]
  apply Set.Subset.antisymm
  · refine convexHull_min (Set.union_subset ?_ ?_) (convex_convexHull ℝ _)
    · rw [AffineMap.image_convexHull]; exact convexHull_mono Set.subset_union_left
    · rw [AffineMap.image_convexHull]; exact convexHull_mono Set.subset_union_right
  · exact convexHull_mono (Set.union_subset_union (Set.image_mono (subset_convexHull ℝ _))
      (Set.image_mono (subset_convexHull ℝ _)))

/-! ### Wedges -/

section wedge
variable {E : Type} [AddCommGroup E] [Module ℝ E] {V : Type} (p : V → E) (h : E →ᵃ[ℝ] ℝ)

/-- The vertices of the wedge: `(p v, 0)`, and `(p v, h (p v))` when this is another point. -/
noncomputable def wpts (q : WedgeOnlyIf.WV {v | h (p v) = 0}) : E × ℝ :=
  (p q.1.1, if q.1.2 then h (p q.1.1) else 0)

lemma wedge_eq (h0 : ∀ v, 0 ≤ h (p v)) :
    wedge (convexHull ℝ (Set.range p)) h = convexHull ℝ (Set.range (wpts p h)) := by
  have bot : ∀ v, (p v, (0 : ℝ)) ∈ Set.range (wpts p h) := fun v =>
    ⟨⟨(v, false), fun _ => rfl⟩, by simp [wpts]⟩
  have top : ∀ v, (p v, h (p v)) ∈ Set.range (wpts p h) := fun v => by
    by_cases hv : h (p v) = 0
    · rw [hv]; exact bot v
    · exact ⟨⟨(v, true), fun h' => absurd h' hv⟩, by simp [wpts]⟩
  apply Set.Subset.antisymm
  · rintro ⟨x, y⟩ ⟨hx, hy0, hy1⟩
    let fb : E →ᵃ[ℝ] E × ℝ := (AffineMap.id ℝ E).prod (AffineMap.const ℝ E 0)
    let ft : E →ᵃ[ℝ] E × ℝ := (AffineMap.id ℝ E).prod h
    have hb : (x, (0 : ℝ)) ∈ convexHull ℝ (Set.range (wpts p h)) := by
      have : fb x ∈ fb '' convexHull ℝ (Set.range p) := ⟨x, hx, rfl⟩
      rw [AffineMap.image_convexHull] at this
      exact convexHull_mono (by rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩; exact bot v) this
    have ht : (x, h x) ∈ convexHull ℝ (Set.range (wpts p h)) := by
      have : ft x ∈ ft '' convexHull ℝ (Set.range p) := ⟨x, hx, rfl⟩
      rw [AffineMap.image_convexHull] at this
      exact convexHull_mono (by rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩; exact top v) this
    simp only at hy0 hy1
    rcases (hy0.trans hy1).eq_or_lt with h1 | h1
    · obtain rfl : y = 0 := le_antisymm (h1 ▸ hy1) hy0
      exact hb
    · have := convex_convexHull ℝ (Set.range (wpts p h)) hb ht
        (sub_nonneg.2 ((div_le_one h1).2 hy1)) (div_nonneg hy0 h1.le) (sub_add_cancel 1 (y / h x))
      convert this using 1
      ext1
      · simp only [Prod.fst_add, Prod.smul_fst]; rw [← add_smul, sub_add_cancel, one_smul]
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_zero, zero_add]
        rw [div_mul_cancel₀ _ h1.ne']
  · refine convexHull_min ?_ ?_
    · rintro _ ⟨q, rfl⟩
      refine ⟨subset_convexHull ℝ _ ⟨q.1.1, rfl⟩, ?_, ?_⟩ <;> simp only [wpts] <;> split_ifs
      · exact h0 _
      · exact le_rfl
      · exact le_rfl
      · exact h0 _
    · rintro ⟨x₁, y₁⟩ ⟨hx₁, h₁, h₁'⟩ ⟨x₂, y₂⟩ ⟨hx₂, h₂, h₂'⟩ a b ha hb hab
      refine ⟨convex_convexHull ℝ _ hx₁ hx₂ ha hb hab, ?_, ?_⟩
      · exact add_nonneg (mul_nonneg ha h₁) (mul_nonneg hb h₂)
      · have := Convex.combo_affine_apply (x := x₁) (y := x₂) (f := h) hab
        change a * y₁ + b * y₂ ≤ h (a • x₁ + b • x₂)
        rw [this]
        exact add_le_add (mul_le_mul_of_nonneg_left h₁' ha) (mul_le_mul_of_nonneg_left h₂' hb)

variable [TopologicalSpace E]

/-- The faces of the wedge are those in the combinatorial description. -/
lemma wedge_VF (hl : StrongDual ℝ E) (c₀ : ℝ) (hh : ∀ x, h x = hl x + c₀) (h0 : ∀ v, 0 ≤ h (p v))
    (A : Set (WedgeOnlyIf.WV {v | h (p v) = 0})) :
    A ∈ VF (wpts p h) ↔ WedgeOnlyIf.WedgeFace (· ∈ VF p) {v | h (p v) = 0} A := by
  have pos : ∀ q : WedgeOnlyIf.WV {v | h (p v) = 0}, q.1.2 = true → 0 < h (p q.1.1) := fun q hq =>
    lt_of_le_of_ne (h0 _) fun h' => by have := q.2 h'.symm; simp [hq] at this
  let bot : V → WedgeOnlyIf.WV {v | h (p v) = 0} := fun v => ⟨(v, false), fun _ => rfl⟩
  constructor
  · rintro ⟨L, M, hM, rfl⟩
    have hL : ∀ x y, L (x, y) = L (x, 0) + y * L (0, 1) := fun x y => by
      rw [← smul_eq_mul, ← map_smul, ← map_add]; simp
    let l : StrongDual ℝ E := L.comp (ContinuousLinearMap.inl ℝ E ℝ)
    have hlx : ∀ x, l x = L (x, 0) := fun x => rfl
    have hq : ∀ q, L (wpts p h q) =
        l (p q.1.1) + (if q.1.2 then h (p q.1.1) else 0) * L (0, 1) := fun q => hL _ _
    have hbot : ∀ v, l (p v) ≤ M := fun v => by simpa [hq, bot] using hM (bot v)
    rcases lt_trichotomy (L (0, 1)) 0 with ha | ha | ha
    · refine ⟨{v | l (p v) = M}, ⟨l, M, hbot, rfl⟩, .inl (Set.ext fun q => ?_)⟩
      simp only [Set.mem_ofPred_eq, hq]
      cases hb : q.1.2 with
      | false => simp
      | true =>
        have := mul_neg_of_pos_of_neg (pos q hb) ha
        have := hbot q.1.1
        simp only [ite_true, reduceCtorEq, and_false, iff_false]
        intro; linarith
    · refine ⟨{v | l (p v) = M}, ⟨l, M, hbot, rfl⟩, .inr (.inr (Set.ext fun q => ?_))⟩
      simp only [Set.mem_ofPred_eq, hq, ha, mul_zero, add_zero]
    · have e : ∀ v, (l + L (0, 1) • hl) (p v) = l (p v) + h (p v) * L (0, 1) - L (0, 1) * c₀ := by
        intro v
        simp only [add_apply, smul_apply, smul_eq_mul, hh]; ring
      refine ⟨{v | l (p v) + h (p v) * L (0, 1) = M},
        ⟨l + L (0, 1) • hl, M - L (0, 1) * c₀, fun v => ?_, Set.ext fun v => ?_⟩,
        .inr (.inl (Set.ext fun q => ?_))⟩
      · rw [e]
        by_cases hv : h (p v) = 0
        · have := hbot v
          rw [hv]; linarith
        · have := hM ⟨(v, true), fun h' => absurd h' hv⟩
          simp only [hq, ite_true] at this
          linarith
      · simp only [Set.mem_ofPred_eq, e, sub_left_inj]
      · simp only [Set.mem_ofPred_eq, hq]
        cases hb : q.1.2 with
        | true => simp
        | false =>
          by_cases hv : h (p q.1.1) = 0
          · simp [hv]
          · have h1 := mul_pos (lt_of_le_of_ne (h0 q.1.1) (Ne.symm hv)) ha
            have h2 := hM ⟨(q.1.1, true), fun h' => absurd h' hv⟩
            simp only [hq, ite_true] at h2
            simp only [hv, or_false, reduceCtorEq, and_false, iff_false, zero_mul, add_zero,
              ite_false]
            intro; linarith
  · rintro ⟨_, ⟨l, M, hM, rfl⟩, h1⟩
    let F : StrongDual ℝ E → ℝ → StrongDual ℝ (E × ℝ) := fun l a =>
      l.comp (ContinuousLinearMap.fst ℝ E ℝ) + a • ContinuousLinearMap.snd ℝ E ℝ
    have hF : ∀ l a q, F l a (wpts p h q) =
        l (p q.1.1) + a * (if q.1.2 then h (p q.1.1) else 0) := fun l a q => rfl
    rcases h1 with rfl | rfl | rfl
    · refine ⟨F l (-1), M, fun q => ?_, Set.ext fun q => ?_⟩
      · rw [hF]; have := hM q.1.1; have := h0 q.1.1
        split_ifs <;> linarith
      · simp only [Set.mem_ofPred_eq, hF]
        cases hb : q.1.2 with
        | false => simp
        | true =>
          have := pos q hb; have := hM q.1.1
          simp only [ite_true, reduceCtorEq, and_false, false_iff]
          intro; linarith
    · have e : ∀ q, F (l - hl) 1 (wpts p h q) =
          l (p q.1.1) - h (p q.1.1) + c₀ + (if q.1.2 then h (p q.1.1) else 0) := fun q => by
        rw [hF, sub_apply, hh]; ring
      refine ⟨F (l - hl) 1, M + c₀, fun q => ?_, Set.ext fun q => ?_⟩
      · rw [e]; have := hM q.1.1; have := h0 q.1.1
        split_ifs <;> linarith
      · simp only [Set.mem_ofPred_eq, e]
        cases hb : q.1.2 with
        | true =>
          simp only [ite_true, true_or, and_true]
          constructor <;> intro <;> linarith
        | false =>
          have h2 := hM q.1.1; have h3 := h0 q.1.1
          simp only [ite_false, reduceCtorEq, false_or]
          constructor
          · rintro ⟨h4, h5⟩; linarith
          · intro h4; exact ⟨by linarith, by linarith⟩
    · refine ⟨F l 0, M, fun q => ?_, Set.ext fun q => ?_⟩
      · rw [hF, zero_mul, add_zero]; exact hM _
      · simp only [Set.mem_ofPred_eq, hF, zero_mul, add_zero]

end wedge

/-- A wedge over a face that is realized geometrically is realized combinatorially. -/
lemma wedge_realizable {n : ℕ} (S : Set (Equiv.Perm (Fin n)))
    (h : Matrix (Fin n) (Fin n) ℝ →ᵃ[ℝ] ℝ) (h0 : ∀ v, 0 ≤ h (pts S v)) {k : ℕ}
    {H : Subgroup (Equiv.Perm (Fin k))} {Q : Set (Matrix (Fin k) (Fin k) ℝ)}
    (hQ : IsExposed ℝ (permPolytope H) Q)
    (hW : CombEquiv (wedge (convexHull ℝ (Set.range (pts S))) h) Q) :
    WedgeOnlyIf.WedgeRealizable (· ∈ VF (pts S)) {v | h (pts S v) = 0} := by
  have hh : ∀ x, h x = LinearMap.toContinuousLinearMap h.linear x + h 0 := fun x => by
    have := h.linear_apply_vsub x 0
    simp only [vsub_eq_sub, sub_zero] at this
    rw [LinearMap.coe_toContinuousLinearMap', this]; ring
  have key := wedge_VF (pts S) h _ _ hh h0
  rw [wedge_eq _ _ h0] at hW
  obtain ⟨e⟩ := hW
  obtain ⟨e'⟩ := comb_verts hQ
  obtain ⟨φ, hφ⟩ := exists_equiv (P := VF (wpts (pts S) h)) (Q := VF (pts (verts H Q)))
    (fun q => (key _).2 (by
      refine ⟨{q.1.1}, singleton_mem S _, ?_⟩
      cases hb : q.1.2 with
      | false =>
        refine .inl (Set.ext fun q' => ?_)
        simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq]
        constructor
        · rintro rfl; exact ⟨rfl, hb⟩
        · rintro ⟨h1, h2⟩; exact Subtype.ext (Prod.ext h1 (h2.trans hb.symm))
      | true =>
        refine .inr (.inl (Set.ext fun q' => ?_))
        simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq]
        constructor
        · rintro rfl; exact ⟨rfl, .inl hb⟩
        · rintro ⟨h1, h2 | h2⟩
          · exact Subtype.ext (Prod.ext h1 (h2.trans hb.symm))
          · rw [h1] at h2
            have := q.2 h2
            simp [hb] at this))
    (empty_mem _) (singleton_mem _) (empty_mem _) ((facesIso _).symm.trans (e.trans e'))
  refine ⟨k, H, fun q => (φ q).1, Subtype.val_injective.comp φ.injective, fun A => ?_⟩
  rw [← key, hφ, sub_face (verts_face hQ), Set.image_image]
  exact Iff.rfl

lemma complement_eq {n : ℕ} (S : Set (Equiv.Perm (Fin n))) (h : Matrix (Fin n) (Fin n) ℝ →ᵃ[ℝ] ℝ) :
    complement (convexHull ℝ (Set.range (pts S))) h =
      convexHull ℝ (pts S '' {v | h (pts S v) = 0}ᶜ) := by
  rw [complement, extreme_eq]
  congr 1; ext x; constructor
  · rintro ⟨⟨v, rfl⟩, hv⟩; exact ⟨v, hv, rfl⟩
  · rintro ⟨v, hv, rfl⟩; exact ⟨⟨v, rfl⟩, hv⟩

lemma only_if_core {n : ℕ} (S : Set (Equiv.Perm (Fin n)))
    (h : Matrix (Fin n) (Fin n) ℝ →ᵃ[ℝ] ℝ) (h0 : ∀ v, 0 ≤ h (pts S v)) {k : ℕ}
    {H : Subgroup (Equiv.Perm (Fin k))} {Q : Set (Matrix (Fin k) (Fin k) ℝ)}
    (hQ : IsExposed ℝ (permPolytope H) Q)
    (hW : CombEquiv (wedge (convexHull ℝ (Set.range (pts S))) h) Q) :
    IsExposed ℝ (convexHull ℝ (Set.range (pts S)))
      (complement (convexHull ℝ (Set.range (pts S))) h) := by
  rw [complement_eq]
  apply hull_exposed
  by_cases hu : {v | h (pts S v) = 0} = Set.univ
  · rw [hu, Set.compl_univ]; exact empty_mem _
  · exact WedgeOnlyIf.conjecture_5_7_only_if (· ∈ VF (pts S)) _ (univ_mem _) (singleton_mem S) hu
      (wedge_realizable S h h0 hQ hW)

/-! ### The wedge over a triangle in `B₃` -/

/-- The three kinds of faces of the wedge, over the face `E` of `B₃`: `A` is the bottom copy of `E`, the
top copy, or the whole part over `E`. -/
abbrev OverE (A : Finset (Fin 9)) (E : Finset (Fin 6)) : Prop :=
  (∀ v, v ∈ A ↔ WedgeIf.down v ∈ E ∧ v.val < 6) ∨
    (∀ v, v ∈ A ↔ WedgeIf.down v ∈ E ∧ (6 ≤ v.val ∨ WedgeIf.down v ∈ ({0, 1, 2} : Finset (Fin 6)))) ∨
    (∀ v, v ∈ A ↔ WedgeIf.down v ∈ E)

/-- The binary digits of `k` describe the set `A`. Used to keep the finite checks below small. -/
abbrev Codes {m : ℕ} (A : Finset (Fin m)) (k : ℕ) : Prop := ∀ v : Fin m, v ∈ A ↔ k.testBit v = true

lemma exists_code {m : ℕ} (A : Finset (Fin m)) : ∃ k < 2 ^ m, Codes A k :=
  ⟨Nat.ofBits fun v => decide (v ∈ A), Nat.ofBits_lt_two_pow _, fun v => by
    rw [Nat.testBit_ofBits_lt _ _ v.2]; simp⟩

/-- `WedgeIf.Closed` for sets given by binary digits. -/
def closedB (m : ℕ) (fs : List ℕ) (k : ℕ) : Bool :=
  (List.range m).all fun v => k.testBit v || fs.any fun f => k &&& f == k && !f.testBit v

lemma closed_iff {m : ℕ} {facets : List (Finset (Fin m))} {fs : List ℕ}
    (hfs : List.Forall₂ Codes facets fs) {A : Finset (Fin m)} {k : ℕ} (hk : k < 2 ^ m)
    (hA : Codes A k) : WedgeIf.Closed facets A ↔ closedB m fs k = true := by
  have hsub : ∀ {F : Finset (Fin m)} {f : ℕ}, Codes F f → (A ⊆ F ↔ k &&& f = k) := by
    intro F f hF
    constructor
    · intro h
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_and]
      by_cases hi : i < m
      · have := @h ⟨i, hi⟩
        rw [hA, hF] at this
        cases h1 : k.testBit i
        · rfl
        · rw [this h1]; rfl
      · rw [Nat.testBit_lt_two_pow (hk.trans_le (Nat.pow_le_pow_right (by norm_num) (not_lt.1 hi)))]
        rfl
    · intro h v hv
      rw [hA, ← h, Nat.testBit_and, Bool.and_eq_true] at hv
      exact (hF v).2 hv.2
  have hall : ∀ v : Fin m, (∀ F ∈ facets, A ⊆ F → v ∈ F) ↔
      (fs.any fun f => k &&& f == k && !f.testBit v) = false := by
    intro v
    clear hA
    induction hfs with
    | nil => simp
    | @cons F f _ _ hF _ ih =>
      rw [List.forall_mem_cons, List.any_cons, Bool.or_eq_false_iff, ih, hsub hF, hF v]
      refine and_congr_left' ?_
      cases f.testBit v <;> simp
  unfold WedgeIf.Closed closedB
  rw [List.all_eq_true]
  constructor
  · intro h v hv
    have := h ⟨v, List.mem_range.1 hv⟩
    rw [hall, hA] at this
    rw [Bool.or_eq_true]
    by_cases h2 : k.testBit v = true
    · exact Or.inl h2
    · exact Or.inr (Bool.eq_true_of_not_eq_false fun h3 => h2 (this h3))
  · intro h v hv
    have := h v (List.mem_range.2 v.2)
    rw [(hall v).1 hv, Bool.or_false] at this
    exact (hA v).2 this

/-- The facets of `B₃`, as binary digits. -/
def codesB3 : List ℕ := [58, 54, 46, 57, 53, 45, 27, 23, 15]
/-- The facets of the wedge, as binary digits. -/
def codesW : List ℕ := [63, 455, 506, 438, 366, 505, 437, 365, 219, 151, 79]

lemma codesB3_ok : List.Forall₂ Codes WedgeIf.B3 codesB3 := by
  repeat' first | exact .nil | refine .cons (by decide +kernel) ?_
lemma codesW_ok : List.Forall₂ Codes WedgeIf.wedgeB3 codesW := by
  repeat' first | exact .nil | refine .cons (by decide +kernel) ?_

/-- The top copy and the whole part over a set of vertices of `B₃`. -/
def topB (e : ℕ) : ℕ := (e &&& 7) ||| ((e >>> 3) <<< 6)
def allB (e : ℕ) : ℕ := e ||| ((e >>> 3) <<< 6)
/-- The image of a set of vertices of the wedge in `B₃`. -/
def downB (k : ℕ) : ℕ := (k &&& 63) ||| ((k >>> 6) <<< 3)

lemma check_down : ∀ k < 2 ^ 9, closedB 9 codesW k = true → downB k < 2 ^ 6 ∧
    closedB 6 codesB3 (downB k) = true ∧
    (k = downB k ∨ k = topB (downB k) ∨ k = allB (downB k)) := by decide +kernel

lemma check_up : ∀ e < 2 ^ 6, topB e < 2 ^ 9 ∧ allB e < 2 ^ 9 ∧ (closedB 6 codesB3 e = true →
    closedB 9 codesW e = true ∧ closedB 9 codesW (topB e) = true ∧ closedB 9 codesW (allB e) = true) := by
  decide +kernel

lemma check_bits : ∀ e < 2 ^ 6, ∀ v : Fin 9,
    (e.testBit v = true ↔ e.testBit (WedgeIf.down v) = true ∧ v.val < 6) ∧
    ((topB e).testBit v = true ↔ e.testBit (WedgeIf.down v) = true ∧
      (6 ≤ v.val ∨ WedgeIf.down v ∈ ({0, 1, 2} : Finset (Fin 6)))) ∧
    ((allB e).testBit v = true ↔ e.testBit (WedgeIf.down v) = true) := by
  decide +kernel

/-- The facet list `WedgeIf.wedgeB3` describes the wedge. -/
lemma wedgeB3_faces (A : Finset (Fin 9)) : WedgeIf.Closed WedgeIf.wedgeB3 A ↔
    ∃ E : Finset (Fin 6), WedgeIf.Closed WedgeIf.B3 E ∧ OverE A E := by
  constructor
  · intro h
    obtain ⟨k, hk, hA⟩ := exists_code A
    obtain ⟨h1, h2, h3⟩ := check_down k hk ((closed_iff codesW_ok hk hA).1 h)
    have hE : Codes (Finset.univ.filter fun u : Fin 6 => (downB k).testBit u = true) (downB k) :=
      fun u => by rw [Finset.mem_filter]; exact and_iff_right (Finset.mem_univ _)
    refine ⟨_, (closed_iff codesB3_ok h1 hE).2 h2, ?_⟩
    have hb := check_bits _ h1
    rcases h3 with h3 | h3 | h3
    · exact Or.inl fun v => by rw [hA, hE, ← (hb v).1, ← h3]
    · exact Or.inr (Or.inl fun v => by rw [hA, hE, ← (hb v).2.1, ← h3])
    · exact Or.inr (Or.inr fun v => by rw [hA, hE, ← (hb v).2.2, ← h3])
  · rintro ⟨E, h1, h2⟩
    obtain ⟨e, he, hE⟩ := exists_code E
    obtain ⟨u1, u2, u3⟩ := check_up e he
    obtain ⟨c1, c2, c3⟩ := u3 ((closed_iff codesB3_ok he hE).1 h1)
    have hb := check_bits e he
    rcases h2 with h2 | h2 | h2
    · exact (closed_iff codesW_ok (he.trans (by norm_num))
        fun v => by rw [h2, hE, ← (hb v).1]).2 c1
    · exact (closed_iff codesW_ok u1 fun v => by rw [h2, hE, ← (hb v).2.1]).2 c2
    · exact (closed_iff codesW_ok u2 fun v => by rw [h2, hE, ← (hb v).2.2]).2 c3

/-- All permutations of three points, as a set. -/
abbrev S3 : Set (Equiv.Perm (Fin 3)) := ((⊤ : Subgroup (Equiv.Perm (Fin 3))) : Set _)

lemma b3_bij : Function.Bijective WedgeIf.b3 := by
  constructor <;> decide +kernel

/-- The numbering `b3` of the vertices of `B₃`. -/
noncomputable def nb : Fin 6 ≃ S3 :=
  (Equiv.ofBijective _ b3_bij).trans (Equiv.Set.univ _).symm

lemma nb_val (v : Fin 6) : (nb v).1 = WedgeIf.b3 v := rfl

lemma nb_faces (A : Finset (Fin 6)) : nb '' A ∈ VF (pts S3) ↔ WedgeIf.Closed WedgeIf.B3 A := by
  rw [← WedgeIf.b3_faces, mem_VF_pts, Set.image_image]
  exact Iff.rfl

lemma not_wedge {Z : Set S3} (hZ : Z = nb '' (({0, 1, 2} : Finset (Fin 6)) : Set (Fin 6))) :
    ¬ WedgeOnlyIf.WedgeRealizable (· ∈ VF (pts S3)) Z := by
  rintro ⟨k, H, φ, hφ, hF⟩
  have mZ : ∀ v, nb v ∈ Z ↔ v ∈ ({0, 1, 2} : Finset (Fin 6)) := fun v => by
    rw [hZ, nb.injective.mem_set_image, Finset.mem_coe]
  let ψ : Fin 9 → WedgeOnlyIf.WV Z := fun v => ⟨(nb (WedgeIf.down v), decide (6 ≤ v.val)), fun h => by
    rw [mZ] at h
    exact (by decide +kernel : ∀ v : Fin 9, WedgeIf.down v ∈ ({0, 1, 2} : Finset (Fin 6)) →
      decide (6 ≤ v.val) = false) v h⟩
  have hψ : Function.Bijective ψ := by
    constructor
    · intro v w h
      have h1 : nb (WedgeIf.down v) = nb (WedgeIf.down w) := congrArg (fun q => q.1.1) h
      have h2 : decide (6 ≤ v.val) = decide (6 ≤ w.val) := congrArg (fun q => q.1.2) h
      exact (by decide +kernel : ∀ v w : Fin 9, WedgeIf.down v = WedgeIf.down w →
        decide (6 ≤ v.val) = decide (6 ≤ w.val) → v = w) v w (nb.injective h1) h2
    · rintro ⟨⟨g, b⟩, hq⟩
      obtain ⟨u, rfl⟩ := nb.surjective g
      obtain ⟨v, h1, h2⟩ := (by decide +kernel : ∀ (u : Fin 6) (b : Bool),
        (u ∈ ({0, 1, 2} : Finset (Fin 6)) → b = false) →
          ∃ v : Fin 9, WedgeIf.down v = u ∧ decide (6 ≤ v.val) = b) u b (fun h => hq ((mZ u).2 h))
      exact ⟨v, Subtype.ext (Prod.ext (congrArg nb h1) h2)⟩
  refine WedgeIf.wedge_not_realizable ⟨k, H, φ ∘ ψ, hφ.comp hψ.1, fun A => ?_⟩
  have e1 : WedgeIf.IsFace H ((φ ∘ ψ) '' A) ↔ WedgeOnlyIf.IsFace H (φ '' (ψ '' A)) := by
    rw [Set.image_comp]; exact Iff.rfl
  have im : ∀ (X : Set (WedgeOnlyIf.WV Z)), ψ '' A = X ↔ ∀ v, v ∈ A ↔ ψ v ∈ X := fun X => by
    constructor
    · rintro rfl v; rw [hψ.1.mem_set_image]; rfl
    · intro h; ext q
      obtain ⟨v, rfl⟩ := hψ.2 q
      rw [hψ.1.mem_set_image]; exact h v
  rw [e1, hF, wedgeB3_faces]
  constructor
  · rintro ⟨E, hE, h⟩
    classical
    refine ⟨Finset.univ.filter fun v => nb v ∈ E, ?_, ?_⟩
    · rw [← nb_faces]
      convert hE using 1
      ext g; constructor
      · rintro ⟨v, hv, rfl⟩; simpa using hv
      · intro hg; exact ⟨nb.symm g, by simpa using hg, by simp⟩
    · rcases h with h | h | h
      · left; intro v; rw [(im _).1 h v]; simp [ψ]
      · right; left; intro v; rw [(im _).1 h v]
        simp only [ψ, Set.mem_ofPred_eq, decide_eq_true_eq, mZ, Finset.mem_filter,
          Finset.mem_univ, true_and]
      · right; right; intro v; rw [(im _).1 h v]; simp [ψ]
  · rintro ⟨E, hE, h⟩
    refine ⟨nb '' E, (nb_faces E).2 hE, ?_⟩
    have mE : ∀ v, nb v ∈ nb '' (E : Set (Fin 6)) ↔ v ∈ E := fun v => by
      rw [nb.injective.mem_set_image, Finset.mem_coe]
    rcases h with h | h | h
    · left; rw [im]; intro v; rw [h v]
      simp only [ψ, Set.mem_ofPred_eq, mE, decide_eq_false_iff_not, not_le]
    · right; left; rw [im]; intro v; rw [h v]
      simp only [ψ, Set.mem_ofPred_eq, mE, decide_eq_true_eq, mZ]
    · right; right; rw [im]; intro v; rw [h v]
      simp only [ψ, Set.mem_ofPred_eq, mE]

/-! ### The results -/

/-- **Conjecture 4.4 is true for `Q₁`**: no face `F` of a permutation polytope has the combinatorial
type of `Q₁`. -/
theorem conjecture_4_4_Q₁ (n : ℕ) (G : Subgroup (Equiv.Perm (Fin n))) (F : Set (Matrix (Fin n) (Fin n) ℝ))
    (hF : IsExposed ℝ (permPolytope G) F) : IsEmpty (Faces F ≃o FacesOfFacets Q₁) := by
  exact not_face (by decide +kernel) (by decide +kernel) PermFaces.Q1_not_realizable hF

/-- **Conjecture 4.4 is true for `Q₂`**: no face `F` of a permutation polytope has the combinatorial
type of `Q₂`. -/
theorem conjecture_4_4_Q₂ (n : ℕ) (G : Subgroup (Equiv.Perm (Fin n))) (F : Set (Matrix (Fin n) (Fin n) ℝ))
    (hF : IsExposed ℝ (permPolytope G) F) : IsEmpty (Faces F ≃o FacesOfFacets Q₂) := by
  exact not_face (by decide +kernel) (by decide +kernel) PermFaces.Q2_not_realizable hF

/-- **Conjecture 5.6 is true**, in a stronger form. Let `F₁` and `F₂` be centrally symmetric faces of
permutation polytopes, neither of them a single point. Then their free sum is affinely equivalent, and
so combinatorially equivalent, to a face `F` of a permutation polytope. -/
theorem conjecture_5_6 (n₁ n₂ : ℕ) (G₁ : Subgroup (Equiv.Perm (Fin n₁)))
    (G₂ : Subgroup (Equiv.Perm (Fin n₂))) (F₁ : Set (Matrix (Fin n₁) (Fin n₁) ℝ))
    (F₂ : Set (Matrix (Fin n₂) (Fin n₂) ℝ)) (hF₁ : IsExposed ℝ (permPolytope G₁) F₁)
    (hF₂ : IsExposed ℝ (permPolytope G₂) F₂) (z₁ : Matrix (Fin n₁) (Fin n₁) ℝ)
    (z₂ : Matrix (Fin n₂) (Fin n₂) ℝ) (hz₁ : CentrallySymmetric F₁ z₁)
    (hz₂ : CentrallySymmetric F₂ z₂) (h₁ : F₁.Nontrivial) (h₂ : F₂.Nontrivial) :
    ∃ (Ω : Type) (_ : Fintype Ω) (_ : DecidableEq Ω) (H : Subgroup (Equiv.Perm Ω))
      (F : Set (Matrix Ω Ω ℝ)), IsExposed ℝ (permPolytope H) F ∧
      ∃ f : Matrix (Fin n₁) (Fin n₁) ℝ × Matrix (Fin n₂) (Fin n₂) ℝ →ᵃ[ℝ] Matrix Ω Ω ℝ,
        Set.InjOn f (freeSum F₁ z₁ F₂ z₂) ∧ f '' freeSum F₁ z₁ F₂ z₂ = F := by
  have e₁ := face_eq hF₁
  have e₂ := face_eq hF₂
  obtain ⟨Ω, i1, i2, H, S, T, T', w, hS, hST, hT⟩ := FreeSum.free_sum G₁ G₂ (verts G₁ F₁)
    (verts G₂ F₂) z₁ z₂ (verts_face hF₁) (verts_face hF₂) (symm_verts (by rw [← e₁]; exact hz₁))
    (symm_verts (by rw [← e₂]; exact hz₂)) (nontrivial_verts (by rw [← e₁]; exact h₁))
    (nontrivial_verts (by rw [← e₂]; exact h₂))
  have e := freeSum_eq (verts G₁ F₁) z₁ (verts G₂ F₂) z₂
  rw [← e₁, ← e₂] at e
  let T₁ : Matrix (Fin n₁) (Fin n₁) ℝ × Matrix (Fin n₂) (Fin n₂) ℝ →ₗ[ℝ] Matrix Ω Ω ℝ :=
    { toFun := fun q => T q
      map_add' := fun x y => T.map_add x y
      map_smul' := fun r x => T.map_smul r x }
  let f : Matrix (Fin n₁) (Fin n₁) ℝ × Matrix (Fin n₂) (Fin n₂) ℝ →ᵃ[ℝ] Matrix Ω Ω ℝ :=
    T₁.toAffineMap + AffineMap.const ℝ _ w
  have hf : ∀ q, f q = T q + w := fun q => rfl
  refine ⟨Ω, i1, i2, H, _, exposed_of_set hS, f, ?_, ?_⟩
  · let V : Set (Matrix (Fin n₁) (Fin n₁) ℝ × Matrix (Fin n₂) (Fin n₂) ℝ) :=
      FreeSum.freeSumVertices (verts G₁ F₁) z₁ (verts G₂ F₂) z₂
    have hspan : freeSum F₁ z₁ F₂ z₂ ⊆ (Submodule.span ℝ V : Set _) := by
      rw [e]
      exact convexHull_min (Submodule.subset_span (s := V)) (Submodule.convex _)
    have hT' : ∀ p ∈ Submodule.span ℝ V, T' (T₁ p) = p := hT
    intro x hx y hy hxy
    have h3 : T₁ x = T₁ y := add_right_cancel (b := (w : Matrix Ω Ω ℝ)) hxy
    exact (hT' x (hspan hx)).symm.trans ((congrArg T' h3).trans (hT' y (hspan hy)))
  · rw [e]
    refine (AffineMap.image_convexHull f _).trans ?_
    refine congrArg (fun s => convexHull ℝ s) ?_
    refine Eq.trans hST.symm ?_
    ext M; constructor
    · rintro ⟨g, hg, rfl⟩; exact ⟨⟨g, hg⟩, (mat_eq g).symm⟩
    · rintro ⟨g, rfl⟩; exact ⟨g.1, g.2, mat_eq g.1⟩

/-- **The "only if" half of Conjecture 5.7 is true.** Let `F` be a face of a permutation polytope. If
the wedge over a face `F'` of `F` is combinatorially equivalent to a face `Q` of some permutation
polytope, then the complement of `F'` in `F` is a face of `F`. -/
theorem conjecture_5_7_only_if (n : ℕ) (G : Subgroup (Equiv.Perm (Fin n)))
    (F : Set (Matrix (Fin n) (Fin n) ℝ)) (hF : IsExposed ℝ (permPolytope G) F)
    (h : Matrix (Fin n) (Fin n) ℝ →ᵃ[ℝ] ℝ) (h0 : ∀ x ∈ F, 0 ≤ h x)
    (k : ℕ) (H : Subgroup (Equiv.Perm (Fin k))) (Q : Set (Matrix (Fin k) (Fin k) ℝ))
    (hQ : IsExposed ℝ (permPolytope H) Q) (hW : CombEquiv (wedge F h) Q) :
    IsExposed ℝ F (complement F h) := by
  have e := face_eq hF
  have key := only_if_core (verts G F) h
    (fun v => h0 _ (e.ge (subset_convexHull ℝ _ ⟨v, rfl⟩))) hQ (by rw [← e]; exact hW)
  rwa [← e] at key

/-- **The "if" half of Conjecture 5.7 is false.** Let `F` be the permutation polytope of the symmetric
group on three points, that is, the Birkhoff polytope `B₃`. There is a face `F'` of `F`, given by an
affine function `h`, whose complement is a face of `F`, such that the wedge over `F'` is not
combinatorially equivalent to a face of any permutation polytope. -/
theorem conjecture_5_7_if_false :
    ∃ h : Matrix (Fin 3) (Fin 3) ℝ →ᵃ[ℝ] ℝ,
      (∀ x ∈ permPolytope (⊤ : Subgroup (Equiv.Perm (Fin 3))), 0 ≤ h x) ∧
      IsExposed ℝ (permPolytope ⊤) (complement (permPolytope ⊤) h) ∧
      ∀ (k : ℕ) (H : Subgroup (Equiv.Perm (Fin k))) (Q : Set (Matrix (Fin k) (Fin k) ℝ)),
        IsExposed ℝ (permPolytope H) Q → ¬ CombEquiv (wedge (permPolytope ⊤) h) Q := by
  obtain ⟨c, M, h1, h2⟩ := (WedgeIf.b3_faces {0, 1, 2}).2 (by decide +kernel)
  let h : Matrix (Fin 3) (Fin 3) ℝ →ᵃ[ℝ] ℝ :=
    AffineMap.const ℝ _ M - (fn c).toLinearMap.toAffineMap
  have hh : ∀ x, h x = M - fn c x := fun x => rfl
  have hp : ∀ v, fn c (pts S3 v) ≤ M := fun v => (fn_perm c v.1).trans_le (h1 v.1 v.2)
  have e := permPolytope_eq (⊤ : Subgroup (Equiv.Perm (Fin 3)))
  have hZ : {v | h (pts S3 v) = 0} = nb '' (({0, 1, 2} : Finset (Fin 6)) : Set (Fin 6)) := by
    ext g
    obtain ⟨v, rfl⟩ := nb.surjective g
    have h3 : WedgeIf.b3 v ∈ WedgeIf.b3 '' (({0, 1, 2} : Finset (Fin 6)) : Set (Fin 6)) ↔
        fn c (pts S3 (nb v)) = M := by
      rw [h2]
      exact ⟨fun h => (fn_perm c _).trans h.2, fun h => ⟨Subgroup.mem_top _, (fn_perm c _).symm.trans h⟩⟩
    rw [b3_bij.1.mem_set_image] at h3
    rw [nb.injective.mem_set_image, h3, Set.mem_ofPred_eq, hh, sub_eq_zero, eq_comm]
  refine ⟨h, ?_, ?_, ?_⟩
  · intro x hx
    rw [e] at hx
    rw [hh]
    exact sub_nonneg.2 (le_on_hull _ _ _ hp hx)
  · rw [e, complement_eq]
    apply hull_exposed
    rw [hZ, ← Set.image_compl_eq nb.bijective, ← Finset.coe_compl, nb_faces]
    decide +kernel
  · intro k H Q hQ hW
    rw [e] at hW
    exact not_wedge hZ (wedge_realizable S3 h (fun v => by rw [hh]; exact sub_nonneg.2 (hp v)) hQ hW)

end PermPolytope
