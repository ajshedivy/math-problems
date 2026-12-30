module

public import PermutationPolytopes.Defs
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Tactic

@[expose] public section

/-!
# From faces of a polytope to sets of vertices

The main proofs work with sets of vertices. Here the faces of the convex hull of a family of points
are identified with the sets of members of the family on them.
-/

open Set

namespace PermPolytope

section general
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] {V : Type*} (p : V → E)

/-- The sets of indices at which some valid linear inequality is tight. -/
def VF : Set (Set V) :=
  {A | ∃ (l : StrongDual ℝ E) (M : ℝ), (∀ v, l (p v) ≤ M) ∧ A = {v | l (p v) = M}}

lemma mem_hull (v : V) : p v ∈ convexHull ℝ (range p) := subset_convexHull ℝ _ ⟨v, rfl⟩

lemma le_on_hull (l : StrongDual ℝ E) (M : ℝ) (h : ∀ v, l (p v) ≤ M) {x : E}
    (hx : x ∈ convexHull ℝ (range p)) : l x ≤ M :=
  convexHull_min (s := range p) (t := {x | l x ≤ M}) (by rintro _ ⟨v, rfl⟩; exact h v)
    (convex_halfSpace_le l.toLinearMap.isLinear M) hx

lemma trace_mem {F : Set E} (hF : IsExposed ℝ (convexHull ℝ (range p)) F) :
    {v | p v ∈ F} ∈ VF p := by
  rcases F.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, 1, by simp, by ext; simp⟩
  · obtain ⟨l, rfl⟩ := hF hne
    obtain ⟨x, hx, hm⟩ := hne
    refine ⟨l, l x, fun v => hm _ (mem_hull p v), ?_⟩
    ext v; constructor
    · rintro ⟨_, h⟩; exact le_antisymm (hm _ (mem_hull p v)) (h x hx)
    · intro h; exact ⟨mem_hull p v, fun y hy => (hm y hy).trans (le_of_eq h.symm)⟩

lemma exists_face {A : Set V} (hA : A ∈ VF p) :
    ∃ F, IsExposed ℝ (convexHull ℝ (range p)) F ∧ {v | p v ∈ F} = A := by
  obtain ⟨l, M, h, rfl⟩ := hA
  refine ⟨{x | x ∈ convexHull ℝ (range p) ∧ l x = M}, ?_, ?_⟩
  · rintro ⟨w, hw, hwM⟩
    refine ⟨l, ?_⟩
    ext x; constructor
    · rintro ⟨hx, hxM⟩; exact ⟨hx, fun y hy => (le_on_hull p l M h hy).trans hxM.symm.le⟩
    · rintro ⟨hx, hx'⟩; exact ⟨hx, le_antisymm (le_on_hull p l M h hx) (hwM.symm.le.trans (hx' w hw))⟩
  · ext v; exact ⟨fun h => h.2, fun h => ⟨mem_hull p v, h⟩⟩

/-- A face is the convex hull of the members of the family on it. -/
lemma face_eq_hull {F : Set E} (hF : IsExposed ℝ (convexHull ℝ (range p)) F) :
    F = convexHull ℝ (p '' {v | p v ∈ F}) := by
  rcases F.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨l, hl⟩ := hF hne
  obtain ⟨w, hw⟩ := hne
  have hw' := hw
  rw [hl] at hw'
  have hle : ∀ v, l (p v) ≤ l w := fun v => hw'.2 _ (mem_hull p v)
  have hmem : ∀ x, x ∈ F ↔ x ∈ convexHull ℝ (range p) ∧ l x = l w := fun x => by
    rw [hl]
    exact ⟨fun h => ⟨h.1, le_antisymm (hw'.2 _ h.1) (h.2 _ hw'.1)⟩,
      fun h => ⟨h.1, fun y hy => (hw'.2 y hy).trans h.2.symm.le⟩⟩
  have hsub : convexHull ℝ (p '' {v | p v ∈ F}) ⊆ convexHull ℝ (range p) :=
    convexHull_mono (image_subset_range _ _)
  have hval : ∀ x ∈ convexHull ℝ (p '' {v | p v ∈ F}), l x = l w := fun x hx =>
    convexHull_min (s := p '' {v | p v ∈ F}) (t := {x | l x = l w})
      (by rintro _ ⟨v, hv, rfl⟩; exact ((hmem _).1 hv).2)
      (convex_hyperplane l.toLinearMap.isLinear _) hx
  apply Subset.antisymm
  · intro x hx
    have key : convexHull ℝ (range p) ⊆
        {x | x ∈ convexHull ℝ (range p) ∧ l x < l w} ∪ convexHull ℝ (p '' {v | p v ∈ F}) := by
      refine convexHull_min ?_ ?_
      · rintro _ ⟨v, rfl⟩
        rcases (hle v).lt_or_eq with h | h
        · exact .inl ⟨mem_hull p v, h⟩
        · exact .inr (subset_convexHull ℝ _ ⟨v, (hmem _).2 ⟨mem_hull p v, h⟩, rfl⟩)
      · rw [convex_iff_forall_pos]
        intro x hx y hy a b ha hb hab
        by_cases h : x ∈ convexHull ℝ (p '' {v | p v ∈ F}) ∧ y ∈ convexHull ℝ (p '' {v | p v ∈ F})
        · exact .inr (convex_convexHull ℝ _ h.1 h.2 ha.le hb.le hab)
        · left
          have hx1 : x ∈ convexHull ℝ (range p) := hx.elim (fun h => h.1) fun h => hsub h
          have hy1 : y ∈ convexHull ℝ (range p) := hy.elim (fun h => h.1) fun h => hsub h
          refine ⟨convex_convexHull ℝ _ hx1 hy1 ha.le hb.le hab, ?_⟩
          have hx2 := le_on_hull p l _ hle hx1
          have hy2 := le_on_hull p l _ hle hy1
          have h3 : l x < l w ∨ l y < l w := by
            rcases hx with hx | hx
            · exact .inl hx.2
            · rcases hy with hy | hy
              · exact .inr hy.2
              · exact absurd ⟨hx, hy⟩ h
          simp only [map_add, map_smul, smul_eq_mul]
          have h4 : l w = a * l w + b * l w := by rw [← add_mul, hab, one_mul]
          rcases h3 with h3 | h3
          · nlinarith [mul_lt_mul_of_pos_left h3 ha, mul_le_mul_of_nonneg_left hy2 hb.le]
          · nlinarith [mul_lt_mul_of_pos_left h3 hb, mul_le_mul_of_nonneg_left hx2 ha.le]
    rcases key ((hmem x).1 hx).1 with h | h
    · exact absurd ((hmem x).1 hx).2 h.2.ne
    · exact h
  · intro x hx
    exact (hmem x).2 ⟨hsub hx, hval x hx⟩

lemma hull_exposed {A : Set V} (hA : A ∈ VF p) :
    IsExposed ℝ (convexHull ℝ (range p)) (convexHull ℝ (p '' A)) := by
  obtain ⟨F, hF, rfl⟩ := exists_face p hA
  rwa [← face_eq_hull p hF]

/-- The face lattice in terms of the sets of members of the family. -/
noncomputable def facesIso : Faces (convexHull ℝ (range p)) ≃o VF p :=
  RelIso.ofSurjective
    (OrderEmbedding.ofMapLEIff (fun F => (⟨{v | p v ∈ F.1}, trace_mem p F.2⟩ : VF p)) (by
      intro F F'
      constructor
      · intro h
        change F.1 ⊆ F'.1
        rw [face_eq_hull p F.2, face_eq_hull p F'.2]
        exact convexHull_mono (image_mono h)
      · intro h v hv; exact h hv))
    (by
      rintro ⟨A, hA⟩
      obtain ⟨F, hF, h⟩ := exists_face p hA
      exact ⟨⟨F, hF⟩, Subtype.ext h⟩)

lemma univ_mem : (univ : Set V) ∈ VF p := ⟨0, 0, by simp, by ext; simp⟩
lemma empty_mem : (∅ : Set V) ∈ VF p := ⟨0, 1, by simp, by ext; simp⟩

end general

/-! ### Isomorphic face lattices give a bijection of the vertices -/

lemma atom {V W : Type*} {P : Set (Set V)} {Q : Set (Set W)} (hP0 : ∅ ∈ P)
    (hQ : ∀ w, {w} ∈ Q) (hQ0 : ∅ ∈ Q) (e : P ≃o Q) (v : V) (hv : {v} ∈ P) :
    ∃ w, (e ⟨{v}, hv⟩).1 = {w} := by
  have h0 : (e ⟨∅, hP0⟩).1 = ∅ := by
    have : e ⟨∅, hP0⟩ ≤ ⟨∅, hQ0⟩ := by
      rw [← e.apply_symm_apply ⟨∅, hQ0⟩, e.le_iff_le]
      exact empty_subset (e.symm ⟨∅, hQ0⟩).1
    exact subset_empty_iff.1 this
  have hne : (e ⟨{v}, hv⟩).1.Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro h
    have : e ⟨{v}, hv⟩ = e ⟨∅, hP0⟩ := Subtype.ext (h.trans h0.symm)
    have := congrArg Subtype.val (e.injective this)
    exact singleton_ne_empty v this
  obtain ⟨w, hw⟩ := hne
  refine ⟨w, ?_⟩
  have h1 : e.symm ⟨{w}, hQ w⟩ ≤ ⟨{v}, hv⟩ := by
    rw [← e.le_iff_le, e.apply_symm_apply]
    exact singleton_subset_iff.2 hw
  have h2 : (e.symm ⟨{w}, hQ w⟩).1 ⊆ {v} := h1
  rcases subset_singleton_iff_eq.1 h2 with h | h
  · have h3 : e.symm ⟨{w}, hQ w⟩ = ⟨∅, hP0⟩ := Subtype.ext h
    have h4 := congrArg (fun x => (e x).1) h3
    simp only [e.apply_symm_apply, h0] at h4
    exact absurd h4 (singleton_ne_empty w)
  · have h3 : e.symm ⟨{w}, hQ w⟩ = ⟨{v}, hv⟩ := Subtype.ext h
    rw [← h3, e.apply_symm_apply]

lemma exists_equiv {V W : Type*} {P : Set (Set V)} {Q : Set (Set W)} (hP : ∀ v, {v} ∈ P)
    (hP0 : ∅ ∈ P) (hQ : ∀ w, {w} ∈ Q) (hQ0 : ∅ ∈ Q) (e : P ≃o Q) :
    ∃ φ : V ≃ W, ∀ A, A ∈ P ↔ φ '' A ∈ Q := by
  choose f hf using fun v => atom hP0 hQ hQ0 e v (hP v)
  choose g hg using fun w => atom hQ0 hP hP0 e.symm w (hQ w)
  have hf' : ∀ v, e ⟨{v}, hP v⟩ = ⟨{f v}, hQ _⟩ := fun v => Subtype.ext (hf v)
  have hg' : ∀ w, e.symm ⟨{w}, hQ w⟩ = ⟨{g w}, hP _⟩ := fun w => Subtype.ext (hg w)
  have h1 : ∀ v, g (f v) = v := fun v => by
    have := hg' (f v)
    rw [← hf', e.symm_apply_apply] at this
    exact (singleton_injective (congrArg Subtype.val this)).symm
  have h2 : ∀ w, f (g w) = w := fun w => by
    have := hf' (g w)
    rw [← hg', e.apply_symm_apply] at this
    exact (singleton_injective (congrArg Subtype.val this)).symm
  let φ : V ≃ W := ⟨f, g, h1, h2⟩
  have key : ∀ (A) (hA : A ∈ P), (e ⟨A, hA⟩).1 = φ '' A := by
    intro A hA; ext w
    have : w ∈ (e ⟨A, hA⟩).1 ↔ g w ∈ A := by
      rw [← singleton_subset_iff, ← singleton_subset_iff]
      change (⟨{w}, hQ w⟩ : Q) ≤ _ ↔ (⟨{g w}, hP _⟩ : P) ≤ ⟨A, hA⟩
      rw [← hg', ← e.le_iff_le, e.apply_symm_apply]
    rw [this]
    exact ⟨fun h => ⟨g w, h, h2 w⟩, by rintro ⟨v, hv, rfl⟩; exact (h1 v).symm ▸ hv⟩
  refine ⟨φ, fun A => ⟨fun hA => key A hA ▸ (e ⟨A, hA⟩).2, fun hA => ?_⟩⟩
  have hB := key _ (e.symm ⟨φ '' A, hA⟩).2
  rw [Subtype.coe_eta, e.apply_symm_apply] at hB
  have : A = (e.symm ⟨φ '' A, hA⟩).1 := φ.injective.image_injective hB
  exact this ▸ (e.symm ⟨φ '' A, hA⟩).2

/-! ### Permutation matrices -/

section perm
variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

lemma perm_apply (g : Equiv.Perm Ω) (i j : Ω) :
    g.permMatrix ℝ i j = if g i = j then 1 else 0 := by
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, eq_comm]

/-- The functional with coefficients `c`. -/
noncomputable def fn (c : Ω → Ω → ℝ) : StrongDual ℝ (Matrix Ω Ω ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun N => ∑ i, ∑ j, c i j * N i j
      map_add' := fun M N => by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun r M => by simp [Finset.mul_sum, mul_left_comm] }

lemma fn_perm (c : Ω → Ω → ℝ) (g : Equiv.Perm Ω) : fn c (g.permMatrix ℝ) = ∑ i, c i (g i) := by
  simp [fn, perm_apply]

lemma exists_coeff (l : StrongDual ℝ (Matrix Ω Ω ℝ)) :
    ∃ c : Ω → Ω → ℝ, ∀ g : Equiv.Perm Ω, l (g.permMatrix ℝ) = ∑ i, c i (g i) := by
  refine ⟨fun i j => l (Matrix.single i j 1), fun g => ?_⟩
  conv_lhs => rw [Matrix.matrix_eq_sum_single (g.permMatrix ℝ)]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single (g i)]
  · simp [perm_apply]
  · intro j _ hj; simp [perm_apply, hj.symm]
  · simp

/-- The family of permutation matrices of a set of permutations. -/
abbrev pts (S : Set (Equiv.Perm Ω)) : S → Matrix Ω Ω ℝ := fun g => g.1.permMatrix ℝ

lemma mem_VF_pts {S : Set (Equiv.Perm Ω)} {A : Set S} : A ∈ VF (pts S) ↔
    ∃ (c : Ω → Ω → ℝ) (M : ℝ), (∀ g ∈ S, ∑ i, c i (g i) ≤ M) ∧
      Subtype.val '' A = {g | g ∈ S ∧ ∑ i, c i (g i) = M} := by
  constructor
  · rintro ⟨l, M, h, rfl⟩
    obtain ⟨c, hc⟩ := exists_coeff l
    refine ⟨c, M, fun g hg => hc g ▸ h ⟨g, hg⟩, ?_⟩
    ext g; constructor
    · rintro ⟨g, hg, rfl⟩; exact ⟨g.2, hc g.1 ▸ hg⟩
    · rintro ⟨hg, h'⟩; exact ⟨⟨g, hg⟩, (hc g).trans h', rfl⟩
  · rintro ⟨c, M, h, h'⟩
    refine ⟨fn c, M, fun g => (fn_perm c _).trans_le (h g.1 g.2), ?_⟩
    ext g
    rw [← Subtype.val_injective.mem_set_image, h']
    simp [pts, fn_perm]

lemma perm_injective : Function.Injective fun g : Equiv.Perm Ω => g.permMatrix ℝ := by
  intro g h e
  ext i
  have := congrFun (congrFun e i) (g i)
  simp only [perm_apply, ite_true] at this
  by_contra hne
  rw [ite_eq_right (Ne.symm hne)] at this
  exact one_ne_zero this

lemma singleton_mem (S : Set (Equiv.Perm Ω)) (g : S) : {g} ∈ VF (pts S) := by
  rw [mem_VF_pts]
  refine ⟨fun i j => if g.1 i = j then 1 else 0, Fintype.card Ω, fun h _ => ?_, ?_⟩
  · calc _ ≤ ∑ _i : Ω, (1 : ℝ) := Finset.sum_le_sum fun i _ => by dsimp only; split_ifs <;> norm_num
      _ = _ := by simp
  · ext h
    simp only [image_singleton, mem_singleton_iff, mem_ofPred_eq]
    constructor
    · rintro rfl; exact ⟨g.2, by simp⟩
    · rintro ⟨_, hs⟩
      have h1 : ∑ i, (if g.1 i = h i then (1 : ℝ) else 0) = ∑ _i : Ω, 1 := by simpa using hs
      have h2 := (Finset.sum_eq_sum_iff_of_le (fun i _ => by split_ifs <;> norm_num)).1 h1
      ext i
      have h3 := h2 i (Finset.mem_univ i)
      by_contra hne
      rw [ite_eq_right (fun h => hne h.symm)] at h3
      exact zero_ne_one h3

lemma permPolytope_eq (G : Subgroup (Equiv.Perm Ω)) :
    permPolytope G = convexHull ℝ (range (pts (G : Set (Equiv.Perm Ω)))) := by
  refine congrArg (fun s => convexHull ℝ s) ?_
  ext M; constructor
  · rintro ⟨g, hg, rfl⟩; exact ⟨⟨g, hg⟩, rfl⟩
  · rintro ⟨g, rfl⟩; exact ⟨g.1, g.2, rfl⟩

/-- The permutations whose matrices lie on the face `F` of `P(G)`. -/
def verts (G : Subgroup (Equiv.Perm Ω)) (F : Set (Matrix Ω Ω ℝ)) : Set (Equiv.Perm Ω) :=
  {g | g ∈ G ∧ g.permMatrix ℝ ∈ F}

lemma verts_face {G : Subgroup (Equiv.Perm Ω)} {F : Set (Matrix Ω Ω ℝ)}
    (hF : IsExposed ℝ (permPolytope G) F) : ∃ (c : Ω → Ω → ℝ) (M : ℝ),
      (∀ g ∈ G, ∑ i, c i (g i) ≤ M) ∧ verts G F = {g | g ∈ G ∧ ∑ i, c i (g i) = M} := by
  rw [permPolytope_eq] at hF
  obtain ⟨c, M, h1, h2⟩ := mem_VF_pts.1 (trace_mem _ hF)
  refine ⟨c, M, h1, ?_⟩
  rw [show {g | g ∈ G ∧ ∑ i, c i (g i) = M} = _ from h2.symm]
  ext g; constructor
  · rintro ⟨hg, h⟩; exact ⟨⟨g, hg⟩, h, rfl⟩
  · rintro ⟨g, h, rfl⟩; exact ⟨g.2, h⟩

lemma face_eq {G : Subgroup (Equiv.Perm Ω)} {F : Set (Matrix Ω Ω ℝ)}
    (hF : IsExposed ℝ (permPolytope G) F) : F = convexHull ℝ (range (pts (verts G F))) := by
  rw [permPolytope_eq] at hF
  conv_lhs => rw [face_eq_hull _ hF]
  congr 1; ext M; constructor
  · rintro ⟨g, hg, rfl⟩; exact ⟨⟨g.1, g.2, hg⟩, rfl⟩
  · rintro ⟨g, rfl⟩; exact ⟨⟨g.1, g.2.1⟩, g.2.2, rfl⟩

lemma exposed_of_set {G : Subgroup (Equiv.Perm Ω)} {S : Set (Equiv.Perm Ω)}
    (hS : ∃ (c : Ω → Ω → ℝ) (M : ℝ), (∀ g ∈ G, ∑ i, c i (g i) ≤ M) ∧
      S = {g | g ∈ G ∧ ∑ i, c i (g i) = M}) :
    IsExposed ℝ (permPolytope G) (convexHull ℝ (range (pts S))) := by
  obtain ⟨c, M, h1, h2⟩ := hS
  have hSG : S ⊆ (G : Set (Equiv.Perm Ω)) := by rw [h2]; exact fun g h => h.1
  have h3 : (Subtype.val ⁻¹' S : Set (G : Set (Equiv.Perm Ω))) ∈ VF (pts (G : Set _)) :=
    mem_VF_pts.2 ⟨c, M, h1, by rw [Subtype.image_preimage_coe, inter_eq_right.2 hSG]; exact h2⟩
  have := hull_exposed _ h3
  rw [← permPolytope_eq] at this
  convert this using 2
  ext M; constructor
  · rintro ⟨g, rfl⟩; exact ⟨⟨g.1, hSG g.2⟩, g.2, rfl⟩
  · rintro ⟨g, h, rfl⟩; exact ⟨⟨g.1, h⟩, rfl⟩

/-- A face of a face is a face. -/
lemma sub_face {G : Subgroup (Equiv.Perm Ω)} {S : Set (Equiv.Perm Ω)}
    (hS : ∃ (c : Ω → Ω → ℝ) (M : ℝ), (∀ g ∈ G, ∑ i, c i (g i) ≤ M) ∧
      S = {g | g ∈ G ∧ ∑ i, c i (g i) = M}) (B : Set S) :
    B ∈ VF (pts S) ↔ ∃ (c : Ω → Ω → ℝ) (M : ℝ), (∀ g ∈ G, ∑ i, c i (g i) ≤ M) ∧
      Subtype.val '' B = {g | g ∈ G ∧ ∑ i, c i (g i) = M} := by
  rw [mem_VF_pts]
  obtain ⟨d, N, hN, hT⟩ := hS
  have hSG : ∀ g ∈ S, g ∈ G := fun g hg => by rw [hT] at hg; exact hg.1
  constructor
  · rintro ⟨c, M, h1, h2⟩
    obtain ⟨K, hK⟩ := (Set.finite_range fun g : Equiv.Perm Ω =>
      (∑ i, c i (g i) - M + 1) / (N - ∑ i, d i (g i))).bddAbove
    have e : ∀ g : Equiv.Perm Ω, ∑ i, (K * d i (g i) + c i (g i)) =
        K * ∑ i, d i (g i) + ∑ i, c i (g i) := by
      intro g; rw [Finset.sum_add_distrib, Finset.mul_sum]
    have h3 : ∀ g ∈ G, ∑ i, d i (g i) ≠ N →
        K * ∑ i, d i (g i) + ∑ i, c i (g i) < K * N + M := by
      intro g hg hne
      have h3 : 0 < N - ∑ i, d i (g i) := sub_pos.2 (lt_of_le_of_ne (hN g hg) hne)
      have h4 := hK ⟨g, rfl⟩
      dsimp only at h4
      rw [div_le_iff₀ h3] at h4
      linarith
    refine ⟨fun a b => K * d a b + c a b, K * N + M, fun g hg => ?_, ?_⟩
    · rw [e]
      by_cases h : ∑ i, d i (g i) = N
      · have := h1 g (by rw [hT]; exact ⟨hg, h⟩)
        rw [h]; linarith
      · exact (h3 g hg h).le
    · rw [h2]; ext g
      simp only [mem_ofPred_eq, e]
      constructor
      · rintro ⟨hg, h'⟩
        have hg' := hg
        rw [hT] at hg'
        exact ⟨hg'.1, by rw [hg'.2, h']⟩
      · rintro ⟨hg, h⟩
        by_cases h' : ∑ i, d i (g i) = N
        · exact ⟨by rw [hT]; exact ⟨hg, h'⟩, by rw [h'] at h; linarith⟩
        · exact absurd h (h3 g hg h').ne
  · rintro ⟨c, M, h1, h2⟩
    refine ⟨c, M, fun g hg => h1 g (hSG g hg), ?_⟩
    ext g; constructor
    · intro hg
      have : g ∈ {g | g ∈ G ∧ ∑ i, c i (g i) = M} := h2 ▸ hg
      obtain ⟨g, _, rfl⟩ := hg
      exact ⟨g.2, this.2⟩
    · rintro ⟨hg, h⟩; rw [h2]; exact ⟨hSG g hg, h⟩

lemma comb_verts {G : Subgroup (Equiv.Perm Ω)} {F : Set (Matrix Ω Ω ℝ)}
    (hF : IsExposed ℝ (permPolytope G) F) : Nonempty (Faces F ≃o VF (pts (verts G F))) := by
  have := facesIso (pts (verts G F))
  rw [← face_eq hF] at this
  exact ⟨this⟩

/-- The vertices of the convex hull of permutation matrices are those matrices. -/
lemma extreme_eq (S : Set (Equiv.Perm Ω)) :
    (convexHull ℝ (range (pts S))).extremePoints ℝ = range (pts S) := by
  apply Subset.antisymm extremePoints_convexHull_subset
  rintro _ ⟨g, rfl⟩
  have h := hull_exposed _ (singleton_mem S g)
  rw [image_singleton, convexHull_singleton] at h
  exact isExtreme_singleton.1 h.isExtreme

end perm

end PermPolytope
