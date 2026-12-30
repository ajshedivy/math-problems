module

public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.RepresentationTheory.Irreducible
public import Mathlib.Topology.Instances.Matrix
public import PermutationPolytopes.Defs
public import PermutationPolytopes.Geometry
public import PermutationPolytopes.DegreeMain

@[expose] public section

/-!
# Permutation polytopes that need more than `2d` points: the proofs

The definitions and statements are those of `PermutationPolytopes/Degree/Challenge.lean`; the first
three definitions are in `PermutationPolytopes/Defs.lean`. The main arguments are in
`PermutationPolytopes/DegreeMain.lean`. They use sets of vertices in place of faces and matrices of
functions in place of Mathlib's representation theory. This file translates.
-/

namespace PermPolytope

/-! ### Polytopes -/

/-- The dimension of a polytope: the dimension of its affine hull, that is, of the space spanned by the
differences of its points. -/
noncomputable def dim {E : Type*} [AddCommGroup E] [Module ℝ E] (P : Set E) : ℕ :=
  Module.finrank ℝ (vectorSpan ℝ P)

/-! ### Permutation representations -/

/-- The linear representation on the functions `Ω → ℂ` given by an action `ρ` of `G` on `Ω`:
`(g • f) a = f (g⁻¹ • a)`. -/
def permRep {G : Type*} [Group G] {Ω : Type*} (ρ : G →* Equiv.Perm Ω) :
    Representation ℂ G (Ω → ℂ) where
  toFun g := LinearMap.funLeft ℂ ℂ (ρ g⁻¹)
  map_one' := by ext; simp [LinearMap.funLeft]
  map_mul' g h := by ext; simp [LinearMap.funLeft]

/-- `σ` occurs in the permutation representation of `ρ`: there is a nonzero `G`-equivariant linear map
into it. For irreducible `σ` this says that `σ` is a constituent. -/
def Occurs {G : Type*} [Group G] {W : Type*} [AddCommGroup W] [Module ℂ W]
    (σ : Representation ℂ G W) {Ω : Type*} (ρ : G →* Equiv.Perm Ω) : Prop :=
  ∃ f : σ.IntertwiningMap (permRep ρ), f ≠ 0

/-- Two permutation representations of `G` are stably equivalent: they have the same nontrivial
irreducible constituents over `ℂ` (multiplicities are ignored). By Theorem 2.4 of the paper this is
equivalent to its definition. -/
def StablyEquiv {G : Type} [Group G] {Ω Ω' : Type} (ρ : G →* Equiv.Perm Ω)
    (ρ' : G →* Equiv.Perm Ω') : Prop :=
  ∀ (W : Type) [AddCommGroup W] [Module ℂ W] (σ : Representation ℂ G W), σ.IsIrreducible →
    (∃ g, σ g ≠ 1) → (Occurs σ ρ ↔ Occurs σ ρ')

/-! ### Translation -/

lemma oldComb {Ω Ω' : Type} [Fintype Ω] [DecidableEq Ω] [Fintype Ω'] [DecidableEq Ω']
    {G : Subgroup (Equiv.Perm Ω)} {G' : Subgroup (Equiv.Perm Ω')}
    (h : CombEquiv (permPolytope G) (permPolytope G')) : PermPoly.CombEquiv G G' := by
  rw [permPolytope_eq, permPolytope_eq] at h
  obtain ⟨e⟩ := h
  obtain ⟨φ, hφ⟩ := exists_equiv (singleton_mem _) (empty_mem _) (singleton_mem _) (empty_mem _)
    ((facesIso _).symm.trans (e.trans (facesIso _)))
  exact ⟨φ, fun A => mem_VF_pts.symm.trans ((hφ A).trans mem_VF_pts)⟩

lemma dim_eq {G : Type} [Group G] {Ω : Type} [Fintype Ω] [DecidableEq Ω] (ρ : G →* Equiv.Perm Ω) :
    dim (permPolytope ρ.range) = PermPoly.dimP ρ := by
  have h : {M : Matrix Ω Ω ℝ | ∃ g ∈ ρ.range, M = g.permMatrix ℝ} = Set.range (PermPoly.permMat ρ) := by
    have h1 : ∀ g, (ρ g).permMatrix ℝ = PermPoly.permMat ρ g⁻¹ := fun g => by
      ext i j
      simp only [perm_apply, PermPoly.permMat, map_inv, Equiv.Perm.inv_eq_iff_eq]
      exact if_congr eq_comm rfl rfl
    ext M; constructor
    · rintro ⟨_, ⟨g, rfl⟩, rfl⟩; exact ⟨g⁻¹, (h1 g).symm⟩
    · rintro ⟨g, rfl⟩; exact ⟨_, ⟨g⁻¹, rfl⟩, by rw [h1, inv_inv]⟩
  rw [dim, PermPoly.dimP, permPolytope, h, ← direction_affineSpan, affineSpan_convexHull,
    direction_affineSpan]

lemma occurs_iff {G : Type} [Group G] {W : Type} [AddCommGroup W] [Module ℂ W]
    (σ : Representation ℂ G W) {Ω : Type} [Fintype Ω] (ρ : G →* Equiv.Perm Ω) :
    Occurs σ ρ ↔ PermPoly.Occurs σ ρ := by
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨f.toLinearMap, fun h => hf ?_, fun g w a => ?_⟩
    · ext w a
      exact congrFun (LinearMap.congr_fun h w) a
    · exact congrFun (LinearMap.congr_fun (f.isIntertwining' g) w) a
  · rintro ⟨T, hT, h⟩
    refine ⟨⟨T, fun g => ?_⟩, fun h0 => hT ?_⟩
    · ext w a; exact h g w a
    · exact congrArg (fun f => f.toLinearMap) h0

lemma irred_of {G : Type} [Group G] {W : Type} [AddCommGroup W] [Module ℂ W]
    (σ : Representation ℂ G W) (h : PermPoly.Irred σ) : σ.IsIrreducible := by
  obtain ⟨hn, h⟩ := h
  have : Nontrivial (Subrepresentation σ) := by
    refine ⟨⊥, ⊤, fun h' => ?_⟩
    have h1 : (⊥ : Submodule ℂ W) = ⊤ := congrArg (fun s => s.toSubmodule) h'
    exact bot_ne_top h1
  refine ⟨fun s => ?_⟩
  rcases h s.toSubmodule (fun g w hw => s.apply_mem_toSubmodule g hw) with h | h
  · exact .inl (Subrepresentation.toSubmodule_injective h)
  · exact .inr (Subrepresentation.toSubmodule_injective h)

lemma oldStable {G : Type} [Group G] {Ω Ω' : Type} [Fintype Ω] [Fintype Ω']
    {ρ : G →* Equiv.Perm Ω} {ρ' : G →* Equiv.Perm Ω'} (h : StablyEquiv ρ ρ') :
    PermPoly.StablyEquiv ρ ρ' := fun W _ _ σ hσ h1 => by
  rw [← occurs_iff, ← occurs_iff]
  exact h W σ (irred_of σ hσ) h1

/-! ### The example on `Fin 60` -/

lemma card_pt : Fintype.card (PermPoly.Pt 5 2) = 60 := by simp [PermPoly.Pt]

/-- A numbering of the `60` points. -/
noncomputable def num : PermPoly.Pt 5 2 ≃ Fin 60 := Fintype.equivFinOfCardEq card_pt

/-- The action of `Z_2^5 × Z_3^2` on `60` points. -/
noncomputable def rho60 : PermPoly.G 5 2 →* Equiv.Perm (Fin 60) :=
  num.permCongrHom.toMonoidHom.comp (PermPoly.rho (s := 5) (t := 2))

lemma rho60_injective : Function.Injective rho60 :=
  num.permCongrHom.injective.comp (PermPoly.rho_injective 0 0)

lemma rho60_dim : dim (permPolytope rho60.range) ≤ 29 := by
  rw [dim_eq, rho60, PermPoly.dim_congr]
  exact PermPoly.dim_le (s := 5) (t := 2)

lemma btw60 (g h k : PermPoly.G 5 2) : PermPoly.Btw (rho60 g) (rho60 h) (rho60 k) ↔
    PermPoly.Btw (PermPoly.rho g) (PermPoly.rho h) (PermPoly.rho k) := by
  have e : ∀ (g : PermPoly.G 5 2) p, rho60 g (num p) = num (PermPoly.rho g p) := fun g p => by
    change num (PermPoly.rho g (num.symm (num p))) = _
    rw [num.symm_apply_apply]
  constructor
  · intro H p
    have := H (num p)
    simpa only [e, num.injective.eq_iff] using this
  · intro H q
    obtain ⟨p, rfl⟩ := num.surjective q
    simpa only [e, num.injective.eq_iff] using H p

lemma sixty_of_comb (n : ℕ) (G' : Subgroup (Equiv.Perm (Fin n)))
    (h : CombEquiv (permPolytope rho60.range) (permPolytope G')) : 60 ≤ n := by
  obtain ⟨φ, hφ⟩ := oldComb h
  let ρ' : PermPoly.X ≃ rho60.range :=
    (Multiplicative.ofAdd (α := PermPoly.X)).trans (MonoidHom.ofInjective rho60_injective).toEquiv
  have hρ : ∀ x, (ρ' x : Equiv.Perm (Fin 60)) = rho60 (Multiplicative.ofAdd x) := fun _ => rfl
  let w := ρ'.symm (φ.symm 1)
  let ψ : PermPoly.X ≃ G' := ((Equiv.addRight w).trans ρ').trans φ
  have h60 := PermPoly.sixty G' ψ (by simp [ψ, w]) (by
    intro x y z
    change PermPoly.Btw (φ (ρ' (x + w)) : Equiv.Perm (Fin n)) (φ (ρ' (y + w))) (φ (ρ' (z + w))) ↔ _
    rw [← PermPoly.btw_transfer φ hφ, hρ, hρ, hρ, btw60, PermPoly.btw_rho, PermPoly.B_add])
  rwa [Fintype.card_fin] at h60

/-! ### The results -/

/-- A permutation group on `60` points whose polytope has dimension at most `29`, such that every
permutation group with a combinatorially equivalent polytope acts on at least `60` points. -/
theorem needs_sixty_points : ∃ G : Subgroup (Equiv.Perm (Fin 60)), dim (permPolytope G) ≤ 29 ∧
    ∀ (n : ℕ) (G' : Subgroup (Equiv.Perm (Fin n))),
      CombEquiv (permPolytope G) (permPolytope G') → 60 ≤ n := by
  exact ⟨rho60.range, rho60_dim, sixty_of_comb⟩

/-- **Conjecture 5.1 is false**, already in its combinatorial form: it is not true that for every
permutation group `G`, with `d = dim P(G)`, some group of permutations of `2d` points has a polytope
combinatorially equivalent to `P(G)`. -/
theorem conjecture_5_1_false : ¬ ∀ (m : ℕ) (G : Subgroup (Equiv.Perm (Fin m))),
    ∃ G' : Subgroup (Equiv.Perm (Fin (2 * dim (permPolytope G)))),
      CombEquiv (permPolytope G) (permPolytope G') := by
  intro H
  obtain ⟨G, hd, h⟩ := needs_sixty_points
  obtain ⟨G', hG'⟩ := H 60 G
  have := h _ G' hG'
  omega

/-- A faithful permutation representation on `60` points of a finite abelian group, with a polytope of
dimension at most `29`, such that every stably equivalent permutation representation, faithful or not,
has at least `60` points. -/
theorem needs_degree_sixty : ∃ (G : Type) (_ : CommGroup G) (_ : Finite G)
    (ρ : G →* Equiv.Perm (Fin 60)), Function.Injective ρ ∧ dim (permPolytope ρ.range) ≤ 29 ∧
      ∀ (n : ℕ) (ρ' : G →* Equiv.Perm (Fin n)), StablyEquiv ρ ρ' → 60 ≤ n := by
  refine ⟨PermPoly.G 5 2, inferInstance, inferInstance, rho60, rho60_injective, rho60_dim,
    fun n ρ' h => ?_⟩
  have h1 := PermPoly.lower_bound ρ'
    ((PermPoly.stably_congr num PermPoly.rho).trans (oldStable h))
  rwa [Fintype.card_fin] at h1

/-- **Conjecture 5.2 is false**: it is not true that every faithful permutation representation `ρ` of a
finite group is stably equivalent to a permutation representation on `n ≤ 2d` points, where `d` is the
dimension of the permutation polytope of `ρ`. -/
theorem conjecture_5_2_false : ¬ ∀ (G : Type) [Group G] [Finite G] (m : ℕ)
    (ρ : G →* Equiv.Perm (Fin m)), Function.Injective ρ →
      ∃ n ≤ 2 * dim (permPolytope ρ.range), ∃ ρ' : G →* Equiv.Perm (Fin n), StablyEquiv ρ ρ' := by
  intro H
  obtain ⟨G, _, _, ρ, hρ, hd, h⟩ := needs_degree_sixty
  obtain ⟨n, hn, ρ', h'⟩ := H G 60 ρ hρ
  have := h n ρ' h'
  omega

end PermPolytope
