module

public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.RepresentationTheory.Irreducible
public import Mathlib.Topology.Instances.Matrix

@[expose] public section

/-!
# Permutation polytopes that need more than `2d` points

The *permutation polytope* `P(G)` of a permutation group `G` is the convex hull of the permutation
matrices of its elements. B. Baumeister, C. Haase, B. Nill and A. Paffenholz, *On permutation
polytopes*, Adv. Math. 222 (2009), 431-452, arXiv:0709.1615, made two conjectures about the number of
points needed for a permutation polytope of dimension `d` (numbering of the arXiv version):

* Conjecture 5.1: every `d`-dimensional permutation polytope is combinatorially equivalent to `P(G)`
  for some group `G` of permutations of `2d` points.
* Conjecture 5.2: every faithful permutation representation of a finite group whose polytope has
  dimension `d` is stably equivalent to one on at most `2d` points.

Both are false. The group `Z_2^5 × Z_3^2` acts on `60` points with a polytope of dimension at most `29`,
and `60` points are needed in both senses.
-/

namespace PermPolytope

/-! ### Polytopes -/

/-- The faces of a polytope `P`, the empty face and `P` itself included, ordered by inclusion. For a
polytope the faces are exactly the subsets exposed by linear functionals. -/
abbrev Faces {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] (P : Set E) : Type _ :=
  {F : Set E // IsExposed ℝ P F}

/-- Two polytopes are combinatorially equivalent: their face lattices are isomorphic. -/
def CombEquiv {E E' : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [AddCommGroup E']
    [Module ℝ E'] [TopologicalSpace E'] (P : Set E) (Q : Set E') : Prop :=
  Nonempty (Faces P ≃o Faces Q)

/-- The permutation polytope `P(G)` of a permutation group `G`: the convex hull of the permutation
matrices of the elements of `G`. -/
def permPolytope {Ω : Type*} [DecidableEq Ω] (G : Subgroup (Equiv.Perm Ω)) : Set (Matrix Ω Ω ℝ) :=
  convexHull ℝ {M | ∃ g ∈ G, M = g.permMatrix ℝ}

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

/-! ### The results -/

/-- A permutation group on `60` points whose polytope has dimension at most `29`, such that every
permutation group with a combinatorially equivalent polytope acts on at least `60` points. -/
theorem needs_sixty_points : ∃ G : Subgroup (Equiv.Perm (Fin 60)), dim (permPolytope G) ≤ 29 ∧
    ∀ (n : ℕ) (G' : Subgroup (Equiv.Perm (Fin n))),
      CombEquiv (permPolytope G) (permPolytope G') → 60 ≤ n := by
  sorry

/-- **Conjecture 5.1 is false**, already in its combinatorial form: it is not true that for every
permutation group `G`, with `d = dim P(G)`, some group of permutations of `2d` points has a polytope
combinatorially equivalent to `P(G)`. -/
theorem conjecture_5_1_false : ¬ ∀ (m : ℕ) (G : Subgroup (Equiv.Perm (Fin m))),
    ∃ G' : Subgroup (Equiv.Perm (Fin (2 * dim (permPolytope G)))),
      CombEquiv (permPolytope G) (permPolytope G') := by
  sorry

/-- A faithful permutation representation on `60` points of a finite abelian group, with a polytope of
dimension at most `29`, such that every stably equivalent permutation representation, faithful or not,
has at least `60` points. -/
theorem needs_degree_sixty : ∃ (G : Type) (_ : CommGroup G) (_ : Finite G)
    (ρ : G →* Equiv.Perm (Fin 60)), Function.Injective ρ ∧ dim (permPolytope ρ.range) ≤ 29 ∧
      ∀ (n : ℕ) (ρ' : G →* Equiv.Perm (Fin n)), StablyEquiv ρ ρ' → 60 ≤ n := by
  sorry

/-- **Conjecture 5.2 is false**: it is not true that every faithful permutation representation `ρ` of a
finite group is stably equivalent to a permutation representation on `n ≤ 2d` points, where `d` is the
dimension of the permutation polytope of `ρ`. -/
theorem conjecture_5_2_false : ¬ ∀ (G : Type) [Group G] [Finite G] (m : ℕ)
    (ρ : G →* Equiv.Perm (Fin m)), Function.Injective ρ →
      ∃ n ≤ 2 * dim (permPolytope ρ.range), ∃ ρ' : G →* Equiv.Perm (Fin n), StablyEquiv ρ ρ' := by
  sorry

end PermPolytope
