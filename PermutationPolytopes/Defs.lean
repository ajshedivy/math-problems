module

public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.Topology.Instances.Matrix

@[expose] public section

/-! The definitions shared by the two challenge files. -/

namespace PermPolytope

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

end PermPolytope
