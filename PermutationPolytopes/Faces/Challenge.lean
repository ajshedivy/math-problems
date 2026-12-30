module

public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.Topology.Instances.Matrix

@[expose] public section

/-!
# Which polytopes are faces of permutation polytopes?

The *permutation polytope* `P(G)` of a permutation group `G` is the convex hull of the permutation
matrices of its elements. The theorems below answer three conjectures of B. Baumeister, C. Haase,
B. Nill and A. Paffenholz, *On permutation polytopes*, Adv. Math. 222 (2009), 431-452,
arXiv:0709.1615, about the polytopes that occur as faces of permutation polytopes (numbering of the
arXiv version):

* Conjecture 4.4, that two types of four-dimensional polytopes, `Q₁` and `Q₂`, do not occur: true.
* Conjecture 5.6, that free sums of centrally symmetric faces occur: true.
* Conjecture 5.7, that the wedge over a face `F'` of a face `F` occurs if, or only if, the complement
  of `F'` in `F` is a face of `F`: "only if" is true, "if" is false.

Two points of interpretation matter. `Q₁` and `Q₂` are defined in Table 2 of the paper by their facets;
the lists used here are our reading of that table. And the counterexample to "if" is a wedge over a
face that is not a facet.
-/

namespace PermPolytope

/-! ### Polytopes and their faces -/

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

/-! ### The results -/

/-- **Conjecture 4.4 is true for `Q₁`**: no face `F` of a permutation polytope has the combinatorial
type of `Q₁`. -/
theorem conjecture_4_4_Q₁ (n : ℕ) (G : Subgroup (Equiv.Perm (Fin n))) (F : Set (Matrix (Fin n) (Fin n) ℝ))
    (hF : IsExposed ℝ (permPolytope G) F) : IsEmpty (Faces F ≃o FacesOfFacets Q₁) := by
  sorry

/-- **Conjecture 4.4 is true for `Q₂`**: no face `F` of a permutation polytope has the combinatorial
type of `Q₂`. -/
theorem conjecture_4_4_Q₂ (n : ℕ) (G : Subgroup (Equiv.Perm (Fin n))) (F : Set (Matrix (Fin n) (Fin n) ℝ))
    (hF : IsExposed ℝ (permPolytope G) F) : IsEmpty (Faces F ≃o FacesOfFacets Q₂) := by
  sorry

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
  sorry

/-- **The "only if" half of Conjecture 5.7 is true.** Let `F` be a face of a permutation polytope. If
the wedge over a face `F'` of `F` is combinatorially equivalent to a face `Q` of some permutation
polytope, then the complement of `F'` in `F` is a face of `F`. -/
theorem conjecture_5_7_only_if (n : ℕ) (G : Subgroup (Equiv.Perm (Fin n)))
    (F : Set (Matrix (Fin n) (Fin n) ℝ)) (hF : IsExposed ℝ (permPolytope G) F)
    (h : Matrix (Fin n) (Fin n) ℝ →ᵃ[ℝ] ℝ) (h0 : ∀ x ∈ F, 0 ≤ h x)
    (k : ℕ) (H : Subgroup (Equiv.Perm (Fin k))) (Q : Set (Matrix (Fin k) (Fin k) ℝ))
    (hQ : IsExposed ℝ (permPolytope H) Q) (hW : CombEquiv (wedge F h) Q) :
    IsExposed ℝ F (complement F h) := by
  sorry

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
  sorry

end PermPolytope
