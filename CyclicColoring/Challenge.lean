module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Order.Bounds.Basic

@[expose] public section

/-!
# Interval cyclic edge-colorings with many colors

An *interval cyclic `t`-coloring* of a finite simple graph is a proper edge-coloring with the colors
`1, ..., t`, all of them used, in which the colors at every vertex are consecutive modulo `t`.
`W_c(G)` is the greatest `t` for which `G` has such a coloring.

P. A. Petrosyan and S. T. Mkhitaryan, *Interval cyclic edge-colorings of graphs*, Discrete Math. 339
(2016), 1848-1860, arXiv:1411.0290, conjectured that a connected graph `G` that has one satisfies

* `W_c(G) ≤ |V(G)|` if `G` is triangle-free (Conjecture 40), and
* `W_c(G) ≤ 2|V(G)| - 3` if `G` has at least two vertices (Conjecture 41).

(Numbering of the arXiv version.) The theorems below state both, a bound in terms of the largest
degree, and two families of graphs for which the bounds are attained.
-/

namespace CyclicColoring

universe u
variable {V : Type u} [Fintype V]

/-- `IsColoring G t c`: the map `c`, read only on the edges of `G`, is an *interval cyclic
`t`-coloring* of `G`. This is the definition of Petrosyan and Mkhitaryan, with the colors
`1, ..., t`. Values of `c` on pairs that are not edges play no role. -/
structure IsColoring (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ) (c : Sym2 V → ℕ) : Prop where
  /-- Every edge has a color between `1` and `t`. -/
  range : ∀ e ∈ G.edgeSet, 1 ≤ c e ∧ c e ≤ t
  /-- The coloring is proper: distinct edges at a common vertex have distinct colors. -/
  proper : ∀ v u w : V, G.Adj v u → G.Adj v w → u ≠ w → c s(v, u) ≠ c s(v, w)
  /-- Each of the colors `1, ..., t` is used. -/
  surj : ∀ k, 1 ≤ k → k ≤ t → ∃ e ∈ G.edgeSet, c e = k
  /-- At each vertex `v`, of degree `d`, the colors of the edges are `d` consecutive colors in the
  cyclic order `1, 2, ..., t, 1, ...`, starting from some color `(a mod t) + 1`. -/
  interval : ∀ v : V, ∃ a : ℕ,
    {k | ∃ u, G.Adj v u ∧ c s(v, u) = k} = {k | ∃ i < G.degree v, k = (a + i) % t + 1}

/-- The set of all `t ≥ 1` for which `G` has an interval cyclic `t`-coloring. When this set is not
empty its greatest element is the number that Petrosyan and Mkhitaryan call `W_c(G)`. -/
def colorCounts (G : SimpleGraph V) [DecidableRel G.Adj] : Set ℕ :=
  {t | 1 ≤ t ∧ ∃ c : Sym2 V → ℕ, IsColoring G t c}

/-- **Conjecture 40** of Petrosyan and Mkhitaryan: `W_c(G) ≤ |V(G)|` for triangle-free `G`. Here
`CliqueFree 3` says that `G` has no triangle. The conjecture is stated for connected graphs;
connectedness is not needed. A bound for every `t` in `colorCounts G` is a bound for `W_c(G)`. -/
theorem conjecture_40 (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.CliqueFree 3)
    (t : ℕ) (ht : t ∈ colorCounts G) : t ≤ Fintype.card V := by
  sorry

/-- **Conjecture 41** of Petrosyan and Mkhitaryan: `W_c(G) ≤ 2|V(G)| - 3` for every `G` with at least
two vertices, written without subtraction. Connectedness is again not needed. -/
theorem conjecture_41 (G : SimpleGraph V) [DecidableRel G.Adj] (hV : 2 ≤ Fintype.card V)
    (t : ℕ) (ht : t ∈ colorCounts G) : t + 3 ≤ 2 * Fintype.card V := by
  sorry

/-- **A bound in terms of the degrees.** If every degree of `G` is at most `D`, where `D ≥ 2`, then
`W_c(G) ≤ 2 |V(G)| (D - 1) / D`, written without division. -/
theorem degree_bound (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℕ) (hD : 2 ≤ D)
    (hdeg : ∀ v, G.degree v ≤ D) (t : ℕ) (ht : t ∈ colorCounts G) :
    D * t ≤ 2 * (D - 1) * Fintype.card V := by
  sorry

/-- **Conjecture 41 is best possible for infinitely many orders**: `W_c(K_n) = 2n - 3` for every
positive multiple `n` of `6`. -/
theorem complete_graph (n : ℕ) (hn : 0 < n) (h6 : 6 ∣ n) :
    IsGreatest (colorCounts (⊤ : SimpleGraph (Fin n))) (2 * n - 3) := by
  sorry

/-- `W_c(K_{m,n}) = m + n` for `m, n ≥ 2`, so Conjecture 40 is best possible as well. (The lower bound
is already in the paper of Petrosyan and Mkhitaryan.) -/
theorem complete_bipartite_graph (m n : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n)
    [DecidableRel (completeBipartiteGraph (Fin m) (Fin n)).Adj] :
    IsGreatest (colorCounts (completeBipartiteGraph (Fin m) (Fin n))) (m + n) := by
  sorry

end CyclicColoring
