module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Order.Bounds.Basic
public import CyclicColoring.Transfer

@[expose] public section

/-!
# Interval cyclic edge-colorings with many colors: the proofs

The definitions and statements are those of `CyclicColoring/Challenge.lean`. The proofs are in
`CyclicColoring/Main.lean`, where the colors are residues modulo `t`. This file translates between
the colors `1, ..., t` and the residues.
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

/-- Colors `1, ..., t` read modulo `t`. -/
theorem toResidues {G : SimpleGraph V} [DecidableRel G.Adj] {t : ℕ} (ht : 1 ≤ t) {c : Sym2 V → ℕ}
    (h : IsColoring G t c) :
    CyclicInterval.IsCyclicIntervalColoring G t (fun e => ((c e : ℕ) : ZMod t)) := by
  have : NeZero t := ⟨by omega⟩
  refine ⟨?_, ?_, ?_⟩
  · intro v u w hu hw hne heq
    have h1 := h.range s(v, u) hu
    have h2 := h.range s(v, w) hw
    apply h.proper v u w hu hw hne
    have h3 := (ZMod.natCast_eq_natCast_iff _ _ _).1 heq
    have h4 : (c s(v, u) : ℤ) ≡ c s(v, w) [ZMOD t] := (Int.natCast_modEq_iff).2 h3
    obtain ⟨k, hk⟩ := h4.dvd
    have : k = 0 := by
      have ht' : (0 : ℤ) < t := by exact_mod_cast ht
      have a1 : (t : ℤ) * k < t * 1 := by omega
      have a2 : (t : ℤ) * (-1) < t * k := by omega
      have b1 := lt_of_mul_lt_mul_left a1 ht'.le
      have b2 := lt_of_mul_lt_mul_left a2 ht'.le
      omega
    subst this
    omega
  · intro x
    have hv := ZMod.val_lt x
    rcases Nat.eq_zero_or_pos x.val with h0 | h0
    · obtain ⟨e, he, hc⟩ := h.surj t ht le_rfl
      refine ⟨e, he, ?_⟩
      simp only [hc, ZMod.natCast_self]
      exact ((ZMod.val_eq_zero x).1 h0).symm
    · obtain ⟨e, he, hc⟩ := h.surj x.val h0 hv.le
      refine ⟨e, he, ?_⟩
      simp only [hc, ZMod.natCast_val, ZMod.cast_id', id]
  · intro v _
    obtain ⟨a, ha⟩ := h.interval v
    refine ⟨(a : ZMod t) + 1, ?_⟩
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩
      have : c s(v, u) ∈ {k | ∃ i < G.degree v, k = (a + i) % t + 1} := ha ▸ ⟨u, hu, rfl⟩
      obtain ⟨i, hi, hk⟩ := this
      refine ⟨i, hi, ?_⟩
      simp only [hk]
      push_cast [ZMod.natCast_mod]
      ring
    · rintro ⟨i, hi, rfl⟩
      have : (a + i) % t + 1 ∈ {k | ∃ u, G.Adj v u ∧ c s(v, u) = k} := ha ▸ ⟨i, hi, rfl⟩
      obtain ⟨u, hu, hk⟩ := this
      refine ⟨u, hu, ?_⟩
      simp only [hk]
      push_cast [ZMod.natCast_mod]
      ring

/-- Residues modulo `t` written as the colors `1, ..., t`. -/
theorem ofResidues {G : SimpleGraph V} [DecidableRel G.Adj] {t : ℕ} (ht : 1 ≤ t)
    {c : Sym2 V → ZMod t} (h : CyclicInterval.IsCyclicIntervalColoring G t c) :
    IsColoring G t (fun e => (c e - 1).val + 1) := by
  have : NeZero t := ⟨by omega⟩
  refine ⟨fun e _ => ⟨by omega, ZMod.val_lt _⟩, ?_, ?_, ?_⟩
  · intro v u w hu hw hne heq
    apply h.proper v u w hu hw hne
    have h1 : (c s(v, u) - 1).val = (c s(v, w) - 1).val := by simpa using heq
    exact sub_left_injective (ZMod.val_injective t h1)
  · intro k h1 h2
    obtain ⟨e, he, hc⟩ := h.surj (k : ZMod t)
    refine ⟨e, he, ?_⟩
    have : ((k : ZMod t) - 1) = ((k - 1 : ℕ) : ZMod t) := by rw [Nat.cast_sub h1, Nat.cast_one]
    simp only [hc, this, ZMod.val_natCast]
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  · intro v
    rcases Nat.eq_zero_or_pos (G.degree v) with h0 | h0
    · refine ⟨0, Set.ext fun k => ⟨?_, ?_⟩⟩
      · rintro ⟨u, hu, -⟩
        exact absurd ((G.degree_pos_iff_exists_adj v).2 ⟨u, hu⟩) (by omega)
      · rintro ⟨i, hi, -⟩; omega
    · obtain ⟨a, ha⟩ := h.interval v h0
      have key : ∀ i : ℕ, (a + i - 1).val = ((a - 1).val + i) % t := by
        intro i
        have : a + i - 1 = (((a - 1).val + i : ℕ) : ZMod t) := by
          push_cast [ZMod.natCast_val, ZMod.cast_id', id]; ring
        rw [this, ZMod.val_natCast]
      refine ⟨(a - 1).val, Set.ext fun k => ⟨?_, ?_⟩⟩
      · rintro ⟨u, hu, rfl⟩
        have : c s(v, u) ∈ {x | ∃ i : ℕ, i < G.degree v ∧ x = a + i} := ha ▸ ⟨u, hu, rfl⟩
        obtain ⟨i, hi, hk⟩ := this
        exact ⟨i, hi, by simp only [hk, key]⟩
      · rintro ⟨i, hi, rfl⟩
        have : a + i ∈ {x | ∃ u, G.Adj v u ∧ c s(v, u) = x} := ha ▸ ⟨i, hi, rfl⟩
        obtain ⟨u, hu, hk⟩ := this
        exact ⟨u, hu, by simp only [hk, key]⟩

theorem colorCounts_eq (G : SimpleGraph V) [DecidableRel G.Adj] : colorCounts G =
    {t | 1 ≤ t ∧ ∃ c : Sym2 V → ZMod t, CyclicInterval.IsCyclicIntervalColoring G t c} :=
  Set.ext fun _ => ⟨fun ⟨ht, _, hc⟩ => ⟨ht, _, toResidues ht hc⟩,
    fun ⟨ht, _, hc⟩ => ⟨ht, _, ofResidues ht hc⟩⟩

/-- **Conjecture 40** of Petrosyan and Mkhitaryan: `W_c(G) ≤ |V(G)|` for triangle-free `G`. Here
`CliqueFree 3` says that `G` has no triangle. The conjecture is stated for connected graphs;
connectedness is not needed. A bound for every `t` in `colorCounts G` is a bound for `W_c(G)`. -/
theorem conjecture_40 (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.CliqueFree 3)
    (t : ℕ) (ht : t ∈ colorCounts G) : t ≤ Fintype.card V := by
  obtain ⟨h1, c, hc⟩ := ht
  exact CyclicInterval.conjecture40 G t h1 _ (toResidues h1 hc) hG

/-- **Conjecture 41** of Petrosyan and Mkhitaryan: `W_c(G) ≤ 2|V(G)| - 3` for every `G` with at least
two vertices, written without subtraction. Connectedness is again not needed. -/
theorem conjecture_41 (G : SimpleGraph V) [DecidableRel G.Adj] (hV : 2 ≤ Fintype.card V)
    (t : ℕ) (ht : t ∈ colorCounts G) : t + 3 ≤ 2 * Fintype.card V := by
  obtain ⟨h1, c, hc⟩ := ht
  exact CyclicInterval.conjecture41 G t h1 _ (toResidues h1 hc) hV

/-- **A bound in terms of the degrees.** If every degree of `G` is at most `D`, where `D ≥ 2`, then
`W_c(G) ≤ 2 |V(G)| (D - 1) / D`, written without division. -/
theorem degree_bound (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℕ) (hD : 2 ≤ D)
    (hdeg : ∀ v, G.degree v ≤ D) (t : ℕ) (ht : t ∈ colorCounts G) :
    D * t ≤ 2 * (D - 1) * Fintype.card V := by
  obtain ⟨h1, c, hc⟩ := ht
  exact CyclicInterval.degree_bound G t h1 _ (toResidues h1 hc) D hD hdeg

/-- **Conjecture 41 is best possible for infinitely many orders**: `W_c(K_n) = 2n - 3` for every
positive multiple `n` of `6`. -/
theorem complete_graph (n : ℕ) (hn : 0 < n) (h6 : 6 ∣ n) :
    IsGreatest (colorCounts (⊤ : SimpleGraph (Fin n))) (2 * n - 3) := by
  rw [colorCounts_eq]
  exact CyclicInterval.Kn n hn h6

/-- `W_c(K_{m,n}) = m + n` for `m, n ≥ 2`, so Conjecture 40 is best possible as well. (The lower bound
is already in the paper of Petrosyan and Mkhitaryan.) -/
theorem complete_bipartite_graph (m n : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n)
    [DecidableRel (completeBipartiteGraph (Fin m) (Fin n)).Adj] :
    IsGreatest (colorCounts (completeBipartiteGraph (Fin m) (Fin n))) (m + n) := by
  rw [colorCounts_eq]
  exact CyclicInterval.Wc_completeBipartite m n hm hn

end CyclicColoring
