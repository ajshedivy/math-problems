import Cyc
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
/-! Checker's bridge: the paper's definition with colours 1..t as natural numbers, and W_c as a maximum. -/
open CyclicInterval
namespace PaperForm
variable {V : Type*} [Fintype V]

structure Col (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ) (c : Sym2 V → ℕ) : Prop where
  range : ∀ e ∈ G.edgeSet, 1 ≤ c e ∧ c e ≤ t
  proper : ∀ v u w : V, G.Adj v u → G.Adj v w → u ≠ w → c s(v, u) ≠ c s(v, w)
  surj : ∀ k, 1 ≤ k → k ≤ t → ∃ e ∈ G.edgeSet, c e = k
  interval : ∀ v : V, 0 < G.degree v → ∃ a : ℕ,
    {k | ∃ u, G.Adj v u ∧ c s(v, u) = k} = {k | ∃ i : ℕ, i < G.degree v ∧ k = (a + i) % t + 1}

/-- `t` ranges over positive integers, as in the paper. -/
def feasible (G : SimpleGraph V) [DecidableRel G.Adj] : Set ℕ := {t | 1 ≤ t ∧ ∃ c, Col G t c}
noncomputable def Wc (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ := sSup (feasible G)

theorem toZMod {G : SimpleGraph V} [DecidableRel G.Adj] {t : ℕ} (ht : 1 ≤ t) {c : Sym2 V → ℕ}
    (h : Col G t c) : IsCyclicIntervalColoring G t (fun e => ((c e : ℕ) : ZMod t)) := by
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
  · intro v hv
    obtain ⟨a, ha⟩ := h.interval v hv
    refine ⟨(a : ZMod t) + 1, ?_⟩
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩
      have : c s(v, u) ∈ {k | ∃ i : ℕ, i < G.degree v ∧ k = (a + i) % t + 1} := ha ▸ ⟨u, hu, rfl⟩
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

/-- Conjecture 40 in the paper's words. -/
theorem c40 (G : SimpleGraph V) [DecidableRel G.Adj] (_ : G.Connected) (hG : G.CliqueFree 3)
    (hN : (feasible G).Nonempty) : Wc G ≤ Fintype.card V :=
  csSup_le hN fun t ⟨ht, c, hc⟩ => conjecture40 G t ht _ (toZMod ht hc) hG

/-- Conjecture 41 in the paper's words. -/
theorem c41 (G : SimpleGraph V) [DecidableRel G.Adj] (_ : G.Connected) (hV : 2 ≤ Fintype.card V)
    (hN : (feasible G).Nonempty) : Wc G + 3 ≤ 2 * Fintype.card V := by
  have : Wc G ≤ 2 * Fintype.card V - 3 := csSup_le hN fun t ⟨ht, c, hc⟩ => by
    have := conjecture41 G t ht _ (toZMod ht hc) hV
    omega
  obtain ⟨t, ht, c, hc⟩ := hN
  have := conjecture41 G t ht _ (toZMod ht hc) hV
  omega

/-- The supremum is a genuine maximum (the set is bounded), so `Wc` is not a junk value. -/
theorem Wc_mem (G : SimpleGraph V) [DecidableRel G.Adj] (hV : 2 ≤ Fintype.card V)
    (hN : (feasible G).Nonempty) : Wc G ∈ feasible G :=
  Nat.sSup_mem hN ⟨2 * Fintype.card V, fun t ⟨ht, c, hc⟩ => by
    have := conjecture41 G t ht _ (toZMod ht hc) hV
    omega⟩
end PaperForm
#print axioms PaperForm.c40
#print axioms PaperForm.c41
#print axioms PaperForm.Wc_mem
