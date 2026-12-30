module

public import CyclicColoring.Main

@[expose] public section

/-! Checker's bridge: the results for any copy of K_n and for K_n on Fin n, and the paper's 1..t, W_c as a maximum. -/
open CyclicInterval
namespace CyclicInterval
variable {V W : Type*} [Fintype V] [Fintype W]
theorem transfer {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H)
    {t : ℕ} {c : Sym2 W → ZMod t} (h : IsCyclicIntervalColoring H t c) :
    IsCyclicIntervalColoring G t (fun s => c (s.map e)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro v u w hu hw hne
    simpa using h.proper (e v) (e u) (e w) (e.map_adj_iff.2 hu) (e.map_adj_iff.2 hw) (e.injective.ne hne)
  · intro x
    obtain ⟨s, hs, hx⟩ := h.surj x
    induction s using Sym2.ind with
    | _ a b =>
      refine ⟨s(e.symm a, e.symm b), ?_, by simpa using hx⟩
      exact e.symm.map_adj_iff.2 hs
  · intro v hv
    have hd : H.degree (e v) = G.degree v := e.degree_eq v
    obtain ⟨a, ha⟩ := h.interval (e v) (hd ▸ hv)
    refine ⟨a, ?_⟩
    rw [← hd, ← ha]
    ext x
    constructor
    · rintro ⟨u, hu, hx⟩; exact ⟨e u, e.map_adj_iff.2 hu, by simpa using hx⟩
    · rintro ⟨u, hu, hx⟩
      refine ⟨e.symm u, ?_, by simpa using hx⟩
      have := e.symm.map_adj_iff.2 hu
      simpa using this
theorem HasWc.iso {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H)
    {w : ℕ} (h : HasWc H w) : HasWc G w := by
  obtain ⟨⟨h1, c, hc⟩, h2⟩ := h
  exact ⟨⟨h1, _, transfer e hc⟩, fun t ⟨ht, c', hc'⟩ => h2 ⟨ht, _, transfer e.symm hc'⟩⟩
/-- `W_c(K_n) = 2n - 3` for `n ≥ 1` divisible by 6, on the usual vertex set `Fin n`. -/
theorem Kn (n : ℕ) (hn : 1 ≤ n) (h6 : 6 ∣ n) : HasWc (⊤ : SimpleGraph (Fin n)) (2 * n - 3) := by
  obtain ⟨j, rfl⟩ := h6
  have e : Fin (6 * j) ≃ Fin 3 × Fin (2 * j) := Fintype.equivOfCardEq (by simp; ring)
  have := HasWc.iso (SimpleGraph.Iso.completeGraph e) (Wc_complete j (by omega))
  rwa [show 2 * (6 * j) - 3 = 12 * j - 3 by omega]
end CyclicInterval
