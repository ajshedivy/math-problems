import Hued
import Mathlib.Data.ENat.Lattice
import Mathlib.Data.ENat.Basic
/-! Checker's restatement of arXiv:2612.46373 Section 5 (1) in the paper's own terms, derived from Hued.lean. -/
open Hued
namespace Audit

/-- The paper's R_k^r(G), as an actual graph on the (k,r)-colourings (C1, C2). -/
def R {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (k r : ℕ) :
    SimpleGraph {c : V → Fin k // (∀ u v, G.Adj u v → c u ≠ c v) ∧
      ∀ v, min (G.degree v) r ≤ ((G.neighborFinset v).image c).card} where
  Adj c c' := ∃! v, c.1 v ≠ c'.1 v
  symm := ⟨fun c c' h => by simpa [ne_comm] using h⟩
  loopless := ⟨fun c h => by obtain ⟨v, hv, -⟩ := h; exact hv rfl⟩

/-- m_r(G): least positive K with R_k^r(G) nonempty and connected for all k ≥ K (⊤ if there is none).
`SimpleGraph.Connected` includes nonemptiness. -/
noncomputable def mr {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : ℕ) : ℕ∞ := ⨅ K : {K : ℕ // 0 < K ∧ ∀ k ≥ K, (R G k r).Connected}, ((K : ℕ) : ℕ∞)

/-- m_r of the class of K₄-minor-free graphs with nonempty vertex set: the supremum. -/
noncomputable def mrK4 (r : ℕ) : ℕ∞ :=
  ⨆ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (_ : Nonempty V) (G : SimpleGraph V)
    (_ : DecidableRel G.Adj) (_ : K4MinorFree G), mr G r

lemma toReconf {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k r : ℕ) (h : (R G k r).Connected) : ReconfConnected G k r := by
  obtain ⟨c0⟩ := h.nonempty
  refine ⟨⟨c0.1, c0.2⟩, fun c c' hc hc' => ?_⟩
  obtain ⟨w⟩ := h.preconnected ⟨c, hc⟩ ⟨c', hc'⟩
  have key : ∀ a b, (R G k r).Walk a b → Relation.ReflTransGen (Step G r) a.1 b.1 := by
    intro a b w
    induction w with
    | nil => exact .refl
    | @cons a b _ hab _ ih =>
      obtain ⟨v, hv, hu⟩ := hab
      exact .head ⟨a.2, b.2, v, hv, fun u hne => by_contra fun h' => hne (hu u h')⟩ ih
  exact key _ _ w

theorem lower (r : ℕ) (hr : 5 ≤ r) (hodd : Odd r) : ((3 * r / 2 + 3 : ℕ) : ℕ∞) ≤ mrK4 r := by
  obtain ⟨n, rfl⟩ := hodd
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have h1 : ((3 * (2 * (m + 2) + 1) / 2 + 3 : ℕ) : ℕ∞) ≤ mr (Gr m) (2 * (m + 2) + 1) := by
    refine le_iInf fun ⟨K, hK0, hK⟩ => ?_
    refine Nat.cast_le.2 ?_
    by_contra h; dsimp only at h
    exact not_connected m (toReconf _ _ _ (hK (3 * (m + 3)) (by omega)))
  refine h1.trans ?_
  unfold mrK4
  refine le_iSup_of_le (V m) ?_
  refine le_iSup_of_le inferInstance ?_
  refine le_iSup_of_le inferInstance ?_
  refine le_iSup_of_le ⟨((0, 0) : V m)⟩ ?_
  refine le_iSup_of_le (Gr m) ?_
  refine le_iSup_of_le inferInstance ?_
  exact le_iSup_of_le (minorFree m) le_rfl

/-- "Does m_r(K) = ⌊3r/2⌋ + 2 hold for every odd r ≥ 5?" No; it fails for each of them. -/
theorem answer_no (r : ℕ) (hr : 5 ≤ r) (hodd : Odd r) : mrK4 r ≠ ((3 * r / 2 + 2 : ℕ) : ℕ∞) := by
  intro h
  have := lower r hr hodd
  rw [h, Nat.cast_le] at this
  omega
end Audit
#print axioms Hued.lower_bound
#print axioms Audit.lower
#print axioms Audit.answer_no
#check @Hued.lower_bound
