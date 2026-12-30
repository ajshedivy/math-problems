import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Nat
import Rado
/-! Independent restatement: colourings live only on [1,N], and R is the infimum of forced N. -/
abbrev I (N : ℕ) := {v : ℕ // 1 ≤ v ∧ v ≤ N}
def F3 (a N : ℕ) : Prop := ∀ c : I N → Fin 2, ∃ x y w : I N,
  x.1 + a * (x.1 + y.1) = 2 * a * w.1 ∧ c x = c y ∧ c y = c w
def F4 (a N : ℕ) : Prop := ∀ c : I N → Fin 2, ∃ x y z w : I N,
  x.1 + a * (y.1 + z.1) = 2 * a * w.1 ∧ c x = c y ∧ c y = c z ∧ c z = c w
def tb : Fin 2 → Bool := fun i => i = 1
def bt : Bool → Fin 2 := fun b => if b then 1 else 0
lemma bt_inj : ∀ {p q}, bt p = bt q → p = q := by decide
lemma tb_inj : ∀ {p q}, tb p = tb q → p = q := by decide
lemma e3 (a N) : F3 a N ↔ Rado.Forced3 a N := by
  constructor
  · intro h c
    obtain ⟨x, y, w, e, p, q⟩ := h fun v => bt (c v.1)
    exact ⟨x, y, w, x.2, y.2, w.2, e, bt_inj p, bt_inj q⟩
  · intro h c
    obtain ⟨x, y, w, hx, hy, hw, e, p, q⟩ := h fun v => if hv : 1 ≤ v ∧ v ≤ N then tb (c ⟨v, hv⟩) else false
    simp only [hx, hy, hw, and_self, dite_true] at p q
    exact ⟨⟨x, hx⟩, ⟨y, hy⟩, ⟨w, hw⟩, e, tb_inj p, tb_inj q⟩
lemma e4 (a N) : F4 a N ↔ Rado.Forced4 a N := by
  constructor
  · intro h c
    obtain ⟨x, y, z, w, e, p, q, r⟩ := h fun v => bt (c v.1)
    exact ⟨x, y, z, w, x.2, y.2, z.2, w.2, e, bt_inj p, bt_inj q, bt_inj r⟩
  · intro h c
    obtain ⟨x, y, z, w, hx, hy, hz, hw, e, p, q, r⟩ :=
      h fun v => if hv : 1 ≤ v ∧ v ≤ N then tb (c ⟨v, hv⟩) else false
    simp only [hx, hy, hz, hw, and_self, dite_true] at p q r
    exact ⟨⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩, ⟨w, hw⟩, e, tb_inj p, tb_inj q, tb_inj r⟩
theorem printed {a : ℕ} (ha : 3 ≤ a) : IsLeast {N | F3 a N} (a ^ 2) := by
  simp only [e3]; exact Rado.conjecture_6_2 ha
theorem fourvar {a : ℕ} (ha : 3 ≤ a) : IsLeast {N | F4 a N} (a ^ 2) := by
  simp only [e4]; exact Rado.conjecture_6_2_four ha
#print axioms printed
#print axioms fourvar
