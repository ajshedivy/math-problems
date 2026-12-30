import Hegarty
/-! Independent restatement, written by the checking session from the paper's definitions.
Integer equation, all of x, y, z free to coincide, the size as a greatest element, membership in A_b by base-b valuation. -/
def Sol (b x y z : ℤ) : Prop := x + b * y = b ^ 2 * z
/-- sizes of subsets of {1,…,n} with no solution -/
def Sizes (b n : ℕ) : Set ℕ :=
  {k | ∃ S : Finset ℕ, (∀ x ∈ S, 0 < x ∧ x ≤ n) ∧
    (¬ ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, Sol b x y z) ∧ S.card = k}
open Classical in
/-- A_b ∩ [1,n] -/
noncomputable def An (b n : ℕ) : Finset ℕ :=
  (Finset.Icc 1 n).filter (fun x => ∃ u i : ℕ, u > 0 ∧ i ≥ 0 ∧ ¬ b ∣ u ∧ x = u * b ^ (3 * i))
lemma sol_iff (b x y z : ℕ) : Sol b x y z ↔ x + b * y = b ^ 2 * z := by
  unfold Sol; exact_mod_cast Iff.rfl
lemma An_eq (b n : ℕ) : An b n = @Finset.filter ℕ (· ∈ Hegarty.A b) (fun _ => Classical.propDecidable _) (Finset.Icc 1 n) := by
  unfold An Hegarty.A; ext x; simp
open Classical in
theorem conj_2_7 (b n : ℕ) (hb : 4 ≤ b) : IsGreatest (Sizes b n) (An b n).card ∧
    ¬ ∃ x ∈ An b n, ∃ y ∈ An b n, ∃ z ∈ An b n, Sol b x y z := by
  have H := Hegarty.hegarty hb n
  have h1 : ¬ ∃ x ∈ An b n, ∃ y ∈ An b n, ∃ z ∈ An b n, Sol b x y z := by
    rintro ⟨x, hx, y, hy, z, hz, h⟩
    rw [An_eq] at hx hy hz
    exact H.1 x (by exact_mod_cast hx) y (by exact_mod_cast hy) z (by exact_mod_cast hz) ((sol_iff ..).1 h)
  refine ⟨⟨⟨An b n, ?_, h1, rfl⟩, ?_⟩, h1⟩
  · intro x hx; unfold An at hx; have := Finset.mem_Icc.1 (Finset.filter_subset _ _ hx); omega
  · rintro k ⟨S, hS, hf, rfl⟩
    rw [An_eq]
    refine H.2 S (fun x hx => Finset.mem_Icc.2 (by have := hS x hx; omega)) ?_
    intro x hx y hy z hz h
    exact hf ⟨x, by exact_mod_cast hx, y, by exact_mod_cast hy, z, by exact_mod_cast hz, (sol_iff ..).2 h⟩
#print axioms conj_2_7
