import Mathlib.Combinatorics.SimpleGraph.Clique
import EC
/-! Independent restatement of the published conjecture with Mathlib's SimpleGraph, derived from EC.lean. -/
abbrev V (n : ℕ) := {x : Fin n → Option Bool // x ≠ fun _ => none}
/-- adjacent iff exactly one coordinate has 0 in one word and 1 in the other -/
def ECG (n : ℕ) : SimpleGraph (V n) where
  Adj x y := ∃! i, ∃ b : Bool, x.1 i = some b ∧ y.1 i = some (!b)
  symm := ⟨by
    rintro x y ⟨i, ⟨b, h1, h2⟩, hu⟩
    exact ⟨i, ⟨!b, h2, by simpa using h1⟩, fun j ⟨c, h3, h4⟩ => hu j ⟨!c, h4, by simpa using h3⟩⟩⟩
  loopless := ⟨by rintro x ⟨i, ⟨b, h1, h2⟩, _⟩; rw [h1] at h2; cases b <;> simp at h2⟩
lemma clash_iff (a b : Option Bool) :
    ExtendedCube.Clash a b ↔ ∃ c : Bool, a = some c ∧ b = some (!c) := by
  revert a b; unfold ExtendedCube.Clash; decide
lemma adj_iff {n} (x y : V n) : (ECG n).Adj x y ↔ ExtendedCube.dist x.1 y.1 = 1 := by
  unfold ExtendedCube.dist
  rw [Finset.card_eq_one]
  constructor
  · rintro ⟨i, hi, hu⟩
    refine ⟨i, Finset.ext fun j => ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, clash_iff]
    exact ⟨hu j, fun h => h ▸ hi⟩
  · rintro ⟨i, hi⟩
    have h : ∀ j, (∃ c : Bool, x.1 j = some c ∧ y.1 j = some (!c)) ↔ j = i := fun j => by
      have := Finset.ext_iff.1 hi j
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, clash_iff] using this
    exact ⟨i, (h i).2 rfl, fun j hj => (h j).1 hj⟩
lemma indep_map {n} (S : Finset (V n)) (h : (ECG n).IsIndepSet (S : Set (V n))) :
    ExtendedCube.Indep (S.map (Function.Embedding.subtype _)) := by
  constructor
  · intro hm
    obtain ⟨a, _, h2⟩ := Finset.mem_map.1 hm
    exact a.2 h2
  · intro x hx y hy hd
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.1 hy
    have hadj : (ECG n).Adj a b := (adj_iff a b).2 hd
    exact h ha hb hadj.ne hadj
/-- alpha(EC(n)) = 2^n - 1 -/
theorem part1 (n : ℕ) : (ECG n).indepNum = 2 ^ n - 1 := by
  apply le_antisymm
  · obtain ⟨S, hS⟩ := (ECG n).exists_isNIndepSet_indepNum
    rw [← hS.card_eq, ← Finset.card_map (Function.Embedding.subtype _)]
    exact ExtendedCube.indep_card (indep_map S hS.isIndepSet)
  · obtain ⟨⟨S, hS, hc⟩, _⟩ := ExtendedCube.independence_number n
    have hne : ∀ x ∈ S, x ≠ fun _ => none := fun x hx e => hS.1 (e ▸ hx)
    have hi : (ECG n).IsIndepSet ((S.subtype fun x => x ≠ fun _ => none : Finset (V n)) : Set (V n)) := by
      intro a ha b hb _ hadj
      exact hS.2 a.1 (by simpa using ha) b.1 (by simpa using hb) ((adj_iff a b).1 hadj)
    have := hi.card_le_indepNum
    rwa [Finset.card_subtype, Finset.filter_true_of_mem hne, hc] at this
/-- every independent set of that size is support-dominated by one full-rank vertex -/
theorem part2 {n : ℕ} (S : Finset (V n)) (h : (ECG n).IsIndepSet (S : Set (V n)))
    (hc : S.card = 2 ^ n - 1) :
    ∃ y : Fin n → Bool, ∀ x ∈ S, ∀ i b, x.1 i = some b → y i = b := by
  obtain ⟨y, _, h2⟩ := ExtendedCube.indep_eq (indep_map S h) (by rwa [Finset.card_map])
  refine ⟨fun i => (y i).getD false, fun x hx i b e => ?_⟩
  have := h2 x.1 (Finset.mem_map.2 ⟨x, hx, rfl⟩) i (by simp [e])
  simp [← this, e]
#print axioms part1
#print axioms part2
