import C36_5_3
theorem restated36 : design.length = 782 ∧ (∀ B ∈ design, B < 2^36 ∧ ((List.range 36).filter (fun x => B.testBit x)).length = 5) ∧
  ∀ a b c : Nat, a < b → b < c → c < 36 → ∃ B ∈ design, B.testBit a ∧ B.testBit b ∧ B.testBit c := by
  refine ⟨size, blocks_ok, fun a b c h1 h2 h3 => ?_⟩
  obtain ⟨B, hB, h⟩ := covers [a,b,c] rfl (by simp; omega) (by simp; omega)
  exact ⟨B, hB, h a (by simp), h b (by simp), h c (by simp)⟩
#print axioms restated36
