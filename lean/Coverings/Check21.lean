import C21_6_5
/-- Restated without `hits`: distinct blocks, each with exactly 6 of 21 points, every 5-set of points inside one. -/
theorem restated21 : design.length = 3786 ∧ (∀ B ∈ design, B < 2^21 ∧ ((List.range 21).filter (fun x => B.testBit x)).length = 6) ∧
  ∀ a b c d e : Nat, a < b → b < c → c < d → d < e → e < 21 → ∃ B ∈ design, B.testBit a ∧ B.testBit b ∧ B.testBit c ∧ B.testBit d ∧ B.testBit e := by
  refine ⟨size, blocks_ok, fun a b c d e h1 h2 h3 h4 h5 => ?_⟩
  obtain ⟨B, hB, h⟩ := covers [a,b,c,d,e] rfl (by simp; omega) (by simp; omega)
  exact ⟨B, hB, h a (by simp), h b (by simp), h c (by simp), h d (by simp), h e (by simp)⟩
#print axioms restated21
