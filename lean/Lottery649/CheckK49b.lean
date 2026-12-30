import K49b
/-- Restated without `hits`: distinct tickets of 6 of 49 numbers; for every six numbers a<b<...<f some ticket contains five of them. -/
theorem restated49b : K49b.design.length = 111100 ∧
  (∀ B ∈ K49b.design, B < 2^49 ∧ ((List.range 49).filter (fun x => B.testBit x)).length = 6) ∧
  ∀ a b c d e f : Nat, a < b → b < c → c < d → d < e → e < f → f < 49 →
    ∃ B ∈ K49b.design, 5 ≤ (B.testBit a).toNat + (B.testBit b).toNat + (B.testBit c).toNat + (B.testBit d).toNat + (B.testBit e).toNat + (B.testBit f).toNat := by
  refine ⟨K49b.size, K49b.tickets_ok, fun a b c d e f h1 h2 h3 h4 h5 h6 => ?_⟩
  obtain ⟨B, hB, h⟩ := K49b.covers [a,b,c,d,e,f] rfl (by simp; omega) (by simp; omega)
  refine ⟨B, hB, ?_⟩
  revert h; unfold hits
  cases ha : B.testBit a <;> cases hb : B.testBit b <;> cases hc : B.testBit c <;> cases hd : B.testBit d <;> cases he : B.testBit e <;> cases hf : B.testBit f <;>
    simp [List.filter_cons, ha, hb, hc, hd, he, hf]
#print axioms restated49b
