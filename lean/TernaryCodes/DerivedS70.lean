/-
  Machine-checked facts about a ternary linear code [72,15,34] (Lean 4 core, no Mathlib).
  Vectors over GF(3) are lists of naturals; a codeword is enc c G reduced mod 3 coordinatewise,
  and wt counts coordinates that are nonzero mod 3.
-/
namespace TernaryCode

def vadd : List Nat → List Nat → List Nat
  | [], ys => ys
  | x :: xs, [] => x :: xs
  | x :: xs, y :: ys => (x + y) :: vadd xs ys

def smul (a : Nat) (r : List Nat) : List Nat := r.map (a * ·)

/-- Unreduced linear combination  c₀·r₀ + c₁·r₁ + ... of the rows. -/
def enc : List Nat → List (List Nat) → List Nat
  | x :: c, r :: rs => vadd (smul x r) (enc c rs)
  | _, _ => []

/-- Hamming weight over GF(3): number of entries not divisible by 3. -/
def wt (v : List Nat) : Nat := (v.filter (fun a => a % 3 != 0)).length

/-- Exhaustive checker: every combination (with at least one nonzero coefficient when nz = false)
    of the remaining rows, added to acc, has weight ≥ d. -/
def chk (d : Nat) : List (List Nat) → List Nat → Bool → Bool
  | [], acc, nz => !nz || decide (d ≤ wt acc)
  | r :: rs, acc, nz =>
      chk d rs (vadd acc (smul 0 r)) nz && chk d rs (vadd acc (smul 1 r)) true &&
      chk d rs (vadd acc (smul 2 r)) true

theorem vadd_nil_right (xs : List Nat) : vadd xs [] = xs := by
  cases xs <;> rfl

theorem vadd_assoc : ∀ a b c : List Nat, vadd (vadd a b) c = vadd a (vadd b c)
  | [], b, c => by cases b <;> cases c <;> rfl
  | x :: a, [], c => by cases c <;> rfl
  | x :: a, y :: b, [] => by simp [vadd, vadd_nil_right]
  | x :: a, y :: b, z :: c => by simp [vadd, Nat.add_assoc, vadd_assoc a b c]

theorem chk_sound (d : Nat) : ∀ (rs : List (List Nat)) (acc : List Nat) (nz : Bool),
    chk d rs acc nz = true → ∀ c : List Nat, c.length = rs.length → (∀ x ∈ c, x < 3) →
    (nz = true ∨ ∃ x ∈ c, x ≠ 0) → d ≤ wt (vadd acc (enc c rs)) := by
  intro rs
  induction rs with
  | nil =>
    intro acc nz h c hc _ hnz
    have hc0 : c = [] := List.eq_nil_of_length_eq_zero hc
    subst hc0
    have hn : nz = true := by
      rcases hnz with h1 | ⟨x, hx, _⟩
      · exact h1
      · cases hx
    subst hn
    simp [chk] at h
    simpa [enc, vadd_nil_right] using h
  | cons r rs ih =>
    intro acc nz h c hc h3 hnz
    cases c with
    | nil => cases hc
    | cons x c =>
      have hc' : c.length = rs.length := by simpa using hc
      have h3' : ∀ y ∈ c, y < 3 := fun y hy => h3 y (List.mem_cons_of_mem _ hy)
      have hx : x < 3 := h3 x List.mem_cons_self
      simp only [chk, Bool.and_eq_true] at h
      obtain ⟨⟨h0, h1⟩, h2⟩ := h
      show d ≤ wt (vadd acc (vadd (smul x r) (enc c rs)))
      rw [← vadd_assoc]
      have : x = 0 ∨ x = 1 ∨ x = 2 := by omega
      rcases this with rfl | rfl | rfl
      · apply ih _ _ h0 c hc' h3'
        rcases hnz with h | ⟨y, hy, hy0⟩
        · exact Or.inl h
        · right
          rcases List.mem_cons.mp hy with rfl | hy
          · exact absurd rfl hy0
          · exact ⟨y, hy, hy0⟩
      · exact ih _ _ h1 c hc' h3' (Or.inl rfl)
      · exact ih _ _ h2 c hc' h3' (Or.inl rfl)

theorem wt_pos_nonzero (v : List Nat) (h : 0 < wt v) : ∃ a ∈ v, a % 3 ≠ 0 := by
  unfold wt at h
  obtain ⟨a, ha⟩ := List.exists_mem_of_length_pos h
  have := List.mem_filter.mp ha
  exact ⟨a, this.1, by simpa using this.2⟩

/-- Generator matrix of the [72,15,34] code (15 rows, 72 columns). -/
def G72 : List (List Nat) := [
  [0,1,2,0,2,1,0,2,2,1,2,2,0,2,2,1,2,0,0,0,1,2,0,2,1,1,1,2,1,2,0,0,0,1,1,1,2,1,1,0,1,1,0,0,0,2,1,1,1,2,0,1,2,2,1,0,0,1,0,1,1,0,0,0,0,0,0,0,0,0,0,2],
  [0,0,1,2,0,2,0,0,2,2,2,2,2,0,2,2,1,2,0,0,0,1,2,0,2,1,1,1,2,1,2,0,0,0,1,1,1,2,1,1,0,1,1,0,0,0,2,1,1,1,2,2,2,2,2,1,0,1,1,0,1,0,0,0,0,0,0,0,0,0,0,1],
  [0,0,0,1,2,0,1,0,0,2,1,2,2,2,0,2,2,2,2,0,0,0,1,2,0,2,1,1,1,2,1,2,0,0,1,1,1,1,2,1,1,0,1,1,0,0,0,2,1,1,1,0,1,2,2,2,1,0,1,1,0,1,0,0,0,0,0,0,0,0,0,2],
  [0,0,0,0,1,2,2,1,0,0,2,1,2,2,2,0,2,1,2,2,0,0,0,1,2,0,2,1,1,1,2,1,2,0,0,1,1,1,1,2,1,1,0,1,1,0,0,0,2,1,1,2,2,1,2,2,2,0,0,1,1,1,1,0,0,0,0,0,0,0,0,0],
  [0,0,0,0,0,1,0,2,1,0,2,2,1,2,2,2,0,2,1,2,2,0,0,0,1,2,0,2,1,1,1,2,1,2,0,0,1,1,1,1,2,1,1,0,1,1,0,0,0,2,1,1,0,2,1,2,2,1,0,0,1,0,1,1,0,0,0,0,0,0,0,2],
  [0,0,0,0,0,0,2,0,2,1,0,2,2,1,2,2,2,2,2,1,2,2,0,0,0,1,2,0,2,1,1,1,2,1,0,0,0,1,1,1,1,2,1,1,0,1,1,0,0,0,2,1,2,0,2,1,2,2,1,0,0,1,0,1,1,0,0,0,0,0,0,1],
  [0,0,0,0,0,0,1,2,0,2,0,0,2,2,1,2,2,0,2,2,1,2,2,0,0,0,1,2,0,2,1,1,1,2,2,0,0,0,1,1,1,1,2,1,1,0,1,1,0,0,0,1,1,2,0,2,1,2,2,1,0,1,1,0,1,1,0,0,0,0,0,1],
  [0,0,0,0,0,0,0,1,2,0,1,0,0,2,2,1,2,2,0,2,2,1,2,2,0,0,0,1,2,0,2,1,1,1,1,2,0,0,0,1,1,1,1,2,1,1,0,1,1,0,0,2,1,1,2,0,2,2,2,2,1,0,1,1,0,1,1,0,0,0,0,1],
  [0,0,0,0,0,0,0,0,1,2,2,1,0,0,2,2,1,2,2,0,2,2,1,2,2,0,0,0,1,2,0,2,1,1,2,1,2,0,0,0,1,1,1,1,2,1,1,0,1,1,0,0,1,1,1,2,0,1,2,2,2,0,0,1,1,0,1,1,0,0,0,2],
  [0,0,0,0,0,0,0,0,0,1,0,2,1,0,0,2,2,2,2,2,0,2,2,1,2,2,0,0,0,1,2,0,2,1,1,2,1,2,0,0,0,1,1,1,1,2,1,1,0,1,1,0,2,1,1,1,2,2,1,2,2,1,0,0,1,1,0,1,1,0,0,0],
  [1,2,0,2,1,0,2,2,1,2,2,0,2,2,1,2,2,0,0,1,2,0,2,1,1,1,2,1,2,0,0,0,1,1,1,2,1,1,0,1,1,0,0,0,2,1,1,1,2,0,2,2,2,1,0,0,1,0,1,1,0,0,0,0,0,0,0,0,0,0,0,2],
  [0,0,0,0,0,0,0,0,0,0,2,2,1,1,1,0,1,1,2,0,0,2,1,0,1,2,0,2,0,0,2,2,2,1,0,0,2,1,2,2,0,0,2,0,0,0,2,1,0,1,2,1,0,1,1,0,0,2,1,1,2,0,1,1,0,2,0,1,2,0,0,0],
  [0,0,0,0,0,0,0,0,0,0,0,1,2,0,2,1,0,2,2,1,2,2,2,0,2,2,1,2,2,0,0,0,1,2,2,1,1,1,2,1,2,0,0,0,1,1,1,1,2,1,1,1,0,0,0,2,1,1,2,0,2,2,2,2,1,0,0,1,1,0,0,1],
  [0,0,0,0,0,0,0,0,0,0,1,0,2,1,0,2,2,2,0,0,2,2,0,0,2,0,0,1,2,2,2,1,0,2,2,1,2,0,2,2,1,2,2,2,2,0,2,0,0,2,0,0,1,1,2,2,1,1,2,1,1,2,1,2,2,0,2,0,0,1,0,1],
  [0,0,0,0,0,0,0,0,0,0,1,0,1,0,2,0,0,2,1,0,0,1,0,0,1,1,0,2,1,2,1,1,0,1,1,2,0,0,2,1,2,1,1,2,2,2,2,0,0,1,1,1,1,2,2,2,2,1,2,0,0,0,0,2,2,1,0,0,2,1,1,0]]


/-- Rows of G72-codewords vanishing at the last coordinate (that coordinate removed). -/
def S71 : List (List Nat) := [
  [0,1,0,2,2,0,0,2,1,0,1,1,2,2,1,0,0,2,0,0,1,0,2,2,0,2,2,0,0,0,2,0,0,1,2,2,0,0,2,1,1,2,1,0,0,2,0,2,2,0,2,0,1,1,0,1,0,2,1,1,2,0,0,0,0,0,0,0,0,0,0],
  [0,2,1,1,0,2,1,1,1,1,2,0,2,0,1,1,0,2,2,0,2,1,1,0,2,1,0,2,0,0,1,2,0,2,0,0,2,0,1,1,0,2,1,1,0,1,2,1,0,2,1,2,2,0,1,2,1,2,1,0,2,1,0,0,0,0,0,0,0,0,0],
  [0,0,0,0,1,2,2,1,0,0,2,1,2,2,2,0,2,1,2,2,0,0,0,1,2,0,2,1,1,1,2,1,2,0,0,1,1,1,1,2,1,1,0,1,1,0,0,0,2,1,1,2,2,1,2,2,2,0,0,1,1,1,1,0,0,0,0,0,0,0,0],
  [0,2,1,0,1,0,0,0,2,2,0,0,1,0,0,1,1,2,1,2,1,1,0,1,0,1,2,0,0,2,1,2,1,1,2,2,2,0,0,1,1,0,1,0,1,2,2,2,2,0,1,0,1,0,0,2,2,0,0,2,0,0,1,1,0,0,0,0,0,0,0],
  [0,1,2,0,2,1,2,2,1,2,2,1,2,0,1,0,1,2,2,1,0,1,0,2,1,2,0,2,0,0,1,1,2,2,1,1,2,2,2,1,2,0,1,1,0,0,2,1,1,2,2,2,1,2,0,1,2,0,1,1,1,1,0,1,1,0,0,0,0,0,0],
  [0,1,2,0,2,1,1,1,2,0,2,2,2,1,0,0,1,0,2,2,2,1,2,2,1,1,2,1,1,1,1,1,1,0,0,1,2,1,2,1,2,2,2,1,1,2,2,2,1,2,0,2,0,1,1,2,1,0,2,2,1,1,1,0,1,1,0,0,0,0,0],
  [0,1,2,0,2,1,0,0,1,1,0,2,0,1,1,2,1,2,0,2,0,0,2,1,1,1,1,0,0,2,2,1,1,2,2,0,2,1,1,1,2,2,1,2,1,0,1,2,2,2,0,0,0,0,0,0,2,0,2,0,2,0,1,1,0,1,1,0,0,0,0],
  [0,2,1,0,1,2,0,1,2,1,0,2,0,1,0,1,2,2,2,0,1,0,1,0,1,2,2,1,0,0,0,2,1,0,1,0,0,2,2,0,0,0,1,1,2,2,0,2,0,2,0,2,2,2,0,2,0,0,2,1,1,0,0,1,1,0,1,1,0,0,0],
  [0,0,0,0,0,0,0,0,0,1,0,2,1,0,0,2,2,2,2,2,0,2,2,1,2,2,0,0,0,1,2,0,2,1,1,2,1,2,0,0,0,1,1,1,1,2,1,1,0,1,1,0,2,1,1,1,2,2,1,2,2,1,0,0,1,1,0,1,1,0,0],
  [1,1,1,2,2,2,2,0,2,1,0,1,2,0,2,1,0,0,0,1,1,1,2,2,0,0,1,2,1,1,0,0,1,0,0,1,2,0,2,1,0,2,0,0,2,2,0,0,1,1,2,1,0,2,2,0,1,2,1,0,2,0,0,0,0,0,0,0,0,0,0],
  [0,0,0,0,0,0,0,0,0,0,2,2,1,1,1,0,1,1,2,0,0,2,1,0,1,2,0,2,0,0,2,2,2,1,0,0,2,1,2,2,0,0,2,0,0,0,2,1,0,1,2,1,0,1,1,0,0,2,1,1,2,0,1,1,0,2,0,1,2,0,0],
  [0,1,2,0,2,1,0,2,2,1,2,0,2,2,1,2,2,2,2,1,0,1,2,2,0,0,2,1,0,2,0,0,1,0,0,2,0,2,0,1,0,1,0,0,1,0,2,2,0,0,1,2,2,2,1,2,1,2,2,1,0,2,2,2,1,0,0,1,1,0,0],
  [0,1,2,0,2,1,0,2,2,1,0,2,2,0,2,0,1,2,0,0,0,1,0,2,0,1,1,0,0,1,2,1,0,0,0,2,1,1,0,2,2,0,2,2,2,2,0,1,1,1,0,1,0,0,0,2,1,2,2,2,2,2,1,2,2,0,2,0,0,1,0],
  [0,0,0,0,0,0,0,0,0,0,1,0,1,0,2,0,0,2,1,0,0,1,0,0,1,1,0,2,1,2,1,1,0,1,1,2,0,0,2,1,2,1,1,2,2,2,2,0,0,1,1,1,1,2,2,2,2,1,2,0,0,0,0,2,2,1,0,0,2,1,1]]


/-- Coefficient vectors (over G72's rows) of the rows of S71. -/
def S71coef : List (List Nat) := [
  [1,1,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [2,0,1,0,0,0,0,0,0,0,0,0,0,0,0],
  [0,0,0,1,0,0,0,0,0,0,0,0,0,0,0],
  [2,0,0,0,1,0,0,0,0,0,0,0,0,0,0],
  [1,0,0,0,0,1,0,0,0,0,0,0,0,0,0],
  [1,0,0,0,0,0,1,0,0,0,0,0,0,0,0],
  [1,0,0,0,0,0,0,1,0,0,0,0,0,0,0],
  [2,0,0,0,0,0,0,0,1,0,0,0,0,0,0],
  [0,0,0,0,0,0,0,0,0,1,0,0,0,0,0],
  [2,0,0,0,0,0,0,0,0,0,1,0,0,0,0],
  [0,0,0,0,0,0,0,0,0,0,0,1,0,0,0],
  [1,0,0,0,0,0,0,0,0,0,0,0,1,0,0],
  [1,0,0,0,0,0,0,0,0,0,0,0,0,1,0],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,1]]

/-- Each row of S71 is a codeword of G72 that is 0 at the last coordinate, with that coordinate deleted:
    S71 is (a basis of) the code G72 shortened at its last coordinate. -/
theorem S71_from_G72 : S71coef.map (fun c => (enc c G72).map (· % 3)) = S71.map (· ++ [0]) := by decide

/-- S71 punctured at its last coordinate. -/
def S70 : List (List Nat) := S71.map (List.take 70)

theorem S70_check : chk 33 S70 [] false = true := by native_decide

/-- [70,14,≥33]: every nonzero GF(3)-combination of the 14 rows has weight ≥ 33
    (in particular the rows are independent, so the dimension is 14). -/
theorem S70_min_dist (c : List Nat) (hl : c.length = 14) (h3 : ∀ x ∈ c, x < 3)
    (hnz : ∃ x ∈ c, x ≠ 0) : 33 ≤ wt (enc c S70) := by
  have := chk_sound 33 S70 [] false S70_check c (by rw [hl]; decide) h3 (Or.inr hnz)
  simpa [vadd] using this

theorem S70_shape : S70.length = 14 ∧ S70.all (fun r => r.length == 70) = true := by decide

end TernaryCode
#print axioms TernaryCode.S70_min_dist
