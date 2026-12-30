import Mathlib.Data.Nat.Basic
import Mathlib.Order.Bounds.Basic
import Mathlib.Tactic

/-!
# The two-colour Rado number of `x + a(x + y) = 2aw`

Source: W. Gasarch, B. Moriarty, N. Tumma, *New upper and lower bounds on the Rado numbers*,
arXiv:1206.4885, Conjecture 6.2: `R(x + a(x + y) = 2aw) = a^2`.  True for every `a ≥ 3`; the same
holds for the four-variable reading `x + a(y + z) = 2aw`.
-/

namespace Rado

/-- Every 2-colouring of `1..N` has a monochromatic solution; repeated values are allowed. -/
def Forced3 (a N : ℕ) : Prop := ∀ c : ℕ → Bool, ∃ x y w, (1 ≤ x ∧ x ≤ N) ∧ (1 ≤ y ∧ y ≤ N) ∧
  (1 ≤ w ∧ w ≤ N) ∧ x + a * (x + y) = 2 * a * w ∧ c x = c y ∧ c y = c w

def Forced4 (a N : ℕ) : Prop := ∀ c : ℕ → Bool, ∃ x y z w, (1 ≤ x ∧ x ≤ N) ∧ (1 ≤ y ∧ y ≤ N) ∧
  (1 ≤ z ∧ z ≤ N) ∧ (1 ≤ w ∧ w ≤ N) ∧ x + a * (y + z) = 2 * a * w ∧ c x = c y ∧ c y = c z ∧ c z = c w

/-- The lower bound, for the four-variable equation (it contains the other one). -/
lemma lower {a N : ℕ} (ha : 1 ≤ a) (h : Forced4 a N) : a ^ 2 ≤ N := by
  obtain ⟨x, y, z, w, hx, hy, hz, hw, e, h1, h2, h3⟩ := h fun v => decide (a ∣ v)
  have dx : a ∣ x := by
    have : a ∣ x + a * (y + z) := by rw [e]; exact ⟨2 * w, by ring⟩
    exact (Nat.dvd_add_left (Dvd.intro _ rfl)).1 this
  simp only [decide_eq_decide] at h1 h2 h3
  obtain ⟨x', rfl⟩ := dx
  obtain ⟨y', rfl⟩ := h1.1 (Dvd.intro _ rfl)
  obtain ⟨z', rfl⟩ := h2.1 (Dvd.intro _ rfl)
  obtain ⟨w', rfl⟩ := h3.1 (Dvd.intro _ rfl)
  have e2 : x' + a * (y' + z') = a * (2 * w') := by
    have : a * (x' + a * (y' + z')) = a * (a * (2 * w')) := by linarith
    exact Nat.eq_of_mul_eq_mul_left (by omega) this
  have dx' : a ∣ x' := (Nat.dvd_add_left (Dvd.intro _ rfl)).1 (e2 ▸ Dvd.intro _ rfl)
  obtain ⟨t, rfl⟩ := dx'
  have ht : 1 ≤ t := by
    rcases Nat.eq_zero_or_pos t with rfl | h; · simp at hx
    · exact h
  nlinarith [hx.2, Nat.mul_le_mul_left (a * a) ht]

lemma three_to_four {a N : ℕ} (h : Forced3 a N) : Forced4 a N := by
  intro c
  obtain ⟨x, y, w, hx, hy, hw, e, h1, h2⟩ := h c
  exact ⟨x, x, y, w, hx, hx, hy, hw, e, rfl, h1, h2⟩

lemma bool3 {p q r : Bool} (h1 : p ≠ q) (h2 : q ≠ r) : p = r := by
  cases p <;> cases q <;> cases r <;> simp_all

/-- The upper bound for `a ≥ 5`. -/
lemma upper5 {a : ℕ} (ha : 5 ≤ a) : Forced3 a (a ^ 2) := by
  intro c
  by_contra hno
  have S : ∀ x y w, 1 ≤ x → 1 ≤ y → 1 ≤ w → x ≤ a ^ 2 → y ≤ a ^ 2 → w ≤ a ^ 2 →
      x + a * (x + y) = 2 * a * w → c x = c y → c y = c w → False :=
    fun x y w h1 h2 h3 h4 h5 h6 e p q =>
      hno ⟨x, y, w, ⟨h1, h4⟩, ⟨h2, h5⟩, ⟨h3, h6⟩, e, p, q⟩
  -- sizes
  have b1 : ∀ u, 1 ≤ u → u ≤ a → 1 ≤ a * u ∧ a * u ≤ a ^ 2 := fun u h1 h2 =>
    ⟨Nat.mul_pos (by omega) h1, by nlinarith⟩
  have b2 : ∀ u, 1 ≤ u → u + 1 ≤ a → 1 ≤ (a + 1) * u ∧ (a + 1) * u ≤ a ^ 2 := fun u h1 h2 =>
    ⟨Nat.mul_pos (by omega) h1, by nlinarith⟩
  -- step 1
  have s1 : ∀ u, 1 ≤ u → u + 1 ≤ a → c (a * u) ≠ c ((a + 1) * u) := by
    intro u h1 h2 h
    obtain ⟨p1, p2⟩ := b1 u h1 (by omega)
    obtain ⟨q1, q2⟩ := b2 u h1 h2
    exact S _ _ _ p1 q1 q1 p2 q2 q2 (by ring) h rfl
  -- step 2, for u and u + 2k
  have s2 : ∀ u k, 1 ≤ u → u + 2 * k + 1 ≤ a → c (a * u) = c (a * (u + 2 * k)) := by
    intro u k h1 h2
    by_contra hne
    have t1 := s1 u h1 (by omega)
    have t2 := s1 (u + 2 * k) (by omega) h2
    have t3 := s1 (u + k) (by omega) (by omega)
    obtain ⟨p1, p2⟩ := b1 u h1 (by omega)
    obtain ⟨p3, p4⟩ := b1 (u + 2 * k) (by omega) (by omega)
    obtain ⟨q1, q2⟩ := b2 u h1 (by omega)
    obtain ⟨q3, q4⟩ := b2 (u + 2 * k) (by omega) h2
    obtain ⟨q5, q6⟩ := b2 (u + k) (by omega) (by omega)
    have r1 := S (a * u) ((a + 1) * (u + 2 * k)) ((a + 1) * (u + k)) p1 q3 q5 p2 q4 q6 (by ring)
    have r2 := S (a * (u + 2 * k)) ((a + 1) * u) ((a + 1) * (u + k)) p3 q1 q5 p4 q2 q6 (by ring)
    revert hne t1 t2 t3 r1 r2
    generalize c (a * u) = A; generalize c (a * (u + 2 * k)) = B; generalize c (a * (u + k)) = C
    generalize c ((a + 1) * u) = A'; generalize c ((a + 1) * (u + 2 * k)) = B'
    generalize c ((a + 1) * (u + k)) = C'
    revert A B C A' B' C'; decide
  -- step 3
  have s3 : c (a * a) = c (a * (a - 2)) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le ha
    have e1 : 5 + m - 2 = m + 3 := by omega
    rw [e1]
    have t0 := s2 (m + 1) 1 (by omega) (by omega)
    have t1 := s1 (m + 1) (by omega) (by omega)
    have t2 := s1 (m + 3) (by omega) (by omega)
    obtain ⟨q1, q2⟩ := b2 (m + 1) (by omega) (by omega)
    obtain ⟨q3, q4⟩ := b2 (m + 3) (by omega) (by omega)
    obtain ⟨p1, p2⟩ := b1 (5 + m) (by omega) le_rfl
    have r := S _ _ _ p1 q1 q3 p2 q2 q4 (by ring)
    rw [show m + 1 + 2 * 1 = m + 3 by ring] at t0
    rw [t0] at t1
    by_contra hne
    have x1 := bool3 hne t1
    exact r x1 (bool3 t1.symm t2)
  -- step 4: the two parity classes have different colours
  have s4 : c (a * a) ≠ c (a * (a - 1)) := by
    intro h
    obtain ⟨p1, p2⟩ := b1 a (by omega) le_rfl
    obtain ⟨p3, p4⟩ := b1 (a - 1) (by omega) (by omega)
    refine S _ _ _ p1 p3 p1 p2 p4 p2 ?_ h h.symm
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le ha
    rw [show 5 + m - 1 = 4 + m by omega]; ring
  have s5 : c (a * 1) ≠ c (a * 2) ∧ c (a * 2) = c (a * 4) := by
    refine ⟨?_, by simpa using s2 2 1 (by omega) (by omega)⟩
    rcases Nat.even_or_odd' a with ⟨k, hk | hk⟩
    · have h1 := s2 1 (k - 1) (by omega) (by omega)
      have h2 := s2 2 (k - 2) (by omega) (by omega)
      rw [show 1 + 2 * (k - 1) = a - 1 by omega] at h1
      rw [show 2 + 2 * (k - 2) = a - 2 by omega] at h2
      rw [h1, h2, ← s3]; exact s4.symm
    · have h1 := s2 1 (k - 1) (by omega) (by omega)
      have h2 := s2 2 (k - 1) (by omega) (by omega)
      rw [show 1 + 2 * (k - 1) = a - 2 by omega] at h1
      rw [show 2 + 2 * (k - 1) = a - 1 by omega] at h2
      rw [h1, h2, ← s3]; exact s4
  -- step 5
  obtain ⟨p1, p2⟩ := b1 1 le_rfl (by omega)
  obtain ⟨p3, p4⟩ := b1 2 (by omega) (by omega)
  obtain ⟨p5, p6⟩ := b1 4 (by omega) (by omega)
  have z1 : 2 * a + 1 ≤ a ^ 2 := by nlinarith
  have z2 : 3 * a + 1 ≤ a ^ 2 := by nlinarith
  have r1 := S (a * 2) (a * 2) (2 * a + 1) p3 p3 (by omega) p4 p4 z1 (by ring) rfl
  have r2 := S (a * 2) (a * 4) (3 * a + 1) p3 p5 (by omega) p4 p6 z2 (by ring) s5.2
  have r3 := S (a * 1) (3 * a + 1) (2 * a + 1) p1 (by omega) (by omega) p2 z2 z1 (by ring)
  rw [← s5.2] at r2
  have y1 := bool3 s5.1 r1
  have y2 := bool3 s5.1 r2
  exact r3 y2 (y2.symm.trans y1)

lemma upper3 : Forced3 3 (3 ^ 2) := by
  intro c
  by_contra hno
  have S : ∀ x y w, x + 3 * (x + y) = 2 * 3 * w → 1 ≤ x → 1 ≤ y → 1 ≤ w → x ≤ 9 → y ≤ 9 → w ≤ 9 →
      ¬ (c x = c y ∧ c y = c w) :=
    fun x y w e h1 h2 h3 h4 h5 h6 p => hno ⟨x, y, w, ⟨h1, h4⟩, ⟨h2, h5⟩, ⟨h3, h6⟩, e, p⟩
  have h0 := S 3 2 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := S 3 4 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 := S 6 4 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 := S 6 6 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 := S 6 8 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 := S 9 2 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 := S 9 6 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  revert h0 h1 h2 h3 h4 h5 h6
  generalize c 2 = c2
  generalize c 3 = c3
  generalize c 4 = c4
  generalize c 6 = c6
  generalize c 7 = c7
  generalize c 8 = c8
  generalize c 9 = c9
  cases c2 <;> cases c3 <;> cases c4 <;> cases c6 <;> cases c7 <;> cases c8 <;> cases c9 <;> simp

lemma upper4 : Forced3 4 (4 ^ 2) := by
  intro c
  by_contra hno
  have S : ∀ x y w, x + 4 * (x + y) = 2 * 4 * w → 1 ≤ x → 1 ≤ y → 1 ≤ w → x ≤ 16 → y ≤ 16 →
      w ≤ 16 → ¬ (c x = c y ∧ c y = c w) :=
    fun x y w e h1 h2 h3 h4 h5 h6 p => hno ⟨x, y, w, ⟨h1, h4⟩, ⟨h2, h5⟩, ⟨h3, h6⟩, e, p⟩
  have h0 := S 8 6 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := S 8 8 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 := S 8 10 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 := S 12 9 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 := S 12 15 15 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 := S 16 10 15 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 := S 16 12 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  revert h0 h1 h2 h3 h4 h5 h6
  generalize c 6 = c6
  generalize c 8 = c8
  generalize c 9 = c9
  generalize c 10 = c10
  generalize c 12 = c12
  generalize c 15 = c15
  generalize c 16 = c16
  cases c6 <;> cases c8 <;> cases c9 <;> cases c10 <;> cases c12 <;> cases c15 <;> cases c16 <;> simp

lemma upper {a : ℕ} (ha : 3 ≤ a) : Forced3 a (a ^ 2) := by
  rcases Nat.lt_or_ge a 5 with h | h
  · interval_cases a
    · exact upper3
    · exact upper4
  · exact upper5 h

/-- **Conjecture 6.2 as printed**, for every `a ≥ 3`. -/
theorem conjecture_6_2 {a : ℕ} (ha : 3 ≤ a) : IsLeast {N | Forced3 a N} (a ^ 2) :=
  ⟨upper ha, fun _ h => lower (by omega) (three_to_four h)⟩

/-- The four-variable reading, for every `a ≥ 3`. -/
theorem conjecture_6_2_four {a : ℕ} (ha : 3 ≤ a) : IsLeast {N | Forced4 a N} (a ^ 2) :=
  ⟨three_to_four (upper ha), fun _ h => lower (by omega) h⟩

end Rado

#print axioms Rado.conjecture_6_2
#print axioms Rado.conjecture_6_2_four
