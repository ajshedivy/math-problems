/-!
Graphs with no triangle and no 4-cycle: definitions and a checker proved correct.
No Mathlib. Every concrete graph is checked by the Lean kernel (`decide +kernel`), never by `native_decide`.
-/
namespace GirthFive

/-- A simple graph on the `n` vertices `0, ..., n-1`. -/
structure Graph (n : Nat) where
  adj : Fin n → Fin n → Bool
  symm : ∀ a b, adj a b = true → adj b a = true
  loopless : ∀ a, adj a a = false

/-- Number of edges: pairs `i < j` that are adjacent. -/
def Graph.edgeCount {n : Nat} (G : Graph n) : Nat :=
  ((List.finRange n).map fun i =>
    (List.finRange n).countP fun j => decide (i < j) && G.adj i j).sum

/-- No three mutually adjacent vertices. -/
def Graph.TriangleFree {n : Nat} (G : Graph n) : Prop :=
  ∀ a b c, G.adj a b = true → G.adj b c = true → G.adj c a = true → False

/-- No closed walk `a b c d` with `a ≠ c` and `b ≠ d`, that is, no cycle of length 4. -/
def Graph.FourCycleFree {n : Nat} (G : Graph n) : Prop :=
  ∀ a b c d, a ≠ c → b ≠ d → G.adj a b = true → G.adj b c = true →
    G.adj c d = true → G.adj d a = true → False

/-- There is a graph with `n` vertices, exactly `e` edges, no triangle and no 4-cycle. -/
def Attains (n e : Nat) : Prop :=
  ∃ G : Graph n, G.edgeCount = e ∧ G.TriangleFree ∧ G.FourCycleFree

/-! ### Checker. The adjacency matrix is one number `B`: bit `n*u+v` says whether `u ~ v`. -/

def allLt : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | k+1, f => f k && allLt k f

theorem allLt_spec {n : Nat} {f : Nat → Bool} (h : allLt n f = true) : ∀ i, i < n → f i = true := by
  induction n with
  | zero => intro i hi; omega
  | succ k ih =>
    simp only [allLt, Bool.and_eq_true] at h
    intro i hi
    by_cases hk : i = k
    · subst hk; exact h.1
    · exact ih h.2 i (by omega)

def bit (n B u v : Nat) : Bool := B.testBit (n * u + v)
def row (n B u : Nat) : Nat := (B >>> (n * u)) % 2 ^ n

theorem row_bit {n B u v : Nat} (hv : v < n) : (row n B u).testBit v = bit n B u v := by
  simp [row, bit, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, hv]

/-- For `u ≠ v`: at most one common neighbour, and none if adjacent. -/
def pairOK (n B u v : Nat) : Bool :=
  let c := row n B u &&& row n B v
  c == 0 || (c == 2 ^ c.log2 && !bit n B u v)

def symOK (n B : Nat) : Bool :=
  allLt n fun u => !bit n B u u && allLt u fun v => bit n B u v == bit n B v u
def cycOK (n B : Nat) : Bool := allLt n fun u => allLt u fun v => pairOK n B u v

theorem sym_of {n B : Nat} (h : symOK n B = true) {u v : Nat} (hu : u < n) (hv : v < n) :
    bit n B u v = bit n B v u := by
  have key : ∀ a b, a < n → b < a → bit n B a b = bit n B b a := by
    intro a b ha hb
    have := allLt_spec h a ha
    simp only [Bool.and_eq_true] at this
    simpa using allLt_spec this.2 b hb
  rcases Nat.lt_trichotomy u v with h1 | h1 | h1
  · exact (key v u hv h1).symm
  · subst h1; rfl
  · exact key u v hu h1

theorem irrefl_of {n B : Nat} (h : symOK n B = true) {u : Nat} (hu : u < n) : bit n B u u = false := by
  have := allLt_spec h u hu
  simp only [Bool.and_eq_true] at this
  simpa using this.1

theorem pair_common {n B u v : Nat} (h : pairOK n B u v = true) {x y : Nat} (hx : x < n) (hy : y < n)
    (h1 : bit n B u x = true) (h2 : bit n B v x = true) (h3 : bit n B u y = true) (h4 : bit n B v y = true) :
    x = y ∧ bit n B u v = false := by
  have ex : (row n B u &&& row n B v).testBit x = true := by
    simp [Nat.testBit_and, row_bit hx, h1, h2]
  have ey : (row n B u &&& row n B v).testBit y = true := by
    simp [Nat.testBit_and, row_bit hy, h3, h4]
  simp only [pairOK, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with h | ⟨h, hb⟩
  · rw [h] at ex; simp at ex
  · rw [h, Nat.testBit_two_pow] at ex ey
    simp only [decide_eq_true_eq] at ex ey
    exact ⟨by omega, by simpa using hb⟩

theorem common {n B : Nat} (hs : symOK n B = true) (hc : cycOK n B = true) {u v x y : Nat}
    (hu : u < n) (hv : v < n) (hne : u ≠ v) (hx : x < n) (hy : y < n)
    (h1 : bit n B u x = true) (h2 : bit n B v x = true) (h3 : bit n B u y = true) (h4 : bit n B v y = true) :
    x = y ∧ bit n B u v = false := by
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have := pair_common (allLt_spec (allLt_spec hc v hv) u h) hx hy h2 h1 h4 h3
    exact ⟨this.1, by rw [sym_of hs hu hv]; exact this.2⟩
  · exact pair_common (allLt_spec (allLt_spec hc u hu) v h) hx hy h1 h2 h3 h4

/-- The graph read off from the number `B`. -/
def ofBits (n B : Nat) (h : symOK n B = true) : Graph n where
  adj a b := bit n B a b
  symm a b hab := by rw [sym_of h b.2 a.2]; exact hab
  loopless a := irrefl_of h a.2

theorem free_of {n B : Nat} (hs : symOK n B = true) (hc : cycOK n B = true) :
    (ofBits n B hs).TriangleFree ∧ (ofBits n B hs).FourCycleFree := by
  refine ⟨?_, ?_⟩
  · intro a b c hab hbc hca
    have hab : bit n B a b = true := hab
    have hbc : bit n B b c = true := hbc
    have hca : bit n B c a = true := hca
    have hne : a.1 ≠ b.1 := by
      intro h; rw [h, irrefl_of hs b.2] at hab; cases hab
    have hac : bit n B a c = true := by rw [sym_of hs a.2 c.2]; exact hca
    have := (common hs hc a.2 b.2 hne c.2 c.2 hac hbc hac hbc).2
    rw [hab] at this; cases this
  · intro a b c d hac hbd hab hbc hcd hda
    have hcb : bit n B c b = true := by rw [sym_of hs c.2 b.2]; exact hbc
    have had : bit n B a d = true := by rw [sym_of hs a.2 d.2]; exact hda
    exact hbd (Fin.ext (common hs hc a.2 c.2 (fun h => hac (Fin.ext h)) b.2 d.2 hab hcb had hcd).1)

theorem attains_of {n e B : Nat} (hs : symOK n B = true) (hc : cycOK n B = true)
    (he : (ofBits n B hs).edgeCount = e) : Attains n e :=
  ⟨ofBits n B hs, he, (free_of hs hc).1, (free_of hs hc).2⟩

end GirthFive
