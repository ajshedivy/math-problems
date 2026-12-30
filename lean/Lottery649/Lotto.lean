/-!
General part for lottery designs L(v,k,t,m). No Mathlib.

A ticket is a natural number read as a set: number x (0 <= x < v) is on ticket B when bit x of B is 1.
-/

/-- how many numbers of the draw `D` are on the ticket `B` -/
def hits (B : Nat) (D : List Nat) : Nat := (D.filter (B.testBit ·)).length

namespace Lotto

/-- run the test `p` on every increasing list of `m` numbers in [lo, v), after the prefix `acc` (reversed) -/
def allD (v : Nat) (p : List Nat → Bool) : Nat → Nat → List Nat → Bool
  | 0, _, acc => p acc.reverse
  | m+1, lo, acc => (List.range' lo (v-lo)).all fun x => allD v p m (x+1) (x::acc)

theorem allD_spec (v : Nat) (p : List Nat → Bool) : ∀ (m lo : Nat) (acc : List Nat), allD v p m lo acc = true →
    ∀ D : List Nat, D.length = m → D.Pairwise (· < ·) → (∀ x ∈ D, lo ≤ x ∧ x < v) → p (acc.reverse ++ D) = true
  | 0, lo, acc, h, D, hl, _, _ => by
    have : D = [] := List.length_eq_zero_iff.mp hl
    subst this
    simpa [allD] using h
  | m+1, lo, acc, h, D, hl, hp, hr => by
    cases D with
    | nil => simp at hl
    | cons y D =>
      simp only [allD, List.all_eq_true] at h
      have hy := hr y (by simp)
      have h1 := h y (by rw [List.mem_range'_1]; omega)
      rw [List.pairwise_cons] at hp
      have h2 := allD_spec v p m (y+1) (y::acc) h1 D (by simpa using hl) hp.2
        (fun x hx => ⟨hp.1 x hx, (hr x (by simp [hx])).2⟩)
      simpa using h2

/-- does the ticket at the position suggested by `w` share at least `t` numbers with the draw?
Nothing about `w` needs to be trusted: a bad suggestion makes the test fail. -/
def ok (A : Array Nat) (t : Nat) (w : List Nat → Nat) (D : List Nat) : Bool :=
  match A[w D]? with
  | some B => decide (t ≤ hits B D)
  | none => false

theorem ok_spec (A : Array Nat) (t : Nat) (w : List Nat → Nat) (D : List Nat) (h : ok A t w D = true) :
    ∃ B ∈ A, t ≤ hits B D := by
  unfold ok at h
  split at h
  · next B hB => exact ⟨B, Array.mem_of_getElem? hB, by simpa using h⟩
  · simp at h

/-! Suggestion table: for each t-subset of a ticket, the position of one such ticket. -/
def subs : Nat → List Nat → List (List Nat)
  | 0, _ => [[]]
  | _+1, [] => []
  | t+1, x::l => (subs t l).map (x :: ·) ++ subs (t+1) l
def binom : Array (Array Nat) := Id.run do
  let mut T := #[]
  for n in [0:80] do
    let mut r := #[1]
    for k in [1:12] do
      r := r.push (if n = 0 then 0 else (T.getD (n-1) #[]).getD (k-1) 0 + (T.getD (n-1) #[]).getD k 0)
    T := T.push r
  return T
def rank (bin : Array (Array Nat)) (s : List Nat) : Nat := (s.foldl (fun (r, i) x => (r + (bin.getD x #[]).getD i 0, i+1)) (0, 1)).1
def table (v t : Nat) (A : Array Nat) : Array Nat := Id.run do
  let bin := binom
  let mut T := Array.replicate ((bin.getD v #[]).getD t 0) A.size
  for i in [0:A.size] do
    let B := A.getD i 0
    for s in subs t ((List.range v).filter (B.testBit ·)) do
      T := T.setIfInBounds (rank bin s) i
  return T
def look (bin : Array (Array Nat)) (T : Array Nat) (n t : Nat) (D : List Nat) : Nat :=
  ((subs t D).findSome? fun s => let i := T.getD (rank bin s) n; if i < n then some i else none).getD n

/-- the whole test -/
def check (v t m : Nat) (L : List Nat) : Bool :=
  let A := L.toArray
  let T := table v t A
  let bin := binom
  allD v (ok A t (look bin T A.size t)) m 0 []

theorem check_spec (v t m : Nat) (L : List Nat) (h : check v t m L = true) :
    ∀ D : List Nat, D.length = m → D.Pairwise (· < ·) → (∀ x ∈ D, x < v) → ∃ B ∈ L, t ≤ hits B D := by
  intro D h1 h2 h3
  have := allD_spec v _ m 0 [] h D h1 h2 (fun x hx => ⟨Nat.zero_le _, h3 x hx⟩)
  obtain ⟨B, hB, hh⟩ := ok_spec _ _ _ _ this
  exact ⟨B, by simpa using hB, by simpa using hh⟩

/-- unpack `n` tickets of `v` bits each from one number -/
def unpack (v n : Nat) (c : Nat) : List Nat := (List.range n).map fun i => (c >>> (v*i)) % 2^v

end Lotto
