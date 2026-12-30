import Lotto
/-!
General part of the kernel-only proof (no `native_decide`) for symmetric designs L(49,6,5,6).
-/
set_option maxRecDepth 100000
namespace Sym

/-- the draw `D` shares at least five numbers with a ticket of `L` -/
def Cov (L : List Nat) (D : List Nat) : Prop := ∃ B ∈ L, 5 ≤ hits B D

theorem hits_perm (B : Nat) {D D' : List Nat} (h : D.Perm D') : hits B D = hits B D' :=
  (h.filter _).length_eq

theorem Cov.perm {L D D'} (h : D.Perm D') (c : Cov L D) : Cov L D' := by
  obtain ⟨B, hB, hh⟩ := c
  exact ⟨B, hB, by rw [← hits_perm B h]; exact hh⟩

/-! ### The tickets, stored as a binary tree of packed numbers -/

/-- ticket number i inside a packed number -/
def slot (c i : Nat) : Nat := (c >>> (49*i)) % 2^49

inductive Tree where
  | leaf (n c : Nat)   -- n+1 tickets
  | node (l r : Tree)

def Tree.toList : Tree → List Nat
  | .leaf n c => (List.range (n+1)).map (slot c)
  | .node l r => l.toList ++ r.toList

/-- follow the binary digits of `i`, last digit first, then take the slot -/
def Tree.get : Tree → Nat → Nat → Nat
  | .leaf n c, _, j => slot c (bif Nat.ble j n then j else 0)
  | .node l r, i, j => bif Nat.beq (i % 2) 0 then l.get (i / 2) j else r.get (i / 2) j

theorem Tree.get_mem : ∀ (t : Tree) (i j : Nat), t.get i j ∈ t.toList
  | .leaf n c, i, j => by
    simp only [get, toList, List.mem_map, List.mem_range]
    refine ⟨_, ?_, rfl⟩
    cases h : Nat.ble j n with
    | true => have := Nat.le_of_ble_eq_true h; simp; omega
    | false => simp
  | .node l r, i, j => by
    simp only [get, toList, List.mem_append]
    cases Nat.beq (i % 2) 0 with
    | true => exact Or.inl (l.get_mem _ _)
    | false => exact Or.inr (r.get_mem _ _)

theorem slot_testBit (c i x : Nat) (hx : x < 49) : (slot c i).testBit x = c.testBit (49*i + x) := by
  unfold slot
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  simp [hx]

/-! ### Packing a list of tickets -/
def pack : List Nat → Nat
  | [] => 0
  | b::l => b % 2^49 + 2^49 * pack l
def mask : List Nat → Nat
  | [] => 0
  | _::l => 1 + 2^49 * mask l

theorem low_testBit (a b n : Nat) (ha : a < 2^49) :
    (a + 2^49 * b).testBit n = if n < 49 then a.testBit n else b.testBit (n - 49) := by
  rw [Nat.add_comm, Nat.testBit_two_pow_mul_add _ ha]

theorem mask_pack : ∀ (l : List Nat) (n : Nat), (mask l).testBit n = true →
    ∃ b ∈ l, ∀ x, x < 49 → (pack l).testBit (x + n) = b.testBit x
  | [], n, h => by simp [mask] at h
  | b::l, n, h => by
    simp only [mask] at h
    rw [low_testBit 1 _ n (by decide)] at h
    split at h
    · next hn =>
      have h0 : n = 0 := by
        rcases Nat.eq_zero_or_pos n with h0 | h0
        · exact h0
        · obtain ⟨m, rfl⟩ : ∃ m, n = m+1 := ⟨n-1, by omega⟩
          simp [Nat.testBit_succ] at h
      subst h0
      refine ⟨b, by simp, fun x hx => ?_⟩
      simp only [pack]
      rw [low_testBit _ _ _ (Nat.mod_lt _ (by decide)), Nat.testBit_mod_two_pow]
      simp [hx]
    · next hn =>
      obtain ⟨b', hb, hh⟩ := mask_pack l (n-49) h
      refine ⟨b', by simp [hb], fun x hx => ?_⟩
      simp only [pack]
      rw [low_testBit _ _ _ (Nat.mod_lt _ (by decide)), ite_eq_right (by omega), ← hh x hx]
      congr 1; omega

theorem pack_testBit : ∀ (l : List Nat) (i x : Nat) (hi : i < l.length), x < 49 →
    (pack l).testBit (49*i + x) = (l[i]).testBit x
  | b::l, 0, x, hi, hx => by
    simp only [pack]
    rw [low_testBit _ _ _ (Nat.mod_lt _ (by decide)), Nat.testBit_mod_two_pow]
    simp [hx]
  | b::l, i+1, x, hi, hx => by
    simp only [pack]
    rw [low_testBit _ _ _ (Nat.mod_lt _ (by decide)), ite_eq_right (by omega)]
    have := pack_testBit l i x (by simpa using hi) hx
    simp only [List.getElem_cons_succ, ← this]
    congr 1; omega

theorem mask_testBit : ∀ (l : List Nat) (i : Nat), i < l.length → (mask l).testBit (49*i) = true
  | b::l, 0, _ => by simp only [mask]; rw [low_testBit 1 _ _ (by decide)]; simp
  | b::l, i+1, hi => by
    simp only [mask]
    rw [low_testBit 1 _ _ (by decide), ite_eq_right (by omega)]
    have := mask_testBit l i (by simpa using hi)
    rw [← this]; congr 1

/-! ### Symmetries -/

/-- a permutation of 0..48, packed with 6 bits per value -/
def app (P x : Nat) : Nat := (P >>> (6*x)) % 64

/-- applying `P` to a ticket of `L` gives a ticket of `L` -/
def Closed (P : Nat) (L : List Nat) : Prop :=
  ∀ B ∈ L, ∃ B' ∈ L, ∀ x, x < 49 → B'.testBit (app P x) = B.testBit x

def pts : List Nat := List.range 49

/-- one leaf: the images of its tickets are the tickets of `T` with the numbers listed in `cert` (17 bits each) -/
def leafClosed (T : Tree) (P n c cert : Nat) : Bool :=
  let l := (List.range (n+1)).map fun i => let j := (cert >>> (17*i)) % 2^17; T.get (j / 64) (j % 64)
  let W := pack l
  let M := mask l
  pts.all fun x => Nat.beq ((c >>> x) &&& M) ((W >>> app P x) &&& M)

def closedTest (T : Tree) (P : Nat) : Tree → List Nat → Bool × List Nat
  | .leaf n c, a::as => (leafClosed T P n c a, as)
  | .leaf _ _, [] => (false, [])
  | .node l r, as =>
    match closedTest T P l as with
    | (true, as') => closedTest T P r as'
    | (false, as') => (false, as')

theorem leafClosed_spec (T : Tree) (P n c cert : Nat) (hP : ∀ x, x < 49 → app P x < 49)
    (h : leafClosed T P n c cert = true) :
    ∀ B ∈ (Tree.leaf n c).toList, ∃ B' ∈ T.toList, ∀ x, x < 49 → B'.testBit (app P x) = B.testBit x := by
  intro B hB
  simp only [Tree.toList, List.mem_map, List.mem_range] at hB
  obtain ⟨i, hi, rfl⟩ := hB
  simp only [leafClosed, List.all_eq_true] at h
  let l := (List.range (n+1)).map fun i => T.get (((cert >>> (17*i)) % 2^17) / 64) (((cert >>> (17*i)) % 2^17) % 64)
  have hl : i < l.length := by simp [l]; omega
  refine ⟨l[i], ?_, fun x hx => ?_⟩
  · simp only [l, List.getElem_map]; exact T.get_mem _ _
  · have hx' := h x (by simpa [pts] using hx)
    have e := congrArg (fun z => Nat.testBit z (49*i)) (Nat.eq_of_beq_eq_true hx')
    simp only [Nat.testBit_and, Nat.testBit_shiftRight] at e
    have hm := mask_testBit l i hl
    change (_ && (mask l).testBit (49*i)) = ((pack l).testBit _ && (mask l).testBit (49*i)) at e
    rw [hm, Bool.and_true, Bool.and_true] at e
    rw [← pack_testBit l i _ hl (hP x hx), slot_testBit c i x hx, Nat.add_comm (49*i) x, e, Nat.add_comm]

theorem closedTest_spec (T : Tree) (P : Nat) (hP : ∀ x, x < 49 → app P x < 49) : ∀ (t : Tree) (as : List Nat),
    (closedTest T P t as).1 = true →
    ∀ B ∈ t.toList, ∃ B' ∈ T.toList, ∀ x, x < 49 → B'.testBit (app P x) = B.testBit x
  | .leaf n c, [], h => by simp [closedTest] at h
  | .leaf n c, a::as, h => leafClosed_spec T P n c a hP (by simpa [closedTest] using h)
  | .node l r, as, h => by
    intro B hB
    simp only [closedTest] at h
    split at h
    · next as' e =>
      rcases List.mem_append.mp (by simpa [Tree.toList] using hB) with hB | hB
      · exact closedTest_spec T P hP l as (by rw [e]) B hB
      · exact closedTest_spec T P hP r as' h B hB
    · simp at h

/-! ### Draws that contain a given set -/

def Draw (D : List Nat) : Prop := D.length = 6 ∧ D.Nodup ∧ ∀ x ∈ D, x < 49

/-- every draw that contains all of `R` is covered -/
def CovSup (L : List Nat) (R : List Nat) : Prop := ∀ D, Draw D → (∀ x ∈ R, x ∈ D) → Cov L D

/-- `Q` undoes `P` -/
def Inv (P Q : Nat) : Prop := ∀ x, x < 49 → app Q x < 49 ∧ app P (app Q x) = x

theorem CovSup.step {L : List Nat} {P Q : Nat} (hc : Closed P L) (hi : Inv P Q) {R : List Nat}
    (hR : ∀ x ∈ R, x < 49) (h : CovSup L (R.map (app Q))) : CovSup L R := by
  intro D hD hRD
  obtain ⟨h1, h2, h3⟩ := hD
  have hd : Draw (D.map (app Q)) := by
    refine ⟨by simpa using h1, ?_, ?_⟩
    · rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
      rw [List.nodup_iff_pairwise_ne] at h2
      refine List.Pairwise.imp_of_mem ?_ h2
      intro a b ha hb hab e
      apply hab
      rw [← (hi a (h3 a ha)).2, ← (hi b (h3 b hb)).2, e]
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact (hi y (h3 y hy)).1
  obtain ⟨B, hB, hh⟩ := h _ hd (by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact List.mem_map_of_mem (hRD y hy))
  obtain ⟨B', hB', e⟩ := hc B hB
  refine ⟨B', hB', ?_⟩
  have : hits B' D = hits B (D.map (app Q)) := by
    unfold hits
    rw [List.filter_map, List.length_map]
    congr 1
    apply List.filter_congr
    intro x hx
    have := e (app Q x) (hi x (h3 x hx)).1
    rw [(hi x (h3 x hx)).2] at this
    simpa using this
  omega

/-! ### Checking all draws that contain a base triple -/

/-- last number -/
def lev1 (C4 : Nat) : List Nat → Bool
  | [] => true
  | X::Xs => bif Nat.beq (C4 &&& X) 0 then false else lev1 C4 Xs
/-- fifth number: B3, B4 = tickets with at least 3, 4 of the first four numbers -/
def lev2 (B3 B4 : Nat) : List Nat → Bool
  | [] => true
  | X::Xs => (bif Nat.beq (B4 &&& X) 0 then lev1 (B4 ||| (B3 &&& X)) Xs else true) && lev2 B3 B4 Xs
/-- fourth number -/
def lev3 (A2 A3 : Nat) : List Nat → Bool
  | [] => true
  | X::Xs => lev2 (A3 ||| (A2 &&& X)) (A3 &&& X) Xs && lev3 A2 A3 Xs

/-- `n` marks the first bit of a stored ticket; count the numbers of `D` on that ticket -/
def cnt (W n : Nat) (D : List Nat) : Nat := (D.filter fun x => W.testBit (x + n)).length
/-- every ticket marked in `A` holds at least `j` numbers of `D` -/
def AL (W M A j : Nat) (D : List Nat) : Prop := ∀ n, A.testBit n = true → M.testBit n = true ∧ j ≤ cnt W n D
def col (W M x : Nat) : Nat := (W >>> x) &&& M

theorem col_testBit {W M x n : Nat} (h : (col W M x).testBit n = true) :
    M.testBit n = true ∧ W.testBit (x + n) = true := by
  simp only [col, Nat.testBit_and, Nat.testBit_shiftRight, Bool.and_eq_true] at h
  exact ⟨h.2, h.1⟩

theorem cnt_cons_ge (W n x : Nat) (D : List Nat) : cnt W n D ≤ cnt W n (x::D) := by
  unfold cnt
  rw [List.filter_cons]
  split <;> simp
theorem cnt_cons_hit {W n x : Nat} (D : List Nat) (h : W.testBit (x + n) = true) : cnt W n (x::D) = cnt W n D + 1 := by
  unfold cnt
  rw [List.filter_cons, ite_eq_left h, List.length_cons]

theorem AL.and {W M A j D} (h : AL W M A j D) (x : Nat) : AL W M (A &&& col W M x) (j+1) (x::D) := by
  intro n hn
  rw [Nat.testBit_and, Bool.and_eq_true] at hn
  obtain ⟨h1, h2⟩ := h n hn.1
  obtain ⟨_, h3⟩ := col_testBit hn.2
  exact ⟨h1, by rw [cnt_cons_hit D h3]; omega⟩
theorem AL.or {W M A B j D} (h : AL W M A j D) (h' : AL W M B j D) : AL W M (A ||| B) j D := by
  intro n hn
  rw [Nat.testBit_or, Bool.or_eq_true] at hn
  rcases hn with hn | hn
  · exact h n hn
  · exact h' n hn
theorem AL.cons {W M A j D} (h : AL W M A j D) (x : Nat) : AL W M A j (x::D) := by
  intro n hn
  obtain ⟨h1, h2⟩ := h n hn
  exact ⟨h1, Nat.le_trans h2 (cnt_cons_ge _ _ _ _)⟩
theorem AL.ex {W M A j D} (h : AL W M A j D) (hA : Nat.beq A 0 = false) :
    ∃ n, M.testBit n = true ∧ j ≤ cnt W n D := by
  have : A ≠ 0 := by intro e; subst e; simp at hA
  obtain ⟨n, hn⟩ := Nat.exists_testBit_of_ne_zero this
  exact ⟨n, h n hn⟩

theorem lev1_spec {W M : Nat} : ∀ (xs : List Nat) (C4 : Nat) (D : List Nat), AL W M C4 4 D →
    lev1 C4 (xs.map (col W M)) = true → ∀ f, [f].Sublist xs → ∃ n, M.testBit n = true ∧ 5 ≤ cnt W n (f::D)
  | [], _, _, _, _, f, hs => by simp at hs
  | x::xs, C4, D, h4, h, f, hs => by
    simp only [List.map_cons, lev1] at h
    cases hb : Nat.beq (C4 &&& col W M x) 0 with
    | true => rw [hb] at h; simp at h
    | false =>
      rw [hb] at h
      cases hs with
      | cons _ hs => exact lev1_spec xs C4 D h4 (by simpa using h) f hs
      | cons_cons _ _ => exact (h4.and _).ex hb

theorem lev2_spec {W M : Nat} : ∀ (xs : List Nat) (B3 B4 : Nat) (D : List Nat), AL W M B3 3 D → AL W M B4 4 D →
    lev2 B3 B4 (xs.map (col W M)) = true → ∀ e f, [e, f].Sublist xs →
    ∃ n, M.testBit n = true ∧ 5 ≤ cnt W n (f::e::D)
  | [], _, _, _, _, _, _, e, f, hs => by simp at hs
  | x::xs, B3, B4, D, h3, h4, h, e, f, hs => by
    simp only [List.map_cons, lev2, Bool.and_eq_true] at h
    cases hs with
    | cons _ hs => exact lev2_spec xs B3 B4 D h3 h4 h.2 e f hs
    | cons_cons _ hs =>
      cases hb : Nat.beq (B4 &&& col W M x) 0 with
      | true =>
        have h1 := h.1
        rw [hb] at h1
        exact lev1_spec xs _ (x::D) ((h4.cons x).or (h3.and x)) (by simpa using h1) f hs
      | false =>
        obtain ⟨n, hn, hc⟩ := (h4.and _).ex hb
        exact ⟨n, hn, Nat.le_trans hc (cnt_cons_ge _ _ _ _)⟩

theorem lev3_spec {W M : Nat} : ∀ (xs : List Nat) (A2 A3 : Nat) (D : List Nat), AL W M A2 2 D → AL W M A3 3 D →
    lev3 A2 A3 (xs.map (col W M)) = true → ∀ d e f, [d, e, f].Sublist xs →
    ∃ n, M.testBit n = true ∧ 5 ≤ cnt W n (f::e::d::D)
  | [], _, _, _, _, _, _, d, e, f, hs => by simp at hs
  | x::xs, A2, A3, D, h2, h3, h, d, e, f, hs => by
    simp only [List.map_cons, lev3, Bool.and_eq_true] at h
    cases hs with
    | cons _ hs => exact lev3_spec xs A2 A3 D h2 h3 h.2 d e f hs
    | cons_cons _ hs => exact lev2_spec xs _ _ (x::D) ((h3.cons x).or (h2.and x)) (h3.and x) h.1 e f hs

/-- a base triple, how many tickets to look at, and their numbers (17 bits each) -/
structure Rep where
  a : Nat
  b : Nat
  c : Nat
  n : Nat
  ix : Nat

def others (r : Rep) : List Nat := pts.filter fun x => !(Nat.beq x r.a || Nat.beq x r.b || Nat.beq x r.c)

def packTest (r : Rep) (W M : Nat) : Bool :=
  let A := col W M r.a
  let B := col W M r.b
  let C := col W M r.c
  lev3 ((A &&& B) ||| ((A &&& C) ||| (B &&& C))) ((A &&& B) &&& C) ((others r).map (col W M))

def repTest (T : Tree) (r : Rep) : Bool :=
  let l := (List.range r.n).map fun i => let j := (r.ix >>> (17*i)) % 2^17; T.get (j / 64) (j % 64)
  Nat.blt r.a r.b && (Nat.blt r.b r.c && (Nat.blt r.c 49 && packTest r (pack l) (mask l)))

theorem packTest_spec (r : Rep) (l : List Nat) (hab : r.a < r.b) (hbc : r.b < r.c) (hc : r.c < 49)
    (h : packTest r (pack l) (mask l) = true) : CovSup l [r.a, r.b, r.c] := by
  intro D hD hRD
  obtain ⟨h1, h2, h3⟩ := hD
  have z : AL (pack l) (mask l) (mask l) 0 [] := fun n hn => ⟨hn, by simp⟩
  have one : ∀ x D, AL (pack l) (mask l) (col (pack l) (mask l) x) 1 (x::D) := by
    intro x D n hn
    obtain ⟨p, q⟩ := col_testBit hn
    exact ⟨p, by rw [cnt_cons_hit D q]; omega⟩
  -- the two starting sets
  have hA3 : AL (pack l) (mask l) ((col (pack l) (mask l) r.a &&& col (pack l) (mask l) r.b) &&& col (pack l) (mask l) r.c) 3 [r.c, r.b, r.a] :=
    ((one r.a []).and r.b).and r.c
  have hA2 : AL (pack l) (mask l) ((col (pack l) (mask l) r.a &&& col (pack l) (mask l) r.b) |||
      ((col (pack l) (mask l) r.a &&& col (pack l) (mask l) r.c) ||| (col (pack l) (mask l) r.b &&& col (pack l) (mask l) r.c))) 2 [r.c, r.b, r.a] :=
    (((one r.a []).and r.b).cons r.c).or ((((one r.a []).cons r.b).and r.c).or ((one r.b [r.a]).and r.c))
  let rest := (others r).filter fun x => D.contains x
  have hp : D.Perm ([r.a, r.b, r.c] ++ rest) := by
    rw [List.perm_ext_iff_of_nodup h2]
    · intro x
      simp only [rest, others, pts, List.mem_append, List.mem_filter, List.mem_range, List.contains_iff_mem]
      constructor
      · intro hx
        by_cases hr : x ∈ [r.a, r.b, r.c]
        · exact Or.inl hr
        · right
          refine ⟨⟨h3 x hx, ?_⟩, hx⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
          have ne : ∀ {p q : Nat}, p ≠ q → Nat.beq p q = false := fun {p q} hpq => by
            cases hb : Nat.beq p q with
            | true => exact absurd (Nat.eq_of_beq_eq_true hb) hpq
            | false => rfl
          rw [ne hr.1, ne hr.2.1, ne hr.2.2]; rfl
      · rintro (hx | hx)
        · exact hRD x hx
        · exact hx.2
    · rw [List.nodup_append]
      refine ⟨?_, ?_, ?_⟩
      · simp; omega
      · exact (List.nodup_range.filter _).filter _
      · intro x hx y hy e
        subst e
        simp only [rest, others, List.mem_filter] at hy
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with e | e | e <;> simp [e] at hy
  have hl : rest.length = 3 := by
    have := hp.length_eq
    simp only [List.length_append, List.length_cons, List.length_nil] at this
    omega
  have hs : rest.Sublist (others r) := List.filter_sublist
  have hlt : ∀ x ∈ rest, x < 49 := fun x hx => h3 x (hp.mem_iff.mpr (List.mem_append_right _ hx))
  match hr : rest, hl with
  | [d, e, f], _ =>
    obtain ⟨n, hn, hc5⟩ := lev3_spec (others r) _ _ _ hA2 hA3 h d e f hs
    obtain ⟨b, hb, hbit⟩ := mask_pack l n hn
    refine ⟨b, hb, ?_⟩
    have hp2 : D.Perm [f, e, d, r.c, r.b, r.a] := hp.trans (by
      have := List.reverse_perm [r.a, r.b, r.c, d, e, f]
      simpa using this.symm)
    rw [hits_perm b hp2]
    have : hits b [f, e, d, r.c, r.b, r.a] = cnt (pack l) n [f, e, d, r.c, r.b, r.a] := by
      unfold hits cnt
      congr 1
      apply List.filter_congr
      intro x hx
      exact (hbit x (h3 x (hp2.mem_iff.mpr hx))).symm
    omega

theorem CovSup.mono {l L R} (h : CovSup l R) (hs : ∀ B ∈ l, B ∈ L) : CovSup L R := by
  intro D hD hR
  obtain ⟨B, hB, hh⟩ := h D hD hR
  exact ⟨B, hs B hB, hh⟩

theorem repTest_spec (T : Tree) (r : Rep) (h : repTest T r = true) : CovSup T.toList [r.a, r.b, r.c] := by
  simp only [repTest, Bool.and_eq_true] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine (packTest_spec r _ (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_of_ble_eq_true h1)) (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_of_ble_eq_true h2)) (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_of_ble_eq_true h3)) h4).mono ?_
  intro B hB
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hB
  exact T.get_mem _ _

/-! ### Moving every triple to a base triple -/

/-- follow the word `w` (binary digits, 1 on top as end mark): digit 0 applies Q0, digit 1 applies Q1 -/
def walk (Q0 Q1 : Nat) : Nat → Nat → List Nat → List Nat
  | 0, _, R => R
  | n+1, w, R => bif Nat.ble w 1 then R else
      walk Q0 Q1 n (w / 2) (bif Nat.beq (w % 2) 0 then R.map (app Q0) else R.map (app Q1))

theorem walk_spec {L : List Nat} {P0 P1 Q0 Q1 : Nat} (c0 : Closed P0 L) (c1 : Closed P1 L) (i0 : Inv P0 Q0) (i1 : Inv P1 Q1) :
    ∀ (n w : Nat) (R : List Nat), (∀ x ∈ R, x < 49) → CovSup L (walk Q0 Q1 n w R) → CovSup L R
  | 0, w, R, _, h => by simpa [walk] using h
  | n+1, w, R, hR, h => by
    simp only [walk] at h
    cases hb : Nat.ble w 1 with
    | true => rw [hb] at h; simpa using h
    | false =>
      rw [hb] at h
      cases hc : Nat.beq (w % 2) 0 with
      | true =>
        rw [hc] at h
        refine CovSup.step c0 i0 hR (walk_spec c0 c1 i0 i1 n (w/2) _ ?_ (by simpa using h))
        intro x hx; obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx; exact (i0 y (hR y hy)).1
      | false =>
        rw [hc] at h
        refine CovSup.step c1 i1 hR (walk_spec c0 c1 i0 i1 n (w/2) _ ?_ (by simpa using h))
        intro x hx; obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx; exact (i1 y (hR y hy)).1

/-- the word and base triple suggested for {a,b,c}: 40 bits, low 8 = number of the base triple -/
def rowTest (Q0 Q1 : Nat) (reps : List (List Nat)) (row : List Nat) (a : Nat) : Bool :=
  pts.all fun b => pts.all fun c =>
    bif Nat.blt a b && Nat.blt b c then
      let k := ((row.getD b 0) >>> (40*c)) % 2^40
      let R := walk Q0 Q1 40 (k / 256) [a, b, c]
      match reps[k % 256]? with
      | some S => S.all fun x => R.any fun y => Nat.beq x y
      | none => false
    else true

theorem all_draws {L : List Nat} {P0 P1 Q0 Q1 : Nat} (c0 : Closed P0 L) (c1 : Closed P1 L) (i0 : Inv P0 Q0) (i1 : Inv P1 Q1)
    (reps : List (List Nat)) (ht : ∀ a, a < 49 → ∃ row, rowTest Q0 Q1 reps row a = true)
    (hr : ∀ S ∈ reps, CovSup L S) :
    ∀ D : List Nat, D.length = 6 → D.Pairwise (· < ·) → (∀ x ∈ D, x < 49) → ∃ B ∈ L, 5 ≤ hits B D := by
  intro D h1 h2 h3
  match D, h1 with
  | [a, b, c, d, e, f], _ =>
    have ha := h3 a (by simp)
    have hb := h3 b (by simp)
    have hc := h3 c (by simp)
    have hab : a < b := by simp at h2; omega
    have hbc : b < c := by simp at h2; omega
    have hnd : [a, b, c, d, e, f].Nodup := h2.imp (fun h => Nat.ne_of_lt h)
    obtain ⟨row, hrow⟩ := ht a ha
    simp only [rowTest, List.all_eq_true] at hrow
    have t := hrow b (by simpa [pts] using hb) c (by simpa [pts] using hc)
    have e1 : (Nat.blt a b && Nat.blt b c) = true := by
      rw [Bool.and_eq_true]
      exact ⟨Nat.ble_eq_true_of_le hab, Nat.ble_eq_true_of_le hbc⟩
    rw [e1] at t
    simp only [Bool.cond_true] at t
    split at t
    · next S hS =>
      have hS' := hr S (List.mem_of_getElem? hS)
      have g : CovSup L (walk Q0 Q1 40 ((((row.getD b 0) >>> (40*c)) % 2^40) / 256) [a, b, c]) := by
        intro D hD hR
        refine hS' D hD (fun x hx => ?_)
        rw [List.all_eq_true] at t
        obtain ⟨y, hy, hxy⟩ := List.any_eq_true.mp (t x hx)
        rw [Nat.eq_of_beq_eq_true hxy]
        exact hR y hy
      exact walk_spec c0 c1 i0 i1 40 _ [a, b, c] (by simp [ha, hb, hc]) g [a, b, c, d, e, f] ⟨rfl, hnd, h3⟩ (by simp)
    · simp at t

def leaves : Tree → Nat
  | .leaf n _ => n+1
  | .node l r => leaves l + leaves r
theorem leaves_eq : ∀ t : Tree, t.toList.length = leaves t
  | .leaf n c => by simp [Tree.toList, leaves]
  | .node l r => by simp [Tree.toList, leaves, leaves_eq l, leaves_eq r]
def allT (p : Nat → Bool) : Tree → Bool
  | .leaf n c => (List.range (n+1)).all fun i => p (slot c i)
  | .node l r => allT p l && allT p r
theorem allT_spec (p : Nat → Bool) : ∀ t : Tree, allT p t = true → ∀ B ∈ t.toList, p B = true
  | .leaf n c, h, B, hB => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hB
    exact List.all_eq_true.mp h i hi
  | .node l r, h, B, hB => by
    simp only [allT, Bool.and_eq_true] at h
    rcases List.mem_append.mp hB with hB | hB
    · exact allT_spec p l h.1 B hB
    · exact allT_spec p r h.2 B hB
theorem allT_node {p l r} (h : allT p l = true) (h' : allT p r = true) : allT p (.node l r) = true := by
  simp [allT, h, h']
def bits : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, B => B % 2 + bits n (B / 2)
theorem bits_eq : ∀ (n B : Nat), bits n B = ((List.range n).filter (B.testBit ·)).length
  | 0, B => by simp [bits]
  | n+1, B => by
    rw [bits, bits_eq n (B/2), List.range_succ_eq_map, List.filter_cons, List.filter_map, ]
    have e : ((fun x => B.testBit x) ∘ Nat.succ) = fun x => (B/2).testBit x := by
      funext x; simp [Nat.testBit_succ]
    rw [e, Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one B with h | h <;> simp [h] <;> omega
def sixOf49 (B : Nat) : Bool := Nat.blt B (2^49) && Nat.beq (bits 49 B) 6
theorem sixOf49_spec {B : Nat} (h : sixOf49 B = true) : B < 2^49 ∧ hits B (List.range 49) = 6 := by
  rw [sixOf49, Bool.and_eq_true] at h
  exact ⟨Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_of_ble_eq_true h.1), (bits_eq 49 B).symm.trans (Nat.eq_of_beq_eq_true h.2)⟩

end Sym
