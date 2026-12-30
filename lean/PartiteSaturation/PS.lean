import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.Sum
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Fin
import Mathlib.Order.Nat
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases

/-!
Girão–Kittipassorn–Popielarz, "Partite saturation of complete graphs" (SIAM J. Discrete Math. 33 (2019)),
Conjecture 13: `β₂(k,r) = 4r-k-2` for `2 ≤ r < k < 2r-1`.  We show `β₂(k,r) < 4r-k-2` for every such pair
except `k = 2r-2`, `(k,r) = (5,4)`, `(k,r) = (6,5)`.
Here `β₂(k,r)` is the least number of vertices of a `K_r`-free `k`-partite graph (parts may be empty)
in which the vertices outside any two parts still contain a `K_{r-1}`.
-/
namespace PS
open Finset

/-- `Has k m N`: some `k`-partite graph on `N` vertices is `K_{m+1}`-free, and any `k-2` parts contain a `K_m`. -/
def Has (k m N : ℕ) : Prop :=
  ∃ (V ι : Type) (_ : Fintype V) (_ : Fintype ι) (_ : DecidableEq V) (_ : DecidableEq ι)
    (G : SimpleGraph V) (p : V → ι),
    Fintype.card V = N ∧ Fintype.card ι = k ∧ (∀ v w, G.Adj v w → p v ≠ p w) ∧ G.CliqueFree (m + 1) ∧
    ∀ i j : ι, i ≠ j → ∃ s : Finset V, G.IsNClique m s ∧ ∀ v ∈ s, p v ≠ i ∧ p v ≠ j

noncomputable def beta2 (k r : ℕ) : ℕ := sInf {N | Has k (r - 1) N}

/-! ### Lemma A (this is Lemma 21 of the paper, with a general number of parts) -/

def uE : Fin 6 → Fin 6 → Bool := fun a b =>
  (a, b) ∈ [((0 : Fin 6), (2 : Fin 6)), (2, 0), (3, 5), (5, 3), (1, 4), (4, 1), (2, 5), (5, 2), (1, 5), (5, 1), (2, 4), (4, 2)]

variable {V W ι κ : Type}

def q6 (p : V → ι) (q : W → κ) (a1 b1 : ι) (a2 b2 : κ) : V ⊕ (W ⊕ Fin 6) → ι ⊕ κ
  | .inl v => .inl (p v)
  | .inr (.inl w) => .inr (q w)
  | .inr (.inr u) => ![.inl a1, .inl a1, .inl b1, .inr a2, .inr a2, .inr b2] u

def adj6 (G : SimpleGraph V) (H : SimpleGraph W) (P : V ⊕ (W ⊕ Fin 6) → ι ⊕ κ) :
    V ⊕ (W ⊕ Fin 6) → V ⊕ (W ⊕ Fin 6) → Prop
  | .inl v, .inl v' => G.Adj v v'
  | .inr (.inl w), .inr (.inl w') => H.Adj w w'
  | .inr (.inr u), .inr (.inr u') => uE u u' = true
  | x, y => P x ≠ P y

theorem uE_symm : ∀ a b, uE a b = true → uE b a = true := by decide
theorem uE_irr : ∀ a, uE a a = false := by decide
theorem uE_tri : ∀ a b c, uE a b = true → uE b c = true → uE a c = true → False := by decide

def G6 (G : SimpleGraph V) (H : SimpleGraph W) (P : V ⊕ (W ⊕ Fin 6) → ι ⊕ κ) :
    SimpleGraph (V ⊕ (W ⊕ Fin 6)) where
  Adj := adj6 G H P
  symm := ⟨by
    rintro (v | w | u) (v' | w' | u') h <;> simp only [adj6] at h ⊢
    · exact h.symm
    · exact h.symm
    · exact h.symm
    · exact h.symm
    · exact h.symm
    · exact h.symm
    · exact h.symm
    · exact h.symm
    · exact uE_symm _ _ h⟩
  loopless := ⟨by
    rintro (v | w | u) h <;> simp only [adj6] at h
    · exact G.irrefl h
    · exact H.irrefl h
    · rw [uE_irr] at h; exact absurd h (by simp)⟩

theorem lemmaA {k1 m1 N1 k2 m2 N2 : ℕ} (h1 : Has k1 m1 N1) (h2 : Has k2 m2 N2)
    (hk1 : 2 ≤ k1) (hk2 : 2 ≤ k2) : Has (k1 + k2) (m1 + m2 + 2) (N1 + N2 + 6) := by
  obtain ⟨V, ι, _, _, _, _, G, p, hV, hι, hp, hf, hc⟩ := h1
  obtain ⟨W, κ, _, _, _, _, H, q, hW, hκ, hq, hf', hc'⟩ := h2
  obtain ⟨a1, b1, hab1⟩ := Fintype.one_lt_card_iff.1 (by omega : 1 < Fintype.card ι)
  obtain ⟨a2, b2, hab2⟩ := Fintype.one_lt_card_iff.1 (by omega : 1 < Fintype.card κ)
  have hU : ∀ u u' : Fin 6, uE u u' = true →
      q6 p q a1 b1 a2 b2 (.inr (.inr u)) ≠ q6 p q a1 b1 a2 b2 (.inr (.inr u')) := by
    intro u u' h
    fin_cases u <;> fin_cases u' <;> first | (exact absurd h (by decide)) | simp [q6, hab1, hab2, hab1.symm, hab2.symm]
  -- how to assemble a clique
  have key : ∀ (A : Finset V) (B : Finset W) (u u' : Fin 6), G.IsNClique m1 A → H.IsNClique m2 B →
      uE u u' = true →
      (∀ v ∈ A, ∀ t ∈ ({u, u'} : Finset (Fin 6)), (Sum.inl (p v) : ι ⊕ κ) ≠ q6 p q a1 b1 a2 b2 (.inr (.inr t))) →
      (∀ w ∈ B, ∀ t ∈ ({u, u'} : Finset (Fin 6)), (Sum.inr (q w) : ι ⊕ κ) ≠ q6 p q a1 b1 a2 b2 (.inr (.inr t))) →
      (G6 G H (q6 p q a1 b1 a2 b2)).IsNClique (m1 + m2 + 2) (A.disjSum (B.disjSum {u, u'})) := by
    intro A B u u' hA hB huu hAu hBu
    have hne : u ≠ u' := by rintro rfl; rw [uE_irr] at huu; exact absurd huu (by simp)
    refine ⟨?_, ?_⟩
    · rintro (v | w | t) hx (v' | w' | t') hy hxy <;>
        simp only [mem_coe, inl_mem_disjSum, inr_mem_disjSum] at hx hy <;>
        simp only [G6, adj6]
      · exact hA.1 hx hy (fun h => hxy (by rw [h]))
      · simp [q6]
      · exact hAu v hx t' hy
      · simp [q6]
      · exact hB.1 hx hy (fun h => hxy (by rw [h]))
      · exact hBu w hx t' hy
      · exact (hAu v' hy t hx).symm
      · exact (hBu w' hy t hx).symm
      · simp only [mem_insert, mem_singleton] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact absurd rfl hxy
        · exact huu
        · exact uE_symm _ _ huu
        · exact absurd rfl hxy
    · rw [card_disjSum, card_disjSum, card_pair hne, hA.2, hB.2]; omega
  refine ⟨V ⊕ (W ⊕ Fin 6), ι ⊕ κ, inferInstance, inferInstance, inferInstance, inferInstance,
    G6 G H (q6 p q a1 b1 a2 b2), q6 p q a1 b1 a2 b2, ?_, ?_, ?_, ?_, ?_⟩
  · simp [hV, hW]; omega
  · simp [hι, hκ]
  · rintro (v | w | u) (v' | w' | u') h
    · exact fun e => hp v v' h (Sum.inl.inj e)
    · exact h
    · exact h
    · exact h
    · exact fun e => hq w w' h (Sum.inr.inj e)
    · exact h
    · exact h
    · exact h
    · exact hU u u' h
  · intro s hs
    have c1 : s.toLeft.card ≤ m1 := by
      by_contra hlt
      obtain ⟨t, ht, htc⟩ := exists_subset_card_eq (by omega : m1 + 1 ≤ s.toLeft.card)
      refine hf t ⟨?_, htc⟩
      intro x hx y hy hxy
      exact hs.1 (mem_coe.2 (mem_toLeft.1 (ht hx))) (mem_coe.2 (mem_toLeft.1 (ht hy))) (fun h => hxy (Sum.inl.inj h))
    have c2 : s.toRight.toLeft.card ≤ m2 := by
      by_contra hlt
      obtain ⟨t, ht, htc⟩ := exists_subset_card_eq (by omega : m2 + 1 ≤ s.toRight.toLeft.card)
      refine hf' t ⟨?_, htc⟩
      intro x hx y hy hxy
      exact hs.1 (mem_coe.2 (mem_toRight.1 (mem_toLeft.1 (ht hx))))
        (mem_coe.2 (mem_toRight.1 (mem_toLeft.1 (ht hy)))) (fun h => hxy (Sum.inl.inj (Sum.inr.inj h)))
    have c3 : s.toRight.toRight.card ≤ 2 := by
      by_contra hlt
      obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := two_lt_card_iff.1 (by omega : 2 < s.toRight.toRight.card)
      have f : ∀ x y : Fin 6, x ∈ s.toRight.toRight → y ∈ s.toRight.toRight → x ≠ y → uE x y = true := by
        intro x y hx hy hxy
        exact hs.1 (mem_coe.2 (mem_toRight.1 (mem_toRight.1 hx))) (mem_coe.2 (mem_toRight.1 (mem_toRight.1 hy)))
          (fun h => hxy (Sum.inr.inj (Sum.inr.inj h)))
      exact uE_tri a b c (f _ _ ha hb hab) (f _ _ hb hc hbc) (f _ _ ha hc hac)
    have := s.card_toLeft_add_card_toRight
    have := s.toRight.card_toLeft_add_card_toRight
    have := hs.2
    omega
  · -- mixed case
    have mixed : ∀ (i : ι) (j : κ), ∃ s : Finset (V ⊕ (W ⊕ Fin 6)),
        (G6 G H (q6 p q a1 b1 a2 b2)).IsNClique (m1 + m2 + 2) s ∧
        ∀ v ∈ s, q6 p q a1 b1 a2 b2 v ≠ .inl i ∧ q6 p q a1 b1 a2 b2 v ≠ .inr j := by
      intro i j
      obtain ⟨u, c, hu, hci⟩ : ∃ (u : Fin 6) (c : ι), ((u = 1 ∧ c = a1) ∨ (u = 2 ∧ c = b1)) ∧ c ≠ i := by
        by_cases h : a1 = i
        · exact ⟨2, b1, .inr ⟨rfl, rfl⟩, fun h' => hab1 (h.trans h'.symm)⟩
        · exact ⟨1, a1, .inl ⟨rfl, rfl⟩, h⟩
      obtain ⟨u', c', hu', hcj⟩ : ∃ (u : Fin 6) (c : κ), ((u = 4 ∧ c = a2) ∨ (u = 5 ∧ c = b2)) ∧ c ≠ j := by
        by_cases h : a2 = j
        · exact ⟨5, b2, .inr ⟨rfl, rfl⟩, fun h' => hab2 (h.trans h'.symm)⟩
        · exact ⟨4, a2, .inl ⟨rfl, rfl⟩, h⟩
      have hqu : q6 p q a1 b1 a2 b2 (.inr (.inr u)) = .inl c := by rcases hu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
      have hqu' : q6 p q a1 b1 a2 b2 (.inr (.inr u')) = .inr c' := by rcases hu' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
      have huu : uE u u' = true := by
        rcases hu with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rcases hu' with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
      obtain ⟨A, hA, hA'⟩ := hc c i hci
      obtain ⟨B, hB, hB'⟩ := hc' c' j hcj
      refine ⟨_, key A B u u' hA hB huu ?_ ?_, ?_⟩
      · intro v hv t ht
        simp only [mem_insert, mem_singleton] at ht
        rcases ht with rfl | rfl
        · rw [hqu]; exact fun e => (hA' v hv).1 (Sum.inl.inj e)
        · rw [hqu']; simp
      · intro v hv t ht
        simp only [mem_insert, mem_singleton] at ht
        rcases ht with rfl | rfl
        · rw [hqu]; simp
        · rw [hqu']; exact fun e => (hB' v hv).1 (Sum.inr.inj e)
      · rintro (v | w | t) hx <;> simp only [inl_mem_disjSum, inr_mem_disjSum] at hx
        · exact ⟨fun e => (hA' v hx).2 (Sum.inl.inj e), by simp [q6]⟩
        · exact ⟨by simp [q6], fun e => (hB' w hx).2 (Sum.inr.inj e)⟩
        · simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl
          · rw [hqu]; exact ⟨fun e => hci (Sum.inl.inj e), by simp⟩
          · rw [hqu']; exact ⟨by simp, fun e => hcj (Sum.inr.inj e)⟩
    rintro (i | i) (j | j) hij
    · obtain ⟨A, hA, hA'⟩ := hc i j (fun h => hij (by rw [h]))
      obtain ⟨B, hB, hB'⟩ := hc' a2 b2 hab2
      refine ⟨_, key A B 3 5 hA hB (by decide) ?_ ?_, ?_⟩
      · intro v hv t ht
        simp only [mem_insert, mem_singleton] at ht
        rcases ht with rfl | rfl <;> simp [q6]
      · intro v hv t ht
        simp only [mem_insert, mem_singleton] at ht
        rcases ht with rfl | rfl
        · exact fun e => (hB' v hv).1 (Sum.inr.inj e)
        · exact fun e => (hB' v hv).2 (Sum.inr.inj e)
      · rintro (v | w | t) hx <;> simp only [inl_mem_disjSum, inr_mem_disjSum] at hx
        · exact ⟨fun e => (hA' v hx).1 (Sum.inl.inj e), fun e => (hA' v hx).2 (Sum.inl.inj e)⟩
        · simp [q6]
        · simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl <;> simp [q6]
    · exact mixed i j
    · obtain ⟨s, hs, h⟩ := mixed j i
      exact ⟨s, hs, fun v hv => (h v hv).symm⟩
    · obtain ⟨A, hA, hA'⟩ := hc a1 b1 hab1
      obtain ⟨B, hB, hB'⟩ := hc' i j (fun h => hij (by rw [h]))
      refine ⟨_, key A B 0 2 hA hB (by decide) ?_ ?_, ?_⟩
      · intro v hv t ht
        simp only [mem_insert, mem_singleton] at ht
        rcases ht with rfl | rfl
        · exact fun e => (hA' v hv).1 (Sum.inl.inj e)
        · exact fun e => (hA' v hv).2 (Sum.inl.inj e)
      · intro v hv t ht
        simp only [mem_insert, mem_singleton] at ht
        rcases ht with rfl | rfl <;> simp [q6]
      · rintro (v | w | t) hx <;> simp only [inl_mem_disjSum, inr_mem_disjSum] at hx
        · simp [q6]
        · exact ⟨fun e => (hB' w hx).1 (Sum.inr.inj e), fun e => (hB' w hx).2 (Sum.inr.inj e)⟩
        · simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl <;> simp [q6]

/-! ### Lemma B: `(k, m, N) → (k+2, m+1, N+2)` (even subdivision of a critical non-edge) -/

def adjB (G : SimpleGraph V) (a b : V) : V ⊕ Bool → V ⊕ Bool → Prop
  | .inl v, .inl w => G.Adj v w ∨ (v = a ∧ w = b) ∨ (v = b ∧ w = a)
  | .inl v, .inr t => v ≠ (if t then a else b)
  | .inr t, .inl v => v ≠ (if t then a else b)
  | .inr _, .inr _ => False

def GB (G : SimpleGraph V) (a b : V) (hab : a ≠ b) : SimpleGraph (V ⊕ Bool) where
  Adj := adjB G a b
  symm := ⟨by
    rintro (v | t) (w | t') h <;> simp only [adjB] at h ⊢
    · rcases h with h | ⟨h, h'⟩ | ⟨h, h'⟩
      · exact .inl h.symm
      · exact .inr (.inr ⟨h', h⟩)
      · exact .inr (.inl ⟨h', h⟩)
    · exact h
    · exact h⟩
  loopless := ⟨by
    rintro (v | t) h <;> simp only [adjB] at h
    rcases h with h | ⟨h, h'⟩ | ⟨h, h'⟩
    · exact G.irrefl h
    · exact hab (h.symm.trans h')
    · exact hab (h'.symm.trans h)⟩

open Classical in
/-- a graph as in `Has` that has a cross non-edge `ab` with a clique of size `m-1` in the common neighbourhood -/
theorem exists_crit {V ι : Type} [Fintype V] [Fintype ι] [DecidableEq V] [DecidableEq ι] (p : V → ι) (m : ℕ)
    (hm : 1 ≤ m) (hk : 3 ≤ Fintype.card ι) :
    ∀ (n : ℕ) (G : SimpleGraph V), (univ.filter fun x : V × V => p x.1 ≠ p x.2 ∧ ¬ G.Adj x.1 x.2).card = n →
      (∀ v w, G.Adj v w → p v ≠ p w) → G.CliqueFree (m + 1) →
      (∀ i j : ι, i ≠ j → ∃ s : Finset V, G.IsNClique m s ∧ ∀ v ∈ s, p v ≠ i ∧ p v ≠ j) →
      ∃ (G' : SimpleGraph V) (a b : V) (C : Finset V), G ≤ G' ∧ (∀ v w, G'.Adj v w → p v ≠ p w) ∧
        G'.CliqueFree (m + 1) ∧ p a ≠ p b ∧ ¬ G'.Adj a b ∧ G'.IsNClique (m - 1) C ∧
        ∀ v ∈ C, G'.Adj v a ∧ G'.Adj v b := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro G hn hp hf hc
    -- a cross non-edge exists
    have hex : ∃ a b, p a ≠ p b ∧ ¬ G.Adj a b := by
      by_contra hno
      push Not at hno
      obtain ⟨i, j, hij⟩ := Fintype.one_lt_card_iff.1 (by omega : 1 < Fintype.card ι)
      obtain ⟨s, hs, -⟩ := hc i j hij
      obtain ⟨v, hv⟩ : s.Nonempty := card_pos.1 (by rw [hs.2]; omega)
      obtain ⟨j', hj'⟩ : ∃ j', p v ≠ j' := by
        by_cases h : p v = i
        · exact ⟨j, fun h' => hij (h.symm.trans h')⟩
        · exact ⟨i, h⟩
      obtain ⟨t, ht, ht'⟩ := hc (p v) j' hj'
      refine hf (insert v t) ⟨?_, ?_⟩
      · intro x hx y hy hxy
        simp only [mem_coe, mem_insert] at hx hy
        rcases hx with rfl | hx <;> rcases hy with rfl | hy
        · exact absurd rfl hxy
        · exact hno _ _ (ht' y hy).1.symm
        · exact hno _ _ (ht' x hx).1
        · exact ht.1 hx hy hxy
      · rw [card_insert_of_notMem (fun h => (ht' v h).1 rfl), ht.2]
    obtain ⟨a, b, hab, hnab⟩ := hex
    have hne : a ≠ b := fun h => hab (by rw [h])
    by_cases hC : ∃ C : Finset V, G.IsNClique (m - 1) C ∧ ∀ v ∈ C, G.Adj v a ∧ G.Adj v b
    · obtain ⟨C, hC, hC'⟩ := hC
      exact ⟨G, a, b, C, le_rfl, hp, hf, hab, hnab, hC, hC'⟩
    · have hle : G ≤ G ⊔ SimpleGraph.edge a b := le_sup_left
      have hadj : ∀ v w, (G ⊔ SimpleGraph.edge a b).Adj v w → G.Adj v w ∨ (v = a ∧ w = b) ∨ (v = b ∧ w = a) := by
        intro v w h
        rcases h with h | h
        · exact .inl h
        · rw [SimpleGraph.edge_adj] at h
          rcases h.1 with h | h
          · exact .inr (.inl ⟨h.1, h.2⟩)
          · exact .inr (.inr ⟨h.1, h.2⟩)
      have hEab : (G ⊔ SimpleGraph.edge a b).Adj a b := .inr (by rw [SimpleGraph.edge_adj]; exact ⟨.inl ⟨rfl, rfl⟩, hne⟩)
      obtain ⟨G', a', b', C, h1, h2⟩ := ih _ (by
          rw [← hn]
          apply card_lt_card
          refine ⟨?_, ?_⟩
          · intro x hx
            simp only [mem_filter, mem_univ, true_and] at hx ⊢
            exact ⟨hx.1, fun h => hx.2 (hle h)⟩
          · intro h
            have := h (by simp only [mem_filter, mem_univ, true_and]; exact ⟨hab, hnab⟩ : (a, b) ∈ _)
            simp only [mem_filter, mem_univ, true_and] at this
            exact this.2 hEab) (G ⊔ SimpleGraph.edge a b) rfl
        (by
          intro v w h
          rcases hadj v w h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hp v w h
          · exact hab
          · exact hab.symm)
        (by
          intro s hs
          have hG : ∀ v ∈ s, ∀ w ∈ s, v ≠ w → ¬(v = a ∧ w = b) → ¬(v = b ∧ w = a) → G.Adj v w := by
            intro v hv w hw hvw h1 h2
            rcases hadj v w (hs.1 hv hw hvw) with h | h | h
            · exact h
            · exact absurd h h1
            · exact absurd h h2
          by_cases has : a ∈ s <;> by_cases hbs : b ∈ s
          · refine hC ⟨(s.erase a).erase b, ⟨?_, ?_⟩, ?_⟩
            · intro x hx y hy hxy
              simp only [mem_coe, mem_erase] at hx hy
              exact hG x hx.2.2 y hy.2.2 hxy (fun h => hx.2.1 h.1) (fun h => hx.1 h.1)
            · rw [card_erase_of_mem (mem_erase.2 ⟨hne.symm, hbs⟩), card_erase_of_mem has, hs.2]; omega
            · intro x hx
              simp only [mem_erase] at hx
              exact ⟨hG x hx.2.2 a has hx.2.1 (fun h => hx.2.1 h.1) (fun h => hx.1 h.1),
                hG x hx.2.2 b hbs hx.1 (fun h => hx.2.1 h.1) (fun h => hx.1 h.1)⟩
          · exact hf s ⟨fun x hx y hy hxy => hG x hx y hy hxy (fun h => hbs (h.2 ▸ hy)) (fun h => hbs (h.1 ▸ hx)), hs.2⟩
          · exact hf s ⟨fun x hx y hy hxy => hG x hx y hy hxy (fun h => has (h.1 ▸ hx)) (fun h => has (h.2 ▸ hy)), hs.2⟩
          · exact hf s ⟨fun x hx y hy hxy => hG x hx y hy hxy (fun h => has (h.1 ▸ hx)) (fun h => has (h.2 ▸ hy)), hs.2⟩)
        (by
          intro i j hij
          obtain ⟨s, hs, hs'⟩ := hc i j hij
          exact ⟨s, hs.mono hle, hs'⟩)
      exact ⟨G', a', b', C, hle.trans h1, h2⟩

theorem lemmaB {k m N : ℕ} (h : Has k m N) (hm : 1 ≤ m) (hk : 3 ≤ k) : Has (k + 2) (m + 1) (N + 2) := by
  classical
  obtain ⟨V, ι, _, _, _, _, G0, p, hV, hι, hp0, hf0, hc0⟩ := h
  obtain ⟨G, a, b, C, hle, hp, hf, hab, hnab, hC, hCab⟩ :=
    exists_crit p m hm (by omega) _ G0 rfl hp0 hf0 hc0
  have hc : ∀ i j : ι, i ≠ j → ∃ s : Finset V, G.IsNClique m s ∧ ∀ v ∈ s, p v ≠ i ∧ p v ≠ j := by
    intro i j hij
    obtain ⟨s, hs, hs'⟩ := hc0 i j hij
    exact ⟨s, hs.mono hle, hs'⟩
  have hne : a ≠ b := fun h => hab (by rw [h])
  -- a clique of `G` missing the forbidden end, plus a new vertex
  have key : ∀ (A : Finset V) (t : Bool), G.IsNClique m A → (∀ v ∈ A, v ≠ (if t then a else b)) →
      (GB G a b hne).IsNClique (m + 1) (A.disjSum {t}) := by
    intro A t hA hAt
    refine ⟨?_, by rw [card_disjSum, hA.2, card_singleton]⟩
    rintro (v | t1) hx (w | t2) hy hxy <;> simp only [mem_coe, inl_mem_disjSum, inr_mem_disjSum, mem_singleton] at hx hy
    · exact .inl (hA.1 hx hy (fun h => hxy (by rw [h])))
    · subst hy; exact hAt v hx
    · subst hx; exact hAt w hy
    · subst hx; subst hy; exact absurd rfl hxy
  refine ⟨V ⊕ Bool, ι ⊕ Bool, inferInstance, inferInstance, inferInstance, inferInstance,
    GB G a b hne, Sum.map p id, by simp [hV], by simp [hι], ?_, ?_, ?_⟩
  · rintro (v | t) (w | t') h
    · intro e
      have e' : p v = p w := Sum.inl.inj e
      rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hp v w h e'
      · exact hab e'
      · exact hab e'.symm
    · simp
    · simp
    · exact absurd h (by simp [GB, adjB])
  · intro s hs
    have hcard := s.card_toLeft_add_card_toRight
    have hs2 := hs.2
    have hR : s.toRight.card ≤ 1 := by
      by_contra hlt
      obtain ⟨t, t', ht, ht', htt⟩ := one_lt_card_iff.1 (by omega : 1 < s.toRight.card)
      exact hs.1 (mem_coe.2 (mem_toRight.1 ht)) (mem_coe.2 (mem_toRight.1 ht')) (fun h => htt (Sum.inr.inj h))
    have hL : ∀ v ∈ s.toLeft, ∀ w ∈ s.toLeft, v ≠ w → ¬(v = a ∧ w = b) → ¬(v = b ∧ w = a) → G.Adj v w := by
      intro v hv w hw hvw h1 h2
      rcases hs.1 (mem_coe.2 (mem_toLeft.1 hv)) (mem_coe.2 (mem_toLeft.1 hw)) (fun h => hvw (Sum.inl.inj h)) with h | h | h
      · exact h
      · exact absurd h h1
      · exact absurd h h2
    -- any subset of the old part of `s` missing `a` or `b` has at most `m` vertices
    have hsmall : ∀ T ⊆ s.toLeft, (a ∉ T ∨ b ∉ T) → T.card ≤ m := by
      intro T hT hor
      by_contra hlt
      obtain ⟨t, ht, htc⟩ := exists_subset_card_eq (by omega : m + 1 ≤ T.card)
      refine hf t ⟨?_, htc⟩
      intro x hx y hy hxy
      refine hL x (hT (ht hx)) y (hT (ht hy)) hxy ?_ ?_
      · rintro ⟨rfl, rfl⟩; rcases hor with h | h
        · exact h (ht hx)
        · exact h (ht hy)
      · rintro ⟨rfl, rfl⟩; rcases hor with h | h
        · exact h (ht hy)
        · exact h (ht hx)
    rcases Nat.eq_zero_or_pos s.toRight.card with h0 | h0
    · have h3 := hsmall (s.toLeft.erase a) (erase_subset _ _) (.inl (by simp))
      have h4 := card_sub_one_le_card_erase (s := s.toLeft) (a := a)
      omega
    · obtain ⟨t, ht⟩ := card_pos.1 h0
      have h3 := hsmall s.toLeft Subset.rfl (by
        have h5 : (if t then a else b) ∉ s.toLeft := by
          intro h6
          exact hs.1 (mem_coe.2 (mem_toRight.1 ht)) (mem_coe.2 (mem_toLeft.1 h6)) (by simp) rfl
        cases t
        · exact .inr (by simpa using h5)
        · exact .inl (by simpa using h5))
      omega
  · -- one new part and one old part
    have mixed : ∀ (i : ι) (t : Bool), ∃ s : Finset (V ⊕ Bool), (GB G a b hne).IsNClique (m + 1) s ∧
        ∀ v ∈ s, Sum.map p id v ≠ (.inl i : ι ⊕ Bool) ∧ Sum.map p id v ≠ (.inr t : ι ⊕ Bool) := by
      intro i t
      obtain ⟨A, hA, hA', hA''⟩ : ∃ A : Finset V, G.IsNClique m A ∧ (∀ v ∈ A, p v ≠ i) ∧
          ∀ v ∈ A, v ≠ (if (!t) then a else b) := by
        by_cases h : p (if (!t) then a else b) = i
        · obtain ⟨j, hj⟩ : ∃ j, i ≠ j := by
            by_cases h' : i = p a
            · exact ⟨p b, h' ▸ hab⟩
            · exact ⟨p a, h'⟩
          obtain ⟨A, hA, hA'⟩ := hc i j hj
          exact ⟨A, hA, fun v hv => (hA' v hv).1, fun v hv e => (hA' v hv).1 (by rw [e]; exact h)⟩
        · obtain ⟨A, hA, hA'⟩ := hc _ i h
          exact ⟨A, hA, fun v hv => (hA' v hv).2, fun v hv e => (hA' v hv).1 (by rw [e])⟩
      refine ⟨_, key A (!t) hA hA'', ?_⟩
      rintro (v | t1) hx <;> simp only [inl_mem_disjSum, inr_mem_disjSum, mem_singleton] at hx
      · exact ⟨fun e => hA' v hx (Sum.inl.inj e), by simp⟩
      · subst hx; exact ⟨by simp, by cases t <;> simp⟩
    rintro (i | t) (j | t') hij
    · obtain ⟨A, hA, hA'⟩ := hc i j (fun h => hij (by rw [h]))
      have : ∃ t : Bool, ∀ v ∈ A, v ≠ (if t then a else b) := by
        by_cases ha : a ∈ A
        · refine ⟨false, fun v hv e => ?_⟩
          have e : v = b := by simpa using e
          subst e
          exact hnab (hA.1 ha hv hne)
        · exact ⟨true, fun v hv e => ha (by have e : v = a := by simpa using e
                                            exact e ▸ hv)⟩
      obtain ⟨t, ht⟩ := this
      refine ⟨_, key A t hA ht, ?_⟩
      rintro (v | t1) hx <;> simp only [inl_mem_disjSum, inr_mem_disjSum] at hx
      · exact ⟨fun e => (hA' v hx).1 (Sum.inl.inj e), fun e => (hA' v hx).2 (Sum.inl.inj e)⟩
      · simp
    · exact mixed i t'
    · obtain ⟨s, hs, h⟩ := mixed j t
      exact ⟨s, hs, fun v hv => (h v hv).symm⟩
    · refine ⟨(insert a (insert b C)).disjSum ∅, ⟨?_, ?_⟩, ?_⟩
      · have hC2 := hC.1
        rintro (v | t1) hx (w | t2) hy hxy <;>
          simp only [mem_coe, inl_mem_disjSum, inr_mem_disjSum, notMem_empty, mem_insert] at hx hy
        have hvw : v ≠ w := fun h => hxy (by rw [h])
        show G.Adj v w ∨ (v = a ∧ w = b) ∨ (v = b ∧ w = a)
        rcases hx with rfl | rfl | hx <;> rcases hy with rfl | rfl | hy
        · exact absurd rfl hvw
        · exact .inr (.inl ⟨rfl, rfl⟩)
        · exact .inl (hCab w hy).1.symm
        · exact .inr (.inr ⟨rfl, rfl⟩)
        · exact absurd rfl hvw
        · exact .inl (hCab w hy).2.symm
        · exact .inl (hCab v hx).1
        · exact .inl (hCab v hx).2
        · exact .inl (hC2 hx hy hvw)
      · have h1 : b ∉ C := fun h => G.irrefl (hCab b h).2
        have h2 : a ∉ insert b C := by
          simp only [mem_insert, not_or]
          exact ⟨hne, fun h => G.irrefl (hCab a h).1⟩
        rw [card_disjSum, card_insert_of_notMem h2, card_insert_of_notMem h1, hC.2, card_empty]; omega
      · rintro (v | t1) hx <;> simp only [inl_mem_disjSum, inr_mem_disjSum, notMem_empty] at hx
        simp

/-! ### Small graphs -/

def adjM (M : List ℕ) (i j : ℕ) : Bool := (M.getD i 0).testBit j

/-- is there a clique of `m` vertices in the list, all adjacent to all of `c`? -/
def hasC (M : List ℕ) : List ℕ → List ℕ → ℕ → Bool
  | _, _, 0 => true
  | [], _, _ + 1 => false
  | v :: t, c, m + 1 => (c.all (fun x => adjM M x v) && hasC M t (v :: c) m) || hasC M t c (m + 1)

theorem hasC_of (M : List ℕ) : ∀ (L c : List ℕ) (m : ℕ) (s : Finset ℕ), L.Nodup → s.card = m → (∀ x ∈ s, x ∈ L) →
    (∀ x ∈ s, ∀ y ∈ s, x ≠ y → adjM M x y = true) → (∀ x ∈ c, ∀ y ∈ s, adjM M x y = true) → hasC M L c m = true := by
  intro L
  induction L with
  | nil =>
    intro c m s _ hs hL _ _
    have : s = ∅ := eq_empty_of_forall_notMem fun x hx => by simpa using hL x hx
    subst this; simp at hs; subst hs; simp [hasC]
  | cons v t ih =>
    intro c m s hnd hs hL hadj hc
    rw [List.nodup_cons] at hnd
    cases m with
    | zero => simp [hasC]
    | succ m =>
      simp only [hasC, Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true]
      by_cases hv : v ∈ s
      · left
        refine ⟨fun x hx => hc x hx v hv, ih _ m (s.erase v) hnd.2 (by rw [card_erase_of_mem hv, hs]; rfl) ?_ ?_ ?_⟩
        · intro x hx
          rw [mem_erase] at hx
          exact (List.mem_cons.1 (hL x hx.2)).resolve_left hx.1
        · intro x hx y hy hxy
          exact hadj x (mem_of_mem_erase hx) y (mem_of_mem_erase hy) hxy
        · intro x hx y hy
          rw [mem_erase] at hy
          rcases List.mem_cons.1 hx with rfl | hx
          · exact hadj _ hv y hy.2 hy.1.symm
          · exact hc x hx y hy.2
      · right
        refine ih c (m + 1) s hnd.2 hs ?_ hadj hc
        intro x hx
        exact (List.mem_cons.1 (hL x hx)).resolve_left (fun h => hv (h ▸ hx))

def check (k m n : ℕ) (M P : List ℕ) (C : List (List ℕ)) : Bool :=
  (List.range n).all (fun i => P.getD i 0 < k) &&
  (List.range n).all (fun i => (List.range n).all fun j => adjM M i j == adjM M j i) &&
  (List.range n).all (fun i => (List.range n).all fun j => !(adjM M i j) || P.getD i 0 != P.getD j 0) &&
  !(hasC M (List.range n) [] (m + 1)) &&
  (List.range k).all fun i => (List.range k).all fun j => C.any fun c =>
    c.length == m && decide c.Nodup && c.all (fun x => decide (x < n) && P.getD x 0 != i && P.getD x 0 != j) &&
      c.all fun x => c.all fun y => x == y || adjM M x y

theorem has_of_check (k m n : ℕ) (M P : List ℕ) (C : List (List ℕ)) (h : check k m n M P C = true) : Has k m n := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq, List.any_eq_true,
    beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne] at h
  obtain ⟨⟨⟨⟨hP, hsym⟩, hpart⟩, hfree⟩, hcl⟩ := h
  let G : SimpleGraph (Fin n) :=
    { Adj := fun i j => adjM M i j = true
      symm := ⟨fun i j h => by rw [← hsym i i.2 j j.2]; exact h⟩
      loopless := ⟨fun i h => by
        rcases hpart i i.2 i i.2 with h' | h'
        · rw [h'] at h; exact absurd h (by simp)
        · exact h' rfl⟩ }
  refine ⟨Fin n, Fin k, inferInstance, inferInstance, inferInstance, inferInstance, G,
    fun i => ⟨P.getD i 0, hP i i.2⟩, by simp, by simp, ?_, ?_, ?_⟩
  · intro v w hvw e
    rcases hpart v v.2 w w.2 with h' | h'
    · have hvw : adjM M v w = true := hvw
      rw [h'] at hvw; exact absurd hvw (by simp)
    · exact h' (congrArg Fin.val e)
  · intro s hs
    have := hasC_of M (List.range n) [] (m + 1) (s.map Fin.valEmbedding) List.nodup_range (by rw [card_map, hs.2])
      (by intro x hx; obtain ⟨y, _, rfl⟩ := mem_map.1 hx; simp)
      (by
        intro x hx y hy hxy
        obtain ⟨x, hx', rfl⟩ := mem_map.1 hx
        obtain ⟨y, hy', rfl⟩ := mem_map.1 hy
        exact hs.1 (mem_coe.2 hx') (mem_coe.2 hy') (fun h => hxy (by rw [h])))
      (by simp)
    rw [hfree] at this; exact absurd this (by simp)
  · intro i j _
    obtain ⟨c, _, ⟨⟨hlen, hnd⟩, hin⟩, hadj⟩ := hcl i i.2 j j.2
    have hlt : ∀ x ∈ c, x < n := fun x hx => (hin x hx).1.1
    refine ⟨c.toFinset.attachFin (fun x hx => hlt x (List.mem_toFinset.1 hx)), ⟨?_, ?_⟩, ?_⟩
    · intro x hx y hy hxy
      rw [mem_coe, mem_attachFin, List.mem_toFinset] at hx hy
      rcases hadj x hx y hy with h | h
      · exact absurd (Fin.ext h) hxy
      · exact h
    · rw [card_attachFin, List.toFinset_card_of_nodup hnd, hlen]
    · intro v hv
      rw [mem_attachFin, List.mem_toFinset] at hv
      exact ⟨fun e => (hin v hv).1.2 (congrArg Fin.val e), fun e => (hin v hv).2 (congrArg Fin.val e)⟩

theorem has75 : Has 7 4 10 :=
  has_of_check 7 4 10 [760, 380, 946, 483, 839, 655, 923, 877, 734, 501]
    [0, 0, 1, 1, 2, 2, 3, 4, 5, 6]
    [[4, 6, 8, 9], [2, 7, 8, 9], [2, 5, 7, 9], [3, 6, 7, 8], [0, 6, 7, 9], [0, 5, 7, 9], [1, 4, 6, 8], [1, 3, 6, 8], [1, 2, 4, 8], [0, 4, 6, 9], [0, 3, 5, 7]]
    (by decide +kernel)

theorem has76 : Has 7 5 14 :=
  has_of_check 7 5 14 [7164, 16120, 16113, 12259, 16199, 13775, 14655, 7983, 15609, 15519, 13246, 9183, 2039, 3966]
    [0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6]
    [[4, 6, 8, 11, 13], [2, 7, 9, 10, 12], [2, 4, 9, 10, 12], [2, 4, 6, 11, 13], [3, 5, 6, 8, 13], [3, 5, 7, 8, 10], [1, 7, 9, 10, 12], [1, 4, 9, 10, 12], [1, 4, 6, 11, 13], [0, 4, 6, 8, 12], [0, 4, 6, 8, 11], [1, 3, 9, 10, 13], [1, 3, 6, 11, 13], [0, 2, 7, 9, 12], [0, 2, 7, 9, 11], [1, 3, 5, 10, 13], [0, 2, 4, 9, 12], [0, 2, 4, 9, 11], [0, 2, 4, 6, 12], [0, 2, 4, 6, 11], [0, 3, 5, 6, 8]]
    (by decide +kernel)

theorem has87 : Has 8 6 17 :=
  has_of_check 8 6 17 [130424, 128936, 114640, 130019, 128997, 56987, 113565, 130174, 65119, 129406, 129463, 124909, 83967, 69599, 106427, 20479, 32479]
    [0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7]
    [[5, 7, 10, 11, 14, 15], [3, 8, 9, 11, 14, 15], [3, 5, 9, 11, 14, 15], [3, 5, 7, 11, 14, 15], [4, 5, 7, 10, 14, 15], [3, 6, 8, 9, 11, 15], [3, 6, 8, 9, 11, 13], [0, 8, 10, 11, 14, 15], [0, 5, 10, 11, 14, 15], [2, 6, 7, 11, 13, 16], [1, 5, 7, 10, 14, 15], [2, 6, 8, 9, 11, 15], [1, 5, 7, 10, 12, 14], [0, 4, 10, 12, 14, 16], [0, 3, 8, 11, 14, 15], [0, 4, 8, 10, 14, 15], [2, 4, 7, 10, 12, 16], [0, 4, 8, 10, 12, 14], [0, 3, 5, 11, 14, 15], [0, 4, 5, 10, 14, 15], [2, 4, 6, 9, 12, 16], [0, 4, 5, 10, 12, 14], [1, 3, 5, 7, 14, 15], [0, 3, 6, 8, 11, 15], [0, 3, 6, 8, 11, 13], [2, 4, 6, 8, 9, 15], [2, 4, 6, 8, 9, 13], [2, 4, 6, 8, 9, 12]]
    (by decide +kernel)

theorem has86 : Has 8 5 13 :=
  has_of_check 8 5 13 [7608, 6104, 3960, 7367, 3015, 5061, 7742, 6971, 7863, 7670, 6991, 6109, 4075]
    [0, 0, 0, 1, 1, 1, 2, 2, 3, 4, 5, 6, 7]
    [[6, 9, 10, 11, 12], [8, 9, 10, 11, 12], [3, 6, 10, 11, 12], [4, 7, 8, 9, 11], [5, 7, 8, 9, 12], [0, 7, 8, 11, 12], [1, 6, 9, 10, 12], [2, 6, 9, 10, 11], [0, 3, 10, 11, 12], [2, 4, 8, 9, 11], [1, 8, 9, 10, 12], [0, 3, 7, 11, 12], [0, 5, 7, 8, 12], [0, 4, 7, 8, 11], [1, 4, 7, 8, 9]]
    (by decide +kernel)

theorem has21 : Has 2 0 0 := has_of_check 2 0 0 [] [] [[]] (by decide +kernel)
theorem has32 : Has 3 1 3 := has_of_check 3 1 3 [0, 0, 0] [0, 1, 2] [[0], [1], [2]] (by decide +kernel)

/-! ### Assembly -/

theorem lemmaB_iter {k m N : ℕ} (h : Has k m N) (hm : 1 ≤ m) (hk : 3 ≤ k) (j : ℕ) :
    Has (k + 2 * j) (m + j) (N + 2 * j) := by
  induction j with
  | zero => exact h
  | succ j ih => exact lemmaB (k := k + 2 * j) (m := m + j) (N := N + 2 * j) ih (by omega) (by omega)

/-- `(r+1, r)` for `r = m+1 ≥ 6`, with `3m-1` vertices (the conjectured value is `3m`). -/
theorem diag (j : ℕ) : Has (7 + 2 * j) (5 + 2 * j) (14 + 6 * j) ∧ Has (8 + 2 * j) (6 + 2 * j) (17 + 6 * j) := by
  induction j with
  | zero => exact ⟨has76, has87⟩
  | succ j ih =>
    constructor
    · convert lemmaA has21 ih.1 (by omega) (by omega) using 1 <;> omega
    · convert lemmaA has21 ih.2 (by omega) (by omega) using 1 <;> omega

theorem has_lt {k r : ℕ} (h1 : r < k) (h2 : k < 2 * r - 1) (h3 : k ≠ 2 * r - 2)
    (h4 : ¬ (k = 5 ∧ r = 4)) (h5 : ¬ (k = 6 ∧ r = 5)) : Has k (r - 1) (4 * r - k - 3) := by
  by_cases c3 : k = 2 * r - 3
  · convert lemmaB_iter has75 (by omega) (by omega) (r - 5) using 1 <;> omega
  by_cases c4 : k = 2 * r - 4
  · convert lemmaB_iter has86 (by omega) (by omega) (r - 6) using 1 <;> omega
  -- `c = 2r-k ≥ 5`; start from `(c+2, c+1)`
  obtain ⟨c, hc⟩ : ∃ c, c = 2 * r - k := ⟨_, rfl⟩
  rcases Nat.even_or_odd' c with ⟨i, hi | hi⟩
  · convert lemmaB_iter (diag (i - 3)).2 (by omega) (by omega) (r - 1 - c) using 1 <;> omega
  · convert lemmaB_iter (diag (i - 2)).1 (by omega) (by omega) (r - 1 - c) using 1 <;> omega

/-- Conjecture 13 of Girão–Kittipassorn–Popielarz fails at every pair in its range except those on the line
`k = 2r-2` and the pairs `(5,4)`, `(6,5)`. -/
theorem conj13_false {k r : ℕ} (h1 : r < k) (h2 : k < 2 * r - 1) (h3 : k ≠ 2 * r - 2)
    (h4 : ¬ (k = 5 ∧ r = 4)) (h5 : ¬ (k = 6 ∧ r = 5)) : beta2 k r < 4 * r - k - 2 := by
  have h : beta2 k r ≤ 4 * r - k - 3 := Nat.sInf_le (has_lt h1 h2 h3 h4 h5)
  omega

end PS

#print axioms PS.conj13_false
