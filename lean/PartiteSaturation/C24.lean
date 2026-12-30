import PS
/-!
Conjecture 24 of Girão–Kittipassorn–Popielarz: `α(k,r) = (k-1)(4r-k-6)` for `5 < r < k < 2r-4`.
Written by the checking session. We prove `α(k,r) < (k-1)(4r-k-6)` at every pair of the range.
-/
namespace PS
open Finset

/-- `K_r`-partite-saturated: `p` is a proper partition, no `K_r`, and adding any missing edge between
different parts creates a `K_r`. -/
def PSat {V ι : Type} (G : SimpleGraph V) (p : V → ι) (r : ℕ) : Prop :=
  (∀ v w, G.Adj v w → p v ≠ p w) ∧ G.CliqueFree r ∧
  ∀ a b, p a ≠ p b → ¬ G.Adj a b → ¬ (G ⊔ SimpleGraph.edge a b).CliqueFree r

open Classical in
/-- `e` is the number of edges between `X` and its complement, for some `K_r`-partite-saturated `k`-partite graph and
some independent set `X` with exactly one vertex in each part. -/
def AlphaVal (k r e : ℕ) : Prop :=
  ∃ (V ι : Type) (_ : Fintype V) (_ : Fintype ι) (G : SimpleGraph V) (p : V → ι) (X : Finset V),
    Fintype.card ι = k ∧ PSat G p r ∧ (∀ i, ∃! x, x ∈ X ∧ p x = i) ∧ (∀ x ∈ X, ∀ y ∈ X, ¬ G.Adj x y) ∧
    (univ.filter fun e : V × V => e.1 ∈ X ∧ e.2 ∉ X ∧ G.Adj e.1 e.2).card = e

noncomputable def alpha (k r : ℕ) : ℕ := sInf {e | AlphaVal k r e}

variable {V ι : Type}

def adjX (G : SimpleGraph V) (p : V → ι) : V ⊕ ι → V ⊕ ι → Prop
  | .inl v, .inl w => G.Adj v w
  | .inl v, .inr i => p v ≠ i
  | .inr i, .inl v => p v ≠ i
  | .inr _, .inr _ => False

def GX (G : SimpleGraph V) (p : V → ι) : SimpleGraph (V ⊕ ι) where
  Adj := adjX G p
  symm := ⟨by rintro (v | i) (w | j) h <;> simp only [adjX] at h ⊢ <;> first | exact h.symm | exact h⟩
  loopless := ⟨by rintro (v | i) h <;> simp only [adjX] at h; exact G.irrefl h⟩

/-- Proposition 7 (upper bound) of the paper. -/
theorem alphaVal_of_has {k m N : ℕ} (h : Has k m N) : AlphaVal k (m + 2) ((k - 1) * N) := by
  classical
  obtain ⟨V, ι, _, _, _, _, G, p, hV, hι, hp, hf, hc⟩ := h
  let P : V ⊕ ι → ι := Sum.elim p id
  let S : Set (SimpleGraph (V ⊕ ι)) := {K | (∀ v w, K.Adj v w → P v ≠ P w) ∧ K.CliqueFree (m + 2) ∧
    ∀ i j : ι, ¬ K.Adj (.inr i) (.inr j)}
  have h0 : GX G p ∈ S := by
    refine ⟨?_, ?_, fun i j h => h⟩
    · rintro (v | i) (w | j) h
      · exact hp v w h
      · exact h
      · exact Ne.symm h
      · exact h.elim
    · intro s hs
      have c1 : s.toLeft.card ≤ m := by
        by_contra hlt
        obtain ⟨t, ht, htc⟩ := exists_subset_card_eq (by omega : m + 1 ≤ s.toLeft.card)
        refine hf t ⟨?_, htc⟩
        intro x hx y hy hxy
        exact hs.1 (mem_coe.2 (mem_toLeft.1 (ht hx))) (mem_coe.2 (mem_toLeft.1 (ht hy))) (fun h => hxy (Sum.inl.inj h))
      have c2 : s.toRight.card ≤ 1 := by
        by_contra hlt
        obtain ⟨a, b, ha, hb, hab⟩ := one_lt_card_iff.1 (by omega : 1 < s.toRight.card)
        exact hs.1 (mem_coe.2 (mem_toRight.1 ha)) (mem_coe.2 (mem_toRight.1 hb)) (fun h => hab (Sum.inr.inj h))
      have := s.card_toLeft_add_card_toRight
      have := hs.2
      omega
  obtain ⟨K, hK, hmax⟩ := (Set.toFinite S).exists_le_maximal h0
  obtain ⟨⟨hKp, hKf, hKi⟩, hKm⟩ := hmax
  have hadj : ∀ i v, K.Adj (.inr i) (.inl v) ↔ p v ≠ i := by
    intro i v
    exact ⟨fun h => Ne.symm (hKp _ _ h), fun h => hK (show (GX G p).Adj (.inr i) (.inl v) from h)⟩
  have hE : ∀ a b x y, (K ⊔ SimpleGraph.edge a b).Adj x y → K.Adj x y ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
    intro a b x y h
    rcases h with h | h
    · exact .inl h
    · rw [SimpleGraph.edge_adj] at h
      rcases h.1 with h | h
      · exact .inr (.inl ⟨h.1, h.2⟩)
      · exact .inr (.inr ⟨h.1, h.2⟩)
  have hEab : ∀ a b, a ≠ b → (K ⊔ SimpleGraph.edge a b).Adj a b := fun a b h =>
    .inr (by rw [SimpleGraph.edge_adj]; exact ⟨.inl ⟨rfl, rfl⟩, h⟩)
  -- a missing edge with at least one end in `V` could be added
  have hbig : ∀ a b, P a ≠ P b → ¬ K.Adj a b → (∀ i j : ι, ¬ (.inr i = a ∧ .inr j = b)) → 
      (∀ i j : ι, ¬ (.inr i = b ∧ .inr j = a)) → ¬ (K ⊔ SimpleGraph.edge a b).CliqueFree (m + 2) := by
    intro a b hab hn h1 h2 hfree
    refine hn (hKm (y := K ⊔ SimpleGraph.edge a b) ⟨?_, hfree, ?_⟩ le_sup_left (hEab a b fun h => hab (by rw [h])))
    · intro x y h
      rcases hE a b x y h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hKp x y h
      · exact hab
      · exact hab.symm
    · intro i j h
      rcases hE a b _ _ h with h | h | h
      · exact hKi i j h
      · exact h1 i j h
      · exact h2 i j h
  refine ⟨V ⊕ ι, ι, inferInstance, inferInstance, K, P, univ.map Function.Embedding.inr, hι, ⟨hKp, hKf, ?_⟩, ?_, ?_, ?_⟩
  · rintro (v | i) (w | j) hab hn
    · exact hbig _ _ hab hn (by simp) (by simp)
    · exact absurd ((hadj j v).2 hab).symm hn
    · exact absurd ((hadj i w).2 (Ne.symm hab)) hn
    · intro hfree
      have hij : i ≠ j := hab
      obtain ⟨A, hA, hA'⟩ := hc i j hij
      have hA2 := hA.1
      refine hfree (A.disjSum {i, j}) ⟨?_, by rw [card_disjSum, hA.2, card_pair hij]⟩
      have hu : ∀ t ∈ ({i, j} : Finset ι), ∀ v ∈ A, K.Adj (.inr t) (.inl v) := by
        intro t ht v hv
        simp only [mem_insert, mem_singleton] at ht
        rcases ht with rfl | rfl
        · exact (hadj _ v).2 (hA' v hv).1
        · exact (hadj _ v).2 (hA' v hv).2
      have hne : (Sum.inr i : V ⊕ ι) ≠ .inr j := fun h => hij (Sum.inr.inj h)
      rintro (v | t) hx (w | t') hy hxy <;> simp only [mem_coe, inl_mem_disjSum, inr_mem_disjSum] at hx hy
      · exact .inl (hK (show (GX G p).Adj (.inl v) (.inl w) from hA2 hx hy (fun h => hxy (by rw [h]))))
      · exact .inl (hu t' hy v hx).symm
      · exact .inl (hu t hx w hy)
      · simp only [mem_insert, mem_singleton] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact absurd rfl hxy
        · exact hEab _ _ hne
        · exact (hEab _ _ hne).symm
        · exact absurd rfl hxy
  · intro i
    refine ⟨.inr i, ⟨by simp, rfl⟩, ?_⟩
    rintro (v | j) ⟨hx, hj⟩
    · simp at hx
    · exact congrArg Sum.inr hj
  · intro x hx y hy
    obtain ⟨i, _, rfl⟩ := mem_map.1 hx
    obtain ⟨j, _, rfl⟩ := mem_map.1 hy
    exact hKi i j
  · have e1 : (univ.filter fun e : (V ⊕ ι) × (V ⊕ ι) => e.1 ∈ univ.map (Function.Embedding.inr : ι ↪ V ⊕ ι) ∧
        e.2 ∉ univ.map (Function.Embedding.inr : ι ↪ V ⊕ ι) ∧ K.Adj e.1 e.2) =
        ((univ : Finset V).sigma fun v => univ.erase (p v)).image fun x => (Sum.inr x.2, Sum.inl x.1) := by
      ext ⟨x, y⟩
      simp only [mem_filter, mem_univ, true_and, mem_image, mem_sigma, mem_erase, and_true]
      constructor
      · rintro ⟨hx, hy, h⟩
        rcases x with v | i
        · simp at hx
        rcases y with v | j
        · exact ⟨⟨v, i⟩, Ne.symm ((hadj i v).1 h), rfl⟩
        · simp at hy
      · rintro ⟨⟨v, i⟩, h, h'⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h'
        exact ⟨by simp, by simp, (hadj i v).2 (Ne.symm h)⟩
    have e2 := congrArg card e1
    rw [card_image_of_injective, card_sigma] at e2
    · refine Eq.trans (by convert rfl) (e2.trans ?_)
      simp only [card_erase_of_mem (mem_univ _), card_univ, hι, sum_const, hV, smul_eq_mul]
      rw [Nat.mul_comm]
    · rintro ⟨v, i⟩ ⟨w, j⟩ h
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
      obtain rfl := Sum.inr.inj h1
      obtain rfl := Sum.inl.inj h2
      rfl

/-- The conjectured value of `α` is too big for all `6 ≤ r ≤ k ≤ 2r-5` except `(k,r) = (6,6)`. This also covers most of the
range `5 ≤ r ≤ k ≤ 2r-4` printed in Popielarz's thesis. -/
theorem alpha_lt {k r : ℕ} (h1 : 5 < r) (h2 : r ≤ k) (h3 : k ≤ 2 * r - 5) (h4 : ¬ (k = 6 ∧ r = 6)) :
    alpha k r < (k - 1) * (4 * r - k - 6) := by
  have h := has_lt (k := k) (r := r - 1) (by omega) (by omega) (by omega) (by omega) (by omega)
  have h' := alphaVal_of_has h
  rw [show r - 1 - 1 + 2 = r by omega] at h'
  have h5 : alpha k r ≤ (k - 1) * (4 * (r - 1) - k - 3) := Nat.sInf_le h'
  exact h5.trans_lt (Nat.mul_lt_mul_of_pos_left (by omega) (by omega))

/-- Conjecture 24 fails at every pair of its range `5 < r < k < 2r-4`. -/
theorem conj24_false {k r : ℕ} (h1 : 5 < r) (h2 : r < k) (h3 : k < 2 * r - 4) :
    alpha k r < (k - 1) * (4 * r - k - 6) :=
  alpha_lt h1 h2.le (by omega) (by omega)

theorem not_conj24 : ¬ ∀ k r : ℕ, 5 < r → r < k → k < 2 * r - 4 → alpha k r = (k - 1) * (4 * r - k - 6) :=
  fun h => absurd (h 7 6 (by norm_num) (by norm_num) (by norm_num)) (conj24_false (by norm_num) (by norm_num) (by norm_num)).ne

theorem not_conj13 : ¬ ∀ k r : ℕ, 2 ≤ r → r < k → k < 2 * r - 1 → beta2 k r = 4 * r - k - 2 :=
  fun h => absurd (h 7 5 (by norm_num) (by norm_num) (by norm_num))
    (conj13_false (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).ne

end PS
#print axioms PS.alpha_lt
#print axioms PS.conj24_false
#print axioms PS.not_conj24
#print axioms PS.not_conj13
#check @PS.has_lt
