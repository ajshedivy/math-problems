/-
Formal companion to: arXiv:2612.46824v1 (Wu, Li, Zhang, Ren), Conjectures 5.1 and 5.2.
Both conjectures are false. For Conjecture 5.2 the correct sharp bound is |E| ≤ n.
For Conjecture 5.1 the correct sharp bound is |E| ≤ 2n/r, for every r ≥ 4.
-/
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Zify
import Mathlib.Tactic

open Finset

namespace LinearTuran

variable {V : Type*} [DecidableEq V]

/-- `E` is the edge set of a linear `r`-graph on `V`. -/
def IsLinear (r : ℕ) (E : Finset (Finset V)) : Prop :=
  (∀ e ∈ E, e.card = r) ∧ ∀ e ∈ E, ∀ f ∈ E, e ≠ f → (e ∩ f).card ≤ 1

/-- three edges meeting pairwise in three distinct points -/
def HasC3 (E : Finset (Finset V)) : Prop :=
  ∃ e ∈ E, ∃ f ∈ E, ∃ g ∈ E, ∃ x y z : V, x ≠ y ∧ y ≠ z ∧ x ≠ z ∧
    e ∩ f = {x} ∧ f ∩ g = {y} ∧ e ∩ g = {z}

/-- `e₁e₂e₃e₄` is a linear path: consecutive edges share one point, the others are disjoint -/
def IsP4 (e₁ e₂ e₃ e₄ : Finset V) : Prop :=
  (e₁ ∩ e₂).card = 1 ∧ (e₂ ∩ e₃).card = 1 ∧ (e₃ ∩ e₄).card = 1 ∧
    Disjoint e₁ e₃ ∧ Disjoint e₁ e₄ ∧ Disjoint e₂ e₄

def HasP5 (E : Finset (Finset V)) : Prop :=
  ∃ e₁ ∈ E, ∃ e₂ ∈ E, ∃ e₃ ∈ E, ∃ e₄ ∈ E, ∃ e₅ ∈ E, IsP4 e₁ e₂ e₃ e₄ ∧
    (e₄ ∩ e₅).card = 1 ∧ Disjoint e₁ e₅ ∧ Disjoint e₂ e₅ ∧ Disjoint e₃ e₅

/-- `P₄''`: a `P₄` plus an edge through the common point of `e₁`, `e₂`, whose other points are new -/
def HasP4pp (E : Finset (Finset V)) : Prop :=
  ∃ e₁ ∈ E, ∃ e₂ ∈ E, ∃ e₃ ∈ E, ∃ e₄ ∈ E, ∃ e₅ ∈ E, IsP4 e₁ e₂ e₃ e₄ ∧
    e₅ ∩ (e₁ ∪ e₂ ∪ e₃ ∪ e₄) = e₁ ∩ e₂

/-! ### Conjecture 5.1 fails for every `r ≥ 4` -/

def row (r : ℕ) (i : Fin r) : Finset (Fin r × Fin r) := univ.image fun j => (i, j)
def col (r : ℕ) (j : Fin r) : Finset (Fin r × Fin r) := univ.image fun i => (i, j)
def grid (r : ℕ) : Finset (Finset (Fin r × Fin r)) := univ.image (row r) ∪ univ.image (col r)

lemma mem_row {r : ℕ} {i : Fin r} {p} : p ∈ row r i ↔ p.1 = i := by
  rcases p with ⟨a, b⟩; simp [row, eq_comm]
lemma mem_col {r : ℕ} {j : Fin r} {p} : p ∈ col r j ↔ p.2 = j := by
  rcases p with ⟨a, b⟩; simp [col, eq_comm]
lemma mem_grid {r : ℕ} {e} : e ∈ grid r ↔ (∃ i, row r i = e) ∨ ∃ j, col r j = e := by simp [grid]

lemma row_inter_col {r : ℕ} (i j : Fin r) : row r i ∩ col r j = {(i, j)} := by
  ext ⟨a, b⟩; simp [mem_row, mem_col, Prod.ext_iff]
lemma row_disj {r : ℕ} {i i' : Fin r} (h : i ≠ i') : row r i ∩ row r i' = ∅ := by
  ext p; simp only [mem_inter, mem_row, notMem_empty, iff_false]; rintro ⟨a, b⟩; exact h (a ▸ b)
lemma col_disj {r : ℕ} {i i' : Fin r} (h : i ≠ i') : col r i ∩ col r i' = ∅ := by
  ext p; simp only [mem_inter, mem_col, notMem_empty, iff_false]; rintro ⟨a, b⟩; exact h (a ▸ b)

/-- two grid edges of the same kind are equal or disjoint, of different kinds meet in a point -/
def kind {r : ℕ} (e : Finset (Fin r × Fin r)) (b : Bool) : Prop :=
  if b then ∃ i, row r i = e else ∃ j, col r j = e

lemma exists_kind {r : ℕ} {e} (h : e ∈ grid r) : ∃ b, kind (r := r) e b := by
  rcases mem_grid.1 h with h | h
  · exact ⟨true, by simpa [kind] using h⟩
  · exact ⟨false, by simpa [kind] using h⟩

lemma kind_same {r : ℕ} {e f : Finset (Fin r × Fin r)} {b} (he : kind e b) (hf : kind f b)
    (h : e ≠ f) : e ∩ f = ∅ := by
  cases b <;> simp only [kind, ite_true, ite_false, Bool.false_eq_true] at he hf <;>
    obtain ⟨i, rfl⟩ := he <;> obtain ⟨j, rfl⟩ := hf
  · exact col_disj fun hh => h (by rw [hh])
  · exact row_disj fun hh => h (by rw [hh])

lemma kind_diff {r : ℕ} {e f : Finset (Fin r × Fin r)} {b c} (he : kind e b) (hf : kind f c)
    (h : b ≠ c) : (e ∩ f).card = 1 := by
  cases b <;> cases c <;> simp only [ne_eq, not_true_eq_false, reduceCtorEq, not_false_eq_true] at h <;>
    simp only [kind, ite_true, ite_false, Bool.false_eq_true] at he hf <;>
    obtain ⟨i, rfl⟩ := he <;> obtain ⟨j, rfl⟩ := hf
  · rw [inter_comm, row_inter_col]; simp
  · rw [row_inter_col]; simp

lemma grid_linear (r : ℕ) : IsLinear r (grid r) := by
  constructor
  · intro e he
    rcases mem_grid.1 he with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · rw [row, card_image_of_injective _ (fun a b h => by simpa using h)]; simp
    · rw [col, card_image_of_injective _ (fun a b h => by simpa using h)]; simp
  · intro e he f hf h
    obtain ⟨b, hb⟩ := exists_kind he
    obtain ⟨c, hc⟩ := exists_kind hf
    by_cases hbc : b = c
    · subst hbc; simp [kind_same hb hc h]
    · exact (kind_diff hb hc hbc).le

/-- meeting in exactly one point forces different kinds, once `r ≥ 2` -/
lemma kind_ne {r : ℕ} (hr : 2 ≤ r) {e f : Finset (Fin r × Fin r)} {b c} (he : kind e b)
    (hf : kind f c) (hE : e ∈ grid r) (h : (e ∩ f).card = 1) : b ≠ c := by
  rintro rfl
  by_cases hh : e = f
  · subst hh; rw [inter_self, (grid_linear r).1 e hE] at h; omega
  · rw [kind_same he hf hh] at h; simp at h

lemma grid_noC3 {r : ℕ} (hr : 2 ≤ r) : ¬ HasC3 (grid r) := by
  rintro ⟨e, he, f, hf, g, hg, x, y, z, -, -, -, h1, h2, h3⟩
  obtain ⟨a, ha⟩ := exists_kind he
  obtain ⟨b, hb⟩ := exists_kind hf
  obtain ⟨c, hc⟩ := exists_kind hg
  have := kind_ne hr ha hb he (by simp [h1])
  have := kind_ne hr hb hc hf (by simp [h2])
  have := kind_ne hr ha hc he (by simp [h3])
  cases a <;> cases b <;> cases c <;> simp_all

lemma grid_noP4 {r : ℕ} (hr : 2 ≤ r) {e₁ e₂ e₃ e₄} (h1 : e₁ ∈ grid r) (h2 : e₂ ∈ grid r)
    (h3 : e₃ ∈ grid r) (h4 : e₄ ∈ grid r) : ¬ IsP4 e₁ e₂ e₃ e₄ := by
  rintro ⟨a1, a2, a3, -, d, -⟩
  obtain ⟨a, ha⟩ := exists_kind h1
  obtain ⟨b, hb⟩ := exists_kind h2
  obtain ⟨c, hc⟩ := exists_kind h3
  obtain ⟨k, hk⟩ := exists_kind h4
  have n1 := kind_ne hr ha hb h1 a1
  have n2 := kind_ne hr hb hc h2 a2
  have n3 := kind_ne hr hc hk h3 a3
  have : a ≠ k := (by decide : ∀ a b c k : Bool, a ≠ b → b ≠ c → c ≠ k → a ≠ k) a b c k n1 n2 n3
  have := kind_diff ha hk this
  rw [disjoint_iff_inter_eq_empty.1 d] at this; simp at this

lemma grid_card {r : ℕ} (hr : 2 ≤ r) : (grid r).card = 2 * r := by
  have hpos : 0 < r := by omega
  have i1 : Function.Injective (row r) := fun a b h => by
    have : (a, (⟨0, hpos⟩ : Fin r)) ∈ row r b := h ▸ mem_row.2 rfl
    exact mem_row.1 this
  have i2 : Function.Injective (col r) := fun a b h => by
    have : ((⟨0, hpos⟩ : Fin r), a) ∈ col r b := h ▸ mem_col.2 rfl
    exact mem_col.1 this
  rw [grid, card_union_of_disjoint, card_image_of_injective _ i1, card_image_of_injective _ i2]
  · simp; ring
  · rw [disjoint_left]
    intro e h1 h2
    obtain ⟨i, -, rfl⟩ := mem_image.1 h1
    obtain ⟨j, -, h⟩ := mem_image.1 h2
    have h3 := row_inter_col i j
    rw [h, inter_self] at h3
    have := (grid_linear r).1 (row r i) (mem_grid.2 (.inl ⟨i, rfl⟩))
    rw [h3] at this; simp at this; omega

/-- **Conjecture 5.1 is false for every `r ≥ 4`.** The conjectured bound `3n/(3r-5)` is written
without division. `V` ranges over vertex types with at least `5r - 4` points. -/
theorem conjecture_5_1_false (r : ℕ) (hr : 4 ≤ r) :
    ¬ ∀ (V : Type) [Fintype V] [DecidableEq V] (E : Finset (Finset V)),
      5 * r - 4 ≤ Fintype.card V → IsLinear r E → ¬ HasC3 E → ¬ HasP5 E →
      E.card * (3 * r - 5) ≤ 3 * Fintype.card V := by
  intro H
  have h := H (Fin r × Fin r) (grid r) (by
      simp only [Fintype.card_prod, Fintype.card_fin]
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hr
      have : 5 * (4 + k) - 4 = 16 + 5 * k := by omega
      rw [this]; nlinarith)
    (grid_linear r) (grid_noC3 (by omega))
    (by rintro ⟨e₁, h1, e₂, h2, e₃, h3, e₄, h4, _, _, hp, _⟩
        exact grid_noP4 (by omega) h1 h2 h3 h4 hp)
  rw [grid_card (by omega)] at h
  simp only [Fintype.card_prod, Fintype.card_fin] at h
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hr
  have : 3 * (4 + k) - 5 = 7 + 3 * k := by omega
  rw [this] at h; nlinarith

/-! ### The correct bound in place of Conjecture 5.2 -/

section bound
variable {E : Finset (Finset V)}

/-- lines through a point -/
def lines (E : Finset (Finset V)) (x : V) : Finset (Finset V) := E.filter (x ∈ ·)

lemma mem_lines {x : V} {e} : e ∈ lines E x ↔ e ∈ E ∧ x ∈ e := by simp [lines]

lemma inter_eq (hl : IsLinear 3 E) {e f : Finset V} (he : e ∈ E) (hf : f ∈ E) (h : e ≠ f) {x : V}
    (hx : x ∈ e) (hx' : x ∈ f) : e ∩ f = {x} := by
  have := hl.2 e he f hf h
  exact (card_le_one.1 this |> fun H => by
    ext y; constructor
    · intro hy; exact mem_singleton.2 (H y hy x (mem_inter.2 ⟨hx, hx'⟩))
    · intro hy; rw [mem_singleton.1 hy]; exact mem_inter.2 ⟨hx, hx'⟩)

/-- triangle-freeness in pointed form -/
lemma no_tri (hl : IsLinear 3 E) (hc : ¬ HasC3 E) {e f g : Finset V} (he : e ∈ E) (hf : f ∈ E)
    (hg : g ∈ E) {x y z : V} (hef : e ≠ f) (hfg : f ≠ g) (heg : e ≠ g)
    (h1 : x ∈ e) (h1' : x ∈ f) (h2 : y ∈ f) (h2' : y ∈ g) (h3 : z ∈ e) (h3' : z ∈ g) (hxy : x ≠ y) :
    False := by
  have a := inter_eq hl he hf hef h1 h1'
  have b := inter_eq hl hf hg hfg h2 h2'
  have c := inter_eq hl he hg heg h3 h3'
  refine hc ⟨e, he, f, hf, g, hg, x, y, z, hxy, ?_, ?_, a, b, c⟩
  · rintro rfl
    exact hxy ((mem_singleton.1 (a ▸ mem_inter.2 ⟨h3, h2⟩)).symm)
  · rintro rfl
    exact hxy (mem_singleton.1 (b ▸ mem_inter.2 ⟨h1', h3'⟩))

/-- Key step: if `x` lies on at least four lines, `a` is one of them, `y ∈ a` is another point, `e`
another line through `y`, and `z ∈ e` another point, then `e` is the only line through `z`. -/
lemma key (hl : IsLinear 3 E) (hc : ¬ HasC3 E) (hp : ¬ HasP4pp E) {x y z : V} {a e f : Finset V}
    (hx : 4 ≤ (lines E x).card) (ha : a ∈ E) (hxa : x ∈ a) (hya : y ∈ a) (hxy : x ≠ y)
    (he : e ∈ E) (hea : e ≠ a) (hye : y ∈ e) (hze : z ∈ e) (hzy : z ≠ y)
    (hf : f ∈ E) (hzf : z ∈ f) : f = e := by
  by_contra hfe
  have hxe : x ∉ e := fun h => hxy <| by
    have := inter_eq hl he ha hea hye hya
    exact mem_singleton.1 (this ▸ mem_inter.2 ⟨h, hxa⟩)
  have hza : z ∉ a := fun h => hzy <| by
    have := inter_eq hl he ha hea hye hya
    exact mem_singleton.1 (this ▸ mem_inter.2 ⟨hze, h⟩)
  have hfa : f ≠ a := by rintro rfl; exact hza hzf
  -- f misses a
  have dfa : Disjoint a f := by
    rw [disjoint_left]; intro w hwa hwf
    exact no_tri hl hc ha he hf hea.symm (Ne.symm hfe) (Ne.symm hfa) hya hye hze hzf hwa hwf hzy.symm
  have hxf : x ∉ f := fun h => (disjoint_left.1 dfa) hxa h
  -- every other line b on x misses e
  have dbe : ∀ b ∈ lines E x, b ≠ a → Disjoint b e := by
    intro b hb hba
    rw [mem_lines] at hb
    have hbe : b ≠ e := by rintro rfl; exact hxe hb.2
    rw [disjoint_left]; intro w hwb hwe
    exact no_tri hl hc hb.1 ha he hba hea.symm hbe hb.2 hxa hya hye hwb hwe hxy
  -- at most one line on x meets f
  have hone : ((lines E x).filter fun b => ¬ Disjoint b f).card ≤ 1 := by
    rw [card_le_one]
    intro b hb c hc'
    by_contra hbc
    rw [mem_filter, mem_lines, not_disjoint_iff] at hb hc'
    obtain ⟨⟨hb, hxb⟩, u, hub, huf⟩ := hb
    obtain ⟨⟨hc1, hxc⟩, v, hvc, hvf⟩ := hc'
    have hbf : b ≠ f := by rintro rfl; exact hxf hxb
    have hcf : c ≠ f := by rintro rfl; exact hxf hxc
    exact no_tri hl hc hb hc1 hf hbc hcf hbf hxb hxc hvc hvf hub huf (by rintro rfl; exact hxf hvf)
  -- so at least two other lines miss f
  have htwo : 1 < (((lines E x).erase a).filter fun b => Disjoint b f).card := by
    have h1 := card_filter_add_card_filter_not (s := (lines E x).erase a) (fun b => Disjoint b f)
    have h2 : ((lines E x).erase a).card = (lines E x).card - 1 :=
      card_erase_of_mem (mem_lines.2 ⟨ha, hxa⟩)
    have h3 : (((lines E x).erase a).filter fun b => ¬ Disjoint b f).card ≤ 1 :=
      (card_le_card (filter_subset_filter _ (erase_subset _ _))).trans hone
    omega
  obtain ⟨b, hb, c, hc', hbc⟩ := one_lt_card.1 htwo
  rw [mem_filter, mem_erase] at hb hc'
  obtain ⟨⟨hba, hbx⟩, dbf⟩ := hb
  obtain ⟨⟨hca, hcx⟩, dcf⟩ := hc'
  have dbe' := dbe b hbx hba
  have dce' := dbe c hcx hca
  rw [mem_lines] at hbx hcx
  have iba := inter_eq hl hbx.1 ha hba hbx.2 hxa
  have ica := inter_eq hl hcx.1 ha hca hcx.2 hxa
  have icb := inter_eq hl hcx.1 hbx.1 (Ne.symm hbc) hcx.2 hbx.2
  refine hp ⟨b, hbx.1, a, ha, e, he, f, hf, c, hcx.1, ⟨?_, ?_, ?_, dbe', dbf, dfa⟩, ?_⟩
  · rw [iba]; simp
  · rw [inter_eq hl ha he hea.symm hya hye]; simp
  · rw [inter_eq hl he hf (Ne.symm hfe) hze hzf]; simp
  · rw [inter_union_distrib_left, inter_union_distrib_left, inter_union_distrib_left, icb, ica, iba,
      disjoint_iff_inter_eq_empty.1 dce', disjoint_iff_inter_eq_empty.1 dcf]; simp

/-- a line has a leaf: a point on no other line -/
def Leaf (E : Finset (Finset V)) (e : Finset V) (p : V) : Prop := p ∈ e ∧ (lines E p).card = 1

/-- Every linear triple system with no `C₃` and no `P₄''` has at most as many edges as points. -/
theorem card_le (V : Type*) [Fintype V] [DecidableEq V] (E : Finset (Finset V))
    (hl : IsLinear 3 E) (hc : ¬ HasC3 E) (hp : ¬ HasP4pp E) : E.card ≤ Fintype.card V := by
  classical
  -- weights: each line hands out 3 units, each point receives at most 3
  have hw : ∀ e ∈ E, ∃ w : V → ℕ, (∑ p ∈ e, w p = 3) ∧
      ((∃ p, Leaf E e p ∧ w = fun q => if q = p then 3 else 0) ∨
       ((∀ p, ¬ Leaf E e p) ∧ (∃ x ∈ e, 4 ≤ (lines E x).card) ∧
          ∃ x ∈ e, ∃ y ∈ e, x ≠ y ∧ 4 ≤ (lines E x).card ∧ w = fun q => if q = y then 3 else 0) ∨
       ((∀ p, ¬ Leaf E e p) ∧ (∀ x ∈ e, (lines E x).card ≤ 3) ∧ w = fun _ => 1)) := by
    intro e he
    by_cases h1 : ∃ p, Leaf E e p
    · obtain ⟨p, hp'⟩ := h1
      exact ⟨fun q => if q = p then 3 else 0, by rw [sum_ite_eq' e p]; simp [hp'.1], .inl ⟨p, hp', rfl⟩⟩
    · push Not at h1
      by_cases h2 : ∃ x ∈ e, 4 ≤ (lines E x).card
      · obtain ⟨x, hx, h4⟩ := h2
        obtain ⟨y, hy, hyx⟩ := exists_mem_ne (by rw [hl.1 e he]; norm_num) x
        exact ⟨fun q => if q = y then 3 else 0, by rw [sum_ite_eq' e y]; simp [hy],
          .inr (.inl ⟨h1, ⟨x, hx, h4⟩, x, hx, y, hy, hyx.symm, h4, rfl⟩)⟩
      · push Not at h2
        exact ⟨fun _ => 1, by simp [hl.1 e he], .inr (.inr ⟨h1, fun x hx => by have := h2 x hx; omega, rfl⟩)⟩
  choose! w hsum hcase using hw
  have hpt : ∀ p : V, ∑ e ∈ lines E p, w e p ≤ 3 := by
    intro p
    by_cases h1 : (lines E p).card ≤ 1
    · rcases Nat.lt_or_ge (lines E p).card 1 with h0 | h0
      · rw [card_eq_zero.1 (by omega : (lines E p).card = 0)]; simp
      · obtain ⟨e, he⟩ := card_eq_one.1 (le_antisymm h1 h0)
        have heE : e ∈ lines E p := he ▸ mem_singleton_self e
        rw [he, sum_singleton]
        rcases hcase e (mem_lines.1 heE).1 with ⟨q, -, h⟩ | ⟨-, -, _, _, y, _, _, _, h⟩ | ⟨-, -, h⟩ <;>
          rw [h] <;> dsimp only <;> (try split_ifs) <;> omega
    · -- p lies on at least two lines, so it is a leaf of none
      have hnl : ∀ e, ¬ Leaf E e p := fun e h => h1 h.2.le
      by_cases hbig : ∃ e ∈ lines E p, w e p = 3
      · obtain ⟨a, haL, ha3⟩ := hbig
        have haE := (mem_lines.1 haL).1
        have hpa := (mem_lines.1 haL).2
        have hx : ∃ x ∈ a, x ≠ p ∧ 4 ≤ (lines E x).card := by
          rcases hcase a haE with ⟨q, hq, h⟩ | ⟨-, -, x, hx, y, hy, hxy, h4, h⟩ | ⟨-, -, h⟩
          · rw [h] at ha3; dsimp only at ha3
            split_ifs at ha3 with hh
            · subst hh; exact absurd hq (hnl a)
          · rw [h] at ha3; dsimp only at ha3
            split_ifs at ha3 with hh
            · subst hh; exact ⟨x, hx, hxy, h4⟩
          · rw [h] at ha3; simp at ha3
        obtain ⟨x, hxa, hxp, h4⟩ := hx
        have hz : ∀ e ∈ lines E p, e ≠ a → w e p = 0 := by
          intro e heL hea
          obtain ⟨heE, hpe⟩ := mem_lines.1 heL
          obtain ⟨z, hze, hzp⟩ := exists_mem_ne (by rw [hl.1 e heE]; norm_num) p
          have hleaf : Leaf E e z := by
            refine ⟨hze, card_eq_one.2 ⟨e, ?_⟩⟩
            ext f; rw [mem_lines, mem_singleton]
            constructor
            · rintro ⟨hf, hzf⟩
              exact key hl hc hp h4 haE hxa hpa hxp heE hea hpe hze hzp hf hzf
            · rintro rfl; exact ⟨heE, hze⟩
          rcases hcase e heE with ⟨q, hq, h⟩ | ⟨h, -⟩ | ⟨h, -⟩
          · rw [h]; dsimp only
            rw [ite_eq_right]; rintro rfl; exact hnl e hq
          · exact absurd hleaf (h z)
          · exact absurd hleaf (h z)
        rw [sum_eq_single_of_mem a haL hz, ha3]
      · push Not at hbig
        -- all received weights are 0 or 1; if some line gives 1 then p has degree at most 3
        have hle : ∀ e ∈ lines E p, w e p ≤ 1 := by
          intro e he
          have h3 := hbig e he
          rcases hcase e (mem_lines.1 he).1 with ⟨q, -, h⟩ | ⟨-, -, _, _, y, _, _, _, h⟩ | ⟨-, -, h⟩ <;>
            rw [h] at h3 ⊢ <;> dsimp only at h3 ⊢ <;> (try split_ifs at h3 ⊢) <;> omega
        by_cases hd : (lines E p).card ≤ 3
        · calc _ ≤ ∑ e ∈ lines E p, 1 := sum_le_sum hle
            _ ≤ 3 := by simpa using hd
        · rw [sum_eq_zero]; · omega
          intro e he
          have h3 := hbig e he
          rcases hcase e (mem_lines.1 he).1 with ⟨q, -, h⟩ | ⟨-, -, _, _, y, _, _, _, h⟩ | ⟨-, h', h⟩
          · rw [h] at h3 ⊢; dsimp only at h3 ⊢; split_ifs at h3 ⊢ <;> first | rfl | exact absurd rfl h3
          · rw [h] at h3 ⊢; dsimp only at h3 ⊢; split_ifs at h3 ⊢ <;> first | rfl | exact absurd rfl h3
          · exact absurd (h' p (mem_lines.1 he).2) hd
  have hcount : 3 * E.card = ∑ p : V, ∑ e ∈ lines E p, w e p := by
    calc 3 * E.card = ∑ e ∈ E, ∑ p ∈ e, w e p := by
            rw [sum_congr rfl hsum]; simp [mul_comm]
      _ = ∑ e ∈ E, ∑ p : V, if p ∈ e then w e p else 0 := by
            refine sum_congr rfl fun e _ => ?_
            rw [← sum_filter]; congr 1; ext p; simp
      _ = ∑ p : V, ∑ e ∈ E, if p ∈ e then w e p else 0 := sum_comm
      _ = _ := by
            refine sum_congr rfl fun p _ => ?_
            rw [lines, sum_filter]
  have : ∑ p : V, ∑ e ∈ lines E p, w e p ≤ ∑ _p : V, 3 := sum_le_sum fun p _ => hpt p
  simp only [sum_const, card_univ, Nat.nsmul_eq_mul] at this
  omega

end bound

/-! ### Conjecture 5.2 is false, and the bound `n` is attained -/

/-- The generalized quadrangle GQ(2,2): the 15 points are numbered by pairs from a 6-set, the lines
are the 15 perfect matchings. -/
def gqL : Fin 15 → Finset (Fin 15) :=
  ![{0, 9, 14}, {0, 10, 13}, {0, 11, 12}, {1, 6, 14}, {1, 7, 13}, {1, 8, 12}, {2, 5, 14},
    {2, 7, 11}, {2, 8, 10}, {3, 5, 13}, {3, 6, 11}, {3, 8, 9}, {4, 5, 12}, {4, 6, 10}, {4, 7, 9}]

lemma gqL_card : ∀ i, (gqL i).card = 3 := by decide +kernel
lemma gqL_inter : ∀ i j, i ≠ j → (gqL i ∩ gqL j).card ≤ 1 := by decide +kernel
lemma gqL_inj : Function.Injective gqL := by
  intro i j h; by_contra hij
  have := gqL_inter i j hij
  rw [h, inter_self, gqL_card] at this; omega
lemma gqL_axiom : ∀ x j, x ∉ gqL j →
    (univ.filter fun i => x ∈ gqL i ∧ ¬ Disjoint (gqL i) (gqL j)).card = 1 := by decide +kernel
lemma gqL_deg : ∀ x, (univ.filter fun i => x ∈ gqL i).card = 3 := by decide +kernel

/-- the edge set of GQ(2,2) -/
def gq : Finset (Finset (Fin 15)) := univ.image gqL

lemma gq_linear : IsLinear 3 gq := by
  constructor
  · intro e he; obtain ⟨i, -, rfl⟩ := mem_image.1 he; exact gqL_card i
  · intro e he f hf h
    obtain ⟨i, -, rfl⟩ := mem_image.1 he
    obtain ⟨j, -, rfl⟩ := mem_image.1 hf
    exact gqL_inter i j fun hh => h (by rw [hh])

lemma gq_card : gq.card = 15 := by
  rw [gq, card_image_of_injective _ gqL_inj]; simp

/-- the quadrangle axiom: if the point `x` is not on the line `f`, exactly one of the lines on `x`
meets `f` -/
lemma gq_axiom : ∀ x : Fin 15, ∀ f ∈ gq, x ∉ f →
    (gq.filter fun e => x ∈ e ∧ ¬ Disjoint e f).card = 1 := by
  intro x f hf hx
  obtain ⟨j, -, rfl⟩ := mem_image.1 hf
  rw [gq, filter_image, card_image_of_injective _ gqL_inj]; exact gqL_axiom x j hx

lemma gq_deg : ∀ x : Fin 15, (gq.filter (x ∈ ·)).card = 3 := by
  intro x; rw [gq, filter_image, card_image_of_injective _ gqL_inj]; exact gqL_deg x

lemma gq_noC3 : ¬ HasC3 gq := by
  rintro ⟨e, he, f, hf, g, hg, x, y, z, hxy, hyz, hxz, h1, h2, h3⟩
  have m1 : x ∈ e ∧ x ∈ f := mem_inter.1 (h1 ▸ mem_singleton_self x)
  have m2 : y ∈ f ∧ y ∈ g := mem_inter.1 (h2 ▸ mem_singleton_self y)
  have m3 : z ∈ e ∧ z ∈ g := mem_inter.1 (h3 ▸ mem_singleton_self z)
  have hxg : x ∉ g := fun h => hxy (mem_singleton.1 (h2 ▸ mem_inter.2 ⟨m1.2, h⟩))
  have := card_le_one.1 (gq_axiom x g hg hxg).le e
    (mem_filter.2 ⟨he, m1.1, not_disjoint_iff.2 ⟨z, m3⟩⟩) f
    (mem_filter.2 ⟨hf, m1.2, not_disjoint_iff.2 ⟨y, m2⟩⟩)
  subst this
  rw [inter_self] at h1
  exact hxz.symm (mem_singleton.1 (h1 ▸ m3.1))

lemma gq_noP4pp : ¬ HasP4pp gq := by
  rintro ⟨a, ha, b, hb, e, he, f, hf, c, hc, ⟨h1, h2, -, d1, d2, d3⟩, h5⟩
  obtain ⟨x, hx⟩ := card_eq_one.1 h1
  have xa : x ∈ a ∧ x ∈ b := mem_inter.1 (hx ▸ mem_singleton_self x)
  have xc : x ∈ c := (mem_inter.1 ((h5.trans hx) ▸ mem_singleton_self x)).1
  have c3 := gq_linear.1
  have hab : a ≠ b := by rintro rfl; rw [inter_self, c3 a ha] at h1; omega
  have hac : a ≠ c := by
    rintro rfl
    have : a ∩ (a ∪ b ∪ e ∪ f) = a := inter_eq_left.2 fun v hv => by simp [hv]
    rw [this] at h5; rw [← h5, c3 a ha] at h1; omega
  have hbc : b ≠ c := by
    rintro rfl
    have : b ∩ (a ∪ b ∪ e ∪ f) = b := inter_eq_left.2 fun v hv => by simp [hv]
    rw [this] at h5; rw [← h5, c3 b hb] at h1; omega
  have hxf : x ∉ f := fun h => disjoint_left.1 d2 xa.1 h
  have dcf : Disjoint c f := by
    rw [disjoint_left]; intro v hv hvf
    have : v ∈ a ∩ b := h5 ▸ mem_inter.2 ⟨hv, by simp [hvf]⟩
    exact disjoint_left.1 d2 (mem_inter.1 this).1 hvf
  have hsub : ({a, b, c} : Finset (Finset (Fin 15))) = gq.filter (x ∈ ·) := by
    refine eq_of_subset_of_card_le ?_ ?_
    · intro u hu; simp only [mem_insert, mem_singleton] at hu
      rcases hu with rfl | rfl | rfl <;> simp [*]
    · rw [gq_deg x, card_eq_three.2 ⟨a, b, c, hab, hac, hbc, rfl⟩]
  obtain ⟨l, hl⟩ := card_eq_one.1 (gq_axiom x f hf hxf)
  have hlm : l ∈ gq.filter fun e => x ∈ e ∧ ¬ Disjoint e f := hl ▸ mem_singleton_self l
  rw [mem_filter] at hlm
  have : l ∈ ({a, b, c} : Finset (Finset (Fin 15))) := hsub ▸ mem_filter.2 ⟨hlm.1, hlm.2.1⟩
  simp only [mem_insert, mem_singleton] at this
  rcases this with rfl | rfl | rfl
  · exact hlm.2.2 d2
  · exact hlm.2.2 d3
  · exact hlm.2.2 dcf

/-- **Conjecture 5.2 is false.** -/
theorem conjecture_5_2_false :
    ¬ ∀ (V : Type) [Fintype V] [DecidableEq V] (E : Finset (Finset V)),
      11 ≤ Fintype.card V → IsLinear 3 E → ¬ HasC3 E → ¬ HasP4pp E →
      4 * E.card ≤ 3 * Fintype.card V := by
  intro H
  have := H (Fin 15) gq (by simp) gq_linear gq_noC3 gq_noP4pp
  rw [gq_card] at this; simp at this

/-- the bound `card_le` is attained -/
theorem card_le_sharp : ∃ E : Finset (Finset (Fin 15)),
    IsLinear 3 E ∧ ¬ HasC3 E ∧ ¬ HasP4pp E ∧ E.card = Fintype.card (Fin 15) :=
  ⟨gq, gq_linear, gq_noC3, gq_noP4pp, by rw [gq_card]; simp⟩

/-! ### A fact about graphs with no induced path on five vertices and no diamond -/
section graph
variable {α : Type*} [DecidableEq α]

/-- What is used about the relation "the lines `x`, `y` are different and meet". -/
structure Meets (M : α → α → Prop) (r : ℕ) : Prop where
  symm : ∀ {x y}, M x y → M y x
  irr : ∀ x, ¬ M x x
  p5 : ∀ {a b c d e}, M a b → M b c → M c d → M d e → ¬ M a c → ¬ M a d → ¬ M a e → ¬ M b d →
    ¬ M b e → ¬ M c e → False
  dia : ∀ {a b c d}, M a b → M c a → M c b → M d a → M d b → c ≠ d → M c d
  cnt : ∀ (h : α) (Y : Finset α), (∀ y ∈ Y, M h y) → (∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → ¬ M x y) → Y.card ≤ r
  ext : ∀ {e a}, M e a → ∃ h, M h e ∧ h ≠ a ∧ ¬ M h a

/-- `x` meets `a` and neither `b` nor `c` -/
def Pt (M : α → α → Prop) (a b c x : α) : Prop := M x a ∧ ¬ M x b ∧ ¬ M x c

variable {M : α → α → Prop} {r : ℕ} {a b c : α}

lemma Pt.swap {x} (h : Pt M a b c x) : Pt M a c b x := ⟨h.1, h.2.2, h.2.1⟩

/-- among lines from three different parts the number of meeting pairs is not one -/
lemma tr (H : Meets M r) (hab : M a b) (hac : M a c) (hbc : M b c) {x y z}
    (hx : Pt M a b c x) (hy : Pt M b a c y) (hz : Pt M c a b z) (h : M x y) : M x z ∨ M y z := by
  by_contra hn; push Not at hn
  exact H.p5 (H.symm h) hx.1 hac (H.symm hz.1) hy.2.1 hy.2.2 hn.2 hx.2.2 hn.1 fun h => hz.2.1 (H.symm h)

/-- two lines of one part that meet the same line `f` off `a` are disjoint -/
lemma ind (H : Meets M r) {x x' f} (hx : M x a) (hx' : M x' a) (hf : ¬ M f a) (hfa : f ≠ a)
    (h : M x f) (h' : M x' f) : ¬ M x x' := fun hh =>
  hf (H.dia hh (H.symm h) (H.symm h') (H.symm hx) (H.symm hx') hfa)

lemma Pt.ne (H : Meets M r) {x} (h : Pt M b a c x) (hac : M a c) : x ≠ a := by
  rintro rfl; exact h.2.2 hac

/-- two lines of one part cannot both meet two meeting lines of the other parts -/
lemma uniq (H : Meets M r) {x x' f g} (hac : M a c) (hx : M x a) (hx' : M x' a) (hf : Pt M b a c f)
    (hfg : M f g) (h1 : M x f) (h2 : M x g) (h3 : M x' f) (h4 : M x' g) : x = x' := by
  by_contra hne
  exact ind H hx hx' hf.2.1 (hf.ne H hac) h1 h3 (H.dia hfg h1 h2 h3 h4 hne)

/-- first step for three pairwise meeting lines `e`, `f`, `g` from different parts -/
lemma rain1 (H : Meets M r) (hab : M a b) (hac : M a c) (hbc : M b c) {e f g x v w}
    (he : Pt M a b c e) (hf : Pt M b a c f) (hg : Pt M c a b g) (ef : M e f) (eg : M e g) (fg : M f g)
    (hx : Pt M a b c x) (xf : ¬ M x f) (hv : Pt M b a c v) (ve : ¬ M v e)
    (hw : Pt M c a b w) (we : ¬ M w e) : False := by
  have s := @H.symm
  have hba := s hab; have hca := s hac; have hcb := s hbc
  have vw : ¬ M v w := fun h => by
    rcases tr H hbc hba hca hv.swap hw.swap he h with h | h
    exacts [ve h, we h]
  have xg : M x g := by
    rcases tr H hbc hba hca hf.swap hg.swap hx fg with h | h
    exacts [absurd (s h) xf, s h]
  have vg : M v g := by
    rcases tr H hac hab hcb he.swap hg hv eg with h | h
    exacts [absurd (s h) ve, s h]
  have wf : M w f := by
    rcases tr H hab hac hbc he hf hw ef with h | h
    exacts [absurd (s h) we, s h]
  have xw : M x w := by
    rcases tr H hbc hba hca hf.swap hw.swap hx (s wf) with h | h
    exacts [absurd (s h) xf, s h]
  have xv : M x v := by
    rcases tr H hac hab hcb hx.swap hw hv xw with h | h
    exacts [h, absurd (s h) vw]
  have fv : ¬ M f v := ind H hf.1 hv.1 hg.2.2 (hg.swap.ne H hba) fg vg
  have ex : ¬ M e x := ind H he.1 hx.1 hg.2.1 (hg.ne H hab) eg xg
  exact H.p5 ef (s wf) (s xw) xv (fun h => we (s h)) ex (fun h => ve (s h)) (fun h => xf (s h)) fv
    (fun h => vw (s h))

lemma third {A : Finset α} (h : 3 ≤ A.card) (x y : α) : ∃ t ∈ A, t ≠ x ∧ t ≠ y := by
  by_contra hn; push Not at hn
  have : A ⊆ {x, y} := fun t ht => by
    by_cases h1 : t = x
    · simp [h1]
    · simp [hn t ht h1]
  have := card_le_card this
  have := card_le_two (a := x) (b := y)
  omega

variable {A B C : Finset α}


/-- the same with any `x ≠ e` in the first part -/
lemma rain1' (H : Meets M r) (hab : M a b) (hac : M a c) (hbc : M b c) {e f g x v w}
    (he : Pt M a b c e) (hf : Pt M b a c f) (hg : Pt M c a b g) (ef : M e f) (eg : M e g) (fg : M f g)
    (hx : Pt M a b c x) (xe : x ≠ e) (hv : Pt M b a c v) (ve : ¬ M v e)
    (hw : Pt M c a b w) (we : ¬ M w e) : False := by
  by_cases xf : M x f
  · have xg : ¬ M x g := fun xg => xe (uniq H hac hx.1 he.1 hf fg xf xg ef eg)
    exact rain1 H hac hab (H.symm hbc) he.swap hg hf eg ef (H.symm fg) hx.swap xg hw we hv ve
  · exact rain1 H hab hac hbc he hf hg ef eg fg hx xf hv ve hw we

lemma rain2 (H : Meets M r) (hab : M a b) (hac : M a c) (hbc : M b c) {e f g x}
    (hA : ∀ x ∈ A, Pt M a b c x) (hB : ∀ x ∈ B, Pt M b a c x) (hC : ∀ x ∈ C, Pt M c a b x)
    (cA : 3 ≤ A.card) (cB : 3 ≤ B.card) (cC : 3 ≤ C.card)
    (he : e ∈ A) (hf : f ∈ B) (hg : g ∈ C) (ef : M e f) (eg : M e g) (fg : M f g)
    (hx : x ∈ A) (xf : ¬ M x f) : False := by
  have s := @H.symm
  have hba := s hab; have hca := s hac; have hcb := s hbc
  obtain ⟨y, hy, yf, -⟩ := third cB f f
  obtain ⟨w, hw, wg, -⟩ := third cC g g
  have h1 : ∀ w ∈ C, M w f := fun w hw => by
    by_contra h
    exact rain1' H hba hbc hac (hB f hf) (hA e he) (hC g hg).swap (s ef) fg eg (hB y hy) yf
      (hA x hx) xf (hC w hw).swap h
  have wf := h1 w hw
  have we : ¬ M w e := fun we => wg (uniq H hcb (hC w hw).1 (hC g hg).1 (hA e he).swap ef we wf (s eg) (s fg))
  have h2 : ∀ v ∈ B, M v e := fun v hv => by
    by_contra h
    exact rain1' H hab hac hbc (hA e he) (hB f hf) (hC g hg) ef eg fg (hA x hx)
      (fun h => xf (h ▸ ef)) (hB v hv) h (hC w hw) we
  have ye := h2 y hy
  have yg : ¬ M y g := fun yg => yf (uniq H hbc (hB y hy).1 (hB f hf).1 (hA e he) eg ye yg (s ef) fg)
  have h3 : ∀ x ∈ A, M x g := fun x hx => by
    by_contra h
    exact rain1' H hca hcb hab (hC g hg) (hA e he).swap (hB f hf).swap (s eg) (s fg) ef (hC w hw) wg
      (hA x hx).swap h (hB y hy).swap yg
  obtain ⟨x', hx', x'e, x'x⟩ := third cA e x
  have x'f : ¬ M x' f := fun h => x'e (uniq H hac (hA _ hx').1 (hA e he).1 (hB f hf) fg h (h3 _ hx') ef eg)
  have yw : M y w := by
    rcases tr H hab hac hbc (hA e he) (hB y hy) (hC w hw) (s ye) with h | h
    exacts [absurd (s h) we, h]
  have k : ∀ x ∈ A, ¬ M x f → M x y ∧ M x w := by
    intro x hx xf
    constructor
    · rcases tr H hac hab hcb (hA x hx).swap (hC g hg) (hB y hy) (h3 x hx) with h | h
      exacts [h, absurd (s h) yg]
    · rcases tr H hbc hba hca (hB f hf).swap (hC w hw).swap (hA x hx) (s wf) with h | h
      exacts [absurd (s h) xf, s h]
  exact x'x (uniq H hac (hA _ hx').1 (hA x hx).1 (hB y hy) yw (k _ hx' x'f).1 (k _ hx' x'f).2
    (k x hx xf).1 (k x hx xf).2)

/-- no three pairwise meeting lines from the three parts -/
lemma rain (H : Meets M r) (hab : M a b) (hac : M a c) (hbc : M b c) {e f g}
    (hA : ∀ x ∈ A, Pt M a b c x) (hB : ∀ x ∈ B, Pt M b a c x) (hC : ∀ x ∈ C, Pt M c a b x)
    (cA : 3 ≤ A.card) (cB : 3 ≤ B.card) (cC : 3 ≤ C.card)
    (he : e ∈ A) (hf : f ∈ B) (hg : g ∈ C) (ef : M e f) (eg : M e g) (fg : M f g) : False := by
  obtain ⟨x, hx, xe, -⟩ := third cA e e
  by_cases xf : M x f
  · have xg : ¬ M x g := fun xg => xe (uniq H hac (hA x hx).1 (hA e he).1 (hB f hf) fg xf xg ef eg)
    exact rain2 H hac hab (H.symm hbc) (fun x h => (hA x h).swap) hC hB cA cC cB he hg hf eg ef
      (H.symm fg) hx xg
  · exact rain2 H hab hac hbc hA hB hC cA cB cC he hf hg ef eg fg hx xf

/-- the case where no two lines of different parts meet -/
lemma caseA (H : Meets M r) (hab : M a b) (hac : M a c) (hbc : M b c)
    (hA : ∀ x ∈ A, Pt M a b c x) (hB : ∀ x ∈ B, Pt M b a c x) (hC : ∀ x ∈ C, Pt M c a b x)
    (memB : ∀ x, Pt M b a c x → x ∈ B) (memC : ∀ x, Pt M c a b x → x ∈ C)
    (cA : 3 ≤ A.card) (cB : r ≤ B.card + 1) (cA' : r ≤ A.card + 1) (hr : 4 ≤ r)
    (h1 : ∀ x ∈ A, ∀ y ∈ B, ¬ M x y) (h2 : ∀ x ∈ A, ∀ y ∈ C, ¬ M x y) : False := by
  have s := @H.symm
  obtain ⟨e, he⟩ := card_pos.1 (by omega : 0 < A.card)
  obtain ⟨f, hf⟩ := card_pos.1 (by omega : 0 < B.card)
  obtain ⟨h, hhe, hne, hha⟩ := H.ext (hA e he).1
  have hhb : ¬ M h b := fun hb => by
    by_cases hc : M h c
    · exact hha (s (H.dia hbc hab hac hb hc hne.symm))
    · exact h1 e he h (memB h ⟨hb, hha, hc⟩) (s hhe)
  have hhc : ¬ M h c := fun hc => h2 e he h (memC h ⟨hc, hha, hhb⟩) (s hhe)
  have a1 : ∀ y ∈ B, M h y := fun y hy => by
    by_contra hn
    exact H.p5 hhe (hA e he).1 hab (s (hB y hy).1) hha hhb hn (hA e he).2.1 (h1 e he y hy)
      fun h => (hB y hy).2.1 (s h)
  have a2 : ∀ x ∈ A, M h x := fun x hx => by
    by_contra hn
    exact H.p5 (a1 f hf) (hB f hf).1 (s hab) (s (hA x hx).1) hhb hha hn (hB f hf).2.1
      (fun h => h1 x hx f hf (s h)) fun h => (hA x hx).2.1 (s h)
  have hb' : h ≠ b := by rintro rfl; exact hha (s hab)
  have hd : Disjoint A B := disjoint_left.2 fun x hx hx' => (hA x hx).2.1 (hB x hx').1
  have := H.cnt h (A ∪ B) (fun y hy => (mem_union.1 hy).elim (a2 y) (a1 y)) (by
    intro x hx y hy hxy
    rcases mem_union.1 hx with hx | hx <;> rcases mem_union.1 hy with hy | hy
    · exact ind H (hA x hx).1 (hA y hy).1 hha hne (s (a2 x hx)) (s (a2 y hy))
    · exact h1 x hx y hy
    · exact fun h => h1 y hy x hx (s h)
    · exact ind H (hB x hx).1 (hB y hy).1 hhb hb' (s (a1 x hx)) (s (a1 y hy)))
  rw [card_union_of_disjoint hd] at this
  omega

/-- if two lines of different colour in one part exist, some such pair is disjoint -/
lemma good (H : Meets M r) (hA : ∀ x ∈ A, M x a) (cA : 3 ≤ A.card) (P : α → Prop)
    (h1 : ∀ x ∈ A, ∀ y ∈ A, (P x ↔ P y) → ¬ M x y) {x y} (hx : x ∈ A) (hy : y ∈ A) (px : P x)
    (py : ¬ P y) : ∃ x ∈ A, ∃ y ∈ A, P x ∧ ¬ P y ∧ ¬ M x y := by
  by_contra hn; push Not at hn
  obtain ⟨t, ht, tx, ty⟩ := third cA x y
  have s := @H.symm
  by_cases pt : P t
  · exact h1 x hx t ht (by tauto) (H.dia (hA y hy) (hn x hx y hy px py) (hA x hx) (hn t ht y hy pt py)
      (hA t ht) tx.symm)
  · exact h1 y hy t ht (by tauto) (H.dia (hA x hx) (s (hn x hx y hy px py)) (hA y hy)
      (s (hn x hx t ht px pt)) (hA t ht) ty.symm)

/-- counting: `h` meets all of the independent set `X`, one more line `u` and the line `a` -/
lemma count (H : Meets M r) {X : Finset α} {h u a : α} (hX : ∀ x ∈ X, M h x) (hu : M h u) (ha : M h a)
    (iX : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → ¬ M x y) (uX : ∀ x ∈ X, ¬ M x u) (aX : ∀ x ∈ X, ¬ M x a)
    (ua : ¬ M u a) (hua : u ≠ a) (uX' : u ∉ X) (aX' : a ∉ X) (hc : r ≤ X.card + 1) : False := by
  have s := @H.symm
  have := H.cnt h (insert u (insert a X)) (by
    intro y hy; simp only [mem_insert] at hy
    rcases hy with rfl | rfl | hy
    exacts [hu, ha, hX y hy]) (by
    intro x hx y hy hxy
    simp only [mem_insert] at hx hy
    rcases hx with rfl | rfl | hx <;> rcases hy with rfl | rfl | hy
    exacts [absurd rfl hxy, ua, fun h => uX y hy (s h), fun h => ua (s h), absurd rfl hxy,
      fun h => aX y hy (s h), uX x hx, aX x hx, iX x hx y hy hxy])
  rw [card_insert_of_notMem (by simp [hua, uX']), card_insert_of_notMem aX'] at this
  omega

lemma ev_aux {p q s : Prop} (t1 : p → q ∨ s) (t2 : q → p ∨ s) (t3 : s → p ∨ q)
    (t4 : p → q → s → False) : p ↔ ¬ (q ↔ s) := by tauto

lemma ab_aux {p q s t u v : Prop} (h1 : p ↔ ¬ (q ↔ s)) (h2 : t ↔ ¬ (q ↔ u)) (h3 : v ↔ ¬ (False ↔ s))
    (hu : u) : p ↔ (t ↔ v) := by tauto

/-- the case with a meeting pair `e`, `f` -/
lemma caseB (H : Meets M r) (hab : M a b) (hac : M a c) (hbc : M b c)
    (hA : ∀ x ∈ A, Pt M a b c x) (hB : ∀ x ∈ B, Pt M b a c x) (hC : ∀ x ∈ C, Pt M c a b x)
    (cA : 3 ≤ A.card) (cB : 3 ≤ B.card) (cC : 3 ≤ C.card)
    (cA' : r ≤ A.card + 1) (cB' : r ≤ B.card + 1) (cC' : r ≤ C.card + 1)
    {e f g} (he : e ∈ A) (hf : f ∈ B) (hg : g ∈ C) (ef : M e f) (eg : ¬ M e g) (fg : M f g) : False := by
  have s := @H.symm
  have hba := s hab; have hca := s hac; have hcb := s hbc
  have ev : ∀ x ∈ A, ∀ y ∈ B, ∀ z ∈ C, (M x y ↔ ¬ (M x z ↔ M y z)) := by
    intro x hx y hy z hz
    have t1 := tr H hab hac hbc (hA x hx) (hB y hy) (hC z hz)
    have t2 := tr H hac hab hcb (hA x hx).swap (hC z hz) (hB y hy)
    have t3 := tr H hbc hba hca (hB y hy).swap (hC z hz).swap (hA x hx)
    have t4 := fun h1 h2 h3 => rain H hab hac hbc hA hB hC cA cB cC hx hy hz h1 h2 h3
    exact ev_aux t1 (fun h => (t2 h).imp id s) (fun h => (t3 h).imp s s) t4
  -- colours: in A "meets f", in B "misses e", in C "misses e"
  have AB : ∀ x ∈ A, ∀ y ∈ B, (M x y ↔ (M x f ↔ M e y)) := by
    intro x hx y hy
    have h3 := ev e he y hy g hg
    rw [eq_false eg] at h3
    exact ab_aux (ev x hx y hy g hg) (ev x hx f hf g hg) h3 fg
  have AC : ∀ x ∈ A, ∀ z ∈ C, (M x z ↔ (M x f ↔ M e z)) := by
    intro x hx z hz
    have h1 := ev x hx f hf z hz; have h2 := ev e he f hf z hz
    clear * - h1 h2 ef; tauto
  have BC : ∀ y ∈ B, ∀ z ∈ C, (M y z ↔ ¬ (M e y ↔ M e z)) := by
    intro y hy z hz
    have h1 := ev e he y hy z hz
    clear * - h1; tauto
  have na : ∀ {f}, f ∈ B → f ≠ a := fun h => (hB _ h).ne H hac
  have nc : ∀ {f}, f ∈ B → f ≠ c := fun h => (hB _ h).swap.ne H hca
  have eA : ∀ {e}, e ∈ A → e ≠ b := fun h => (hA _ h).ne H hbc
  have eC : ∀ {e}, e ∈ A → e ≠ c := fun h => (hA _ h).swap.ne H hcb
  have ga : ∀ {g}, g ∈ C → g ≠ a := fun h => (hC _ h).ne H hab
  have gb : ∀ {g}, g ∈ C → g ≠ b := fun h => (hC _ h).swap.ne H hba
  have dAC : ∀ {x}, x ∈ A → x ∉ C := fun h h' => (hC _ h').2.1 (hA _ h).1
  have dAB : ∀ {x}, x ∈ A → x ∉ B := fun h h' => (hB _ h').2.1 (hA _ h).1
  have bf := (hB f hf).1
  -- all six classes are nonempty
  obtain ⟨z', hz', ez'⟩ : ∃ z ∈ C, M e z := by
    by_contra hn; push Not at hn
    have k : ∀ z ∈ C, M f z := fun z hz => (BC f hf z hz).2 (by simp [ef, hn z hz])
    exact count H k (s ef) bf (fun x hx y hy _ => ind H (hC x hx).1 (hC y hy).1 (hB f hf).2.2 (nc hf)
      (s (k x hx)) (s (k y hy))) (fun z hz h => hn z hz (s h)) (fun z hz => (hC z hz).2.2)
      (hA e he).2.1 (eA he) (dAC he) (fun h => (hC _ h).2.1 hba) cC'
  obtain ⟨x', hx', xf'⟩ : ∃ x ∈ A, ¬ M x f := by
    by_contra hn; push Not at hn
    exact count H (fun x hx => s (hn x hx)) fg bf (fun x hx y hy _ => ind H (hA x hx).1 (hA y hy).1
      (hB f hf).2.1 (na hf) (hn x hx) (hn y hy)) (fun x hx h => eg (((AC x hx g hg).1 h).1 (hn x hx)))
      (fun x hx => (hA x hx).2.1) (hC g hg).2.2 (gb hg) (fun h => dAC h hg)
      (fun h => (hA _ h).2.2 hbc) cA'
  have gx' : M g x' := s ((AC x' hx' g hg).2 (by simp [xf', eg]))
  obtain ⟨y', hy', ey'⟩ : ∃ y ∈ B, ¬ M e y := by
    by_contra hn; push Not at hn
    have k : ∀ y ∈ B, M g y := fun y hy => s ((BC y hy g hg).2 (by simp [eg, hn y hy]))
    exact count H k gx' (hC g hg).1 (fun x hx y hy _ => ind H (hB x hx).1 (hB y hy).1 (hC g hg).2.2 (gb hg)
      (s (k x hx)) (s (k y hy))) (fun y hy h => xf' (((AB x' hx' y hy).1 (s h)).2 (hn y hy)))
      (fun y hy => (hB y hy).2.2) (hA x' hx').2.2 (eC hx') (dAB hx') (fun h => (hB _ h).2.1 hca) cB'
  -- lines of the same colour in A, and in B, are disjoint
  have iA : ∀ x ∈ A, ∀ y ∈ A, (M x f ↔ M y f) → ¬ M x y := by
    intro x hx y hy hxy
    by_cases h : M x f
    · exact ind H (hA x hx).1 (hA y hy).1 (hB f hf).2.1 (na hf) h (hxy.1 h)
    · exact ind H (hA x hx).1 (hA y hy).1 (hC g hg).2.1 (ga hg) ((AC x hx g hg).2 (by simp [h, eg]))
        ((AC y hy g hg).2 (by simp [← hxy, h, eg]))
  have iB : ∀ x ∈ B, ∀ y ∈ B, (M e x ↔ M e y) → ¬ M x y := by
    intro x hx y hy hxy
    by_cases h : M e x
    · exact ind H (hB x hx).1 (hB y hy).1 (hA e he).2.1 (eA he) (s h) (s (hxy.1 h))
    · exact ind H (hB x hx).1 (hB y hy).1 (hC z' hz').2.2 (gb hz') ((BC x hx z' hz').2 (by simp [h, ez']))
        ((BC y hy z' hz').2 (by simp [← hxy, h, ez']))
  obtain ⟨x, hx, x2, hx2, p1, p2, p3⟩ := good H (fun x hx => (hA x hx).1) cA (M · f) iA he hx' ef xf'
  obtain ⟨y, hy, y2, hy2, q1, q2, q3⟩ := good H (fun x hx => (hB x hx).1) cB (M e ·) iB hf hy' ef ey'
  -- x, y, g, x2, y2 is an induced path
  exact H.p5 ((AB x hx y hy).2 (by simp [p1, q1])) ((BC y hy g hg).2 (by simp [q1, eg]))
    (s ((AC x2 hx2 g hg).2 (by simp [p2, eg]))) ((AB x2 hx2 y2 hy2).2 (by simp [p2, q2]))
    (fun h => eg (((AC x hx g hg).1 h).1 p1)) p3 (fun h => q2 (((AB x hx y2 hy2).1 h).1 p1))
    (fun h => p2 (((AB x2 hx2 y hy).1 (s h)).2 q1)) q3
    (fun h => (BC y2 hy2 g hg).1 (s h) (by simp [q2, eg]))

/-- **Key step.** Three lines through a point cannot all meet `r - 1` or more other lines off it. -/
theorem key3 (H : Meets M r) (hr : 4 ≤ r) (hab : M a b) (hac : M a c) (hbc : M b c)
    (hA : ∀ x, x ∈ A ↔ Pt M a b c x) (hB : ∀ x, x ∈ B ↔ Pt M b a c x) (hC : ∀ x, x ∈ C ↔ Pt M c a b x)
    (cA' : r ≤ A.card + 1) (cB' : r ≤ B.card + 1) (cC' : r ≤ C.card + 1) : False := by
  have s := @H.symm
  have hba := s hab; have hca := s hac; have hcb := s hbc
  have cA : 3 ≤ A.card := by omega
  have cB : 3 ≤ B.card := by omega
  have cC : 3 ≤ C.card := by omega
  have A1 := fun x h => (hA x).1 h; have B1 := fun x h => (hB x).1 h; have C1 := fun x h => (hC x).1 h
  have A2 := fun x h => (A1 x h).swap; have B2 := fun x h => (B1 x h).swap
  have C2 := fun x h => (C1 x h).swap
  obtain ⟨x0, hx0⟩ := card_pos.1 (by omega : 0 < A.card)
  obtain ⟨z0, hz0⟩ := card_pos.1 (by omega : 0 < C.card)
  obtain ⟨y0, hy0⟩ := card_pos.1 (by omega : 0 < B.card)
  by_cases h1 : ∃ x ∈ A, ∃ y ∈ B, M x y
  · obtain ⟨x, hx, y, hy, h⟩ := h1
    by_cases h2 : M x z0
    · have h3 : ¬ M y z0 := fun h3 => rain H hab hac hbc A1 B1 C1 cA cB cC hx hy hz0 h h2 h3
      exact caseB H hba hbc hac B1 A1 C2 cB cA cC cB' cA' cC' hy hx hz0 (s h) h3 h2
    · have h3 := (tr H hab hac hbc (A1 x hx) (B1 y hy) (C1 z0 hz0) h).resolve_left h2
      exact caseB H hab hac hbc A1 B1 C1 cA cB cC cA' cB' cC' hx hy hz0 h h2 h3
  · push Not at h1
    by_cases h2 : ∃ x ∈ A, ∃ z ∈ C, M x z
    · obtain ⟨x, hx, z, hz, h⟩ := h2
      have h3 := (tr H hac hab hcb (A2 x hx) (C1 z hz) (B1 y0 hy0) h).resolve_left (h1 x hx y0 hy0)
      exact caseB H hac hab hcb A2 C1 B1 cA cC cB cA' cC' cB' hx hz hy0 h (h1 x hx y0 hy0) h3
    · push Not at h2
      exact caseA H hab hac hbc A1 B1 C1 (fun x => (hB x).2) (fun x => (hC x).2) cA cB' cA' hr h1 h2
end graph

/-! ### The corrected bound for Conjecture 5.1: at most `2n/r` edges -/
section bound51
variable {E : Finset (Finset V)} {r : ℕ}

/-- `e` and `f` are different lines of `E` that meet -/
def Mt (E : Finset (Finset V)) (e f : Finset V) : Prop := e ∈ E ∧ f ∈ E ∧ e ≠ f ∧ ¬ Disjoint e f

lemma one_pt (hl : IsLinear r E) {e f : Finset V} (he : e ∈ E) (hf : f ∈ E) (h : e ≠ f) {x y : V}
    (hx : x ∈ e) (hx' : x ∈ f) (hy : y ∈ e) (hy' : y ∈ f) : x = y :=
  card_le_one.1 (hl.2 e he f hf h) x (mem_inter.2 ⟨hx, hx'⟩) y (mem_inter.2 ⟨hy, hy'⟩)

lemma inter_sing (hl : IsLinear r E) {e f : Finset V} (he : e ∈ E) (hf : f ∈ E) (h : e ≠ f) {x : V}
    (hx : x ∈ e) (hx' : x ∈ f) : e ∩ f = {x} := by
  ext y; rw [mem_inter, mem_singleton]
  exact ⟨fun hy => one_pt hl he hf h hy.1 hy.2 hx hx', fun hy => hy ▸ ⟨hx, hx'⟩⟩

/-- three pairwise meeting lines pass through one point -/
lemma conc (hl : IsLinear r E) (hc : ¬ HasC3 E) {e f g : Finset V} (h1 : Mt E e f) (h2 : Mt E g e)
    (h3 : Mt E g f) {x : V} (hx : x ∈ e) (hx' : x ∈ f) : x ∈ g := by
  obtain ⟨he, hf, ef, -⟩ := h1
  obtain ⟨hg, -, ge, h2⟩ := h2
  obtain ⟨-, -, gf, h3⟩ := h3
  obtain ⟨z, zg, ze⟩ := not_disjoint_iff.1 h2
  obtain ⟨y, yg, yf⟩ := not_disjoint_iff.1 h3
  by_contra hxg
  refine hc ⟨e, he, f, hf, g, hg, x, y, z, ?_, ?_, ?_, inter_sing hl he hf ef hx hx',
    inter_sing hl hf hg gf.symm yf yg, inter_sing hl he hg ge.symm ze zg⟩
  · rintro rfl; exact hxg yg
  · rintro rfl; exact hxg (one_pt hl he hf ef hx hx' ze yf ▸ yg)
  · rintro rfl; exact hxg zg

lemma meets (hl : IsLinear r E) (hc : ¬ HasC3 E) (hp : ¬ HasP5 E)
    (hm : ∀ e ∈ E, 2 ≤ (e.filter fun q => 2 ≤ (lines E q).card).card) : Meets (Mt E) r where
  symm h := ⟨h.2.1, h.1, h.2.2.1.symm, fun hd => h.2.2.2 hd.symm⟩
  irr x h := h.2.2.1 rfl
  p5 := by
    intro a b c d e ab bc cd de nac nad nae nbd nbe nce
    have k : ∀ {x y}, Mt E x y → (x ∩ y).card = 1 := fun {x y} h =>
      le_antisymm (hl.2 x h.1 y h.2.1 h.2.2.1)
        (card_pos.2 (not_disjoint_iff_nonempty_inter.1 h.2.2.2))
    have dj : ∀ {x y}, x ∈ E → y ∈ E → x ≠ y → ¬ Mt E x y → Disjoint x y := fun {x y} hx hy hxy h => by
      by_contra hd; exact h ⟨hx, hy, hxy, hd⟩
    have hA := ab.1; have hB := bc.1; have hC := cd.1; have hD := de.1; have hE := de.2.1
    have nac' : a ≠ c := by rintro rfl; exact nad cd
    have nad' : a ≠ d := by rintro rfl; exact nae de
    have nae' : a ≠ e := by rintro rfl; exact nbe ⟨hB, hA, ab.2.2.1.symm, fun h => ab.2.2.2 h.symm⟩
    have nbd' : b ≠ d := by rintro rfl; exact nad ab
    have nbe' : b ≠ e := by rintro rfl; exact nae ab
    have nce' : c ≠ e := by rintro rfl; exact nbe bc
    exact hp ⟨a, hA, b, hB, c, hC, d, hD, e, hE, ⟨k ab, k bc, k cd, dj hA hC nac' nac, dj hA hD nad' nad,
      dj hB hD nbd' nbd⟩, k de, dj hA hE nae' nae, dj hB hE nbe' nbe, dj hC hE nce' nce⟩
  dia := by
    intro a b c d ab ca cb da db hcd
    obtain ⟨x, xa, xb⟩ := not_disjoint_iff.1 ab.2.2.2
    exact ⟨ca.1, da.1, hcd, not_disjoint_iff.2 ⟨x, conc hl hc ab ca cb xa xb, conc hl hc ab da db xa xb⟩⟩
  cnt := by
    intro h Y hY hI
    rcases Y.eq_empty_or_nonempty with rfl | ⟨y0, hy0⟩
    · simp
    rw [← hl.1 h (hY y0 hy0).1]
    have : ∀ y ∈ Y, ∃ q, q ∈ h ∧ q ∈ y := fun y hy => not_disjoint_iff.1 (hY y hy).2.2.2
    have hne : Nonempty V := ⟨(this y0 hy0).choose⟩
    choose! q hq1 hq2 using this
    refine card_le_card_of_injOn q (fun y hy => hq1 y hy) fun x hx y hy hxy => ?_
    by_contra hne
    exact hI x hx y hy hne ⟨(hY x hx).2.1, (hY y hy).2.1, hne,
      not_disjoint_iff.2 ⟨q x, hq2 x hx, hxy ▸ hq2 y hy⟩⟩
  ext := by
    intro e a hea
    obtain ⟨he, ha, hne, hd⟩ := hea
    obtain ⟨x, xe, xa⟩ := not_disjoint_iff.1 hd
    obtain ⟨z, hz, hzx⟩ := exists_mem_ne (hm e he) x
    rw [mem_filter] at hz
    obtain ⟨h, hh, hhe⟩ := exists_mem_ne hz.2 e
    rw [mem_lines] at hh
    have za : z ∉ a := fun za => hzx (one_pt hl he ha hne hz.1 za xe xa)
    have hha : h ≠ a := by rintro rfl; exact za hh.2
    have m1 : Mt E h e := ⟨hh.1, he, hhe, not_disjoint_iff.2 ⟨z, hh.2, hz.1⟩⟩
    refine ⟨h, m1, hha, fun m2 => hzx ?_⟩
    exact one_pt hl hh.1 he hhe hh.2 hz.1 (conc hl hc ⟨he, ha, hne, hd⟩ m1 m2 xe xa) xe

/-- a line with fewer points of degree 1 than points of degree at least 3 -/
def Bad (E : Finset (Finset V)) (e : Finset V) : Prop :=
  (e.filter fun q => (lines E q).card = 1).card < (e.filter fun q => 3 ≤ (lines E q).card).card

/-- the lines that meet `a` outside `p` -/
def off (E : Finset (Finset V)) (p : V) (a : Finset V) : Finset (Finset V) :=
  (a.erase p).biUnion fun q => (lines E q).erase a

lemma mem_off (hl : IsLinear r E) {p : V} {a b : Finset V} (ha : a ∈ E) (hp : p ∈ a) :
    b ∈ off E p a ↔ Mt E b a ∧ p ∉ b := by
  simp only [off, mem_biUnion, mem_erase, mem_lines]
  constructor
  · rintro ⟨q, ⟨hqp, hqa⟩, hba, hb, hqb⟩
    exact ⟨⟨hb, ha, hba, not_disjoint_iff.2 ⟨q, hqb, hqa⟩⟩,
      fun hpb => hqp (one_pt hl hb ha hba hqb hqa hpb hp)⟩
  · rintro ⟨⟨hb, -, hba, hd⟩, hpb⟩
    obtain ⟨q, qb, qa⟩ := not_disjoint_iff.1 hd
    exact ⟨q, ⟨by rintro rfl; exact hpb qb, qa⟩, hba, hb, qb⟩

/-- a bad line meets at least `r - 1` lines outside any of its points of degree at least 3 -/
lemma bad_off (hl : IsLinear r E) {p : V} {a : Finset V} (ha : a ∈ E) (hp : p ∈ a)
    (h3 : 3 ≤ (lines E p).card) (hb : Bad E a) : r ≤ (off E p a).card + 1 := by
  have hdeg : ∀ q ∈ a, ((lines E q).erase a).card + 1 = (lines E q).card := fun q hq =>
    card_erase_add_one (mem_lines.2 ⟨ha, hq⟩)
  have h1 : (off E p a).card = ∑ q ∈ a.erase p, ((lines E q).erase a).card := by
    refine card_biUnion fun q hq q' hq' hne => disjoint_left.2 fun b hb hb' => hne ?_
    rw [mem_erase, mem_lines] at hb hb'
    exact one_pt hl hb.2.1 ha hb.1 hb.2.2 (mem_of_mem_erase hq) hb'.2.2 (mem_of_mem_erase hq')
  have h2 : (a.erase p).card + ((a.erase p).filter fun q => 3 ≤ (lines E q).card).card ≤
      (off E p a).card + ((a.erase p).filter fun q => (lines E q).card = 1).card := by
    rw [h1, card_filter, card_filter, card_eq_sum_ones, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun q hq => ?_
    have := hdeg q (mem_of_mem_erase hq)
    split_ifs <;> omega
  have h4 : (a.erase p).card + 1 = r := by rw [card_erase_add_one hp, hl.1 a ha]
  have h5 : ((a.erase p).filter fun q => 3 ≤ (lines E q).card).card + 1 =
      (a.filter fun q => 3 ≤ (lines E q).card).card := by
    rw [filter_erase, card_erase_add_one (mem_filter.2 ⟨hp, h3⟩)]
  have h6 : ((a.erase p).filter fun q => (lines E q).card = 1).card ≤
      (a.filter fun q => (lines E q).card = 1).card :=
    card_le_card (filter_subset_filter _ (erase_subset _ _))
  unfold Bad at hb
  omega

/-- a point of degree at least 3 lies on at most two bad lines -/
lemma two_bad (hr : 4 ≤ r) (hl : IsLinear r E) (hc : ¬ HasC3 E) (hp : ¬ HasP5 E)
    (hm : ∀ e ∈ E, 2 ≤ (e.filter fun q => 2 ≤ (lines E q).card).card) {p : V}
    (h3 : 3 ≤ (lines E p).card) [DecidablePred (Bad E)] : ((lines E p).filter (Bad E)).card ≤ 2 := by
  by_contra hn
  obtain ⟨a, ha, b, hb, c, hc', hab, hac, hbc⟩ := two_lt_card.1 (not_le.1 hn)
  rw [mem_filter, mem_lines] at ha hb hc'
  have m : ∀ {x y : Finset V}, x ∈ E ∧ p ∈ x → y ∈ E ∧ p ∈ y → x ≠ y → Mt E x y := fun hx hy h =>
    ⟨hx.1, hy.1, h, not_disjoint_iff.2 ⟨p, hx.2, hy.2⟩⟩
  have key : ∀ {x y z : Finset V}, x ∈ E ∧ p ∈ x → y ∈ E ∧ p ∈ y → z ∈ E ∧ p ∈ z → x ≠ y → x ≠ z →
      y ≠ z → ∀ e, e ∈ off E p x ↔ Pt (Mt E) x y z e := by
    intro x y z hx hy hz hxy hxz hyz e
    rw [mem_off hl hx.1 hx.2]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, fun h => h2 (conc hl hc (m hx hy hxy) h1 h hx.2 hy.2),
        fun h => h2 (conc hl hc (m hx hz hxz) h1 h hx.2 hz.2)⟩
    · rintro ⟨h1, h2, h3⟩
      refine ⟨h1, fun hpe => ?_⟩
      by_cases h4 : e = y
      · subst h4; exact h3 (m ⟨h1.1, hpe⟩ hz hyz)
      · exact h2 (m ⟨h1.1, hpe⟩ hy h4)
  exact key3 (meets hl hc hp hm) hr (m ha.1 hb.1 hab) (m ha.1 hc'.1 hac) (m hb.1 hc'.1 hbc)
    (key ha.1 hb.1 hc'.1 hab hac hbc) (key hb.1 ha.1 hc'.1 hab.symm hbc hac)
    (key hc'.1 ha.1 hb.1 hac.symm hbc.symm hab)
    (bad_off hl ha.1.1 ha.1.2 h3 ha.2) (bad_off hl hb.1.1 hb.1.2 h3 hb.2)
    (bad_off hl hc'.1.1 hc'.1.2 h3 hc'.2)

/-- the counting step, when every line has two points of degree at least 2 -/
lemma count_le (hr : 4 ≤ r) (hl : IsLinear r E) (hc : ¬ HasC3 E) (hp : ¬ HasP5 E)
    (hm : ∀ e ∈ E, 2 ≤ (e.filter fun q => 2 ≤ (lines E q).card).card) :
    r * E.card ≤ 2 * (E.biUnion id).card := by
  classical
  set U := E.biUnion id with hU
  have hsub : ∀ e ∈ E, e ⊆ U := fun e he q hq => mem_biUnion.2 ⟨e, he, hq⟩
  -- double counting of incidences between points with property P and lines with property Q
  have dc : ∀ (P : V → Prop) (Q : Finset V → Prop) [DecidablePred P] [DecidablePred Q],
      ∑ p ∈ U with P p, ((lines E p).filter Q).card = ∑ e ∈ E with Q e, (e.filter P).card := by
    intro P Q _ _
    calc _ = ∑ p ∈ U with P p, ∑ e ∈ E with Q e, if p ∈ e then 1 else 0 := by
            refine sum_congr rfl fun p _ => ?_
            rw [← card_filter, lines, filter_filter, filter_filter]
            congr 1; ext e; simp [and_comm]
      _ = ∑ e ∈ E with Q e, ∑ p ∈ U with P p, if p ∈ e then 1 else 0 := sum_comm
      _ = _ := by
            refine sum_congr rfl fun e he => ?_
            rw [← card_filter, filter_filter]
            congr 1; ext p; simp only [mem_filter]
            exact ⟨fun h => ⟨h.2.2, h.2.1⟩, fun h => ⟨hsub e (mem_filter.1 he).1 h.1, h.2, h.1⟩⟩
  have e1 : ∑ p ∈ U, (lines E p).card = r * E.card := by
    have := dc (fun _ => True) (fun _ => True)
    simp only [filter_true] at this
    rw [this, sum_congr rfl hl.1]; simp [mul_comm]
  have e2 : ∑ p ∈ U with 3 ≤ (lines E p).card, ((lines E p).filter fun e => ¬ Bad E e).card ≤
      (U.filter fun p => (lines E p).card = 1).card := by
    rw [dc]
    calc _ ≤ ∑ e ∈ E with ¬ Bad E e, (e.filter fun q => (lines E q).card = 1).card :=
            sum_le_sum fun e he => not_lt.1 (mem_filter.1 he).2
      _ ≤ ∑ e ∈ E, (e.filter fun q => (lines E q).card = 1).card :=
            sum_le_sum_of_subset (filter_subset _ _)
      _ = ∑ p ∈ U with (lines E p).card = 1, (lines E p).card := by
            have := dc (fun p => (lines E p).card = 1) (fun _ => True)
            simp only [filter_true] at this
            exact this.symm
      _ = _ := by rw [sum_congr rfl fun p hp => (mem_filter.1 hp).2]; simp
  have e3 : ∑ p ∈ U, ((lines E p).card + if (lines E p).card = 1 then 1 else 0) ≤
      ∑ p ∈ U, (2 + if 3 ≤ (lines E p).card then ((lines E p).filter fun e => ¬ Bad E e).card else 0) := by
    refine sum_le_sum fun p _ => ?_
    by_cases h3 : 3 ≤ (lines E p).card
    · have h1 := two_bad hr hl hc hp hm h3
      have h2 := card_filter_add_card_filter_not (s := lines E p) (Bad E)
      rw [ite_eq_left h3, ite_eq_right (by omega)]; omega
    · rw [ite_eq_right h3]; split_ifs <;> omega
  rw [sum_add_distrib, sum_add_distrib, e1, ← card_filter, ← sum_filter] at e3
  simp only [sum_const, smul_eq_mul] at e3
  omega

lemma bound_aux (hr : 4 ≤ r) : ∀ (n : ℕ) (E : Finset (Finset V)), E.card = n → IsLinear r E →
    ¬ HasC3 E → ¬ HasP5 E → r * E.card ≤ 2 * (E.biUnion id).card := by
  intro n
  induction n with
  | zero => intro E h _ _ _; simp [h]
  | succ n ih =>
    intro E hE hl hc hp
    by_cases hm : ∀ e ∈ E, 2 ≤ (e.filter fun q => 2 ≤ (lines E q).card).card
    · exact count_le hr hl hc hp hm
    push Not at hm
    obtain ⟨a, ha, h2⟩ := hm
    have hs : E.erase a ⊆ E := erase_subset _ _
    have hce : (E.erase a).card = n := by rw [card_erase_of_mem ha, hE]; rfl
    have h1 := ih (E.erase a) hce
      ⟨fun e he => hl.1 e (hs he), fun e he f hf => hl.2 e (hs he) f (hs hf)⟩
      (fun ⟨e, he, f, hf, g, hg, h⟩ => hc ⟨e, hs he, f, hs hf, g, hs hg, h⟩)
      (fun ⟨e, he, f, hf, g, hg, u, hu, v, hv, h⟩ =>
        hp ⟨e, hs he, f, hs hf, g, hs hg, u, hs hu, v, hs hv, h⟩)
    set L := a.filter fun q => ¬ 2 ≤ (lines E q).card with hL
    have h3 : r ≤ L.card + 1 := by
      have := card_filter_add_card_filter_not (s := a) (fun q => 2 ≤ (lines E q).card)
      rw [hl.1 a ha] at this; rw [hL]; omega
    have hd : Disjoint ((E.erase a).biUnion id) L := by
      rw [disjoint_left]; intro q hq hqL
      obtain ⟨e, he, hqe⟩ := mem_biUnion.1 hq
      rw [mem_erase] at he
      rw [hL, mem_filter] at hqL
      exact hqL.2 (one_lt_card.2 ⟨e, mem_lines.2 ⟨he.2, hqe⟩, a, mem_lines.2 ⟨ha, hqL.1⟩, he.1⟩)
    have h4 : ((E.erase a).biUnion id ∪ L).card ≤ (E.biUnion id).card := by
      refine card_le_card (union_subset (biUnion_subset_biUnion_of_subset_left _ hs) fun q hq => ?_)
      exact mem_biUnion.2 ⟨a, ha, (mem_filter.1 hq).1⟩
    rw [card_union_of_disjoint hd] at h4
    rw [hce] at h1; rw [hE, mul_add]
    omega

/-- **The corrected Conjecture 5.1.** For `r ≥ 4` a linear `r`-graph on `n` points with no `C₃` and no
`P₅` has at most `2n/r` edges. -/
theorem card_le_two_mul_div (V : Type*) [Fintype V] [DecidableEq V] (r : ℕ) (hr : 4 ≤ r)
    (E : Finset (Finset V)) (hl : IsLinear r E) (hc : ¬ HasC3 E) (hp : ¬ HasP5 E) :
    r * E.card ≤ 2 * Fintype.card V :=
  (bound_aux hr _ E rfl hl hc hp).trans (Nat.mul_le_mul_left _ (card_le_univ _))

/-- The bound is attained by the grid, on `r²` points. -/
theorem card_le_two_mul_div_sharp (r : ℕ) (hr : 4 ≤ r) :
    ∃ E : Finset (Finset (Fin r × Fin r)), IsLinear r E ∧ ¬ HasC3 E ∧ ¬ HasP5 E ∧
      r * E.card = 2 * Fintype.card (Fin r × Fin r) := by
  refine ⟨grid r, grid_linear r, grid_noC3 (by omega), ?_, ?_⟩
  · rintro ⟨e₁, h1, e₂, h2, e₃, h3, e₄, h4, -, -, h, -⟩
    exact grid_noP4 (by omega) h1 h2 h3 h4 h
  · rw [grid_card (by omega)]; simp; ring

end bound51

end LinearTuran

#print axioms LinearTuran.conjecture_5_1_false
#print axioms LinearTuran.conjecture_5_2_false
#print axioms LinearTuran.card_le
#print axioms LinearTuran.card_le_sharp

#print axioms LinearTuran.card_le_two_mul_div
#print axioms LinearTuran.card_le_two_mul_div_sharp
