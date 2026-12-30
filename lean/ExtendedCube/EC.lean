import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic

/-!
# The independence number of the extended cube EC(n)

Source: Z. Gao, B. D. McKay, R. Naserasr, B. Stevens, *Bipartite edge partitions and the former
Alon-Saks-Seymour conjecture*, Australas. J. Combin. 66 (2016) 211-228, Section 3 and Problem 7.2:
the independence number of `EC(n)` is `2^n - 1`, and each independent set of that size is
support-dominated by a full-rank vertex.

A word is a function `Fin n → Option Bool`; `none` stands for the symbol `∞`.
-/

open Finset

namespace ExtendedCube

/-- One coordinate where one word has 0 and the other has 1. -/
def Clash (a b : Option Bool) : Prop := a ≠ none ∧ b ≠ none ∧ a ≠ b
instance (a b : Option Bool) : Decidable (Clash a b) := by unfold Clash; infer_instance

/-- The distance of two words: the number of coordinates where they clash. -/
def dist {n : ℕ} (x y : Fin n → Option Bool) : ℕ := (univ.filter fun i => Clash (x i) (y i)).card

/-- `S` is an independent set of `EC(n)`: it does not contain the word `∞...∞`, and no two of its
members are at distance exactly 1. -/
def Indep {n : ℕ} (S : Finset (Fin n → Option Bool)) : Prop :=
  (fun _ => none) ∉ S ∧ ∀ x ∈ S, ∀ y ∈ S, dist x y ≠ 1

/-- `x` is support-dominated by `y`. -/
def Dominated {n : ℕ} (x y : Fin n → Option Bool) : Prop := ∀ i, x i ≠ none → x i = y i

/-- No two members at distance exactly 1. -/
def Good {n : ℕ} (F : Finset (Fin n → Option Bool)) : Prop := ∀ x ∈ F, ∀ y ∈ F, dist x y ≠ 1

lemma dist_self {n : ℕ} (x : Fin n → Option Bool) : dist x x = 0 := by simp [dist, Clash]

lemma dist_cons {n : ℕ} (a b : Option Bool) (x y : Fin n → Option Bool) :
    dist (Fin.cons a x : Fin (n + 1) → Option Bool) (Fin.cons b y) =
      (if Clash a b then 1 else 0) + dist x y := by
  simp only [dist, card_filter, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]

/-- The words `u` with `cu ∈ F`. -/
def sl {n : ℕ} (F : Finset (Fin (n + 1) → Option Bool)) (c : Option Bool) :
    Finset (Fin n → Option Bool) := univ.filter fun u => (Fin.cons c u : Fin (n + 1) → _) ∈ F

lemma mem_sl {n : ℕ} {F : Finset (Fin (n + 1) → Option Bool)} {c u} :
    u ∈ sl F c ↔ (Fin.cons c u : Fin (n + 1) → Option Bool) ∈ F := by simp [sl]

lemma card_sl {n : ℕ} (F : Finset (Fin (n + 1) → Option Bool)) :
    F.card = (sl F none).card + (sl F (some false)).card + (sl F (some true)).card := by
  have h : F.card = ∑ c : Option Bool, (sl F c).card := by
    rw [card_eq_sum_card_fiberwise (f := fun x => x 0) (t := univ) (by simp)]
    refine sum_congr rfl fun c _ => ?_
    refine card_bij (fun x _ => Fin.tail x) ?_ ?_ ?_
    · intro x hx; rw [mem_filter] at hx
      rw [mem_sl, ← hx.2, Fin.cons_self_tail]; exact hx.1
    · intro x hx y hy h
      rw [mem_filter] at hx hy
      rw [← Fin.cons_self_tail x, ← Fin.cons_self_tail y, h, hx.2, hy.2]
    · intro u hu
      exact ⟨Fin.cons c u, by simpa using mem_sl.1 hu, by simp⟩
  rw [h, Fintype.sum_option, Fintype.sum_bool]; omega

lemma good_union {n : ℕ} {F : Finset (Fin (n + 1) → Option Bool)} (h : Good F) (b : Bool) :
    Good (sl F (some b) ∪ sl F none) := by
  intro x hx y hy
  rw [mem_union, mem_sl, mem_sl] at hx hy
  rcases hx with hx | hx <;> rcases hy with hy | hy <;>
    · have := h _ hx _ hy
      rw [dist_cons] at this
      simpa [Clash] using this

lemma disj {n : ℕ} {F : Finset (Fin (n + 1) → Option Bool)} (h : Good F) {u}
    (h0 : u ∈ sl F (some false)) (h1 : u ∈ sl F (some true)) : False := by
  have := h _ (mem_sl.1 h0) _ (mem_sl.1 h1)
  rw [dist_cons, dist_self] at this
  simp [Clash] at this

/-- `|F| + |F_∞ \ (F_0 ∪ F_1)| ≤ |F_0 ∪ F_∞| + |F_1 ∪ F_∞|` -/
lemma count {n : ℕ} {F : Finset (Fin (n + 1) → Option Bool)} (h : Good F) :
    F.card + (sl F none \ (sl F (some false) ∪ sl F (some true))).card ≤
      (sl F (some false) ∪ sl F none).card + (sl F (some true) ∪ sl F none).card := by
  have a := card_union_add_card_inter (sl F (some false)) (sl F none)
  have b := card_union_add_card_inter (sl F (some true)) (sl F none)
  have d : Disjoint (sl F (some false) ∩ sl F none) (sl F (some true) ∩ sl F none) := by
    rw [disjoint_left]; intro u h0 h1
    exact disj h (mem_inter.1 h0).1 (mem_inter.1 h1).1
  have e := card_sdiff_add_card_inter (sl F none) (sl F (some false) ∪ sl F (some true))
  have f : sl F none ∩ (sl F (some false) ∪ sl F (some true)) =
      (sl F (some false) ∩ sl F none) ∪ (sl F (some true) ∩ sl F none) := by
    ext u; simp only [mem_inter, mem_union]; tauto
  rw [f, card_union_of_disjoint d] at e
  have := card_sl F
  omega

theorem good_card {n : ℕ} : ∀ {F : Finset (Fin n → Option Bool)}, Good F → F.card ≤ 2 ^ n := by
  induction n with
  | zero => intro F _; exact (card_le_univ F).trans (by simp)
  | succ n ih =>
    intro F h
    have := count h
    have := ih (good_union h false)
    have := ih (good_union h true)
    rw [pow_succ]; omega

/-- the words dominated by `y` -/
def Dn {n : ℕ} (y : Fin n → Bool) : Finset (Fin n → Option Bool) :=
  univ.filter fun x => ∀ i, x i = none ∨ x i = some (y i)

lemma mem_Dn {n : ℕ} {y : Fin n → Bool} {x} : x ∈ Dn y ↔ ∀ i, x i = none ∨ x i = some (y i) := by
  simp [Dn]

theorem good_eq {n : ℕ} : ∀ {F : Finset (Fin n → Option Bool)}, Good F → F.card = 2 ^ n →
    ∃ y : Fin n → Bool, F = Dn y := by
  induction n with
  | zero =>
    intro F _ hc
    refine ⟨fun i => i.elim0, ?_⟩
    have h1 : F = univ := (card_eq_iff_eq_univ F).1 (by simpa using hc)
    rw [h1]; ext x
    simp only [mem_univ, mem_Dn, true_iff]; exact fun i => i.elim0
  | succ n ih =>
    intro F h hc
    have c0 := count h
    have c1 := good_card (good_union h false)
    have c2 := good_card (good_union h true)
    rw [pow_succ] at hc
    have hsub : sl F none ⊆ sl F (some false) ∪ sl F (some true) := by
      rw [← sdiff_eq_empty_iff_subset, ← card_eq_zero]; omega
    obtain ⟨y0, h0⟩ := ih (good_union h false) (by omega)
    obtain ⟨y1, h1⟩ := ih (good_union h true) (by omega)
    have w0 : (fun _ => none) ∈ sl F (some false) ∪ sl F none := by rw [h0, mem_Dn]; simp
    have w1 : (fun _ => none) ∈ sl F (some true) ∪ sl F none := by rw [h1, mem_Dn]; simp
    have hw : (fun _ => none) ∈ sl F none := by
      rw [mem_union] at w0 w1
      rcases w0 with w0 | w0
      · rcases w1 with w1 | w1
        · exact (disj h w0 w1).elim
        · exact w1
      · exact w0
    -- if the word ∞...∞ lies in F_b then F_{not b} is empty
    have key : ∀ b : Bool, (fun _ => none) ∈ sl F (some b) → ∀ u, u ∉ sl F (some (!b)) := by
      intro b hb u hu
      have := h _ (mem_sl.1 hb) _ (mem_sl.1 hu)
      rw [dist_cons] at this
      revert this; cases b <;> simp [Clash, dist]
    have fin : ∀ b : Bool, (fun _ => none) ∈ sl F (some b) →
        (∃ y, sl F (some b) ∪ sl F none = Dn y) → ∃ y, F = Dn y := by
      rintro b hb ⟨y, hy⟩
      have he := key b hb
      have hle : sl F none ⊆ sl F (some b) := by
        intro u hu
        have := hsub hu
        rw [mem_union] at this
        have h2 := he u
        cases b <;> simp_all
      have hcard : (sl F (some b)).card ≤ (sl F none).card := by
        have h3 : (sl F (some (!b))) = ∅ := eq_empty_of_forall_notMem he
        have h4 := card_sl F
        have h5 := card_le_card hle
        rw [union_eq_left.2 hle] at hy
        have h6 : (sl F (some b)).card ≤ 2 ^ n := by
          have := good_card (good_union h b); rwa [union_eq_left.2 hle] at this
        cases b <;> simp only [Bool.not_false, Bool.not_true] at h3 <;>
          rw [h3, card_empty] at h4 <;> omega
      have heq : sl F none = sl F (some b) := eq_of_subset_of_card_le hle hcard
      rw [heq, union_self] at hy
      refine ⟨Fin.cons b y, ?_⟩
      ext x
      rw [← Fin.cons_self_tail x, ← mem_sl, mem_Dn, Fin.forall_fin_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [← mem_Dn, ← hy]
      rcases hx : x 0 with _ | c
      · simp [heq]
      · by_cases hcb : c = b
        · subst hcb; simp
        · have : c = !b := by cases c <;> cases b <;> simp_all
          subst this
          simp [he]
    have := hsub hw
    rw [mem_union] at this
    rcases this with hb | hb
    · exact fin false hb ⟨y0, h0⟩
    · exact fin true hb ⟨y1, h1⟩

lemma dist_none {n : ℕ} (x : Fin n → Option Bool) :
    dist (fun _ => none) x = 0 ∧ dist x (fun _ => none) = 0 := by simp [dist, Clash]

lemma good_insert {n : ℕ} {S : Finset (Fin n → Option Bool)} (h : Indep S) :
    Good (insert (fun _ => none) S) := by
  intro x hx y hy
  rw [mem_insert] at hx hy
  rcases hx with rfl | hx
  · rw [(dist_none y).1]; exact zero_ne_one
  · rcases hy with rfl | hy
    · rw [(dist_none x).2]; exact zero_ne_one
    · exact h.2 x hx y hy

/-- Upper bound. -/
theorem indep_card {n : ℕ} {S : Finset (Fin n → Option Bool)} (h : Indep S) :
    S.card ≤ 2 ^ n - 1 := by
  have := good_card (good_insert h)
  rw [card_insert_of_notMem h.1] at this; omega

/-- **Second part of the conjecture**: an independent set of size `2^n - 1` is support-dominated by a
full-rank word (one with no `∞`). -/
theorem indep_eq {n : ℕ} {S : Finset (Fin n → Option Bool)} (h : Indep S)
    (hc : S.card = 2 ^ n - 1) :
    ∃ y : Fin n → Option Bool, (∀ i, y i ≠ none) ∧ ∀ x ∈ S, Dominated x y := by
  have hp : 0 < 2 ^ n := by positivity
  obtain ⟨y, hy⟩ := good_eq (good_insert h) (by rw [card_insert_of_notMem h.1]; omega)
  refine ⟨fun i => some (y i), by simp, fun x hx i hi => ?_⟩
  have : x ∈ Dn y := hy ▸ mem_insert_of_mem hx
  exact (mem_Dn.1 this i).resolve_left hi

lemma card_Dn {n : ℕ} (y : Fin n → Bool) : (Dn y).card = 2 ^ n := by
  have : Dn y = Fintype.piFinset fun i => ({none, some (y i)} : Finset (Option Bool)) := by
    ext x; simp [mem_Dn, Fintype.mem_piFinset]
  rw [this, Fintype.card_piFinset]; simp

/-- **First part of the conjecture**: the independence number of `EC(n)` is `2^n - 1`. -/
theorem independence_number (n : ℕ) :
    IsGreatest {k | ∃ S : Finset (Fin n → Option Bool), Indep S ∧ S.card = k} (2 ^ n - 1) := by
  constructor
  · refine ⟨(Dn fun _ => true).erase fun _ => none, ⟨by simp, ?_⟩, ?_⟩
    · intro x hx y hy
      have hx := mem_Dn.1 (mem_of_mem_erase hx)
      have hy := mem_Dn.1 (mem_of_mem_erase hy)
      have : dist x y = 0 := by
        rw [dist, card_eq_zero, filter_eq_empty_iff]
        rintro i - ⟨h1, h2, h3⟩
        exact h3 (((hx i).resolve_left h1).trans ((hy i).resolve_left h2).symm)
      rw [this]; exact zero_ne_one
    · rw [card_erase_of_mem (by simp [mem_Dn]), card_Dn]
  · rintro k ⟨S, hS, rfl⟩; exact indep_card hS

end ExtendedCube

#print axioms ExtendedCube.independence_number
#print axioms ExtendedCube.indep_eq
