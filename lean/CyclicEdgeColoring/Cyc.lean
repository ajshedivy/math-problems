import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Cyclic interval edge-colourings: Conjectures 40 and 41 of Petrosyan and Mkhitaryan

Source: P. A. Petrosyan, S. T. Mkhitaryan, *Interval cyclic edge-colorings of graphs*,
arXiv:1411.0290.  If a graph on `n` vertices has a cyclic interval `t`-colouring, then
`t ≤ n` if it is triangle-free (Conjecture 40), and `t ≤ 2n - 3` if `n ≥ 2` (Conjecture 41).  If all degrees are at most `D`, where `D ≥ 2`,
then `t ≤ 2n(D - 1)/D` (`degree_bound`).
Connectedness of the graph is not needed.
-/

open Finset

namespace CyclicInterval

/-! ## Definition of the colourings -/

/-- `IsCyclicIntervalColoring G t c`: the function `c`, looked at only on the edges of `G`, is a
cyclic interval `t`-colouring of `G`, with colours the residues modulo `t`. -/
structure IsCyclicIntervalColoring {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (t : ℕ) (c : Sym2 V → ZMod t) : Prop where
  /-- Distinct edges at a common vertex have distinct colours. -/
  proper : ∀ v u w : V, G.Adj v u → G.Adj v w → u ≠ w → c s(v, u) ≠ c s(v, w)
  /-- Every colour is used on some edge. -/
  surj : ∀ x : ZMod t, ∃ e ∈ G.edgeSet, c e = x
  /-- At each vertex `v` of positive degree `d`, the set of colours of the edges at `v` is
  `{a, a + 1, ..., a + (d - 1)}` for some residue `a`. -/
  interval : ∀ v : V, 0 < G.degree v → ∃ a : ZMod t,
    {x | ∃ u, G.Adj v u ∧ c s(v, u) = x} = {x | ∃ i : ℕ, i < G.degree v ∧ x = a + i}

/-! ## The path lemma for integer colourings

`E x y C` is read "`x` and `y` are joined by an edge of colour `C`". -/

/-- `E` is a simple graph with integer edge colours, convex at every vertex. -/
structure IntCol {W : Type*} (E : W → W → ℤ → Prop) : Prop where
  symm : ∀ {x y C}, E x y C → E y x C
  irrefl : ∀ {x C}, ¬ E x x C
  uniq : ∀ {x y C C'}, E x y C → E x y C' → C = C'
  conv : ∀ {x y z C C' D}, E x y C → E x z C' → C < D → D < C' → ∃ w, E x w D
  nonneg : ∀ {x y C}, E x y C → 0 ≤ C

variable {W : Type*} {E : W → W → ℤ → Prop}

/-- `Reach E S n x`: there is a walk with `n` edges from `x` to a vertex satisfying `S`. -/
def Reach (E : W → W → ℤ → Prop) (S : W → Prop) : ℕ → W → Prop
  | 0, x => S x
  | n + 1, x => ∃ y C, E x y C ∧ Reach E S n y

theorem Reach.join (h : IntCol E) {A B : W → Prop} : ∀ (i j : ℕ) (x : W),
    Reach E A i x → Reach E B j x → ∃ z, A z ∧ Reach E B (i + j) z
  | 0, j, x, ha, hb => ⟨x, ha, by simpa using hb⟩
  | i + 1, j, x, ⟨y, C, e, hy⟩, hb => by
    have := Reach.join h i (j + 1) y hy ⟨x, C, h.symm e, hb⟩
    rwa [show i + 1 + j = i + (j + 1) by omega]

/-- A shortest-type walk to `B` built greedily, always taking the least possible colour. -/
theorem greedy (h : IntCol E) {B : W → Prop} : ∀ (m : ℕ) (x : W), Reach E B m x →
    ∃ (q : ℕ → W) (c : ℕ → ℤ), q 0 = x ∧ (∀ i ≤ m, Reach E B (m - i) (q i)) ∧
      ∀ i < m, E (q i) (q (i + 1)) (c i) ∧
        ∀ w C, E (q i) w C → Reach E B (m - i - 1) w → c i ≤ C
  | 0, x, hx => ⟨fun _ => x, fun _ => 0, rfl, fun i hi => by simpa using hx,
      fun i hi => absurd hi (by omega)⟩
  | m + 1, x, hx => by
    obtain ⟨y₀, C₀, e₀, r₀⟩ := hx
    obtain ⟨⟨y, C⟩, ⟨e, r⟩, hmin⟩ := WellFounded.has_min
      (measure (fun p : W × ℤ => p.2.toNat)).wf
      {p : W × ℤ | E x p.1 p.2 ∧ Reach E B m p.1} ⟨(y₀, C₀), e₀, r₀⟩
    obtain ⟨q, c, hq0, hq, hc⟩ := greedy h m y r
    simp only at e r
    refine ⟨fun i => Nat.casesOn i x q, fun i => Nat.casesOn i C c, rfl, ?_, ?_⟩
    · rintro (_ | i) hi
      · exact ⟨y, C, e, r⟩
      · simpa using hq i (by omega)
    · rintro (_ | i) hi
      · refine ⟨by simpa [hq0] using e, fun w D hw hr => ?_⟩
        have h1 := hmin (w, D) ⟨hw, by simpa using hr⟩
        have h2 := h.nonneg hw
        have h3 := h.nonneg e
        simp only [InvImage, WellFoundedRelation.rel] at h1
        have h4 : ¬ (D.toNat < C.toNat) := h1
        show C ≤ D
        omega
      · have := hc i (by omega)
        refine ⟨this.1, fun w D hw hr => this.2 w D hw ?_⟩
        simpa using hr

/-- The path lemma.  `m + 2` is the number of edges of the path, ends included. -/
theorem core (h : IntCol E) (K : Finset W) (hK : ∀ {x y C}, x ∈ K → E x y C → y ∈ K)
    {lo hi : ℤ} (hlt : lo < hi)
    (hconn : ∃ m x, (x ∈ K ∧ ∃ y, E x y lo) ∧ Reach E (fun z => ∃ y, E z y hi) m x) :
    ∃ m : ℕ, (∀ B : ℤ, (∀ {x y z C C'}, E x y C → E x z C' → C' - C ≤ B) →
        hi - lo ≤ (m + 1) * B) ∧
      hi - lo + 1 ≤ 2 * (K.card : ℤ) - m - 3 ∧
      ((∀ {x y z C C' C''}, E x y C → E y z C' → E x z C'' → False) →
        hi - lo + 1 ≤ (K.card : ℤ) - 1) := by
  classical
  set A : W → Prop := fun x => x ∈ K ∧ ∃ y, E x y lo with hA
  set B : W → Prop := fun z => ∃ y, E z y hi with hB
  obtain ⟨m, ⟨x₀, hx₀A, hx₀⟩, hm⟩ : ∃ m, (∃ x, A x ∧ Reach E B m x) ∧
      ∀ m', (∃ x, A x ∧ Reach E B m' x) → m ≤ m' :=
    ⟨Nat.find hconn, Nat.find_spec hconn, fun m' hm' => Nat.find_min' hconn hm'⟩
  have hmin : ∀ i j x, Reach E A i x → Reach E B j x → m ≤ i + j :=
    fun i j x h1 h2 => hm _ (Reach.join h i j x h1 h2)
  obtain ⟨q, c, hq0, hqB, hc⟩ := greedy h m x₀ hx₀
  obtain ⟨a, ha⟩ : ∃ a, E (q 0) a lo := hq0 ▸ hx₀A.2
  obtain ⟨b, hb⟩ : ∃ b, E (q m) b hi := by simpa [Reach, hB] using hqB m le_rfl
  set g : ℕ → ℤ := fun i => if i = 0 then lo else if i = m + 1 then hi else c (i - 1) with hg
  have g0 : g 0 = lo := by simp [hg]
  have gm : g (m + 1) = hi := by simp [hg]
  have gc : ∀ i < m, g (i + 1) = c i := fun i hi => by
    have : ¬ (i = m) := by omega
    simp [hg, this]
  have hgE : ∀ i < m, E (q i) (q (i + 1)) (g (i + 1)) := fun i hi => by
    rw [gc i hi]; exact (hc i hi).1
  have hout : ∀ i ≤ m, ∃ y, E (q i) y (g (i + 1)) := fun i hi => by
    rcases Nat.lt_or_ge i m with h1 | h1
    · exact ⟨_, hgE i h1⟩
    · obtain rfl : i = m := by omega
      exact ⟨b, gm ▸ hb⟩
  have hin : ∀ i ≤ m, ∃ y, E (q i) y (g i) := fun i hi => by
    rcases i with _ | i
    · exact ⟨a, g0 ▸ ha⟩
    · exact ⟨_, h.symm (hgE i (by omega))⟩
  have hqK : ∀ i ≤ m, q i ∈ K := by
    intro i
    induction i with
    | zero => intro _; rw [hq0]; exact hx₀A.1
    | succ i ih => intro hi; exact hK (ih (by omega)) (hgE i (by omega))
  have hqA : ∀ i ≤ m, Reach E A i (q i) := by
    intro i
    induction i with
    | zero => intro _; rw [hq0]; exact hx₀A
    | succ i ih => intro hi; exact ⟨_, _, h.symm (hgE i (by omega)), ih (by omega)⟩
  have haA : Reach E A 0 a := ⟨hK (hqK 0 (by omega)) ha, _, h.symm ha⟩
  have hbB : Reach E B 0 b := ⟨_, h.symm hb⟩
  have haK : a ∈ K := haA.1
  have hbK : b ∈ K := hK (hqK m le_rfl) hb
  have hinj : ∀ i ≤ m, ∀ j ≤ m, q i = q j → i ≤ j → i = j := fun i hi j hj hij hle => by
    have h1 := hmin i (m - j) (q j) (hij ▸ hqA i hi) (hqB j hj)
    omega
  have haq : ∀ i ≤ m, a ≠ q i := fun i hi e => by
    have h1 := hmin 0 (m - i) a haA (e ▸ hqB i hi)
    obtain rfl : i = 0 := by omega
    rw [← e] at ha; exact h.irrefl ha
  have hbq : ∀ i ≤ m, b ≠ q i := fun i hi e => by
    have h1 := hmin i 0 b (e ▸ hqA i hi) hbB
    obtain rfl : i = m := by omega
    rw [← e] at hb; exact h.irrefl hb
  have hab : a ≠ b := fun e => by
    have h1 := hmin 0 0 a haA (e ▸ hbB)
    obtain rfl : m = 0 := by omega
    rw [← e] at hb
    exact hlt.ne (h.uniq ha hb)
  -- the path
  set Q : Finset W := insert a (insert b ((range (m + 1)).image q)) with hQ
  have hQK : Q ⊆ K := by
    intro z hz
    simp only [hQ, mem_insert, mem_image, mem_range] at hz
    rcases hz with rfl | rfl | ⟨i, hi, rfl⟩
    · exact haK
    · exact hbK
    · exact hqK i (by omega)
  have hQcard : Q.card = m + 3 := by
    rw [hQ, card_insert_of_notMem, card_insert_of_notMem, card_image_of_injOn, card_range]
    · intro i hi j hj e
      simp only [coe_range, Set.mem_Iio] at hi hj
      rcases Nat.le_total i j with h1 | h1
      · exact hinj i (by omega) j (by omega) e h1
      · exact (hinj j (by omega) i (by omega) e.symm h1).symm
    · simp only [mem_image, mem_range, not_exists, not_and]
      exact fun i hi e => hbq i (by omega) e.symm
    · simp only [mem_insert, mem_image, mem_range, not_or, not_exists, not_and]
      exact ⟨hab, fun i hi e => haq i (by omega) e.symm⟩
  have hKQ : ((K \ Q).card : ℤ) = K.card - m - 3 := by
    have := card_sdiff_add_card_eq_card hQK
    omega
  -- the colours off the path
  set X : Finset ℤ := Ioo lo hi \ (range m).image (fun i => g (i + 1)) with hX
  have hXcard : hi - lo - 1 - m ≤ X.card := by
    have h1 := le_card_sdiff ((range m).image (fun i => g (i + 1))) (Ioo lo hi)
    have h2 : ((range m).image (fun i => g (i + 1))).card ≤ m := by
      simpa using card_image_le (s := range m) (f := fun i => g (i + 1))
    rw [Int.card_Ioo] at h1
    rw [← hX] at h1
    omega
  have hchoice : ∀ x : ℤ, x ∈ X → ∃ p : W × ℕ, p.2 ≤ m ∧ E (q p.2) p.1 x ∧
      g p.2 < x ∧ x < g (p.2 + 1) := by
    intro x hx
    simp only [hX, mem_sdiff, mem_Ioo, mem_image, mem_range, not_exists, not_and] at hx
    obtain ⟨⟨hx1, hx2⟩, hx3⟩ := hx
    have hex : ∃ i, x ≤ g i := ⟨m + 1, by rw [gm]; exact hx2.le⟩
    obtain ⟨n, hn, hnmin⟩ : ∃ n, x ≤ g n ∧ ∀ j < n, ¬ x ≤ g j :=
      ⟨Nat.find hex, Nat.find_spec hex, fun j hj => Nat.find_min hex hj⟩
    rcases n with _ | i
    · rw [g0] at hn; omega
    have hi : i ≤ m := by
      by_contra hcon
      exact hnmin (m + 1) (by omega) (by rw [gm]; exact hx2.le)
    have hne : x ≠ g (i + 1) := by
      rcases Nat.lt_or_ge i m with h1 | h1
      · exact fun e => hx3 i h1 e.symm
      · obtain rfl : i = m := by omega
        rw [gm]; exact hx2.ne
    have h1 : g i < x := not_le.1 (hnmin i (by omega))
    have h2 : x < g (i + 1) := lt_of_le_of_ne hn hne
    obtain ⟨y, hy⟩ := hin i hi
    obtain ⟨z, hz⟩ := hout i hi
    obtain ⟨w, hw⟩ := h.conv hy hz h1 h2
    exact ⟨(w, i), hi, hw, h1, h2⟩
  have : Nonempty W := ⟨a⟩
  choose! f hf using hchoice
  -- greedy choice, in terms of `g`
  have hgr : ∀ x ∈ X, Reach E B (m - (f x).2 - 1) (f x).1 → (f x).2 = m := by
    intro x hx hr
    obtain ⟨h1, h2, h3, h4⟩ := hf x hx
    by_contra hne
    have hlt' : (f x).2 < m := by omega
    have := (hc _ hlt').2 _ _ h2 hr
    rw [gc _ hlt'] at h4
    omega
  have key1 : ∀ x ∈ X, (f x).1 ∈ Q → (f x).1 = a ∧ (f x).2 = 1 := by
    intro x hx hxQ
    obtain ⟨h1, h2, h3, h4⟩ := hf x hx
    have rA : Reach E A ((f x).2 + 1) (f x).1 := ⟨_, _, h.symm h2, hqA _ h1⟩
    have rB : Reach E B (m - (f x).2 + 1) (f x).1 := ⟨_, _, h.symm h2, hqB _ h1⟩
    have hgr' := hgr x hx
    generalize (f x).1 = u at *
    generalize (f x).2 = i at *
    simp only [hQ, mem_insert, mem_image, mem_range] at hxQ
    rcases hxQ with rfl | rfl | ⟨j, hj, rfl⟩
    · refine ⟨rfl, ?_⟩
      have h5 := hmin 0 _ _ haA rB
      have h6 : i ≠ 0 := by
        rintro rfl
        have := h.uniq h2 ha
        rw [g0] at h3
        omega
      omega
    · exfalso
      have h5 := hmin _ 0 _ rA hbB
      have h6 : i ≠ m := by
        rintro rfl
        have := h.uniq h2 hb
        rw [gm] at h4
        omega
      apply h6
      apply hgr'
      rw [show m - i - 1 = 0 by omega]
      exact hbB
    · exfalso
      have h5 := hmin _ _ _ rA (hqB j (by omega))
      have h6 := hmin _ _ _ (hqA j (by omega)) rB
      rcases (by omega : j = i + 1 ∨ j = i ∨ i = j + 1) with rfl | rfl | rfl
      · have := h.uniq h2 (hgE i (by omega))
        omega
      · exact h.irrefl h2
      · have := h.uniq (h.symm h2) (hgE j (by omega))
        omega
  have key2 : ∀ x ∈ X, ∀ y ∈ X, (f x).1 = (f y).1 → (f x).2 ≤ (f y).2 →
      x = y ∨ (f y).2 = (f x).2 + 1 := by
    intro x hx y hy hxy hle
    obtain ⟨h1, h2, h3, h4⟩ := hf x hx
    obtain ⟨h1', h2', h3', h4'⟩ := hf y hy
    have rA : Reach E A ((f x).2 + 1) (f x).1 := ⟨_, _, h.symm h2, hqA _ h1⟩
    have rB : Reach E B (m - (f y).2 + 1) (f x).1 := hxy ▸ ⟨_, _, h.symm h2', hqB _ h1'⟩
    have h5 := hmin _ _ _ rA rB
    rcases (by omega : (f y).2 = (f x).2 ∨ (f y).2 = (f x).2 + 1 ∨ (f y).2 = (f x).2 + 2)
      with h6 | h6 | h6
    · left
      rw [h6, ← hxy] at h2'
      exact h.uniq h2 h2'
    · exact Or.inr h6
    · exfalso
      have := hgr x hx (by
        rw [show m - (f x).2 - 1 = m - (f y).2 + 1 by omega]; exact rB)
      omega
  have hfK : ∀ x ∈ X, (f x).1 ∈ K := fun x hx =>
    hK (hqK _ (hf x hx).1) (hf x hx).2.1
  refine ⟨m, ?_, ?_, ?_⟩
  · intro D hD
    have : ∀ i ≤ m + 1, g i - lo ≤ i * D := by
      intro i
      induction i with
      | zero => intro _; simp [g0]
      | succ i ih =>
        intro hi
        obtain ⟨y, hy⟩ := hin i (by omega)
        obtain ⟨z, hz⟩ := hout i (by omega)
        have h1 := hD hy hz
        have h2 := ih (by omega)
        push_cast
        linarith
    have := this (m + 1) le_rfl
    rw [gm] at this
    push_cast at this
    exact this
  · have hle : X.card ≤ (insert (a, 1) ((K \ Q) ×ˢ range 2)).card := by
      apply card_le_card_of_injOn (fun x => ((f x).1, (f x).2 % 2))
      · intro x hx
        have hx : x ∈ X := hx
        simp only [coe_insert, Set.mem_insert_iff, mem_coe, mem_product, mem_sdiff, mem_range,
          Prod.mk.injEq]
        by_cases hq : (f x).1 ∈ Q
        · left
          obtain ⟨h1, h2⟩ := key1 x hx hq
          exact ⟨h1, by rw [h2]⟩
        · exact Or.inr ⟨⟨hfK x hx, hq⟩, by omega⟩
      · intro x hx y hy hxy
        have hx : x ∈ X := hx
        have hy : y ∈ X := hy
        simp only [Prod.mk.injEq] at hxy
        rcases Nat.le_total (f x).2 (f y).2 with h1 | h1
        · rcases key2 x hx y hy hxy.1 h1 with h2 | h2
          · exact h2
          · omega
        · rcases key2 y hy x hx hxy.1.symm h1 with h2 | h2
          · exact h2.symm
          · omega
    have h2 := card_insert_le (a, 1) ((K \ Q) ×ˢ range 2)
    rw [card_product, card_range] at h2
    omega
  · intro htri
    have hle : X.card ≤ (K \ Q).card := by
      apply card_le_card_of_injOn (fun x => (f x).1)
      · intro x hx
        have hx : x ∈ X := hx
        simp only [mem_coe, mem_sdiff]
        refine ⟨hfK x hx, fun hq => ?_⟩
        obtain ⟨h1, h2⟩ := key1 x hx hq
        obtain ⟨h3, h4, -, -⟩ := hf x hx
        rw [h1, h2] at h4
        rw [h2] at h3
        exact htri (hgE 0 (by omega)) h4 ha
      · intro x hx y hy hxy
        have hx : x ∈ X := hx
        have hy : y ∈ X := hy
        simp only at hxy
        have aux : ∀ x ∈ X, ∀ y ∈ X, (f x).1 = (f y).1 → (f y).2 = (f x).2 + 1 → False := by
          intro x hx y hy hxy h2
          obtain ⟨h3, h4, -, -⟩ := hf x hx
          obtain ⟨h3', h4', -, -⟩ := hf y hy
          rw [h2, ← hxy] at h4'
          exact htri (hgE _ (by omega)) h4' h4
        rcases Nat.le_total (f x).2 (f y).2 with h1 | h1
        · rcases key2 x hx y hy hxy h1 with h2 | h2
          · exact h2
          · exact (aux x hx y hy hxy h2).elim
        · rcases key2 y hy x hx hxy.symm h1 with h2 | h2
          · exact h2.symm
          · exact (aux y hy x hx hxy.symm h2).elim
    omega

/-! ## Summing over connected components -/

/-- `x` and `y` are joined by an edge of some colour. -/
def Joined (E : W → W → ℤ → Prop) (x y : W) : Prop := ∃ C, E x y C

theorem reach_of_rtg (B : W → Prop) {x y : W} (hxy : Relation.ReflTransGen (Joined E) x y)
    (hy : B y) : ∃ m, Reach E B m x := by
  induction hxy using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0, hy⟩
  | head h1 _ ih =>
    obtain ⟨C, hC⟩ := h1
    obtain ⟨m, hm⟩ := ih
    exact ⟨m + 1, _, C, hC, hm⟩

/-- The path lemma for the set `T` of colours of a component with vertex set `K`. -/
theorem comp (h : IntCol E) (K : Finset W) (hK : ∀ {x y C}, x ∈ K → E x y C → y ∈ K)
    (hcon : ∀ x ∈ K, ∀ y ∈ K, Relation.ReflTransGen (Joined E) x y)
    (T : Finset ℤ) (hT : ∀ C ∈ T, ∃ x ∈ K, ∃ y, E x y C) :
    (∀ B : ℕ, 1 ≤ B → (∀ {x y z C C'}, E x y C → E x z C' → C' - C ≤ B) →
        (B + 1) * T.card ≤ 2 * B * K.card) ∧
      ((∀ {x y z C C' C''}, E x y C → E y z C' → E x z C'' → False) → T.card ≤ K.card) := by
  classical
  rcases T.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨x, hx, y, hxy⟩ := hT _ (T.min'_mem hne)
  obtain ⟨x', hx', y', hxy'⟩ := hT _ (T.max'_mem hne)
  have hsub : T ⊆ Icc (T.min' hne) (T.max' hne) := fun C hC =>
    mem_Icc.2 ⟨T.min'_le _ hC, T.le_max' _ hC⟩
  have hcard := card_le_card hsub
  rw [Int.card_Icc] at hcard
  have hle : T.min' hne ≤ T.max' hne := T.min'_le_max' hne
  generalize T.min' hne = lo at *
  generalize T.max' hne = hi at *
  rcases hle.eq_or_lt with rfl | hlt
  · have h2 : 2 ≤ K.card := by
      have hxney : x ≠ y := by rintro rfl; exact h.irrefl hxy
      rw [← card_pair hxney]
      apply card_le_card
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hx
      · exact hK hx hxy
    have h3 : T.card ≤ 1 := by omega
    refine ⟨fun B hB _ => ?_, fun _ => by omega⟩
    calc (B + 1) * T.card ≤ (B + 1) * 1 := Nat.mul_le_mul_left _ h3
      _ ≤ 2 * B * 2 := by omega
      _ ≤ 2 * B * K.card := Nat.mul_le_mul_left _ h2
  · obtain ⟨n, hn⟩ := reach_of_rtg (fun z => ∃ y, E z y hi) (hcon x hx x' hx') ⟨y', hxy'⟩
    obtain ⟨m, h1, h2, h3⟩ := core h K hK hlt ⟨n, x, ⟨hx, y, hxy⟩, hn⟩
    have h4 : (T.card : ℤ) ≤ hi - lo + 1 := by omega
    refine ⟨fun B hB hB' => ?_, fun htri => ?_⟩
    · have h5 := h1 B hB'
      have hB1 : (1 : ℤ) ≤ B := by exact_mod_cast hB
      zify
      have h6 : (B : ℤ) * (T.card) ≤ B * (2 * K.card - m - 3) :=
        mul_le_mul_of_nonneg_left (h4.trans h2) (by omega)
      nlinarith
    · have := h3 htri
      omega

/-- Global form of the path lemma: a finite graph, not necessarily connected. -/
theorem total [Fintype W] (h : IntCol E) (T : Finset ℤ) (hT : ∀ C ∈ T, ∃ x y, E x y C) :
    (∀ B : ℕ, 1 ≤ B → (∀ {x y z C C'}, E x y C → E x z C' → C' - C ≤ B) →
        (B + 1) * T.card ≤ 2 * B * Fintype.card W) ∧
      ((∀ {x y z C C' C''}, E x y C → E y z C' → E x z C'' → False) →
        T.card ≤ Fintype.card W) := by
  classical
  have hsymm : Std.Symm (Joined E) := ⟨fun x y ⟨C, hC⟩ => ⟨C, h.symm hC⟩⟩
  let s : Setoid W := ⟨Relation.ReflTransGen (Joined E), fun _ => .refl,
    fun hxy => (Relation.ReflTransGen.stdSymm (r := Joined E)).symm _ _ hxy, fun h1 h2 => h1.trans h2⟩
  let K : Quotient s → Finset W := fun k => univ.filter (fun x => Quotient.mk s x = k)
  let U : Quotient s → Finset ℤ := fun k => T.filter (fun C => ∃ x ∈ K k, ∃ y, E x y C)
  have hsum : Fintype.card W = ∑ k, (K k).card :=
    card_eq_sum_card_fiberwise (fun x _ => mem_coe.2 (mem_univ (Quotient.mk s x)))
  have hTle : T.card ≤ ∑ k, (U k).card := by
    refine le_trans (card_le_card ?_) card_biUnion_le
    intro C hC
    obtain ⟨x, y, hxy⟩ := hT C hC
    simp only [mem_biUnion, mem_univ, true_and]
    exact ⟨Quotient.mk s x, mem_filter.2 ⟨hC, x, by simp [K], y, hxy⟩⟩
  have hc := fun k => comp h (K k)
    (by
      intro x y C hx hxy
      simp only [K, mem_filter, mem_univ, true_and] at hx ⊢
      rw [← hx]
      exact Quotient.sound (s := s) (Relation.ReflTransGen.single ⟨C, h.symm hxy⟩))
    (by
      intro x hx y hy
      simp only [K, mem_filter, mem_univ, true_and] at hx hy
      exact Quotient.exact (s := s) (hx.trans hy.symm))
    (U k) (fun C hC => (mem_filter.1 hC).2)
  constructor
  · intro B hB hB'
    calc (B + 1) * T.card ≤ (B + 1) * ∑ k, (U k).card := Nat.mul_le_mul_left _ hTle
      _ = ∑ k, (B + 1) * (U k).card := Finset.mul_sum _ _ _
      _ ≤ ∑ k, 2 * B * (K k).card := sum_le_sum fun k _ => (hc k).1 B hB hB'
      _ = 2 * B * Fintype.card W := by rw [hsum, Finset.mul_sum]
  · intro htri
    rw [hsum]
    exact hTle.trans (sum_le_sum fun k _ => (hc k).2 htri)

/-! ## The strip of the cyclic cover -/

section Strip

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ)
  (c : Sym2 V → ZMod t) (a : V → ℤ)

/-- The strip: the vertex `(v, j)` carries the integer colours `C` with
`a v + (j - 1) t ≤ C < a v + j t`, and only integer colours `0 ≤ C < N t` are kept. -/
def SE (N : ℕ) (x y : V × Fin (N + 1)) (C : ℤ) : Prop :=
  0 ≤ C ∧ C < N * t ∧ G.Adj x.1 y.1 ∧ (C : ZMod t) = c s(x.1, y.1) ∧
    ((x.2 : ℕ) : ℤ) = (C - a x.1) / t + 1 ∧ ((y.2 : ℕ) : ℤ) = (C - a y.1) / t + 1

variable {G t c a}

theorem level_exists (ht : 1 ≤ t) {N : ℕ} {C α : ℤ} (h0 : 0 ≤ C) (h1 : C < N * t)
    (h2 : 0 ≤ α) (h3 : α < t) : ∃ j : Fin (N + 1), ((j : ℕ) : ℤ) = (C - α) / t + 1 := by
  have ht' : (0 : ℤ) < t := by exact_mod_cast ht
  have h4 : -1 ≤ (C - α) / t := by
    rw [Int.le_ediv_iff_mul_le ht']; linarith
  have h5 : (C - α) / t < N := by
    rw [Int.ediv_lt_iff_lt_mul ht']; linarith
  exact ⟨⟨((C - α) / t + 1).toNat, by omega⟩, by simp only; omega⟩

/-- The position of a colour inside the arc of a vertex. -/
theorem index (ht : 1 ≤ t)
    (ha : ∀ v x, (∃ u, G.Adj v u ∧ c s(v, u) = x) ↔ ∃ i : ℕ, i < G.degree v ∧ x = (a v : ZMod t) + i)
    {N : ℕ} {x y : V × Fin (N + 1)} {C : ℤ} (h : SE G t c a N x y C) :
    ∃ i : ℤ, 0 ≤ i ∧ i < t ∧ i < G.degree x.1 ∧ C = a x.1 + (((x.2 : ℕ) : ℤ) - 1) * t + i := by
  have ht' : (0 : ℤ) < t := by exact_mod_cast ht
  obtain ⟨-, -, hadj, hc, hx, -⟩ := h
  obtain ⟨j, hj, hj'⟩ := (ha x.1 (C : ZMod t)).1 ⟨y.1, hadj, hc.symm⟩
  have h1 : ((C - a x.1 : ℤ) : ZMod t) = ((j : ℤ) : ZMod t) := by
    push_cast; rw [hj']; ring
  have h2 : (C - a x.1) % t = (j : ℤ) % t := (ZMod.intCast_eq_intCast_iff _ _ _).1 h1
  have h3 : (j : ℤ) % t ≤ j := by
    have := Nat.mod_le j t
    exact_mod_cast this
  refine ⟨(C - a x.1) % t, Int.emod_nonneg _ ht'.ne', Int.emod_lt_of_pos _ ht', by omega, ?_⟩
  have h4 := Int.emod_add_mul_ediv (C - a x.1) t
  rw [hx]
  linear_combination -h4

theorem strip_intCol (ht : 1 ≤ t) (ha0 : ∀ v, 0 ≤ a v ∧ a v < t)
    (ha : ∀ v x, (∃ u, G.Adj v u ∧ c s(v, u) = x) ↔ ∃ i : ℕ, i < G.degree v ∧ x = (a v : ZMod t) + i)
    (N : ℕ) : IntCol (SE G t c a N) where
  symm := fun ⟨h1, h2, h3, h4, h5, h6⟩ => ⟨h1, h2, h3.symm, by rw [h4, Sym2.eq_swap], h6, h5⟩
  irrefl := fun ⟨_, _, h3, _⟩ => G.loopless.irrefl _ h3
  nonneg := fun h => h.1
  uniq := by
    rintro x y C C' ⟨-, -, -, h1, h2, -⟩ ⟨-, -, -, h1', h2', -⟩
    have h3 : C % t = C' % t := (ZMod.intCast_eq_intCast_iff _ _ _).1 (h1.trans h1'.symm)
    have h4 : (C - a x.1) % t = (C' - a x.1) % t := by
      rw [Int.sub_emod, h3, ← Int.sub_emod]
    have h5 : (C - a x.1) / t = (C' - a x.1) / t := by omega
    have h6 := Int.emod_add_mul_ediv (C - a x.1) t
    have h7 := Int.emod_add_mul_ediv (C' - a x.1) t
    rw [h4, h5] at h6
    omega
  conv := by
    rintro x y z C C' D hC hC' h1 h2
    have ht' : (0 : ℤ) < t := by exact_mod_cast ht
    obtain ⟨i, hi0, hit, hid, hi⟩ := index ht ha hC
    obtain ⟨j, hj0, hjt, hjd, hj⟩ := index ht ha hC'
    have hD0 : 0 ≤ D := hC.1.trans h1.le
    have hDN : D < N * t := h2.trans hC'.2.1
    obtain ⟨k, hk⟩ : ∃ k : ℤ, D = a x.1 + (((x.2 : ℕ) : ℤ) - 1) * t + k :=
      ⟨D - (a x.1 + (((x.2 : ℕ) : ℤ) - 1) * t), by ring⟩
    have hk0 : 0 ≤ k := by linarith
    have hkj : k < j := by linarith
    obtain ⟨u, hu, hcu⟩ := (ha x.1 (D : ZMod t)).2 ⟨k.toNat, by omega, by
      have : ((k.toNat : ℕ) : ZMod t) = ((k : ℤ) : ZMod t) := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg hk0]
      rw [this, hk]
      push_cast
      simp⟩
    obtain ⟨l, hl⟩ := level_exists ht hD0 hDN (ha0 u).1 (ha0 u).2
    refine ⟨(u, l), hD0, hDN, hu, hcu.symm, ?_, hl⟩
    have h3 : (D - a x.1) / t = ((x.2 : ℕ) : ℤ) - 1 := by
      rw [show D - a x.1 = k + (((x.2 : ℕ) : ℤ) - 1) * t by rw [hk]; ring,
        Int.add_mul_ediv_right _ _ ht'.ne', Int.ediv_eq_zero_of_lt hk0 (by omega)]
      ring
    omega

end Strip

/-! ## The theorems -/

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {t : ℕ}
  {c : Sym2 V → ZMod t}

theorem exists_lift (ht : 1 ≤ t) (hc : IsCyclicIntervalColoring G t c) :
    ∃ a : V → ℤ, (∀ v, 0 ≤ a v ∧ a v < t) ∧
      ∀ v x, (∃ u, G.Adj v u ∧ c s(v, u) = x) ↔
        ∃ i : ℕ, i < G.degree v ∧ x = (a v : ZMod t) + i := by
  have : NeZero t := ⟨by omega⟩
  have : ∀ v, ∃ α : ℤ, (0 ≤ α ∧ α < t) ∧ ∀ x, (∃ u, G.Adj v u ∧ c s(v, u) = x) ↔
      ∃ i : ℕ, i < G.degree v ∧ x = (α : ZMod t) + i := by
    intro v
    rcases Nat.eq_zero_or_pos (G.degree v) with h0 | hpos
    · refine ⟨0, ⟨le_rfl, by exact_mod_cast ht⟩, fun x => ⟨?_, ?_⟩⟩
      · rintro ⟨u, hu, -⟩
        have : 0 < G.degree v := (G.degree_pos_iff_exists_adj v).2 ⟨u, hu⟩
        omega
      · rintro ⟨i, hi, -⟩
        omega
    · obtain ⟨α, hα⟩ := hc.interval v hpos
      refine ⟨(α.val : ℤ), ⟨by positivity, by exact_mod_cast ZMod.val_lt α⟩, fun x => ?_⟩
      have := Set.ext_iff.1 hα x
      simp only [Set.mem_ofPred_eq] at this
      rw [this]
      simp
  choose a h1 h2 using this
  exact ⟨a, h1, h2⟩

theorem strip_colours (ht : 1 ≤ t) (hc : IsCyclicIntervalColoring G t c) {a : V → ℤ}
    (ha0 : ∀ v, 0 ≤ a v ∧ a v < t) (N : ℕ) :
    ∀ C ∈ Ico (0 : ℤ) (N * t), ∃ x y, SE G t c a N x y C := by
  intro C hC
  rw [mem_Ico] at hC
  obtain ⟨e, he, hce⟩ := hc.surj (C : ZMod t)
  induction e using Sym2.ind with
  | _ u v =>
    obtain ⟨j, hj⟩ := level_exists ht hC.1 hC.2 (ha0 u).1 (ha0 u).2
    obtain ⟨l, hl⟩ := level_exists ht hC.1 hC.2 (ha0 v).1 (ha0 v).2
    exact ⟨(u, j), (v, l), hC.1, hC.2, he, hce.symm, hj, hl⟩

/-- Letting the length `N` of the strip grow. -/
theorem limit {p r : ℕ} (h : ∀ N : ℕ, p * N ≤ r * (N + 1)) : p ≤ r := by
  by_contra hcon
  have h1 := h (r + 1)
  have h2 : (r + 1) * (r + 1) ≤ p * (r + 1) := Nat.mul_le_mul_right _ (by omega)
  nlinarith

/-- **Conjecture 40.** A triangle-free graph on `n` vertices with a cyclic interval
`t`-colouring has `t ≤ n`. -/
theorem conjecture40 {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (t : ℕ) (ht : 1 ≤ t) (c : Sym2 V → ZMod t) (hc : IsCyclicIntervalColoring G t c)
    (hG : G.CliqueFree 3) : t ≤ Fintype.card V := by
  classical
  obtain ⟨a, ha0, ha⟩ := exists_lift ht hc
  apply limit
  intro N
  have h := (total (strip_intCol ht ha0 ha N) _ (strip_colours ht hc ha0 N)).2 (by
    rintro x y z C C' C'' ⟨-, -, h1, -⟩ ⟨-, -, h2, -⟩ ⟨-, -, h3, -⟩
    exact hG {x.1, y.1, z.1} (SimpleGraph.is3Clique_triple_iff.2 ⟨h1, h3, h2⟩))
  rw [Int.card_Ico, Fintype.card_prod, Fintype.card_fin] at h
  have h' : ((N : ℤ) * t - 0).toNat = N * t := by
    rw [sub_zero]; exact_mod_cast Int.toNat_natCast (N * t)
  rw [h'] at h
  linarith [mul_comm N t]

/-- **Conjecture 41.** A graph on `n ≥ 2` vertices with a cyclic interval `t`-colouring has
`t ≤ 2n - 3` (stated as `t + 3 ≤ 2n` to avoid truncated subtraction). -/
theorem conjecture41 {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (t : ℕ) (ht : 1 ≤ t) (c : Sym2 V → ZMod t) (hc : IsCyclicIntervalColoring G t c)
    (hV : 2 ≤ Fintype.card V) : t + 3 ≤ 2 * Fintype.card V := by
  classical
  rcases hV.eq_or_lt with h2 | h3
  · -- two vertices: there is at most one edge
    rw [← h2]
    by_contra hcon
    have : Fact (1 < t) := ⟨by omega⟩
    obtain ⟨e, he, h0⟩ := hc.surj 0
    obtain ⟨e', he', h1⟩ := hc.surj 1
    have hle := G.card_edgeFinset_le_card_choose_two
    rw [← h2] at hle
    have : e = e' := card_le_one.1 (by simpa using hle) e (by simpa using he) e' (by simpa using he')
    rw [← this, h0] at h1
    exact zero_ne_one h1
  · obtain ⟨a, ha0, ha⟩ := exists_lift ht hc
    obtain ⟨b, hb⟩ : ∃ b, Fintype.card V = b + 2 := ⟨Fintype.card V - 2, by omega⟩
    have key : (b + 1) * t ≤ 2 * b * Fintype.card V := by
      apply limit
      intro N
      have h := (total (strip_intCol ht ha0 ha N) _ (strip_colours ht hc ha0 N)).1 b (by omega) (by
        intro x y z C C' hC hC'
        obtain ⟨i, hi0, -, -, hi⟩ := index ht ha hC
        obtain ⟨j, -, -, hjd, hj⟩ := index ht ha hC'
        have := G.degree_lt_card_verts x.1
        have : C' - C = j - i := by rw [hi, hj]; ring
        omega)
      rw [Int.card_Ico, Fintype.card_prod, Fintype.card_fin] at h
      have h' : ((N : ℤ) * t - 0).toNat = N * t := by
        rw [sub_zero]; exact_mod_cast Int.toNat_natCast (N * t)
      rw [h'] at h
      calc (b + 1) * t * N = (b + 1) * (N * t) := by ring
        _ ≤ _ := h
        _ = _ := by ring
    rw [hb] at key ⊢
    by_contra hcon
    have h4 : 2 * b + 2 ≤ t := by omega
    have h5 : (b + 1) * (2 * b + 2) ≤ (b + 1) * t := Nat.mul_le_mul_left _ h4
    nlinarith

/-- **The stronger bound.** If every degree is at most `D`, where `D ≥ 2`, then a cyclic interval
`t`-colouring has `t ≤ 2n(D - 1)/D`, stated without division. -/
theorem degree_bound {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (t : ℕ) (ht : 1 ≤ t) (c : Sym2 V → ZMod t) (hc : IsCyclicIntervalColoring G t c)
    (D : ℕ) (hD2 : 2 ≤ D) (hD : ∀ v, G.degree v ≤ D) :
    D * t ≤ 2 * (D - 1) * Fintype.card V := by
  classical
  obtain ⟨a, ha0, ha⟩ := exists_lift ht hc
  obtain ⟨b, rfl⟩ : ∃ b, D = b + 1 := ⟨D - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  apply limit
  intro N
  have h := (total (strip_intCol ht ha0 ha N) _ (strip_colours ht hc ha0 N)).1 b (by omega) (by
    intro x y z C C' hC hC'
    obtain ⟨i, hi0, -, -, hi⟩ := index ht ha hC
    obtain ⟨j, -, -, hjd, hj⟩ := index ht ha hC'
    have := hD x.1
    have : C' - C = j - i := by rw [hi, hj]; ring
    omega)
  rw [Int.card_Ico, Fintype.card_prod, Fintype.card_fin] at h
  have h' : ((N : ℤ) * t - 0).toNat = N * t := by
    rw [sub_zero]; exact_mod_cast Int.toNat_natCast (N * t)
  rw [h'] at h
  calc (b + 1) * t * N = (b + 1) * (N * t) := by ring
    _ ≤ _ := h
    _ = _ := by ring

/-- Sanity check that the definition is satisfiable and that Conjecture 41 is sharp for `n = 3`:
the triangle, with edge `xy` coloured `x + y` modulo `3`, uses `3 = 2 * 3 - 3` colours. -/
example : IsCyclicIntervalColoring (⊤ : SimpleGraph (ZMod 3)) 3
    (Sym2.lift ⟨fun x y => x + y, fun x y => add_comm x y⟩) where
  proper := by decide
  surj := by
    have : ∀ x : ZMod 3, ∃ u v : ZMod 3, u ≠ v ∧ u + v = x := by decide
    intro x
    obtain ⟨u, v, huv, hx⟩ := this x
    exact ⟨s(u, v), huv, hx⟩
  interval := by
    have : ∀ v : ZMod 3, ∃ a : ZMod 3, ∀ x : ZMod 3,
        (∃ u, (⊤ : SimpleGraph (ZMod 3)).Adj v u ∧ v + u = x) ↔
          ∃ i : ℕ, i < (⊤ : SimpleGraph (ZMod 3)).degree v ∧ x = a + i := by decide
    intro v _
    obtain ⟨a, ha⟩ := this v
    exact ⟨a, Set.ext ha⟩

/-! ## The bounds are attained -/

/-- A way to verify a colouring: at each vertex `v` the neighbours `u` are numbered `g v u`, without
repetition and exactly by `0, ..., L v - 1`, and the edge `vu` has colour `a v + g v u`. -/
theorem of_local {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {t : ℕ}
    {c : Sym2 V → ZMod t} (a : V → ZMod t) (g : V → V → ℕ) (L : V → ℕ) (hL : ∀ v, L v ≤ t)
    (hc : ∀ v u, G.Adj v u → c s(v, u) = a v + g v u)
    (hlt : ∀ v u, G.Adj v u → g v u < L v)
    (hinj : ∀ v u w, G.Adj v u → G.Adj v w → g v u = g v w → u = w)
    (hsur : ∀ v i, i < L v → ∃ u, G.Adj v u ∧ g v u = i)
    (hs : ∀ x : ZMod t, ∃ e ∈ G.edgeSet, c e = x) : IsCyclicIntervalColoring G t c where
  surj := hs
  proper := by
    intro v u w hu hw huw h
    rw [hc v u hu, hc v w hw, add_right_inj, ZMod.natCast_eq_natCast_iff] at h
    exact huw (hinj v u w hu hw (Nat.ModEq.eq_of_lt_of_lt h ((hlt v u hu).trans_le (hL v))
      ((hlt v w hw).trans_le (hL v))))
  interval := by
    classical
    intro v _
    have hd : G.degree v = L v := by
      rw [← card_range (L v), ← G.card_neighborFinset_eq_degree]
      refine card_bij (fun u _ => g v u) ?_ ?_ ?_
      · intro u hu; exact mem_range.2 (hlt v u ((G.mem_neighborFinset v u).1 hu))
      · intro u hu w hw h
        exact hinj v u w ((G.mem_neighborFinset v u).1 hu) ((G.mem_neighborFinset v w).1 hw) h
      · intro i hi
        obtain ⟨u, hu, h⟩ := hsur v i (mem_range.1 hi)
        exact ⟨u, (G.mem_neighborFinset v u).2 hu, h⟩
    refine ⟨a v, Set.ext fun x => ⟨?_, ?_⟩⟩
    · rintro ⟨u, hu, rfl⟩; exact ⟨g v u, hd ▸ hlt v u hu, hc v u hu⟩
    · rintro ⟨i, hi, rfl⟩
      obtain ⟨u, hu, h⟩ := hsur v i (hd ▸ hi)
      exact ⟨u, hu, by rw [hc v u hu, h]⟩

/-- `W_c(G) = w`: the largest number of colours in a cyclic interval colouring. -/
def HasWc {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (w : ℕ) : Prop :=
  IsGreatest {t : ℕ | 1 ≤ t ∧ ∃ c : Sym2 V → ZMod t, IsCyclicIntervalColoring G t c} w

/-! ### Complete bipartite graphs: `W_c(K_{m,n}) = m + n` for `m, n ≥ 2` -/

/-- The colour of the edge between `i` on the first side and `j` on the second. -/
def bcol (m n i j : ℕ) : ℕ := if i = m - 1 ∧ j = 0 then m + n - 1 else i + j

theorem Wc_completeBipartite (m n : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n)
    [DecidableRel (completeBipartiteGraph (Fin m) (Fin n)).Adj] :
    HasWc (completeBipartiteGraph (Fin m) (Fin n)) (m + n) := by
  classical
  constructor
  · refine ⟨by omega, Sym2.lift ⟨fun p q => match p, q with
      | .inl i, .inr j => ((bcol m n i j : ℕ) : ZMod (m + n))
      | .inr j, .inl i => ((bcol m n i j : ℕ) : ZMod (m + n))
      | _, _ => 0, by rintro (i | i) (j | j) <;> rfl⟩, ?_⟩
    have hz : ((m + n : ℕ) : ZMod (m + n)) = 0 := ZMod.natCast_self _
    refine of_local
      (a := fun p => match p with
        | .inl i => if (i : ℕ) = m - 1 then (m : ZMod (m + n)) else ((i : ℕ) : ZMod (m + n))
        | .inr j => if (j : ℕ) = 0 then -1 else ((j : ℕ) : ZMod (m + n)))
      (g := fun p q => match p, q with
        | .inl i, .inr j => if (i : ℕ) = m - 1 then (if (j : ℕ) = 0 then n - 1 else j - 1) else j
        | .inr j, .inl i => if (j : ℕ) = 0 then (if (i : ℕ) = m - 1 then 0 else i + 1) else i
        | _, _ => 0)
      (L := fun p => match p with | .inl _ => n | .inr _ => m) ?_ ?_ ?_ ?_ ?_ ?_
    · rintro (i | j) <;> simp
    · rintro (i | j) (i' | j') h <;> simp only [completeBipartiteGraph_adj] at h <;>
        first | (exfalso; simp at h; done) | skip
      · have hi := i.2; have hj := j'.2
        simp only [Sym2.lift_mk, bcol]
        by_cases h1 : (i : ℕ) = m - 1 <;> by_cases h2 : (j' : ℕ) = 0
        · simp only [h1, h2, and_self, ite_true]
          rw [← Nat.cast_add]; congr 1; omega
        · simp only [h1, h2, and_false, ite_true, ite_false]
          rw [← Nat.cast_add]; congr 1; omega
        · simp only [h1, h2, false_and, ite_false]; push_cast; ring
        · simp only [h1, h2, false_and, ite_false]; push_cast; ring
      · have hi := i'.2; have hj := j.2
        simp only [Sym2.lift_mk, bcol]
        by_cases h1 : (i' : ℕ) = m - 1 <;> by_cases h2 : (j : ℕ) = 0
        · simp only [h1, h2, and_self, ite_true]
          rw [Nat.cast_sub (by omega), hz]; simp
        · simp only [h1, h2, and_false, ite_false]; push_cast; ring
        · simp only [h1, h2, false_and, ite_true, ite_false]; push_cast; ring
        · simp only [h1, h2, false_and, ite_false]; push_cast; ring
    · rintro (i | j) (i' | j') h <;> simp only [completeBipartiteGraph_adj] at h <;>
        first | (exfalso; simp at h; done) | skip
      · have := j'.2; dsimp only; split_ifs <;> omega
      · have := i'.2; dsimp only; split_ifs <;> omega
    · rintro (i | j) (i' | j') (i'' | j'') h h' e <;>
        simp only [completeBipartiteGraph_adj] at h h' <;>
        first | (exfalso; simp at h; done) | (exfalso; simp at h'; done) | skip
      · have := j'.2; have := j''.2; congr 1; ext; dsimp only at e; split_ifs at e <;> omega
      · have := i'.2; have := i''.2; congr 1; ext; dsimp only at e; split_ifs at e <;> omega
    · rintro (i | j) k hk <;> dsimp only at hk
      · by_cases h1 : (i : ℕ) = m - 1
        · by_cases h2 : k = n - 1
          · exact ⟨.inr ⟨0, by omega⟩, by simp, by simp [h1, h2]⟩
          · exact ⟨.inr ⟨k + 1, by omega⟩, by simp, by simp [h1]⟩
        · exact ⟨.inr ⟨k, hk⟩, by simp, by simp [h1]⟩
      · by_cases h1 : (j : ℕ) = 0
        · by_cases h2 : k = 0
          · exact ⟨.inl ⟨m - 1, by omega⟩, by simp, by simp [h1, h2]⟩
          · refine ⟨.inl ⟨k - 1, by omega⟩, by simp, ?_⟩
            simp only [h1, ite_true]; rw [ite_eq_right (by omega)]; omega
        · exact ⟨.inl ⟨k, hk⟩, by simp, by simp [h1]⟩
    · intro x
      have : NeZero (m + n) := ⟨by omega⟩
      have hx := ZMod.val_lt x
      -- find i, j with bcol = x.val
      have : ∃ i j, ∃ (hi : i < m) (hj : j < n), bcol m n i j = x.val := by
        by_cases h1 : x.val = m + n - 1
        · exact ⟨m - 1, 0, by omega, by omega, by simp [bcol, h1]⟩
        · by_cases h2 : x.val < m - 1
          · exact ⟨x.val, 0, by omega, by omega, by rw [bcol, ite_eq_right (by omega)]; omega⟩
          · by_cases h3 : x.val = m - 1
            · exact ⟨m - 2, 1, by omega, by omega, by rw [bcol, ite_eq_right (by omega)]; omega⟩
            · exact ⟨m - 1, x.val - (m - 1), by omega, by omega,
                by rw [bcol, ite_eq_right (by omega)]; omega⟩
      obtain ⟨i, j, hi, hj, h⟩ := this
      refine ⟨s(.inl ⟨i, hi⟩, .inr ⟨j, hj⟩), by simp, ?_⟩
      simp only [Sym2.lift_mk]; rw [h]; exact ZMod.natCast_zmod_val x
  · rintro t ⟨ht, c, hc⟩
    have h := conjecture40 _ t ht c hc (by
      intro s hs
      rw [SimpleGraph.is3Clique_iff] at hs
      obtain ⟨a, b, d, h1, h2, h3, -⟩ := hs
      rcases a with a | a <;> rcases b with b | b <;> rcases d with d | d <;> simp_all)
    simpa using h

/-! ### Complete graphs: `W_c(K_{6j}) = 12j - 3` -/

/-- A 1-factorization of the complete graph on `m = q + 1` points, `q` odd, with colours below `q`. -/
def ka (q x y : ℕ) : ℕ := if y = q then 2 * x % q else if x = q then 2 * y % q else (x + y) % q

lemma ka_symm {q x y : ℕ} (h : x ≠ y) : ka q x y = ka q y x := by
  unfold ka; split_ifs <;> first | omega | (rw [add_comm]) | rfl

lemma ka_lt {q : ℕ} (hq : 0 < q) (x y : ℕ) : ka q x y < q := by
  unfold ka; split_ifs <;> exact Nat.mod_lt _ hq

lemma mod_cancel {q x y z : ℕ} (hy : y < q) (hz : z < q) (h : (x + y) % q = (x + z) % q) : y = z :=
  Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.add_left_cancel' x h) hy hz

lemma two_cancel {q x y : ℕ} (ho : q % 2 = 1) (hx : x < q) (hy : y < q)
    (h : 2 * x % q = 2 * y % q) : x = y := by
  have hco : Nat.gcd q 2 = 1 := by 
    rcases (Nat.dvd_prime Nat.prime_two).1 (Nat.gcd_dvd_right q 2) with h1 | h1
    · exact h1
    · have := h1 ▸ Nat.gcd_dvd_left q 2; omega
  exact Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.cancel_left_of_coprime hco h) hx hy

lemma ka_inj {q x y z : ℕ} (ho : q % 2 = 1) (hx : x ≤ q) (hy : y ≤ q) (hz : z ≤ q) (hxy : x ≠ y)
    (hxz : x ≠ z) (h : ka q x y = ka q x z) : y = z := by
  unfold ka at h
  split_ifs at h with h1 h2 h3 h4
  · omega
  · omega
  · exfalso
    rw [two_mul] at h
    exact hxz (mod_cancel (by omega) (by omega) h)
  · omega
  · exact two_cancel ho (by omega) (by omega) h
  · exfalso
    rw [two_mul] at h
    exact hxy (mod_cancel (by omega) (by omega) h).symm
  · exact mod_cancel (by omega) (by omega) h

lemma ka_sur {q x r : ℕ} (ho : q % 2 = 1) (hx : x ≤ q) (hr : r < q) :
    ∃ y, y ≤ q ∧ x ≠ y ∧ ka q x y = r := by
  rcases hx.eq_or_lt with rfl | hx
  · -- 2y = r or r + q
    rcases Nat.mod_two_eq_zero_or_one r with h | h
    · refine ⟨r / 2, by omega, by omega, ?_⟩
      rw [ka, ite_eq_right (by omega), ite_eq_left rfl, show 2 * (r / 2) = r by omega,
        Nat.mod_eq_of_lt hr]
    · refine ⟨(r + x) / 2, by omega, by omega, ?_⟩
      rw [ka, ite_eq_right (by omega), ite_eq_left rfl, show 2 * ((r + x) / 2) = r + x by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hr]
  · have key : ∃ y, y < q ∧ (x + y) % q = r := by
      by_cases h : x ≤ r
      · exact ⟨r - x, by omega, by rw [show x + (r - x) = r by omega, Nat.mod_eq_of_lt hr]⟩
      · exact ⟨r + q - x, by omega, by
          rw [show x + (r + q - x) = r + q by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hr]⟩
    obtain ⟨y, hy, h⟩ := key
    by_cases hxy : x = y
    · subst hxy
      exact ⟨q, le_rfl, by omega, by rw [ka, ite_eq_left rfl, two_mul, h]⟩
    · exact ⟨y, by omega, hxy, by rw [ka, ite_eq_right (by omega), ite_eq_right (by omega), h]⟩

lemma add_sur {q x r : ℕ} (hx : x ≤ q) (hr : r ≤ q) : ∃ y, y ≤ q ∧ (x + y) % (q + 1) = r := by
  by_cases h : x ≤ r
  · exact ⟨r - x, by omega, by rw [show x + (r - x) = r by omega, Nat.mod_eq_of_lt (by omega)]⟩
  · exact ⟨r + (q + 1) - x, by omega, by
      rw [show x + (r + (q + 1) - x) = r + (q + 1) by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]⟩

/-- the number of `(j, y)` as a neighbour of `(i, x)` in the complete graph on `Fin 3 × Fin m` -/
def kg (q : ℕ) (i x j y : ℕ) : ℕ :=
  if i = j then q + 1 + ka q x y
  else if j = (i + 1) % 3 then 2 * q + 1 + (x + y) % (q + 1) else (x + y) % (q + 1)

theorem Wc_complete (j : ℕ) (hj : 1 ≤ j) :
    HasWc (⊤ : SimpleGraph (Fin 3 × Fin (2 * j))) (12 * j - 3) := by
  classical
  obtain ⟨q, hq⟩ : ∃ q, 2 * j = q + 1 := ⟨2 * j - 1, by omega⟩
  have ho : q % 2 = 1 := by omega
  have ht : 12 * j - 3 = 3 * (2 * q + 1) := by omega
  rw [ht, hq]
  constructor
  · -- the colour of the edge from (i, x) to (j, y)
    let f : Fin 3 × Fin (q + 1) → Fin 3 × Fin (q + 1) → ZMod (3 * (2 * q + 1)) := fun p r =>
      (((p.1 : ℕ) * (2 * q + 1) + kg q p.1 p.2 r.1 r.2 : ℕ) : ZMod (3 * (2 * q + 1)))
    have hf : ∀ p r, p ≠ r → f p r = f r p := by
      rintro ⟨i, x⟩ ⟨k, y⟩ h
      simp only [f, kg]
      by_cases hik : i = k
      · subst hik
        have hxy : (x : ℕ) ≠ y := fun e => h (by rw [Fin.ext e])
        simp only [ite_true]; rw [ka_symm hxy]
      · rw [ZMod.natCast_eq_natCast_iff]
        rw [Nat.add_comm (y : ℕ) x]
        generalize ((x : ℕ) + y) % (q + 1) = z
        have hik' : (i : ℕ) ≠ k := fun e => hik (Fin.ext e)
        have hi := i.2
        have hk := k.2
        generalize (i : ℕ) = i' at *
        generalize (k : ℕ) = k' at *
        have hi3 : i' = 0 ∨ i' = 1 ∨ i' = 2 := by omega
        have hk3 : k' = 0 ∨ k' = 1 ∨ k' = 2 := by omega
        unfold Nat.ModEq
        rcases hi3 with rfl | rfl | rfl <;> rcases hk3 with rfl | rfl | rfl <;>
          first | exact absurd rfl hik' | skip
        all_goals norm_num
        all_goals first
          | exact congrArg (· % _) (by omega)
          | exact (Nat.add_mod_right _ _).symm.trans (congrArg (· % _) (by omega))
          | exact ((Nat.add_mod_right _ _).symm.trans (congrArg (· % _) (by omega))).symm
    refine ⟨by omega, Sym2.lift ⟨fun p r => if p = r then 0 else f p r, ?_⟩, ?_⟩
    · intro p r
      by_cases h : p = r
      · subst h; rfl
      · simp only [h, Ne.symm h, ite_false]; exact hf p r h
    have hc : ∀ v u : Fin 3 × Fin (q + 1), v ≠ u →
        (Sym2.lift ⟨fun p r => if p = r then 0 else f p r, by
          intro p r
          by_cases h : p = r
          · subst h; rfl
          · simp only [h, Ne.symm h, ite_false]; exact hf p r h⟩ s(v, u) : ZMod (3 * (2 * q + 1))) =
          (((v.1 : ℕ) * (2 * q + 1) : ℕ) : ZMod (3 * (2 * q + 1))) + (kg q v.1 v.2 u.1 u.2 : ℕ) := by
      intro v u h
      simp only [Sym2.lift_mk, h, ite_false, f]; push_cast; ring
    have hsur : ∀ (v : Fin 3 × Fin (q + 1)) (i : ℕ), i < 3 * q + 2 →
        ∃ u, (⊤ : SimpleGraph (Fin 3 × Fin (q + 1))).Adj v u ∧ kg q v.1 v.2 u.1 u.2 = i := by
      rintro ⟨i, x⟩ r hr
      have hx : (x : ℕ) ≤ q := by omega
      have hi := i.2
      by_cases c1 : r ≤ q
      · obtain ⟨y, hy, h⟩ := add_sur hx c1
        refine ⟨(⟨((i : ℕ) + 2) % 3, by omega⟩, ⟨y, by omega⟩), ?_, ?_⟩
        · intro e; have := congrArg (fun p => (p.1 : ℕ)) e; dsimp only at this; omega
        · simp only [kg]; rw [ite_eq_right (by omega), ite_eq_right (by omega), h]
      · by_cases c2 : r ≤ 2 * q
        · obtain ⟨y, hy, hxy, h⟩ := ka_sur (r := r - (q + 1)) ho hx (by omega)
          refine ⟨(i, ⟨y, by omega⟩), ?_, ?_⟩
          · intro e; exact hxy (congrArg (fun p => (p.2 : ℕ)) e)
          · simp only [kg, ite_true]; omega
        · obtain ⟨y, hy, h⟩ := add_sur (r := r - (2 * q + 1)) hx (by omega)
          refine ⟨(⟨((i : ℕ) + 1) % 3, by omega⟩, ⟨y, by omega⟩), ?_, ?_⟩
          · intro e; have := congrArg (fun p => (p.1 : ℕ)) e; dsimp only at this; omega
          · simp only [kg, ite_true]; rw [ite_eq_right (by omega)]; omega
    refine of_local (a := fun v => (((v.1 : ℕ) * (2 * q + 1) : ℕ) : ZMod (3 * (2 * q + 1))))
      (g := fun v u => kg q v.1 v.2 u.1 u.2) (L := fun _ => 3 * q + 2) ?_ ?_ ?_ ?_ hsur ?_
    · intro _; omega
    · intro v u h; exact hc v u h
    · rintro ⟨i, x⟩ ⟨k, y⟩ h
      have h1 := ka_lt (q := q) (by omega) x y
      have h2 := Nat.mod_lt ((x : ℕ) + y) (show 0 < q + 1 by omega)
      simp only [kg]; split_ifs <;> omega
    · rintro ⟨i, x⟩ ⟨k, y⟩ ⟨l, z⟩ h h' e
      have h1 := ka_lt (q := q) (by omega) x y
      have h2 := Nat.mod_lt ((x : ℕ) + y) (show 0 < q + 1 by omega)
      have h3 := ka_lt (q := q) (by omega) x z
      have h4 := Nat.mod_lt ((x : ℕ) + z) (show 0 < q + 1 by omega)
      have hh : k = l ∧ (y : ℕ) = z := by
        have hx := x.2; have hy := y.2; have hz := z.2
        have h : i ≠ k ∨ (x : ℕ) ≠ y := by
          by_contra hn; push Not at hn; exact h (by rw [hn.1, Fin.ext hn.2])
        have h' : i ≠ l ∨ (x : ℕ) ≠ z := by
          by_contra hn; push Not at hn; exact h' (by rw [hn.1, Fin.ext hn.2])
        have e : kg q i x k y = kg q i x l z := e
        unfold kg at e
        have hi := i.2; have hk := k.2; have hl := l.2
        split_ifs at e with a1 a2 a3 a4 a5 a6
        · refine ⟨Fin.ext (by omega), ka_inj (x := x) ho (by omega) (by omega) (by omega) ?_ ?_ (by omega)⟩
          · exact h.resolve_left fun hn => hn (Fin.ext a1)
          · exact h'.resolve_left fun hn => hn (Fin.ext a2)
        all_goals first | omega | skip
        · exact ⟨Fin.ext (by omega), mod_cancel (x := x) hy hz (by omega)⟩
        · exact ⟨Fin.ext (by omega), mod_cancel (x := x) hy hz (by omega)⟩
      rw [hh.1, Fin.ext hh.2]
    · intro x
      have : NeZero (3 * (2 * q + 1)) := ⟨by omega⟩
      have hx := ZMod.val_lt x
      have hd := Nat.div_add_mod x.val (2 * q + 1)
      have hm := Nat.mod_lt x.val (show 0 < 2 * q + 1 by omega)
      have h3 : x.val / (2 * q + 1) < 3 := Nat.div_lt_of_lt_mul (by linarith)
      obtain ⟨u, hu, h⟩ := hsur (⟨x.val / (2 * q + 1), h3⟩, ⟨0, by omega⟩) (x.val % (2 * q + 1))
        (by omega)
      refine ⟨s(_, u), hu, ?_⟩
      rw [hc _ _ hu, h, ← Nat.cast_add]
      conv_rhs => rw [← ZMod.natCast_zmod_val x]
      congr 1; dsimp only; rw [mul_comm]; exact hd
  · rintro t ⟨h1, c, hc⟩
    have h := conjecture41 _ t h1 c hc (by simp; omega)
    simp at h; omega


end CyclicInterval

#print axioms CyclicInterval.conjecture40
#print axioms CyclicInterval.conjecture41
#print axioms CyclicInterval.degree_bound
#print axioms CyclicInterval.Wc_completeBipartite
#print axioms CyclicInterval.Wc_complete
