import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Hued recolouring of `K₄`-minor-free graphs

Source: arXiv:2612.46373v1, Section 5, problem (1): is `m_r = ⌊3r/2⌋ + 2` for the class of
`K₄`-minor-free graphs, for odd `r ≥ 5`? We prove `m_r ≥ ⌊3r/2⌋ + 3` for every odd `r ≥ 5`, so the
answer is no. (The paper proves `m_r ≤ ⌊3r/2⌋ + 3`.)
-/

open Finset

namespace Hued

/-! ## Definitions -/

/-- A `(k, r)`-colouring: proper, and the neighbourhood of `v` gets at least `min (deg v) r` colours. -/
def IsHued {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (r : ℕ) (c : V → Fin k) : Prop :=
  (∀ u v, G.Adj u v → c u ≠ c v) ∧ ∀ v, min (G.degree v) r ≤ ((G.neighborFinset v).image c).card

/-- Two `(k, r)`-colourings that differ at exactly one vertex. -/
def Step {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (r : ℕ) (c c' : V → Fin k) : Prop :=
  IsHued G r c ∧ IsHued G r c' ∧ ∃ v, c v ≠ c' v ∧ ∀ u, u ≠ v → c u = c' u

/-- The reconfiguration graph of the `(k, r)`-colourings is nonempty and connected. -/
def ReconfConnected {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k r : ℕ) : Prop :=
  (∃ c : V → Fin k, IsHued G r c) ∧
    ∀ c c' : V → Fin k, IsHued G r c → IsHued G r c' → Relation.ReflTransGen (Step G r) c c'

/-- No `K₄`-minor: there are no four disjoint connected vertex sets with edges between any two. -/
def K4MinorFree {V : Type} (G : SimpleGraph V) : Prop :=
  ¬ ∃ B : Fin 4 → Set V, (∀ i, (G.induce (B i)).Connected) ∧ (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
    ∀ i j, i ≠ j → ∃ x ∈ B i, ∃ y ∈ B j, G.Adj x y

/-! ## The graph

Six blocks of `m + 3` vertices, `r = 2m + 5`. There are six hubs `0, …, 5` in cyclic order. Block `j`
with `j` even consists of the hubs `j` and `j + 1`, joined by an edge, and `m + 1` vertices of degree 2
joined to both; block `j` with `j` odd consists of `m + 3` vertices of degree 2 joined to the hubs `j`
and `j + 1`. Only the class of the index (0, 1, or larger) matters for adjacency. -/

/-- which hub, if any, a vertex of the given block and class is -/
def hc (x : Fin 6 × Fin 3) : Option (Fin 6) :=
  if x.1.val % 2 = 0 then (if x.2 = 0 then some x.1 else if x.2 = 1 then some (x.1 + 1) else none)
  else none

def A (x y : Fin 6 × Fin 3) : Bool :=
  match hc x, hc y with
  | some h, some h' => h != h' && x.1 == y.1
  | some h, none => h == y.1 || h == y.1 + 1
  | none, some h => h == x.1 || h == x.1 + 1
  | none, none => false

/-- block and class of a hub -/
def hb (h : Fin 6) : Fin 6 × Fin 3 := if h.val % 2 = 0 then (h, 0) else (h - 1, 1)

variable {m : ℕ}

abbrev V (m : ℕ) := Fin 6 × Fin (m + 3)

def cls (x : V m) : Fin 6 × Fin 3 := (x.1, if x.2.val = 0 then 0 else if x.2.val = 1 then 1 else 2)

def hub (h : Fin 6) : V m := if h.val % 2 = 0 then (h, 0) else (h - 1, 1)

lemma cls_hub (h : Fin 6) : cls (hub h : V m) = hb h := by
  unfold cls hub hb; split_ifs <;> simp_all

def Gr (m : ℕ) : SimpleGraph (V m) where
  Adj x y := A (cls x) (cls y) = true
  symm := ⟨fun x y h => (by decide +kernel : ∀ x y, A x y = true → A y x = true) _ _ h⟩
  loopless := ⟨fun x h => (by decide +kernel : ∀ x, ¬ A x x = true) _ h⟩

instance : DecidableRel (Gr m).Adj := fun x y => inferInstanceAs (Decidable (A (cls x) (cls y) = true))

lemma adj_iff {x y : V m} : (Gr m).Adj x y ↔ A (cls x) (cls y) = true := Iff.rfl

lemma cls_eq {x y : V m} (h : cls x = cls y) (h2 : (cls x).2 ≠ 2) : x = y := by
  obtain ⟨i, a⟩ := x; obtain ⟨j, b⟩ := y
  simp only [cls, Prod.mk.injEq] at h h2
  refine Prod.ext h.1 (Fin.ext ?_)
  have h3 := h.2
  dsimp only
  split_ifs at h3 h2 <;> first | omega | exact absurd h3 (by decide) | exact absurd rfl h2

lemma eq_hub {x : V m} {h : Fin 6} (hx : hc (cls x) = some h) : x = hub h := by
  have := (by decide +kernel : ∀ y h, hc y = some h → y = hb h ∧ y.2 ≠ 2) _ _ hx
  exact cls_eq (by rw [cls_hub, this.1]) this.2

/-- the colour: block modulo 3, and index -/
def col (x : V m) : Fin 3 × Fin (m + 3) := (⟨x.1.val % 3, Nat.mod_lt _ (by norm_num)⟩, x.2)

/-- two different vertices of the same colour are at distance at least 3 -/
lemma far {x y : V m} (hxy : x ≠ y) (h : col x = col y) :
    ¬ (Gr m).Adj x y ∧ ∀ z, ¬ ((Gr m).Adj z x ∧ (Gr m).Adj z y) := by
  obtain ⟨i, a⟩ := x; obtain ⟨j, b⟩ := y
  simp only [col, Prod.mk.injEq, Fin.mk.injEq] at h
  obtain ⟨h1, rfl⟩ := h
  have h2 : j ≠ i := fun h => hxy (by rw [h])
  have h3 : j = i + 3 :=
    (by decide +kernel : ∀ i j : Fin 6, i.val % 3 = j.val % 3 → j ≠ i → j = i + 3) i j h1 h2
  subst h3
  have key := (by decide +kernel : ∀ (i : Fin 6) (t : Fin 3), ¬ A (i, t) (i + 3, t) = true ∧
    ∀ z, ¬ (A z (i, t) = true ∧ A z (i + 3, t) = true)) i (cls ((i, a) : V m)).2
  exact ⟨key.1, fun z => key.2 (cls z)⟩

/-- every other colour is seen within distance 2 -/
lemma near (x : V m) (q : Fin 3 × Fin (m + 3)) (hq : q ≠ col x) :
    ∃ y, y ≠ x ∧ col y = q ∧ ((Gr m).Adj x y ∨ ∃ z, (Gr m).Adj z x ∧ (Gr m).Adj z y) := by
  obtain ⟨i, a⟩ := x; obtain ⟨p, b⟩ := q
  obtain ⟨j, hj, hp⟩ := (by decide +kernel : ∀ (i : Fin 6) (p : Fin 3), ∃ j : Fin 6,
    (j = i - 1 ∨ j = i ∨ j = i + 1) ∧ (⟨j.val % 3, Nat.mod_lt _ (by norm_num)⟩ : Fin 3) = p) i p
  have hne : ((j, b) : V m) ≠ (i, a) := by
    intro h; rw [← h] at hq; exact hq (by simp [col, hp])
  refine ⟨(j, b), hne, by simp [col, hp], ?_⟩
  have h1 : cls ((j, b) : V m) ≠ cls (i, a) ∨ (cls ((j, b) : V m)).2 = 2 := by
    by_contra h; push Not at h; exact hne (cls_eq h.1 h.2)
  have key := (by decide +kernel : ∀ (i : Fin 6) (s : Fin 3) (j : Fin 6) (t : Fin 3),
    (j = i - 1 ∨ j = i ∨ j = i + 1) → ((j, t) ≠ (i, s) ∨ t = 2) →
      A (i, s) (j, t) = true ∨ ∃ h, A (hb h) (i, s) = true ∧ A (hb h) (j, t) = true)
    i (cls ((i, a) : V m)).2 j (cls ((j, b) : V m)).2 hj h1
  rcases key with h | ⟨h, h2, h3⟩
  · exact .inl h
  · exact .inr ⟨hub h, by rw [adj_iff, cls_hub]; exact h2, by rw [adj_iff, cls_hub]; exact h3⟩

lemma degree_le (x : V m) : (Gr m).degree x ≤ 2 * m + 5 := by
  rcases hx : hc (cls x) with _ | h
  · have : (Gr m).neighborFinset x ⊆ ({x.1, x.1 + 1} : Finset (Fin 6)).image hub := by
      intro y hy
      rw [SimpleGraph.mem_neighborFinset, adj_iff] at hy
      obtain ⟨h, h1, h2⟩ := (by decide +kernel : ∀ x y, hc x = none → A x y = true →
        ∃ h, hc y = some h ∧ (h = x.1 ∨ h = x.1 + 1)) _ _ hx hy
      exact mem_image.2 ⟨h, by simpa [cls] using h2, (eq_hub h1).symm⟩
    have h1 := (card_le_card this).trans card_image_le
    have h2 : ({x.1, x.1 + 1} : Finset (Fin 6)).card ≤ 2 := card_le_two
    rw [SimpleGraph.card_neighborFinset_eq_degree] at h1; omega
  · have : insert x ((Gr m).neighborFinset x) ⊆ ({h - 1, h} : Finset (Fin 6)) ×ˢ univ := by
      intro y hy
      rw [mem_product]
      refine ⟨?_, mem_univ _⟩
      rcases mem_insert.1 hy with rfl | hy
      · simpa [cls] using (by decide +kernel : ∀ y h, hc y = some h → y.1 = h - 1 ∨ y.1 = h) _ _ hx
      · rw [SimpleGraph.mem_neighborFinset, adj_iff] at hy
        simpa [cls] using (by decide +kernel : ∀ x y h, hc x = some h → A x y = true →
          y.1 = h - 1 ∨ y.1 = h) _ _ _ hx hy
    have h1 := card_le_card this
    rw [card_insert_of_notMem (by simp), card_product, card_univ, Fintype.card_fin,
      SimpleGraph.card_neighborFinset_eq_degree] at h1
    have h2 : ({h - 1, h} : Finset (Fin 6)).card ≤ 2 := card_le_two
    nlinarith

/-- a colouring whose equal colours are far apart is a `(k, r)`-colouring -/
lemma hued_of_inj {k r : ℕ} (e : Fin 3 × Fin (m + 3) → Fin k) (he : Function.Injective e) :
    IsHued (Gr m) r fun x => e (col x) := by
  refine ⟨fun u v h h' => (far h.ne (he h')).1 h, fun v => ?_⟩
  rw [card_image_of_injOn, SimpleGraph.card_neighborFinset_eq_degree]
  · exact min_le_left _ _
  · intro y hy z hz h
    by_contra hne
    exact (far hne (he h)).2 v ⟨by simpa using hy, by simpa using hz⟩

/-- the colouring is frozen: no single vertex can be recoloured -/
lemma frozen {k : ℕ} (e : Fin 3 × Fin (m + 3) ≃ Fin k) (c : V m → Fin k) :
    ¬ Step (Gr m) (2 * m + 5) (fun x => e (col x)) c := by
  rintro ⟨-, ⟨hp, hh⟩, v, hv, hu⟩
  obtain ⟨y, hyv, hy, h⟩ := near v (e.symm (c v)) (fun h => hv (by simp [← h]))
  have hcy : c y = c v := by rw [← hu y hyv]; simp [hy]
  rcases h with h | ⟨z, h1, h2⟩
  · exact hp _ _ h hcy.symm
  · have h3 := hh z
    rw [min_eq_left (degree_le z)] at h3
    have h4 : ((Gr m).neighborFinset z).image c = (((Gr m).neighborFinset z).erase v).image c := by
      apply Subset.antisymm
      · intro q hq
        obtain ⟨w, hw, rfl⟩ := mem_image.1 hq
        by_cases hwv : w = v
        · subst hwv
          exact mem_image.2 ⟨y, mem_erase.2 ⟨hyv, by simpa using h2⟩, hcy⟩
        · exact mem_image_of_mem _ (mem_erase.2 ⟨hwv, hw⟩)
      · exact image_subset_image (erase_subset _ _)
    have h5 : v ∈ (Gr m).neighborFinset z := by simpa using h1
    have h6 := card_image_le (s := ((Gr m).neighborFinset z).erase v) (f := c)
    rw [← h4, card_erase_of_mem h5, SimpleGraph.card_neighborFinset_eq_degree] at h6
    have h7 : 0 < (Gr m).degree z := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]; exact card_pos.2 ⟨v, h5⟩
    omega

theorem not_connected (m : ℕ) : ¬ ReconfConnected (Gr m) (3 * (m + 3)) (2 * m + 5) := by
  rintro ⟨-, h⟩
  let e : Fin 3 × Fin (m + 3) ≃ Fin (3 * (m + 3)) := finProdFinEquiv
  let e' := (Equiv.swap ((0, 0) : Fin 3 × Fin (m + 3)) (1, 0)).trans e
  have h1 := h _ _ (hued_of_inj (r := 2 * m + 5) e e.injective) (hued_of_inj e' e'.injective)
  rcases Relation.ReflTransGen.cases_head h1 with h2 | ⟨c, h2, -⟩
  · have := e.injective (congrFun h2 ((0, 0) : V m))
    have h3 : col ((0, 0) : V m) = (0, 0) := rfl
    rw [h3] at this
    change _ = Equiv.swap ((0, 0) : Fin 3 × Fin (m + 3)) (1, 0) (0, 0) at this
    rw [Equiv.swap_apply_left] at this
    exact absurd (congrArg Prod.fst this) (by simp)
  · exact frozen e c h2

/-! ## No `K₄`-minor -/

lemma has_nbr {V : Type} {G : SimpleGraph V} {B : Set V} (h : (G.induce B).Connected) {x y : V}
    (hx : x ∈ B) (hy : y ∈ B) (hxy : x ≠ y) : ∃ z ∈ B, G.Adj x z := by
  obtain ⟨w⟩ := h.preconnected ⟨x, hx⟩ ⟨y, hy⟩
  cases w with
  | nil => exact absurd rfl hxy
  | cons h _ => exact ⟨_, Subtype.property _, h⟩

/-- `{a, b} = {i, j}` -/
def pr (i j a b : Fin 5) : Bool := (a == i && b == j) || (a == j && b == i)

/-- six labels around a cycle cannot realize all six pairs from `{0, 1, 2, 3}` as consecutive labels
(`4` stands for no label) -/
lemma cyc : ∀ a b c d e f : Fin 5, ¬ ∀ i j : Fin 5, i < j → j < 4 →
    (pr i j a b || pr i j b c || pr i j c d || pr i j d e || pr i j e f || pr i j f a) = true := by
  decide +kernel

theorem minorFree (m : ℕ) : K4MinorFree (Gr m) := by
  classical
  rintro ⟨B, hB, hd, hadj⟩
  have disj : ∀ {i j x}, x ∈ B i → x ∈ B j → i = j := fun {i j x} h1 h2 => by
    by_contra h; exact Set.disjoint_left.1 (hd i j h) h1 h2
  have mid : ∀ {x y : V m}, hc (cls x) = none → (Gr m).Adj x y →
      ∃ h, y = hub h ∧ (h = x.1 ∨ h = x.1 + 1) := fun {x y} hx hxy => by
    obtain ⟨h, h1, h2⟩ := (by decide +kernel : ∀ x y, hc x = none → A x y = true →
        ∃ h, hc y = some h ∧ (h = x.1 ∨ h = x.1 + 1)) _ _ hx hxy
    exact ⟨h, eq_hub h1, h2⟩
  -- every branch set contains a hub
  have hasHub : ∀ i, ∃ h, hub h ∈ B i := by
    intro i
    by_contra hno
    push Not at hno
    obtain ⟨⟨x, hx⟩⟩ := (hB i).nonempty
    have hx0 : hc (cls x) = none := by
      rcases h : hc (cls x) with _ | h'
      · rfl
      · exact absurd (eq_hub h ▸ hx) (hno h')
    have honly : ∀ y ∈ B i, y = x := by
      intro y hy
      by_contra hne
      obtain ⟨z, hz, h⟩ := has_nbr (hB i) hx hy (Ne.symm hne)
      obtain ⟨h', rfl, -⟩ := mid hx0 h
      exact hno h' hz
    have h1 : ∀ j, j ≠ i → hub x.1 ∈ B j ∨ hub (x.1 + 1) ∈ B j := by
      intro j hj
      obtain ⟨u, hu, w, hw, h⟩ := hadj i j hj.symm
      rw [honly u hu] at h
      obtain ⟨h', rfl, rfl | rfl⟩ := mid hx0 h
      · exact .inl hw
      · exact .inr hw
    obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := (by decide : ∀ i : Fin 4, ∃ a b c : Fin 4,
      a ≠ i ∧ b ≠ i ∧ c ≠ i ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c) i
    rcases h1 a ha with h2 | h2 <;> rcases h1 b hb with h3 | h3 <;> rcases h1 c hc with h4 | h4 <;>
      first | exact hab (disj h2 h3) | exact hac (disj h2 h4) | exact hbc (disj h3 h4)
  -- branch sets joined by an edge contain consecutive hubs
  have cons : ∀ i j, i ≠ j → ∃ h, (hub h ∈ B i ∧ hub (h + 1) ∈ B j) ∨ (hub h ∈ B j ∧ hub (h + 1) ∈ B i) := by
    -- a vertex of degree 2 in `B i` next to a hub in `B j`
    have one : ∀ i j x y, i ≠ j → x ∈ B i → y ∈ B j → (Gr m).Adj x y → hc (cls x) = none →
        ∃ h, (hub h ∈ B i ∧ hub (h + 1) ∈ B j) ∨ (hub h ∈ B j ∧ hub (h + 1) ∈ B i) := by
      intro i j x y hij hx hy h hx0
      obtain ⟨g, hg⟩ := hasHub i
      have hxg : x ≠ hub g := by
        intro h'
        rw [h', cls_hub] at hx0
        exact (by decide +kernel : ∀ g, hc (hb g) ≠ none) g hx0
      obtain ⟨z, hz, h2⟩ := has_nbr (hB i) hx hg hxg
      obtain ⟨p, rfl, hp⟩ := mid hx0 h
      obtain ⟨q, rfl, hq⟩ := mid hx0 h2
      rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
      · exact absurd (disj hz hy) hij
      · exact ⟨_, .inr ⟨hy, hz⟩⟩
      · exact ⟨_, .inl ⟨hz, hy⟩⟩
      · exact absurd (disj hz hy) hij
    intro i j hij
    obtain ⟨x, hx, y, hy, h⟩ := hadj i j hij
    rcases hx0 : hc (cls x) with _ | p
    · exact one i j x y hij hx hy h hx0
    rcases hy0 : hc (cls y) with _ | q
    · obtain ⟨g, hg⟩ := one j i y x hij.symm hy hx h.symm hy0
      exact ⟨g, hg.symm⟩
    · have := (by decide +kernel : ∀ x y p q, hc x = some p → hc y = some q → A x y = true →
        q = p + 1 ∨ p = q + 1) _ _ _ _ hx0 hy0 h
      rw [eq_hub hx0] at hx; rw [eq_hub hy0] at hy
      rcases this with rfl | rfl
      · exact ⟨_, .inl ⟨hx, hy⟩⟩
      · exact ⟨_, .inr ⟨hy, hx⟩⟩
  let l : Fin 6 → Fin 5 := fun h => if H : ∃ i, hub h ∈ B i then (Classical.choose H).castSucc else 4
  have hl : ∀ {h i}, hub h ∈ B i → l h = i.castSucc := fun {h i} hi => by
    have H : ∃ i, hub h ∈ B i := ⟨i, hi⟩
    simp only [l, dite_eq_left H]
    rw [disj (Classical.choose_spec H) hi]
  refine cyc (l 0) (l 1) (l 2) (l 3) (l 4) (l 5) fun i j hij hj => ?_
  obtain ⟨h, h'⟩ := cons ⟨i, by omega⟩ ⟨j, by omega⟩ (by intro h; simp only [Fin.mk.injEq] at h; omega)
  have h2 : pr i j (l h) (l (h + 1)) = true := by
    rcases h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have e1 : l h = i := (hl h1).trans (Fin.ext rfl)
      have e2 : l (h + 1) = j := (hl h2).trans (Fin.ext rfl)
      simp [pr, e1, e2]
    · have e1 : l h = j := (hl h1).trans (Fin.ext rfl)
      have e2 : l (h + 1) = i := (hl h2).trans (Fin.ext rfl)
      simp [pr, e1, e2]
  simp only [Bool.or_eq_true]
  fin_cases h
  · exact .inl (.inl (.inl (.inl (.inl h2))))
  · exact .inl (.inl (.inl (.inl (.inr h2))))
  · exact .inl (.inl (.inl (.inr h2)))
  · exact .inl (.inl (.inr h2))
  · exact .inl (.inr h2)
  · exact .inr h2

/-- **The answer to problem (1) is no.** For every odd `r ≥ 5` and every `K` such that the
`(k, r)`-colourings of all `K₄`-minor-free graphs have a nonempty connected reconfiguration graph for
all `k ≥ K`, we have `K ≥ ⌊3r/2⌋ + 3`; that is, `m_r ≥ ⌊3r/2⌋ + 3`. -/
theorem lower_bound (r : ℕ) (hr : 5 ≤ r) (hodd : Odd r) (K : ℕ)
    (hK : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      K4MinorFree G → ∀ k ≥ K, ReconfConnected G k r) : 3 * r / 2 + 3 ≤ K := by
  obtain ⟨n, rfl⟩ := hodd
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  by_contra h
  exact not_connected m (hK (V m) (Gr m) (minorFree m) (3 * (m + 3)) (by omega))

end Hued

#print axioms Hued.lower_bound
