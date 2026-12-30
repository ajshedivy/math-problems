import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic

/-!
# Question 5.5 of "On permutation polytopes": the answer is yes

Source: B. Baumeister, C. Haase, B. Nill, A. Paffenholz, *On permutation polytopes*, Adv. Math. 222
(2009), arXiv:0709.1615, Question 5.5: is there a centrally symmetric face of a permutation polytope
that is not composable as products or free sums of lower dimensional centrally symmetric faces of
permutation polytopes?

Example: the 6-dimensional demicube, the permutation polytope of the group of even flips of six pairs
of points. It is centrally symmetric, and not combinatorially a product or a free sum of any two
polytopes of positive dimension. A polytope is a face of itself.
-/

open Finset

namespace Demicube

section comb
variable {Ω : Type} [Fintype Ω]

/-- the permutation matrix of `g` -/
def mat [DecidableEq Ω] (g : Equiv.Perm Ω) : Ω → Ω → ℝ := fun i j => if g i = j then 1 else 0

/-- `P(G)` is centrally symmetric -/
def CentrallySymmetric [DecidableEq Ω] (G : Subgroup (Equiv.Perm Ω)) : Prop :=
  ∃ z : Ω → Ω → ℝ, ∀ g ∈ G, ∃ g' ∈ G, mat g + mat g' = (2 : ℝ) • z

/-- The value of the linear functional with coefficients `c` at the permutation matrix of `g`. -/
def val (c : Ω → Ω → ℝ) (g : Equiv.Perm Ω) : ℝ := ∑ i, c i (g i)

/-- `S` is the vertex set of a face of the permutation polytope `P(G)`: the vertices at which some
valid linear inequality is tight. -/
def IsFace (G : Subgroup (Equiv.Perm Ω)) (S : Set (Equiv.Perm Ω)) : Prop :=
  ∃ (c : Ω → Ω → ℝ) (M : ℝ), (∀ g ∈ G, val c g ≤ M) ∧ S = {g | g ∈ G ∧ val c g = M}

/-- `P(G)` and `P(G')` are combinatorially equivalent: a bijection of the vertices preserves faces. -/
def CombEquiv {Ω' : Type} [Fintype Ω'] (G : Subgroup (Equiv.Perm Ω))
    (G' : Subgroup (Equiv.Perm Ω')) : Prop :=
  ∃ φ : G ≃ G', ∀ A : Set G, IsFace G (Subtype.val '' A) ↔ IsFace G' (Subtype.val '' (φ '' A))

/-- `k` agrees at every point with `g` or `h` -/
def Btw (g h k : Equiv.Perm Ω) : Prop := ∀ p, k p = g p ∨ k p = h p

lemma whole (G : Subgroup (Equiv.Perm Ω)) (P : Ω → Ω → Prop) :
    IsFace G {g | g ∈ G ∧ ∀ i, P i (g i)} := by
  classical
  refine ⟨fun i j => if P i j then 0 else -1, 0, ?_, ?_⟩
  · exact fun g _ => sum_nonpos fun i _ => by dsimp only; split_ifs <;> norm_num
  · ext g
    simp only [Set.mem_ofPred_eq, val]
    refine and_congr_right fun _ => ?_
    rw [sum_eq_zero_iff_of_nonpos fun i _ => by split_ifs <;> norm_num]
    constructor
    · intro h i _; rw [ite_eq_left (h i)]
    · intro h i
      by_contra h3
      have := h i (mem_univ _)
      rw [ite_eq_right h3] at this; norm_num at this

lemma opp_apply {x y v : Equiv.Perm Ω} (h : Btw x y v) (i) :
    (v i = x i ∧ (x * v⁻¹ * y) i = y i) ∨ (v i = y i ∧ (x * v⁻¹ * y) i = x i) := by
  by_cases h1 : v i = y i
  · exact .inr ⟨h1, by simp [Equiv.Perm.mul_apply, ← h1]⟩
  · have h2 := (h i).resolve_right h1
    refine .inl ⟨h2, ?_⟩
    simp only [Equiv.Perm.mul_apply]
    have hp : v (v⁻¹ (y i)) = y i := by simp
    rcases h (v⁻¹ (y i)) with h3 | h3
    · rw [← h3, hp]
    · rw [hp] at h3
      have h4 := y.injective h3
      exact absurd (by rw [← hp, ← h4]) h1

/-- the smallest face containing `g` and `h` consists of the `k` in `G` between them -/
lemma btw_iff {G : Subgroup (Equiv.Perm Ω)} {g h k : Equiv.Perm Ω} (hg : g ∈ G) (hh : h ∈ G)
    (hk : k ∈ G) : Btw g h k ↔ ∀ S, IsFace G S → g ∈ S → h ∈ S → k ∈ S := by
  constructor
  · rintro hb S ⟨c, M, hM, rfl⟩ ⟨-, h1⟩ ⟨-, h2⟩
    have h3 : val c k + val c (g * k⁻¹ * h) = val c g + val c h := by
      simp only [val, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rcases opp_apply hb i with ⟨h4, h5⟩ | ⟨h4, h5⟩ <;> rw [h4, h5]
      ring
    have h4 := hM _ hk
    have h5 := hM _ (G.mul_mem (G.mul_mem hg (G.inv_mem hk)) hh)
    exact ⟨hk, by linarith⟩
  · intro H
    exact (H _ (whole G fun p q => q = g p ∨ q = h p) ⟨hg, fun _ => .inl rfl⟩ ⟨hh, fun _ => .inr rfl⟩).2


/-- `P(G)` is combinatorially a product of two polytopes with at least two vertices each: the vertices
are the pairs `(i, j)` and the nonempty faces are the products of faces. `FI`, `FJ` say which sets of
vertices are faces of the factors. -/
def IsProduct (G : Subgroup (Equiv.Perm Ω)) : Prop :=
  ∃ (I J : Type) (_ : Nontrivial I) (_ : Nontrivial J) (FI : Set I → Prop) (FJ : Set J → Prop)
    (φ : G ≃ I × J), ∀ A : Set G, A.Nonempty →
      (IsFace G (Subtype.val '' A) ↔ ∃ S T, FI S ∧ FJ T ∧ φ '' A = S ×ˢ T)

/-- `P(G)` is combinatorially a free sum of two polytopes with at least two vertices each: the vertices
are those of the two parts, and the proper faces are the unions of a proper face of each part. -/
def IsFreeSum (G : Subgroup (Equiv.Perm Ω)) : Prop :=
  ∃ (I J : Type) (_ : Nontrivial I) (_ : Nontrivial J) (FI : Set I → Prop) (FJ : Set J → Prop)
    (φ : G ≃ I ⊕ J), (∀ i, FI {i}) ∧ (∀ j, FJ {j}) ∧ ∀ A : Set G, A ≠ Set.univ →
      (IsFace G (Subtype.val '' A) ↔ ∃ S T, FI S ∧ S ≠ Set.univ ∧ FJ T ∧ T ≠ Set.univ ∧
        φ '' A = Sum.inl '' S ∪ Sum.inr '' T)

end comb

/-! ### The group -/

abbrev W := Fin 6 → ZMod 2

/-- flip the pairs `i` with `x i = 1` -/
def fl (x : W) : Equiv.Perm (Fin 6 × ZMod 2) where
  toFun p := (p.1, p.2 + x p.1)
  invFun p := (p.1, p.2 - x p.1)
  left_inv p := by simp
  right_inv p := by simp

lemma fl_apply (x : W) (p) : fl x p = (p.1, p.2 + x p.1) := rfl
lemma fl_inj : Function.Injective fl := by
  intro x y h; ext1 i
  have := congrArg Prod.snd (congrArg (fun g => g (i, (0 : ZMod 2))) h)
  simpa [fl_apply] using this

/-- the even flips -/
def E : Subgroup (Equiv.Perm (Fin 6 × ZMod 2)) where
  carrier := {g | ∃ x : W, ∑ i, x i = 0 ∧ g = fl x}
  one_mem' := ⟨0, by simp, by ext p <;> simp [fl_apply]⟩
  mul_mem' := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    refine ⟨x + y, by simp [sum_add_distrib, hx, hy], ?_⟩
    ext p <;> simp [fl_apply, Equiv.Perm.mul_apply, add_assoc, add_comm (x _)]
  inv_mem' := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨-x, by simp [hx], ?_⟩
    rw [inv_eq_iff_mul_eq_one]
    ext p
    · simp [fl_apply, Equiv.Perm.mul_apply]
    · simpa [fl_apply, Equiv.Perm.mul_apply] using (by decide : ∀ a b : ZMod 2, a + b + b = a) _ _

/-- weight -/
def wt (x : W) : ℕ := (univ.filter fun i => x i ≠ 0).card

/-- the element of the group given by an even word -/
def el (x : W) (h : ∑ i, x i = 0) : E := ⟨fl x, x, h, rfl⟩

lemma btw_fl (x y z : W) : Btw (fl x) (fl y) (fl z) ↔ ∀ i, z i = x i ∨ z i = y i := by
  constructor
  · intro h i; simpa [fl_apply] using h (i, 0)
  · rintro h ⟨i, c⟩; simpa [fl_apply] using h i

/-- words at distance 2 are joined by an edge -/
lemma edge {x y : W} (hx : ∑ i, x i = 0) (hy : ∑ i, y i = 0) (h : wt (y - x) = 2) :
    IsFace E (Subtype.val '' ({el x hx, el y hy} : Set E)) := by
  have key : ∀ d u : W, wt d = 2 → ∑ i, u i = 0 → (∀ i, u i = 0 ∨ u i = d i) → u = 0 ∨ u = d := by
    decide +kernel
  have h2 := whole E fun p q => q = fl x p ∨ q = fl y p
  convert h2 using 1
  ext g; constructor
  · rintro ⟨_, rfl | rfl, rfl⟩
    · exact ⟨(el x hx).2, fun _ => .inl rfl⟩
    · exact ⟨(el y hy).2, fun _ => .inr rfl⟩
  · rintro ⟨⟨z, hz, rfl⟩, h3⟩
    have h4 := (btw_fl x y z).1 h3
    rcases key (y - x) (z - x) h (by simp [hz, hx]) (fun i => by
      rcases h4 i with h | h <;> simp [h]) with h5 | h5
    · exact ⟨el x hx, .inl rfl, by rw [sub_eq_zero.1 h5]; rfl⟩
    · exact ⟨el y hy, .inr rfl, by rw [sub_left_inj.1 h5]; rfl⟩

/-- words at distance 4 are not joined by an edge -/
lemma not_edge {x y : W} (hx : ∑ i, x i = 0) (hy : ∑ i, y i = 0) (h : wt (y - x) = 4) :
    ¬ IsFace E (Subtype.val '' ({el x hx, el y hy} : Set E)) := by
  intro hF
  obtain ⟨u, hu, h1, h2, h3⟩ := (by decide +kernel : ∀ d : W, wt d = 4 → ∃ u : W, ∑ i, u i = 0 ∧
    (∀ i, u i = 0 ∨ u i = d i) ∧ u ≠ 0 ∧ u ≠ d) _ h
  have hz : ∑ i, (u + x) i = 0 := by simp [sum_add_distrib, hu, hx]
  have hb : Btw (fl x) (fl y) (fl (u + x)) := (btw_fl _ _ _).2 fun i => by
    rcases h1 i with h | h
    · left; simp [h]
    · right; simp [h]
  obtain ⟨g, hg, h4⟩ := (btw_iff (el x hx).2 (el y hy).2 (el _ hz).2).1 hb _ hF
    ⟨_, .inl rfl, rfl⟩ ⟨_, .inr rfl, rfl⟩
  rcases hg with rfl | rfl
  · exact h2 (by simpa using fl_inj h4)
  · exact h3 (by rw [eq_sub_iff_add_eq]; exact (fl_inj h4).symm)

lemma surj (g : E) : ∃ x hx, g = el x hx := by
  obtain ⟨_, x, hx, rfl⟩ := g; exact ⟨x, hx, rfl⟩

theorem symmetric : CentrallySymmetric E := by
  refine ⟨fun p q => if p.1 = q.1 then 1 / 2 else 0, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨fl (x + 1), ⟨x + 1, by simp [sum_add_distrib, hx]; decide, rfl⟩, ?_⟩
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [Pi.add_apply, mat, fl_apply, Pi.smul_apply, smul_eq_mul, Prod.mk.injEq, Pi.one_apply]
  by_cases hij : i = j
  · subst hij
    have : ∀ a b c : ZMod 2, (a + c = b ∧ ¬ a + (c + 1) = b) ∨ (¬ a + c = b ∧ a + (c + 1) = b) := by decide
    rcases this a b (x i) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
  · simp [hij]

theorem not_freeSum : ¬ IsFreeSum E := by
  rintro ⟨I, J, _, _, FI, FJ, φ, hI, hJ, hF⟩
  -- words at distance 4 lie in the same part
  have cross : ∀ g h : E, (φ g).isLeft = true → (φ h).isLeft = false →
      IsFace E (Subtype.val '' ({g, h} : Set E)) := by
    intro g h hg hh
    obtain ⟨i, hi⟩ := Sum.isLeft_iff.1 hg
    obtain ⟨j, hj⟩ := Sum.isRight_iff.1 (by rw [← Sum.not_isLeft, hh]; simp)
    obtain ⟨i', hi'⟩ := exists_ne i
    refine (hF _ fun hu => ?_).2 ⟨{i}, {j}, hI i, Set.singleton_ne_univ i, hJ j,
      Set.singleton_ne_univ j, ?_⟩
    · have : φ.symm (.inl i') ∈ ({g, h} : Set E) := by rw [hu]; trivial
      rcases this with h1 | h1
      · rw [← h1, Equiv.apply_symm_apply] at hi; exact hi' (Sum.inl_injective hi)
      · rw [← h1, Equiv.apply_symm_apply] at hj; simp at hj
    · rw [Set.image_pair, hi, hj, Set.image_singleton, Set.image_singleton]; rfl
  have step : ∀ x y hx hy, wt (y - x) = 4 → (φ (el x hx)).isLeft = (φ (el y hy)).isLeft := by
    intro x y hx hy h
    rcases h1 : (φ (el x hx)).isLeft <;> rcases h2 : (φ (el y hy)).isLeft
    · rfl
    · exact absurd (by rw [Set.pair_comm]; exact cross _ _ h2 h1) (not_edge hx hy h)
    · exact absurd (cross _ _ h1 h2) (not_edge hx hy h)
    · rfl
  have step2 : ∀ x y hx hy, wt (y - x) = 4 ∨ wt (y - x) = 2 ∨ y - x = 0 →
      (φ (el x hx)).isLeft = (φ (el y hy)).isLeft := by
    rintro x y hx hy (h | h | h)
    · exact step x y hx hy h
    · obtain ⟨u, hu, h1, h2⟩ := (by decide +kernel : ∀ d : W, wt d = 2 → ∃ u : W, ∑ i, u i = 0 ∧
        wt u = 4 ∧ wt (d - u) = 4) _ h
      have hz : ∑ i, (u + x) i = 0 := by simp [sum_add_distrib, hu, hx]
      exact (step x (u + x) hx hz (by simpa using h1)).trans
        (step _ y hz hy (by rw [add_comm, ← sub_sub]; exact h2))
    · have := sub_eq_zero.1 h; subst this; rfl
  have all : ∀ g : E, (φ g).isLeft = (φ (el 0 (by simp))).isLeft := by
    intro g
    obtain ⟨x, hx, rfl⟩ := surj g
    obtain ⟨u, hu, h1, h2⟩ := (by decide +kernel : ∀ d : W, ∑ i, d i = 0 → ∃ u : W, ∑ i, u i = 0 ∧
        (wt u = 4 ∨ wt u = 2 ∨ u = 0) ∧ (wt (d - u) = 4 ∨ wt (d - u) = 2 ∨ d - u = 0)) x hx
    exact ((step2 0 u _ hu (by simpa using h1)).trans (step2 u x hu hx h2)).symm
  obtain ⟨i⟩ := (inferInstance : Nonempty I)
  obtain ⟨j⟩ := (inferInstance : Nonempty J)
  have h1 := all (φ.symm (.inl i))
  have h2 := all (φ.symm (.inr j))
  rw [← h2] at h1; simp at h1

theorem not_product : ¬ IsProduct E := by
  rintro ⟨I, J, hI, hJ, FI, FJ, φ, hF⟩
  -- the ends of an edge share a coordinate
  have share : ∀ x y hx hy, wt (y - x) = 2 →
      (φ (el x hx)).1 = (φ (el y hy)).1 ∨ (φ (el x hx)).2 = (φ (el y hy)).2 := by
    intro x y hx hy h
    by_contra hno
    push Not at hno
    obtain ⟨S, T, -, -, h1⟩ := (hF _ ⟨_, Set.mem_insert _ _⟩).1 (edge hx hy h)
    rw [Set.image_pair] at h1
    have a : φ (el x hx) ∈ S ×ˢ T := by rw [← h1]; exact .inl rfl
    have b : φ (el y hy) ∈ S ×ˢ T := by rw [← h1]; exact .inr rfl
    have c : ((φ (el x hx)).1, (φ (el y hy)).2) ∈ S ×ˢ T := ⟨a.1, b.2⟩
    rw [← h1] at c
    rcases c with c | c
    · exact hno.2 (congrArg Prod.snd c).symm
    · have c' : ((φ (el x hx)).1, (φ (el y hy)).2) = φ (el y hy) := c
      have c'' := congrArg Prod.fst c'
      exact hno.1 c''
  have inj : ∀ x y hx hy, wt (y - x) = 2 →
      ¬ ((φ (el x hx)).1 = (φ (el y hy)).1 ∧ (φ (el x hx)).2 = (φ (el y hy)).2) := by
    intro x y hx hy h h1
    have h2 := congrArg Subtype.val (φ.injective (Prod.ext h1.1 h1.2))
    have h3 := fl_inj h2
    subst h3
    rw [sub_self] at h; revert h; decide
  -- at each vertex all edges keep the first coordinate, or all keep the second
  have loc : ∀ x hx, (∀ y hy, wt (y - x) = 2 → (φ (el x hx)).1 = (φ (el y hy)).1) ∨
      (∀ y hy, wt (y - x) = 2 → (φ (el x hx)).2 = (φ (el y hy)).2) := by
    intro x hx
    by_contra hno
    push Not at hno
    obtain ⟨⟨y, hy, y2, y1⟩, z, hz, z2, z1⟩ := hno
    have ys := (share x y hx hy y2).resolve_left y1
    have zf := (share x z hx hz z2).resolve_right z1
    have tri : ∀ p q hp hq, wt (q - p) = 2 → ¬ ((φ (el p hp)).1 ≠ (φ (el x hx)).1 ∧
        (φ (el p hp)).2 = (φ (el x hx)).2 ∧ (φ (el q hq)).1 = (φ (el x hx)).1 ∧
        (φ (el q hq)).2 ≠ (φ (el x hx)).2) := by
      rintro p q hp hq h ⟨h1, h2, h3, h4⟩
      rcases share p q hp hq h with h5 | h5
      · exact h1 (h5.trans h3)
      · exact h4 (h5.symm.trans h2)
    obtain ⟨u, hu, u0, u1, u2⟩ := (by decide +kernel : ∀ a b : W, wt a = 2 → wt b = 2 → ∃ u : W,
      ∑ i, u i = 0 ∧ wt u = 2 ∧ (wt (u - a) = 2 ∨ u = a) ∧ (wt (b - u) = 2 ∨ u = b)) _ _ y2 z2
    have hw : ∑ i, (u + x) i = 0 := by simp [sum_add_distrib, hu, hx]
    have w2 : wt (u + x - x) = 2 := by simpa using u0
    have e1 : u + x - y = u - (y - x) := by abel
    have e2 : z - (u + x) = z - x - u := by abel
    rcases share x (u + x) hx hw w2 with h | h
    · have h' : (φ (el x hx)).2 ≠ (φ (el _ hw)).2 := fun h' => inj _ _ hx hw w2 ⟨h, h'⟩
      rcases u1 with h1 | h1
      · exact tri y (u + x) hy hw (by rw [e1]; exact h1) ⟨Ne.symm y1, ys.symm, h.symm, Ne.symm h'⟩
      · have : u + x = y := by rw [h1]; abel
        subst this; exact y1 h
    · have h' : (φ (el x hx)).1 ≠ (φ (el _ hw)).1 := fun h' => inj _ _ hx hw w2 ⟨h', h⟩
      rcases u2 with h1 | h1
      · exact tri (u + x) z hw hz (by rw [e2]; exact h1) ⟨Ne.symm h', h.symm, zf.symm, Ne.symm z1⟩
      · have : u + x = z := by rw [h1]; abel
        subst this; exact z1 h
  have symm2 : ∀ a b : W, wt (a - b) = wt (b - a) := by
    intro a b
    unfold wt
    congr 1; ext i
    simp only [mem_filter, mem_univ, true_and, Pi.sub_apply, ne_eq, sub_eq_zero]
    exact not_congr eq_comm
  -- so one coordinate is constant
  have conn : ∀ (C : ∀ x : W, ∑ i, x i = 0 → Prop), (∀ x y hx hy, wt (y - x) = 2 → C x hx → C y hy) →
      C 0 (by simp) → ∀ x hx, C x hx := by
    intro C hC h0 x hx
    have one : ∀ a b ha hb, wt (b - a) = 2 ∨ b - a = 0 → C a ha → C b hb := by
      rintro a b ha hb (h | h) h1
      · exact hC a b ha hb h h1
      · have := sub_eq_zero.1 h; subst this; exact h1
    obtain ⟨u, hu, h1, h2⟩ := (by decide +kernel : ∀ d : W, ∑ i, d i = 0 → ∃ u : W, ∑ i, u i = 0 ∧
        (wt u = 2 ∨ u = 0) ∧ wt (d - u) ≤ 4) x hx
    have hs : ∑ i, (x - u) i = 0 := by simp [hx, hu]
    obtain ⟨v, hv, h3, h4⟩ := (by decide +kernel : ∀ d : W, ∑ i, d i = 0 → wt d ≤ 4 → ∃ u : W,
        ∑ i, u i = 0 ∧ (wt u = 2 ∨ u = 0) ∧ (wt (d - u) = 2 ∨ d - u = 0)) _ hs h2
    have hw : ∑ i, (v + u) i = 0 := by simp [sum_add_distrib, hu, hv]
    refine one (v + u) x hw hx (by rw [add_comm, ← sub_sub]; exact h4) ?_
    refine one u (v + u) hu hw (by simpa using h3) ?_
    exact one 0 u _ hu (by simpa using h1) h0
  rcases loc 0 (by simp) with h0 | h0
  · have h1 := conn (fun x hx => (∀ y hy, wt (y - x) = 2 → (φ (el x hx)).1 = (φ (el y hy)).1) ∧
      (φ (el x hx)).1 = (φ (el 0 (by simp))).1) (by
        rintro x y hx hy h ⟨h1, h2⟩
        have h3 := h1 y hy h
        refine ⟨(loc y hy).resolve_right fun h4 => ?_, h3.symm.trans h2⟩
        exact inj x y hx hy h ⟨h3, (h4 x hx (by rw [symm2]; exact h)).symm⟩) ⟨h0, rfl⟩
    obtain ⟨i, i', hii⟩ := exists_pair_ne I
    obtain ⟨j⟩ := (inferInstance : Nonempty J)
    obtain ⟨x, hx, e⟩ := surj (φ.symm (i, j)); obtain ⟨x', hx', e'⟩ := surj (φ.symm (i', j))
    have a := (h1 x hx).2; have b := (h1 x' hx').2
    rw [← e, Equiv.apply_symm_apply] at a; rw [← e', Equiv.apply_symm_apply] at b
    exact hii (a.trans b.symm)
  · have h1 := conn (fun x hx => (∀ y hy, wt (y - x) = 2 → (φ (el x hx)).2 = (φ (el y hy)).2) ∧
      (φ (el x hx)).2 = (φ (el 0 (by simp))).2) (by
        rintro x y hx hy h ⟨h1, h2⟩
        have h3 := h1 y hy h
        refine ⟨(loc y hy).resolve_left fun h4 => ?_, h3.symm.trans h2⟩
        exact inj x y hx hy h ⟨(h4 x hx (by rw [symm2]; exact h)).symm, h3⟩) ⟨h0, rfl⟩
    obtain ⟨j, j', hjj⟩ := exists_pair_ne J
    obtain ⟨i⟩ := (inferInstance : Nonempty I)
    obtain ⟨x, hx, e⟩ := surj (φ.symm (i, j)); obtain ⟨x', hx', e'⟩ := surj (φ.symm (i, j'))
    have a := (h1 x hx).2; have b := (h1 x' hx').2
    rw [← e, Equiv.apply_symm_apply] at a; rw [← e', Equiv.apply_symm_apply] at b
    exact hjj (a.trans b.symm)

/-- **The answer to Question 5.5 is yes.** -/
theorem question_5_5 : CentrallySymmetric E ∧ ¬ IsProduct E ∧ ¬ IsFreeSum E :=
  ⟨symmetric, not_product, not_freeSum⟩

end Demicube

#print axioms Demicube.question_5_5
