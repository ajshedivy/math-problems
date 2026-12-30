import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic

/-!
# The "only if" half of Conjecture 5.7 of "On permutation polytopes" is true

Source: B. Baumeister, C. Haase, B. Nill, A. Paffenholz, *On permutation polytopes*, Adv. Math. 222
(2009), arXiv:0709.1615, Conjecture 5.7: "Let F be a face of a permutation polytope. Then the wedge
over a face F' of F can be combinatorially realized as a face of a permutation polytope, if (or only
if) the complement of F' in F is a face of F."

If the wedge over `F'` is combinatorially a face of a permutation polytope then the vertices of `F`
outside `F'` form a face of `F`. `F` can be any polytope; it need not be a face of a permutation
polytope. The "if" half is false, see `Wedge57.lean`.
-/

open Finset

namespace WedgeOnlyIf

variable {n : ℕ}

/-- The value of the linear functional with coefficient matrix `c` at the permutation matrix of `g`. -/
def val (c : Fin n → Fin n → ℝ) (g : Equiv.Perm (Fin n)) : ℝ := ∑ i, c i (g i)

/-- `S` is the vertex set of a face (possibly empty or everything) of the permutation polytope `P(G)`:
the vertices at which some valid linear inequality is tight. -/
def IsFace (G : Subgroup (Equiv.Perm (Fin n))) (S : Set (Equiv.Perm (Fin n))) : Prop :=
  ∃ (c : Fin n → Fin n → ℝ) (M : ℝ), (∀ g ∈ G, val c g ≤ M) ∧ S = {g | g ∈ G ∧ val c g = M}

/-- If `{y, z}` is an edge and `x` agrees at every point with `y` or `z`, then `x` is `y` or `z`. -/
lemma edge {G : Subgroup (Equiv.Perm (Fin n))} {x y z : Equiv.Perm (Fin n)} (hx : x ∈ G)
    (hy : y ∈ G) (hz : z ∈ G) (hE : IsFace G {y, z}) (h : ∀ i, x i = y i ∨ x i = z i) :
    x = y ∨ x = z := by
  obtain ⟨c, M, hM, hS⟩ := hE
  have vy : val c y = M := (hS ▸ (by simp : y ∈ ({y, z} : Set _)) : y ∈ {g | _}).2
  have vz : val c z = M := (hS ▸ (by simp : z ∈ ({y, z} : Set _)) : z ∈ {g | _}).2
  have hx' : y * x⁻¹ * z ∈ G := G.mul_mem (G.mul_mem hy (G.inv_mem hx)) hz
  have key : ∀ i, c i (x i) + c i ((y * x⁻¹ * z) i) = c i (y i) + c i (z i) := by
    intro i
    by_cases h1 : x i = z i
    · have : (y * x⁻¹ * z) i = y i := by simp [Equiv.Perm.mul_apply, ← h1]
      rw [this, h1, add_comm]
    · have h2 := (h i).resolve_right h1
      have : (y * x⁻¹ * z) i = z i := by
        simp only [Equiv.Perm.mul_apply]
        have hp : x (x⁻¹ (z i)) = z i := by simp
        rcases h (x⁻¹ (z i)) with h3 | h3
        · rw [← h3, hp]
        · rw [hp] at h3
          have h4 := z.injective h3
          exact absurd (by rw [← hp, ← h4]) h1
      rw [this, h2]
  have hsum : val c x + val c (y * x⁻¹ * z) = val c y + val c z := by
    simp only [val, ← sum_add_distrib]; exact sum_congr rfl fun i _ => key i
  have := hM _ hx'
  have := hM _ hx
  have hxS : x ∈ ({y, z} : Set (Equiv.Perm (Fin n))) := by
    rw [hS]; exact ⟨hx, by linarith⟩
  simpa using hxS

/-- the coordinate `(i, j)` as a functional -/
def co (i j : Fin n) : Fin n → Fin n → ℝ := fun a b => if a = i ∧ b = j then 1 else 0
lemma val_co (i j : Fin n) (g : Equiv.Perm (Fin n)) : val (co i j) g = if g i = j then 1 else 0 := by
  rw [val, sum_eq_single i]
  · simp [co]
  · intro b _ hb; simp [co, hb]
  · simp
lemma val_add (c d : Fin n → Fin n → ℝ) (g) : val (fun a b => c a b + d a b) g = val c g + val d g := by
  simp [val, sum_add_distrib]
lemma val_sub (c d : Fin n → Fin n → ℝ) (g) : val (fun a b => c a b - d a b) g = val c g - val d g := by
  simp [val, sum_sub_distrib]

/-! ### Permutation matrices and linear functionals -/

/-- the permutation matrix of `g` -/
def mat (g : Equiv.Perm (Fin n)) : Fin n → Fin n → ℝ := fun i j => if g i = j then 1 else 0

/-- the linear functional with coefficient matrix `c` -/
def L (c : Fin n → Fin n → ℝ) : (Fin n → Fin n → ℝ) →ₗ[ℝ] ℝ where
  toFun x := ∑ i, ∑ j, c i j * x i j
  map_add' x y := by simp [mul_add, sum_add_distrib]
  map_smul' r x := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum, mul_left_comm]

lemma L_mat (c : Fin n → Fin n → ℝ) (g) : L c (mat g) = val c g := by
  simp [L, mat, val]

lemma exists_coeff (f : (Fin n → Fin n → ℝ) →ₗ[ℝ] ℝ) :
    ∃ c : Fin n → Fin n → ℝ, ∀ g, val c g = f (mat g) := by
  classical
  refine ⟨fun i j => f (Pi.single i (Pi.single j 1)), fun g => ?_⟩
  rw [val, ← map_sum]
  congr 1
  ext a b
  rw [Finset.sum_apply, Finset.sum_apply, sum_eq_single a]
  · simp [mat, Pi.single_apply, eq_comm]
  · intro i _ hi; simp [hi.symm]
  · simp

/-- a face of a face is a face -/
lemma face_of_face {G : Subgroup (Equiv.Perm (Fin n))} {T S : Set (Equiv.Perm (Fin n))}
    (hT : IsFace G T) (c : Fin n → Fin n → ℝ) (M : ℝ) (h1 : ∀ g ∈ T, val c g ≤ M)
    (hS : S = {g | g ∈ T ∧ val c g = M}) : IsFace G S := by
  obtain ⟨d, N, hN, hT⟩ := hT
  obtain ⟨K, hK⟩ := (Set.finite_range fun g : Equiv.Perm (Fin n) =>
    (val c g - M + 1) / (N - val d g)).bddAbove
  have e : ∀ g, val (fun a b => K * d a b + c a b) g = K * val d g + val c g := by
    intro g; simp [val, sum_add_distrib, mul_sum]
  have h2 : ∀ g ∈ G, val d g ≠ N → K * val d g + val c g < K * N + M := by
    intro g hg hne
    have h3 : 0 < N - val d g := sub_pos.2 (lt_of_le_of_ne (hN g hg) hne)
    have h4 := hK ⟨g, rfl⟩
    dsimp only at h4
    rw [div_le_iff₀ h3] at h4
    linarith
  refine ⟨fun a b => K * d a b + c a b, K * N + M, fun g hg => ?_, ?_⟩
  · rw [e]
    by_cases h : val d g = N
    · have := h1 g (by rw [hT]; exact ⟨hg, h⟩)
      rw [h]; linarith
    · exact (h2 g hg h).le
  · rw [hS]; ext g
    simp only [hT, Set.mem_ofPred_eq, e]
    constructor
    · rintro ⟨⟨hg, h⟩, h'⟩; exact ⟨hg, by rw [h, h']⟩
    · rintro ⟨hg, h⟩
      by_cases h' : val d g = N
      · exact ⟨⟨hg, h'⟩, by rw [h'] at h; linarith⟩
      · exact absurd h (h2 g hg h').ne

/-- If `v` agrees at each point with `x` or `y`, then `x v⁻¹ y` is the opposite vertex. -/
lemma opposite {x y v : Equiv.Perm (Fin n)} (h : ∀ i, v i = x i ∨ v i = y i) :
    mat v + mat (x * v⁻¹ * y) = mat x + mat y := by
  ext i j
  have : (v i = x i ∧ (x * v⁻¹ * y) i = y i) ∨ (v i = y i ∧ (x * v⁻¹ * y) i = x i) := by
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
  simp only [Pi.add_apply, mat]
  rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
  ring


lemma mat_inj {g h : Equiv.Perm (Fin n)} (e : mat g = mat h) : g = h := by
  ext i
  have := congrFun (congrFun e i) (h i)
  by_contra hne
  simp only [mat, ite_true] at this
  rw [ite_eq_right (fun h' => hne (by rw [h']))] at this
  norm_num at this

lemma between {x y v v' : Equiv.Perm (Fin n)} (h : mat v + mat v' = mat x + mat y) (i) :
    v i = x i ∨ v i = y i := by
  by_contra hno
  push Not at hno
  have := congrFun (congrFun h i) (v i)
  simp only [Pi.add_apply, mat, ite_true, ite_eq_right hno.1.symm, ite_eq_right hno.2.symm] at this
  split_ifs at this <;> norm_num at this

/-- pointwise conditions cut out a face of a face -/
lemma face_cond {G : Subgroup (Equiv.Perm (Fin n))} {T : Set (Equiv.Perm (Fin n))}
    (hT : IsFace G T) (P : Fin n → Fin n → Prop) : IsFace G {g | g ∈ T ∧ ∀ i, P i (g i)} := by
  classical
  refine face_of_face hT (fun i j => if P i j then 0 else -1) 0 ?_ ?_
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

/-! ### The wedge

A polytope is given by its finite vertex set `V` and the predicate `Face` telling which sets of
vertices are the vertex sets of faces. -/

variable {V : Type}

/-- Vertices of the wedge over `F'`: a vertex of `F'` occurs once, every other vertex twice, at the
bottom (`false`) and at the top (`true`). -/
abbrev WV (F' : Set V) := {p : V × Bool // p.1 ∈ F' → p.2 = false}

/-- The faces of the wedge over `F'`: the copy of a face `E` in the bottom facet, its copy in the top
facet, and the part of the wedge over `E`. -/
def WedgeFace (Face : Set V → Prop) (F' : Set V) (A : Set (WV F')) : Prop :=
  ∃ E, Face E ∧ (A = {p | p.1.1 ∈ E ∧ p.1.2 = false} ∨
    A = {p | p.1.1 ∈ E ∧ (p.1.2 = true ∨ p.1.1 ∈ F')} ∨ A = {p | p.1.1 ∈ E})

/-- The wedge is combinatorially equivalent to a face of the permutation polytope `P(G)`. -/
def WedgeRealizable (Face : Set V → Prop) (F' : Set V) : Prop :=
  ∃ (n : ℕ) (G : Subgroup (Equiv.Perm (Fin n))) (φ : WV F' → Equiv.Perm (Fin n)),
    Function.Injective φ ∧ ∀ A : Set (WV F'), IsFace G (φ '' A) ↔ WedgeFace Face F' A

theorem conjecture_5_7_only_if (Face : Set V → Prop) (F' : Set V) (hu : Face Set.univ)
    (hv : ∀ v, Face {v}) (hF' : F' ≠ Set.univ) (hW : WedgeRealizable Face F') : Face F'ᶜ := by
  classical
  obtain ⟨n, G, φ, hφ, hF⟩ := hW
  obtain ⟨u, hu'⟩ := (Set.ne_univ_iff_exists_notMem _).1 hF'
  let bot : V → WV F' := fun v => ⟨(v, false), fun _ => rfl⟩
  let top : ∀ v, v ∉ F' → WV F' := fun v h => ⟨(v, true), fun h' => absurd h' h⟩
  have fW : IsFace G (φ '' Set.univ) := (hF _).2 ⟨_, hu, .inr (.inr (by ext; simp))⟩
  have fB := (hF {p | p.1.2 = false}).2 ⟨_, hu, .inl (by ext; simp)⟩
  have fT := (hF {p | p.1.2 = true ∨ p.1.1 ∈ F'}).2 ⟨_, hu, .inr (.inl (by ext; simp))⟩
  obtain ⟨c, M, hM, hS⟩ := id fW
  have inG : ∀ p, φ p ∈ G ∧ val c (φ p) = M := fun p => by
    have : φ p ∈ φ '' Set.univ := ⟨p, trivial, rfl⟩
    rwa [hS] at this
  have onW : ∀ g ∈ G, val c g = M → ∃ p, φ p = g := fun g h1 h2 => by
    have : g ∈ φ '' Set.univ := by rw [hS]; exact ⟨h1, h2⟩
    obtain ⟨p, -, h⟩ := this; exact ⟨p, h⟩
  have img : ∀ (A : Set (WV F')) p, φ p ∈ φ '' A ↔ p ∈ A := fun A p => hφ.mem_set_image
  have vsum : ∀ (d : Fin n → Fin n → ℝ) {a b x y : Equiv.Perm (Fin n)},
      mat a + mat b = mat x + mat y → val d a + val d b = val d x + val d y := by
    intro d a b x y h
    simpa only [map_add, L_mat] using congrArg (L d) h
  -- all vertical edges are parallel
  have par : ∀ u' (h' : u' ∉ F'), mat (φ (top u hu')) + mat (φ (bot u')) =
      mat (φ (bot u)) + mat (φ (top u' h')) := by
    intro u' h'
    by_cases huu : u' = u
    · subst huu; exact add_comm _ _
    have h1 : ∀ i, φ (top u hu') i = φ (bot u) i ∨ φ (top u hu') i = φ (top u' h') i := by
      intro i
      by_contra hno
      push Not at hno
      have h2 := face_cond fW fun a b => a = i → b ≠ φ (top u hu') i
      have h3 : {g | g ∈ φ '' Set.univ ∧ ∀ a, a = i → g a ≠ φ (top u hu') i} =
          φ '' {p | φ p i ≠ φ (top u hu') i} := by
        ext g; constructor
        · rintro ⟨⟨p, -, rfl⟩, h⟩; exact ⟨p, h i rfl, rfl⟩
        · rintro ⟨p, h, rfl⟩; exact ⟨⟨p, trivial, rfl⟩, by rintro _ rfl; exact h⟩
      rw [h3, hF] at h2
      obtain ⟨E, -, hE⟩ := h2
      have e1 : bot u ∈ {p | φ p i ≠ φ (top u hu') i} := hno.1.symm
      have e2 : top u' h' ∈ {p | φ p i ≠ φ (top u hu') i} := hno.2.symm
      have e3 : top u hu' ∉ {p | φ p i ≠ φ (top u hu') i} := fun h => h rfl
      rcases hE with hE | hE | hE <;> rw [hE] at e1 e2 e3
      · exact absurd e2.2 (by simp [top])
      · rcases e1.2 with h | h
        · simp [bot] at h
        · exact hu' h
      · exact e3 e1
    have h2 := opposite h1
    have wG := G.mul_mem (G.mul_mem (inG (bot u)).1 (G.inv_mem (inG (top u hu')).1)) (inG (top u' h')).1
    obtain ⟨q, hq⟩ := onW _ wG (by
      have := vsum c h2
      rw [(inG _).2, (inG _).2, (inG _).2] at this; linarith)
    rw [← hq] at h2
    -- the edge opposite to the vertical edge over `u`
    have fE := (hF {p | p.1.1 ∈ ({u} : Set V)}).2 ⟨_, hv u, .inr (.inr rfl)⟩
    obtain ⟨d, N, hN, hd⟩ := id fE
    have dE : ∀ p, val d (φ p) = N ↔ p.1.1 = u := by
      intro p
      have : φ p ∈ φ '' {p | p.1.1 ∈ ({u} : Set V)} ↔ _ := img _ p
      rw [hd] at this
      exact ⟨fun h => this.1 ⟨(inG p).1, h⟩, fun h => (this.2 h).2⟩
    have fS := face_cond fW fun i j => j = φ (bot u) i ∨ j = φ (top u' h') i
    have opp : ∀ p, (∀ i, φ p i = φ (bot u) i ∨ φ p i = φ (top u' h') i) →
        ∃ p', mat (φ p) + mat (φ p') = mat (φ (bot u)) + mat (φ (top u' h')) := by
      intro p hp
      have h3 := opposite hp
      obtain ⟨p', hp'⟩ := onW _ (G.mul_mem (G.mul_mem (inG (bot u)).1 (G.inv_mem (inG p).1))
        (inG (top u' h')).1) (by
          have := vsum c h3
          rw [(inG _).2, (inG _).2, (inG _).2] at this; linarith)
      exact ⟨p', by rw [hp']; exact h3⟩
    have hyN : val d (φ (bot u)) = N := (dE _).2 rfl
    have hvN : val d (φ (top u hu')) = N := (dE _).2 rfl
    have hqy : val d (φ q) = val d (φ (top u' h')) := by have := vsum d h2; linarith
    have fO : IsFace G (φ '' {p | p = q ∨ p = top u' h'}) := by
      refine face_of_face fS (fun a b => -d a b) (-val d (φ (top u' h'))) ?_ ?_
      · rintro _ ⟨⟨p, -, rfl⟩, hp⟩
        obtain ⟨p', h3⟩ := opp p hp
        have h4 := vsum d h3
        have h5 := hN _ (inG p').1
        have : val (fun a b => -d a b) (φ p) = -val d (φ p) := by simp [val]
        rw [this]; linarith
      · ext g; constructor
        · rintro ⟨p, hp, rfl⟩
          have e0 : val (fun a b => -d a b) (φ p) = -val d (φ p) := by simp [val]
          rcases hp with rfl | rfl
          · refine ⟨⟨⟨_, trivial, rfl⟩, between ((add_comm _ _).trans h2)⟩, by rw [e0, hqy]⟩
          · exact ⟨⟨⟨_, trivial, rfl⟩, fun i => .inr rfl⟩, e0⟩
        · rintro ⟨⟨⟨p, -, rfl⟩, hp⟩, h⟩
          have e0 : val (fun a b => -d a b) (φ p) = -val d (φ p) := by simp [val]
          rw [e0] at h
          obtain ⟨p', h3⟩ := opp p hp
          have h4 := vsum d h3
          have h5 := (dE p').1 (by linarith)
          refine ⟨p, ?_, rfl⟩
          -- `p'` lies over `u`, so it is `bot u` or `top u`
          have h6 : p' = bot u ∨ p' = top u hu' := by
            obtain ⟨⟨a, b⟩, hab⟩ := p'
            dsimp only at h5; subst h5
            cases b
            · exact .inl rfl
            · exact .inr rfl
          rcases h6 with rfl | rfl
          · right; apply hφ; apply mat_inj
            have := h3; rw [add_comm] at this; exact add_left_cancel this
          · left; apply hφ; apply mat_inj
            have := h3.trans h2.symm; rw [add_comm] at this; exact add_left_cancel this
    rw [hF] at fO
    obtain ⟨E, -, hE⟩ := fO
    have m1 : top u' h' ∈ {p | p = q ∨ p = top u' h'} := .inr rfl
    have m2 : q ∈ {p | p = q ∨ p = top u' h'} := .inl rfl
    have hq0 : q = bot u' := by
      rcases hE with hE | hE | hE
      · rw [hE] at m1; exact absurd m1.2 (by simp [top])
      · exfalso
        rw [hE] at m2
        obtain ⟨t, R, hR, ht⟩ := fT
        have tT : ∀ p, val t (φ p) = R ↔ (p.1.2 = true ∨ p.1.1 ∈ F') := by
          intro p
          have : φ p ∈ φ '' {p | p.1.2 = true ∨ p.1.1 ∈ F'} ↔ _ := img _ p
          rw [ht] at this
          exact ⟨fun h => this.1 ⟨(inG p).1, h⟩, fun h => (this.2 h).2⟩
        have h3 := vsum t h2
        rw [(tT (top u hu')).2 (.inl rfl), (tT q).2 m2.2, (tT (top u' h')).2 (.inl rfl)] at h3
        rcases (tT (bot u)).1 (by linarith) with h | h
        · simp [bot] at h
        · exact hu' h
      · rw [hE] at m1
        have m3 : bot u' ∈ {p | p = q ∨ p = top u' h'} := by rw [hE]; exact m1
        rcases m3 with h | h
        · exact h.symm
        · have := congrArg (fun p => p.1.2) h; simp [bot, top] at this
    rw [hq0] at h2; exact h2
  -- the face of the bottom facet where the rows moved by the vertical edge are as in `bot u`
  have fK := face_cond fB fun i j => φ (bot u) i ≠ φ (top u hu') i → j = φ (bot u) i
  have hK : {g | g ∈ φ '' {p | p.1.2 = false} ∧
      ∀ i, φ (bot u) i ≠ φ (top u hu') i → g i = φ (bot u) i} =
      φ '' {p | p.1.1 ∉ F' ∧ p.1.2 = false} := by
    ext g; constructor
    · rintro ⟨⟨p, hp, rfl⟩, h⟩
      refine ⟨p, ⟨fun hpF => ?_, hp⟩, rfl⟩
      -- then `p` moved by the vertical edge is a vertex of the top that is not at the top
      let z := (φ (bot u))⁻¹ * φ (top u hu')
      have hz : ∀ i, φ (bot u) (z i) = φ (top u hu') i := fun i => by simp [z, Equiv.Perm.mul_apply]
      have h1 : mat (φ p * z) + mat (φ (bot u)) = mat (φ p) + mat (φ (top u hu')) := by
        ext i j
        simp only [Pi.add_apply, mat]
        by_cases hi : φ (bot u) i = φ (top u hu') i
        · have : z i = i := (φ (bot u)).injective (by rw [hz, hi])
          have e1 : (φ p * z) i = φ p i := by rw [Equiv.Perm.mul_apply, this]
          rw [e1, hi]
        · have h2 : φ (bot u) (z i) ≠ φ (top u hu') (z i) := by
            intro h3
            rw [hz] at h3
            have h4 := (φ (top u hu')).injective h3
            exact hi (by rw [← hz i, ← h4])
          have e1 : (φ p * z) i = φ (top u hu') i := by rw [Equiv.Perm.mul_apply, h _ h2, hz]
          rw [e1, h i hi, add_comm]
      have h2 := vsum c h1
      rw [(inG _).2, (inG _).2, (inG _).2] at h2
      obtain ⟨r, hr⟩ := onW (φ p * z) (G.mul_mem (inG p).1
        (G.mul_mem (G.inv_mem (inG _).1) (inG _).1)) (by linarith)
      rw [← hr] at h1
      obtain ⟨t, R, hR, ht⟩ := fB
      have tB : ∀ p, val t (φ p) = R ↔ p.1.2 = false := by
        intro p
        have : φ p ∈ φ '' {p | p.1.2 = false} ↔ _ := img _ p
        rw [ht] at this
        exact ⟨fun h => this.1 ⟨(inG p).1, h⟩, fun h => (this.2 h).2⟩
      have h3 := vsum t h1
      rw [(tB (bot u)).2 rfl, (tB p).2 hp] at h3
      have h4 : r.1.2 = true := by
        by_contra h5
        rw [Bool.not_eq_true] at h5
        rw [(tB r).2 h5] at h3
        exact absurd ((tB (top u hu')).1 (by linarith)) (by simp [top])
      have h5 : r.1.1 ∉ F' := fun h6 => by have := r.2 h6; rw [h4] at this; simp at this
      have h6 := par _ h5
      have h7 : top r.1.1 h5 = r := Subtype.ext (Prod.ext rfl h4.symm)
      rw [h7] at h6
      have h8 : φ (bot r.1.1) = φ p := by
        apply mat_inj
        have : mat (φ (top u hu')) + mat (φ (bot r.1.1)) = mat (φ (top u hu')) + mat (φ p) := by
          rw [h6, add_comm, h1, add_comm]
        exact add_left_cancel this
      rw [← hφ h8] at hpF
      exact h5 hpF
    · rintro ⟨p, ⟨h1, h2⟩, rfl⟩
      refine ⟨⟨p, h2, rfl⟩, fun i hi => ?_⟩
      have h3 := par _ h1
      have h4 : bot p.1.1 = p := Subtype.ext (Prod.ext rfl h2.symm)
      rw [h4] at h3
      have h5 := congrFun (congrFun h3 i) (φ (bot u) i)
      simp only [Pi.add_apply, mat, ite_true, ite_eq_right hi.symm] at h5
      by_contra h6
      rw [ite_eq_right h6] at h5
      split_ifs at h5 <;> norm_num at h5
  rw [hK, hF] at fK
  obtain ⟨E, hE, h⟩ := fK
  have m : bot u ∈ {p : WV F' | p.1.1 ∉ F' ∧ p.1.2 = false} := ⟨hu', rfl⟩
  have : F'ᶜ = E := by
    rcases h with h | h | h
    · ext v
      have := Set.ext_iff.1 h (bot v)
      simpa [bot] using this
    · rw [h] at m
      rcases m.2 with h1 | h1
      · simp [bot] at h1
      · exact absurd h1 hu'
    · rw [h] at m
      have m' : top u hu' ∈ {p : WV F' | p.1.1 ∉ F' ∧ p.1.2 = false} := by rw [h]; exact m
      exact absurd m'.2 (by simp [top])
  rw [this]; exact hE



/-- the hypotheses are satisfiable: the wedge (prism) over a point is the segment P(S_2) -/
theorem sanity_point : WedgeRealizable (V := Unit) (fun _ => True) ∅ := by
  classical
  refine ⟨2, ⊤, fun p => if p.1.2 then Equiv.swap 0 1 else 1, ?_, fun A => ⟨fun _ => ?_, fun _ => ?_⟩⟩
  · rintro ⟨⟨⟨⟩, a⟩, _⟩ ⟨⟨⟨⟩, b⟩, _⟩ h
    have : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by decide
    cases a <;> cases b <;> simp_all
  · let b : WV (∅ : Set Unit) := ⟨((), false), by simp⟩
    let t : WV (∅ : Set Unit) := ⟨((), true), by simp⟩
    have all : ∀ p : WV (∅ : Set Unit), p = b ∨ p = t := by
      rintro ⟨⟨⟨⟩, a⟩, _⟩; cases a
      · exact .inl rfl
      · exact .inr rfl
    by_cases hb : b ∈ A <;> by_cases ht : t ∈ A
    · exact ⟨Set.univ, trivial, .inr (.inr (by ext p; rcases all p with rfl | rfl <;> simp [hb, ht]))⟩
    · exact ⟨Set.univ, trivial, .inl (by ext p; rcases all p with rfl | rfl <;> simp [hb, ht] <;> simp [b, t])⟩
    · exact ⟨Set.univ, trivial, .inr (.inl (by ext p; rcases all p with rfl | rfl <;> simp [hb, ht] <;> simp [b, t]))⟩
    · exact ⟨∅, trivial, .inl (by ext p; rcases all p with rfl | rfl <;> simp [hb, ht])⟩
  · set S := (fun p : WV (∅ : Set Unit) => if p.1.2 then (Equiv.swap 0 1 : Equiv.Perm (Fin 2)) else 1) '' A
    refine ⟨fun i j => if ∃ g ∈ S, g i = j then 0 else -1, 0, fun g _ => ?_, ?_⟩
    · exact sum_nonpos fun i _ => by dsimp only; split_ifs <;> norm_num
    · ext g
      simp only [Set.mem_ofPred_eq, Subgroup.mem_top, true_and, val]
      rw [sum_eq_zero_iff_of_nonpos fun i _ => by split_ifs <;> norm_num]
      constructor
      · intro h i _; rw [ite_eq_left ⟨g, h, rfl⟩]
      · intro h
        have h0 : ∃ k ∈ S, k 0 = g 0 := by
          by_contra h3
          have := h 0 (mem_univ _)
          rw [ite_eq_right h3] at this; norm_num at this
        obtain ⟨k, hk, e⟩ := h0
        have : ∀ k g : Equiv.Perm (Fin 2), k 0 = g 0 → k = g := by decide
        rwa [← this k g e]
end WedgeOnlyIf
#print axioms WedgeOnlyIf.sanity_point
