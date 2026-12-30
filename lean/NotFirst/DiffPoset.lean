import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic

/-!
# An 8-differential poset whose up map has torsion in its cokernel

Refutes Conjecture 2.4 of A. Miller and V. Reiner, *Differential posets and Smith normal forms*,
Order 26 (2009), arXiv:0811.1983: "in an r-differential poset, for every n the matrix `U_n` has only
ones and zeroes in its Smith form over ℤ" (equivalently, the cokernel of `U_n` is free).

A locally finite graded poset with a least element is given by its ranks `L n` and the zero-one
matrices `U n` (`U n x y = 1` iff `y` covers `x`).  It is `r`-differential iff `DU - UD = r`, which
in matrix form is `U₀U₀ᵀ = r` and `Uₙ₊₁Uₙ₊₁ᵀ = UₙᵀUₙ + r`.
-/

open Matrix

set_option linter.style.haveILetI false

namespace MillerReiner

/-- An `r`-differential poset, given by its ranks and its covering matrices. -/
structure DiffPoset (r : ℕ) where
  L : ℕ → Type
  fin : ∀ n, Fintype (L n)
  dec : ∀ n, DecidableEq (L n)
  U : ∀ n, Matrix (L n) (L (n + 1)) ℤ
  zero_one : ∀ n x y, U n x y = 0 ∨ U n x y = 1
  bot : Fintype.card (L 0) = 1
  rel_zero : U 0 * (U 0)ᵀ = (r : ℤ) • (1 : Matrix (L 0) (L 0) ℤ)
  rel_succ : ∀ n, U (n + 1) * (U (n + 1))ᵀ = (U n)ᵀ * U n + (r : ℤ) • (1 : Matrix (L (n + 1)) (L (n + 1)) ℤ)

/-- One covering matrix together with its index types. -/
structure Layer where
  A : Type
  B : Type
  fA : Fintype A
  fB : Fintype B
  dA : DecidableEq A
  dB : DecidableEq B
  M : Matrix A B ℤ
  zo : ∀ x y, M x y = 0 ∨ M x y = 1

/-- Wagner's extension: over `B` put one element for each `a : A`, covering what covers `a`, and `r`
elements over each `b : B`. -/
def Layer.step (r : ℕ) (S : Layer) : Layer where
  A := S.B
  B := S.A ⊕ S.B × Fin r
  fA := S.fB
  fB := by letI := S.fA; letI := S.fB; infer_instance
  dA := S.dB
  dB := by letI := S.dA; letI := S.dB; infer_instance
  M := fun b x => letI := S.dB; Sum.elim (fun a => S.M a b) (fun q => if q.1 = b then 1 else 0) x
  zo := by
    intro b x
    rcases x with a | q
    · exact S.zo a b
    · by_cases h : q.1 = b <;> simp [h]

theorem Layer.step_rel (r : ℕ) (S : Layer) :
    letI := S.fA; letI := S.fB; letI := S.dA; letI := S.dB
    letI := (S.step r).fB
    ((S.step r).M * (S.step r).Mᵀ : Matrix S.B S.B ℤ) = S.Mᵀ * S.M + (r : ℤ) • (1 : Matrix S.B S.B ℤ) := by
  letI := S.fA; letI := S.fB; letI := S.dA; letI := S.dB
  refine Matrix.ext fun (b c : S.B) => ?_
  have : (∑ x : S.A ⊕ S.B × Fin r, (S.step r).M b x * (S.step r).M c x)
      = (∑ a, S.M a b * S.M a c) + if b = c then (r : ℤ) else 0 := by
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    congr 1
    simp only [Layer.step, Sum.elim_inr, mul_ite, mul_one, mul_zero]
    by_cases h : b = c
    · subst h; simp [Finset.sum_ite_eq']
    · rw [ite_eq_right h]
      apply Finset.sum_eq_zero
      intro x _
      by_cases h1 : x = c
      · subst h1; simp [Ne.symm h]
      · simp [h1]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.mul_apply,
    Matrix.transpose_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  exact this

/-! ### The explicit ranks 0 to 3 -/

/-- Lower covers (as bit masks of points `0..7`) of the 44 elements of rank 2: 28 pairs, 16 singles. -/
def low2 : Array ℕ := #[
    3, 5, 9, 17, 33, 65, 129, 6, 10, 18, 34, 66, 130, 12, 20, 36, 68, 132, 24, 40, 72, 136, 48,
    80, 144, 96, 160, 192, 1, 1, 2, 2, 4, 4, 8, 8, 16, 16, 32, 32, 64, 64, 128, 128]

/-- Lower covers (as bit masks of rank 2 elements) of the 216 elements of rank 3. -/
def low3 : Array ℕ := #[
    268435522, 268435492, 268435480, 536870980, 536870922, 536870960, 73, 21, 35, 80, 40, 6, 96,
    18, 12, 805306369, 1073746048, 1073744128, 1073743360, 2147488000, 2147484288, 2147486720,
    4609, 1281, 2177, 5120, 2560, 384, 6144, 1152, 768, 3221225473, 4295098370, 4295032960,
    4295016448, 8590065792, 8589950978, 8590032896, 155648, 41088, 73730, 163840, 81920, 130,
    196608, 32770, 16512, 12884910080, 17181966340, 17180918016, 17180655616, 34361835776,
    34360000516, 34361311232, 2367488, 532736, 1056772, 2621440, 1310720, 260, 3145728, 524292,
    262400, 51539615744, 68736253960, 68727865856, 68719755264, 137455731200, 137438969864,
    137447604224, 20987904, 4456960, 12582920, 17039360, 8404992, 520, 25165824, 262152, 16896,
    206162624512, 274945015824, 274911462400, 274878464000, 549822923776, 549755846672,
    549789892608, 71335936, 4719616, 37748752, 67633152, 33587200, 1040, 100663296, 524304, 33792,
    824637915136, 1099545182240, 1099520018432, 1099512741888, 2199056812032, 2199023321120,
    2199032692736, 167837696, 135268352, 142606368, 34603008, 8454144, 2080, 41943040, 1048608,
    67584, 3298669101056, 4398113620032, 4398063292416, 4398048739328, 8796160135168,
    8796093153344, 8796111896576, 201457664, 136318976, 150995008, 69206016, 16908288, 4160,
    83886080, 2097216, 135168, 13194273751040, 1, 1, 8192, 8192, 4194304, 4194304, 134217728,
    134217728, 268435456, 268435456, 268435456, 268435456, 268435456, 536870912, 536870912,
    536870912, 536870912, 536870912, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824,
    2147483648, 2147483648, 2147483648, 2147483648, 2147483648, 4294967296, 4294967296,
    4294967296, 4294967296, 4294967296, 8589934592, 8589934592, 8589934592, 8589934592,
    8589934592, 17179869184, 17179869184, 17179869184, 17179869184, 17179869184, 34359738368,
    34359738368, 34359738368, 34359738368, 34359738368, 68719476736, 68719476736, 68719476736,
    68719476736, 68719476736, 137438953472, 137438953472, 137438953472, 137438953472,
    137438953472, 274877906944, 274877906944, 274877906944, 274877906944, 274877906944,
    549755813888, 549755813888, 549755813888, 549755813888, 549755813888, 1099511627776,
    1099511627776, 1099511627776, 1099511627776, 1099511627776, 2199023255552, 2199023255552,
    2199023255552, 2199023255552, 2199023255552, 4398046511104, 4398046511104, 4398046511104,
    4398046511104, 4398046511104, 8796093022208, 8796093022208, 8796093022208, 8796093022208,
    8796093022208]

def m0 : Matrix (Fin 1) (Fin 8) ℤ := fun _ _ => 1
def m1 : Matrix (Fin 8) (Fin 44) ℤ := fun x y => if (low2.getD y 0).testBit x then 1 else 0
def m2 : Matrix (Fin 44) (Fin 216) ℤ := fun x y => if (low3.getD y 0).testBit x then 1 else 0

/-- The set `H`: the 24 pairs outside the perfect matching. -/
def hmask : ℕ := 130015230
def h : Fin 44 → ℤ := fun x => if hmask.testBit x then 1 else 0

def T0 : Layer := ⟨Fin 1, Fin 8, inferInstance, inferInstance, inferInstance, inferInstance, m0,
  fun _ _ => Or.inr rfl⟩
def T1 : Layer := ⟨Fin 8, Fin 44, inferInstance, inferInstance, inferInstance, inferInstance, m1,
  fun x y => by unfold m1; split_ifs <;> simp⟩
def T2 : Layer := ⟨Fin 44, Fin 216, inferInstance, inferInstance, inferInstance, inferInstance, m2,
  fun x y => by unfold m2; split_ifs <;> simp⟩

theorem r0 : m0 * m0ᵀ = (8 : ℤ) • (1 : Matrix (Fin 1) (Fin 1) ℤ) := by decide +kernel
theorem r1 : m1 * m1ᵀ = m0ᵀ * m0 + (8 : ℤ) • (1 : Matrix (Fin 8) (Fin 8) ℤ) := by decide +kernel
/-- Row `b` of the relation in rank 2, checked separately to keep the memory use small. -/
def rowOK (b : Fin 44) : Prop :=
  ∀ c : Fin 44, (m2 * m2ᵀ) b c = (m1ᵀ * m1 + (8 : ℤ) • (1 : Matrix (Fin 44) (Fin 44) ℤ)) b c
instance (b : Fin 44) : Decidable (rowOK b) := by unfold rowOK; infer_instance
theorem row0 : rowOK 0 := by decide +kernel
theorem row1 : rowOK 1 := by decide +kernel
theorem row2 : rowOK 2 := by decide +kernel
theorem row3 : rowOK 3 := by decide +kernel
theorem row4 : rowOK 4 := by decide +kernel
theorem row5 : rowOK 5 := by decide +kernel
theorem row6 : rowOK 6 := by decide +kernel
theorem row7 : rowOK 7 := by decide +kernel
theorem row8 : rowOK 8 := by decide +kernel
theorem row9 : rowOK 9 := by decide +kernel
theorem row10 : rowOK 10 := by decide +kernel
theorem row11 : rowOK 11 := by decide +kernel
theorem row12 : rowOK 12 := by decide +kernel
theorem row13 : rowOK 13 := by decide +kernel
theorem row14 : rowOK 14 := by decide +kernel
theorem row15 : rowOK 15 := by decide +kernel
theorem row16 : rowOK 16 := by decide +kernel
theorem row17 : rowOK 17 := by decide +kernel
theorem row18 : rowOK 18 := by decide +kernel
theorem row19 : rowOK 19 := by decide +kernel
theorem row20 : rowOK 20 := by decide +kernel
theorem row21 : rowOK 21 := by decide +kernel
theorem row22 : rowOK 22 := by decide +kernel
theorem row23 : rowOK 23 := by decide +kernel
theorem row24 : rowOK 24 := by decide +kernel
theorem row25 : rowOK 25 := by decide +kernel
theorem row26 : rowOK 26 := by decide +kernel
theorem row27 : rowOK 27 := by decide +kernel
theorem row28 : rowOK 28 := by decide +kernel
theorem row29 : rowOK 29 := by decide +kernel
theorem row30 : rowOK 30 := by decide +kernel
theorem row31 : rowOK 31 := by decide +kernel
theorem row32 : rowOK 32 := by decide +kernel
theorem row33 : rowOK 33 := by decide +kernel
theorem row34 : rowOK 34 := by decide +kernel
theorem row35 : rowOK 35 := by decide +kernel
theorem row36 : rowOK 36 := by decide +kernel
theorem row37 : rowOK 37 := by decide +kernel
theorem row38 : rowOK 38 := by decide +kernel
theorem row39 : rowOK 39 := by decide +kernel
theorem row40 : rowOK 40 := by decide +kernel
theorem row41 : rowOK 41 := by decide +kernel
theorem row42 : rowOK 42 := by decide +kernel
theorem row43 : rowOK 43 := by decide +kernel
theorem r2 : m2 * m2ᵀ = m1ᵀ * m1 + (8 : ℤ) • (1 : Matrix (Fin 44) (Fin 44) ℤ) := by
  refine Matrix.ext fun b c => ?_
  have h : rowOK b := by
    fin_cases b
    · exact row0
    · exact row1
    · exact row2
    · exact row3
    · exact row4
    · exact row5
    · exact row6
    · exact row7
    · exact row8
    · exact row9
    · exact row10
    · exact row11
    · exact row12
    · exact row13
    · exact row14
    · exact row15
    · exact row16
    · exact row17
    · exact row18
    · exact row19
    · exact row20
    · exact row21
    · exact row22
    · exact row23
    · exact row24
    · exact row25
    · exact row26
    · exact row27
    · exact row28
    · exact row29
    · exact row30
    · exact row31
    · exact row32
    · exact row33
    · exact row34
    · exact row35
    · exact row36
    · exact row37
    · exact row38
    · exact row39
    · exact row40
    · exact row41
    · exact row42
    · exact row43
  exact h c

/-- Each element of rank 3 covers an even number of elements of `H`. -/
theorem even_rows : ∀ y : Fin 216, (∑ x, m2 x y * h x) = 2 * ((∑ x, m2 x y * h x) / 2) := by
  decide +kernel

/-- The layers: explicit for `n ≤ 2`, then Wagner's extension. -/
def lay : ℕ → Layer
  | 0 => T0
  | 1 => T1
  | 2 => T2
  | n + 3 => (lay (n + 2)).step 8

/-- The covering matrices as maps between consecutive ranks. -/
def cov : ∀ n, Matrix (lay n).A (lay (n + 1)).A ℤ
  | 0 => m0
  | 1 => m1
  | 2 => m2
  | n + 3 => (lay (n + 3)).M

/-- The 8-differential poset. -/
def P : DiffPoset 8 where
  L n := (lay n).A
  fin n := (lay n).fA
  dec n := (lay n).dA
  U := cov
  zero_one
    | 0 => T0.zo
    | 1 => T1.zo
    | 2 => T2.zo
    | n + 3 => (lay (n + 3)).zo
  bot := rfl
  rel_zero := r0
  rel_succ
    | 0 => r1
    | 1 => r2
    | 2 => Layer.step_rel 8 T2
    | n + 3 => Layer.step_rel 8 (lay (n + 3))

/-- In a differential poset with `r > 0` the up maps are injective. -/
theorem up_injective {A B C : Type} [Fintype A] [Fintype B] [Fintype C] [DecidableEq B] (r : ℤ)
    (hr : 0 < r) (M : Matrix A B ℤ) (N : Matrix B C ℤ)
    (hrel : N * Nᵀ = Mᵀ * M + r • (1 : Matrix B B ℤ)) (v : B → ℤ) (hv : Nᵀ *ᵥ v = 0) : v = 0 := by
  have h1 : (N * Nᵀ) *ᵥ v = 0 := by rw [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
  rw [hrel, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at h1
  have h2 : v ⬝ᵥ (Mᵀ *ᵥ (M *ᵥ v)) + r * (v ⬝ᵥ v) = 0 := by
    have h' : v ⬝ᵥ (Mᵀ *ᵥ (M *ᵥ v) + r • v) = v ⬝ᵥ 0 := by rw [h1]
    rwa [dotProduct_add, dotProduct_smul, dotProduct_zero, smul_eq_mul] at h'
  have h3 : v ⬝ᵥ (Mᵀ *ᵥ (M *ᵥ v)) = (M *ᵥ v) ⬝ᵥ (M *ᵥ v) := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  have h4 : 0 ≤ (M *ᵥ v) ⬝ᵥ (M *ᵥ v) := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have h5 : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have h6 : v ⬝ᵥ v = 0 := by
    rw [h3] at h2
    nlinarith
  exact dotProduct_self_eq_zero.mp h6

/-- **Conjecture 2.4 of Miller and Reiner is false.**  There is an 8-differential poset and `n` such
that the cokernel of the up map `U n : ℤ^{L n} → ℤ^{L (n+1)}` has an element `y` of order 2. -/
theorem miller_reiner_2_4_false :
    ∃ (P : DiffPoset 8) (n : ℕ), letI := P.fin n
      ∃ y : P.L (n + 1) → ℤ, (∃ z : P.L n → ℤ, (P.U n)ᵀ *ᵥ z = 2 • y) ∧
        ¬ ∃ w : P.L n → ℤ, (P.U n)ᵀ *ᵥ w = y := by
  refine ⟨P, 2, ?_⟩
  change ∃ y : Fin 216 → ℤ, (∃ z : Fin 44 → ℤ, m2ᵀ *ᵥ z = 2 • y) ∧ ¬ ∃ w : Fin 44 → ℤ, m2ᵀ *ᵥ w = y
  have key : m2ᵀ *ᵥ h = 2 • fun y => (∑ x, m2 x y * h x) / 2 := by
    funext y
    simpa [Matrix.mulVec, dotProduct] using even_rows y
  refine ⟨fun y => (∑ x, m2 x y * h x) / 2, ⟨h, key⟩, ?_⟩
  rintro ⟨w, hw⟩
  have h0 : m2ᵀ *ᵥ (h - 2 • w) = 0 := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hw, key, sub_self]
  have h1 := up_injective 8 (by norm_num) m1 m2 r2 _ h0
  have h2 : h 1 - 2 * w 1 = 0 := by simpa using congrFun h1 1
  have h3 : h 1 = 1 := by decide
  omega

end MillerReiner

#print axioms MillerReiner.miller_reiner_2_4_false
