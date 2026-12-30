import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic

/-!
# The Moshkovitz-Shapira conjecture on `K_{s,t}`-saturated bipartite graphs

Conjecture (G. Moshkovitz, A. Shapira, *Exact bounds for some hypergraph saturation problems*; restated in
W. Gan, D. Korandi, B. Sudakov, *K_{s,t}-saturated bipartite graphs*, European J. Combin. 45 (2015), and as
Conjecture 1.1 in D. Chakraborti, D. Chen, M. Hasabnis, arXiv:2009.07651):
for `s ≤ t` and large `n`, `sat(K_{n,n}, K_{s,t}) = (s+t-2)n - ⌊((s+t-2)/2)²⌋`.
Main results: `MS.moshkovitz_shapira` (lower bound, all `n ≥ s-1`) and `MS.sat_eq` (exact value).
Human-readable proof: PROOF_MS.md.
-/

open Finset Module

namespace MS

/-- moment-curve vectors -/
def g (n k : ℕ) (u : Fin n) : Fin k → ℚ := fun j => (u.val : ℚ) ^ j.val

lemma g_indep (n k : ℕ) (X : Finset (Fin n)) (hX : X.card = k) :
    LinearIndependent ℚ (fun u : X => g n k u.1) := by
  let e : Fin k ≃ X := (X.equivFinOfCardEq hX).symm
  rw [← linearIndependent_equiv e]
  have hdet : (Matrix.vandermonde (fun i : Fin k => ((e i).1.val : ℚ))).det ≠ 0 := by
    rw [Matrix.det_vandermonde_ne_zero_iff]
    intro i j hij
    apply e.injective
    apply Subtype.ext
    apply Fin.ext
    have hij' : ((e i).1.val : ℚ) = ((e j).1.val : ℚ) := hij
    exact_mod_cast hij'
  have := Matrix.linearIndependent_rows_of_det_ne_zero hdet
  exact this

/-- a set of at most `k` vectors `g u` is independent: relation form -/
lemma g_rel (n k : ℕ) (hk : k ≤ n) (X : Finset (Fin n)) (hX : X.card ≤ k) (c : Fin n → ℚ)
    (h : ∑ u ∈ X, c u • g n k u = 0) : ∀ u ∈ X, c u = 0 := by
  obtain ⟨Y, hXY, hY⟩ := Finset.exists_superset_card_eq hX (by simpa using hk)
  have hi := g_indep n k Y hY
  rw [Fintype.linearIndependent_iff] at hi
  intro u hu
  have := hi (fun y => if y.1 ∈ X then c y.1 else 0) (by
    rw [Finset.sum_coe_sort Y (fun y => (if y ∈ X then c y else 0) • g n k y)]
    rw [← h]
    simp only [ite_smul, zero_smul]
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 hXY]) ⟨u, hXY hu⟩
  simpa [hu] using this

/-- the relation on an `s`-set, with full support -/
lemma exists_z (n k : ℕ) (hk : k ≤ n) (Q : Finset (Fin n)) (hQ : Q.card = k + 1) :
    ∃ z : Fin n → ℚ, (∀ u, u ∉ Q → z u = 0) ∧ (∀ u ∈ Q, z u ≠ 0) ∧ ∑ u, z u • g n k u = 0 := by
  classical
  have hdep : ¬ LinearIndependent ℚ (fun u : Q => g n k u.1) := by
    intro h
    have := h.fintype_card_le_finrank
    simp [hQ] at this
  rw [Fintype.not_linearIndependent_iff] at hdep
  obtain ⟨c, hc, i, hi⟩ := hdep
  let z : Fin n → ℚ := fun u => if h : u ∈ Q then c ⟨u, h⟩ else 0
  have hz0 : ∀ u, u ∉ Q → z u = 0 := fun u hu => by simp [z, hu]
  have hzQ : ∑ u ∈ Q, z u • g n k u = 0 := by
    rw [← Finset.sum_coe_sort Q, ← hc]
    apply Finset.sum_congr rfl
    intro u _
    simp [z]
  refine ⟨z, hz0, ?_, ?_⟩
  · intro u hu h0
    have h1 : ∑ w ∈ Q.erase u, z w • g n k w = 0 := by
      rw [← hzQ, ← Finset.add_sum_erase Q _ hu, h0]; simp
    have h2 := g_rel n k hk (Q.erase u) (by rw [Finset.card_erase_of_mem hu]; omega) z h1
    apply hi
    have : z i.1 = 0 := by
      by_cases hiu : i.1 = u
      · rw [hiu]; exact h0
      · exact h2 _ (Finset.mem_erase.2 ⟨hiu, i.2⟩)
    simpa [z] using this
  · rw [← hzQ]
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro u _ hu
    rw [hz0 u hu]; simp

/-- Step 1: the quotient space for one side. `T` is the set of tight `s`-sets, `s = k+1`. -/
lemma side (n k : ℕ) (hk : k ≤ n) (T : Finset (Fin n) → Prop) (hT : ∀ Q, T Q → Q.card = k + 1) :
    ∃ (d r : ℕ) (a : Fin n → (Fin r → ℚ)) (I : Fin d → Finset (Fin n)) (z : Fin d → Fin n → ℚ),
      d + r = n ∧ k ≤ r ∧ Submodule.span ℚ (Set.range a) = ⊤ ∧
      (∀ Q, T Q → ∀ u ∈ Q, a u ∈ Submodule.span ℚ (a '' {w | w ∈ Q ∧ w ≠ u})) ∧
      (∀ X : Finset (Fin n), k ≤ X.card → k ≤ finrank ℚ (Submodule.span ℚ (a '' (X : Set (Fin n))))) ∧
      (∀ i, T (I i)) ∧ (∀ i u, u ∉ I i → z i u = 0) ∧ LinearIndependent ℚ z ∧
      (∀ i, ∑ u, z i u • a u = 0) := by
  classical
  have hz := fun Q (hQ : T Q) => exists_z n k hk Q (hT Q hQ)
  choose! zz hz0 hz1 hz2 using hz
  let S : Set (Fin n → ℚ) := zz '' {Q | T Q}
  let Z := Submodule.span ℚ S
  let r := finrank ℚ ((Fin n → ℚ) ⧸ Z)
  let φ : ((Fin n → ℚ) ⧸ Z) ≃ₗ[ℚ] (Fin r → ℚ) := (finBasis ℚ _).equivFun
  let π : (Fin n → ℚ) →ₗ[ℚ] (Fin r → ℚ) := φ.toLinearMap ∘ₗ Z.mkQ
  let a : Fin n → (Fin r → ℚ) := fun u => π (Pi.single u 1)
  have hπ : ∀ x : Fin n → ℚ, π x = ∑ u, x u • a u := by
    intro x
    conv_lhs => rw [← Finset.univ_sum_single x]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro u _
    rw [← map_smul]
    congr 1
    ext v
    simp [Pi.single_apply]
  have hπ0 : ∀ x ∈ Z, π x = 0 := by
    intro x hx
    simp [π, (Submodule.Quotient.mk_eq_zero Z).2 hx]
  have hker : ∀ x, π x = 0 → x ∈ Z := by
    intro x hx
    have : Z.mkQ x = 0 := φ.injective (by simpa [π] using hx)
    simpa using this
  -- the map to the moment-curve space factors
  let G : (Fin n → ℚ) →ₗ[ℚ] (Fin k → ℚ) := Fintype.linearCombination ℚ (g n k)
  have hG : Z ≤ LinearMap.ker G := by
    apply Submodule.span_le.2
    rintro _ ⟨Q, hQ, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker]
    simpa [G, Fintype.linearCombination_apply] using hz2 Q hQ
  let Gb : (Fin r → ℚ) →ₗ[ℚ] (Fin k → ℚ) := (Z.liftQ G hG) ∘ₗ φ.symm.toLinearMap
  have hGb : ∀ u, Gb (a u) = g n k u := by
    intro u
    simp [Gb, a, π, G, Fintype.linearCombination_apply, Pi.single_apply]
  have hii : ∀ X : Finset (Fin n), k ≤ X.card →
      k ≤ finrank ℚ (Submodule.span ℚ (a '' (X : Set (Fin n)))) := by
    intro X hX
    obtain ⟨Y, hYX, hY⟩ := Finset.exists_subset_card_eq hX
    have hind : LinearIndependent ℚ (fun y : Y => a y.1) := by
      apply LinearIndependent.of_comp Gb
      have := g_indep n k Y hY
      convert this using 2 with y
      exact hGb y.1
    have h1 := finrank_span_eq_card hind
    rw [Fintype.card_coe, hY] at h1
    rw [← h1]
    apply Submodule.finrank_mono
    apply Submodule.span_mono
    rintro _ ⟨y, rfl⟩
    exact ⟨y.1, hYX y.2, rfl⟩
  -- basis of Z
  obtain ⟨b, hbS, hbspan, hbind⟩ := exists_linearIndependent ℚ S
  have hbfin : b.Finite := hbind.setFinite
  have := hbfin.fintype
  let e : b ≃ Fin (Fintype.card b) := Fintype.equivFin b
  have hd : Fintype.card b = finrank ℚ Z := by
    have := finrank_span_eq_card hbind
    rw [Subtype.range_coe, hbspan] at this
    exact this.symm
  have hI : ∀ y : b, ∃ Q, T Q ∧ zz Q = y.1 := fun y => hbS y.2
  choose I hI1 hI2 using hI
  refine ⟨Fintype.card b, r, a, fun i => I (e.symm i), fun i => (e.symm i).1, ?_, ?_, ?_, ?_, hii,
    fun i => hI1 _, ?_, ?_, ?_⟩
  · rw [hd]
    have := Submodule.finrank_quotient_add_finrank Z
    simp only [Module.finrank_fin_fun] at this
    omega
  · have := hii Finset.univ (by simpa using hk)
    refine this.trans ?_
    have h3 := Submodule.finrank_le (Submodule.span ℚ (a '' ((Finset.univ : Finset (Fin n)) : Set (Fin n))))
    simpa using h3
  · rw [eq_top_iff]
    intro x _
    obtain ⟨y, hy⟩ : ∃ y, π y = x := by
      obtain ⟨y, hy⟩ := Z.mkQ_surjective (φ.symm x)
      exact ⟨y, by simp only [π, LinearMap.comp_apply, hy]; simp⟩
    rw [← hy, hπ]
    exact Submodule.sum_mem _ fun u _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨u, rfl⟩)
  · intro Q hQ u hu
    have h1 : ∑ w, zz Q w • a w = 0 := by
      rw [← hπ]; exact hπ0 _ (Submodule.subset_span ⟨Q, hQ, rfl⟩)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)] at h1
    have h2 : a u = -(zz Q u)⁻¹ • ∑ w ∈ Finset.univ.erase u, zz Q w • a w := by
      have h3 : zz Q u • a u = - ∑ w ∈ Finset.univ.erase u, zz Q w • a w := eq_neg_of_add_eq_zero_left h1
      rw [neg_smul, ← smul_neg, ← h3, smul_smul, inv_mul_cancel₀ (hz1 Q hQ u hu), one_smul]
    rw [h2]
    apply Submodule.smul_mem
    apply Submodule.sum_mem
    intro w hw
    by_cases hwQ : w ∈ Q
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨w, ⟨hwQ, (Finset.mem_erase.1 hw).1⟩, rfl⟩)
    · rw [hz0 Q hQ w hwQ]; simp
  · intro i u hu
    have := hz0 _ (hI1 (e.symm i)) u hu
    rw [hI2] at this
    exact this
  · exact hbind.comp _ e.symm.injective
  · intro i
    rw [← hπ]
    apply hπ0
    exact Submodule.subset_span (hbS (e.symm i).2)

/-- Step 2 for one vertex. -/
lemma step2 {p r d : ℕ} (a : Fin p → (Fin r → ℚ)) (I : Fin d → Finset (Fin p)) (z : Fin d → Fin p → ℚ)
    (hz0 : ∀ i u, u ∉ I i → z i u = 0) (hzi : LinearIndependent ℚ z)
    (hza : ∀ i, ∑ u, z i u • a u = 0) (N : Finset (Fin p)) :
    finrank ℚ (Submodule.span ℚ (a '' (N : Set (Fin p)))) + (univ.filter fun i => I i ⊆ N).card
      ≤ N.card := by
  classical
  let L : (N → ℚ) →ₗ[ℚ] (Fin r → ℚ) := Fintype.linearCombination ℚ (fun u : N => a u.1)
  have hr : LinearMap.range L = Submodule.span ℚ (a '' (N : Set (Fin p))) := by
    rw [Fintype.range_linearCombination]
    congr 1
    ext x
    simp
  have hrn := LinearMap.finrank_range_add_finrank_ker L
  rw [hr] at hrn
  have hdim : finrank ℚ (N → ℚ) = N.card := by simp
  rw [hdim] at hrn
  let J := {i // I i ⊆ N}
  have hJ : (univ.filter fun i => I i ⊆ N).card = Fintype.card J := by
    rw [Fintype.card_subtype]
  let y : J → LinearMap.ker L := fun i => ⟨fun u => z i.1 u.1, by
    rw [LinearMap.mem_ker, Fintype.linearCombination_apply, Finset.sum_coe_sort N (fun u => z i.1 u • a u),
      ← hza i.1]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro u _ hu
    rw [hz0 i.1 u (fun h => hu (i.2 h)), zero_smul]⟩
  have hy : LinearIndependent ℚ y := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h1 := hzi.comp (fun i : J => i.1) Subtype.val_injective
    rw [Fintype.linearIndependent_iff] at h1
    apply h1 c _ i
    ext u
    by_cases hu : u ∈ N
    · have h2 := congrArg (fun w : LinearMap.ker L => w.1 ⟨u, hu⟩) hc
      simpa [y, Finset.sum_apply] using h2
    · simp only [Finset.sum_apply, Pi.smul_apply, Function.comp_apply, Pi.zero_apply]
      apply Finset.sum_eq_zero
      intro j _
      rw [hz0 j.1 u (fun h => hu (j.2 h)), smul_zero]
  have := hy.fintype_card_le_finrank
  omega

/-- Step 3. -/
lemma step3 {p q r r' d' k : ℕ} (a : Fin p → (Fin r → ℚ)) (b : Fin q → (Fin r' → ℚ))
    (A : Fin q → Submodule ℚ (Fin r → ℚ)) (I' : Fin d' → Finset (Fin q)) (z' : Fin d' → Fin q → ℚ)
    (X : Fin d' → Submodule ℚ (Fin r → ℚ))
    (hX : ∀ i, k ≤ finrank ℚ (X i)) (hXA : ∀ i, ∀ v ∈ I' i, X i ≤ A v)
    (hz0 : ∀ i v, v ∉ I' i → z' i v = 0) (hzi : LinearIndependent ℚ z')
    (hzb : ∀ i, ∑ v, z' i v • b v = 0)
    (ha : Submodule.span ℚ (Set.range a) = ⊤) (hb : Submodule.span ℚ (Set.range b) = ⊤)
    (hfull : ∀ M : Submodule ℚ (Fin r → Fin r' → ℚ),
      (∀ v, ∀ x ∈ A v, (fun i j => x i * b v j) ∈ M) → ∀ u v, (fun i j => a u i * b v j) ∈ M) :
    r * r' + k * d' ≤ ∑ v, finrank ℚ (A v) := by
  classical
  let Φ : (∀ v, A v) →ₗ[ℚ] (Fin r → Fin r' → ℚ) :=
    { toFun := fun x => fun i j => ∑ v, (x v).1 i * b v j
      map_add' := by
        intro x y; ext i j
        simp [add_mul, Finset.sum_add_distrib]
      map_smul' := by
        intro c x; ext i j
        simp [Finset.mul_sum, mul_assoc] }
  have hmem : ∀ v, ∀ x ∈ A v, (fun i j => x i * b v j) ∈ LinearMap.range Φ := by
    intro v x hx
    refine ⟨fun w => if h : w = v then ⟨x, h ▸ hx⟩ else 0, ?_⟩
    ext i j
    change ∑ w, ((if h : w = v then (⟨x, h ▸ hx⟩ : A w) else 0 : A w)).1 i * b w j = x i * b v j
    rw [Finset.sum_eq_single v]
    · simp
    · intro w _ hw
      simp [hw]
    · simp
  have hab := hfull _ hmem
  -- bilinear extension
  have h1 : ∀ x : Fin r → ℚ, ∀ v, (fun i j => x i * b v j) ∈ LinearMap.range Φ := by
    intro x v
    have hx : x ∈ Submodule.span ℚ (Set.range a) := by rw [ha]; trivial
    induction hx using Submodule.span_induction with
    | mem x hx => obtain ⟨u, rfl⟩ := hx; exact hab u v
    | zero => exact ⟨0, by rw [map_zero]; ext i j; simp⟩
    | add x y _ _ hx hy =>
      have := Submodule.add_mem _ hx hy
      convert this using 1
      ext i j; simp [add_mul]
    | smul c x _ hx =>
      have := Submodule.smul_mem _ c hx
      convert this using 1
      ext i j; simp [mul_assoc]
  have h2 : ∀ (x : Fin r → ℚ) (y : Fin r' → ℚ), (fun i j => x i * y j) ∈ LinearMap.range Φ := by
    intro x y
    have hy : y ∈ Submodule.span ℚ (Set.range b) := by rw [hb]; trivial
    induction hy using Submodule.span_induction with
    | mem y hy => obtain ⟨v, rfl⟩ := hy; exact h1 x v
    | zero => exact ⟨0, by rw [map_zero]; ext i j; simp⟩
    | add y w _ _ hx hy =>
      have := Submodule.add_mem _ hx hy
      convert this using 1
      ext i j; simp [mul_add]
    | smul c y _ hx =>
      have := Submodule.smul_mem _ c hx
      convert this using 1
      ext i j; simp only [Pi.smul_apply, smul_eq_mul]; ring
  have hsurj : LinearMap.range Φ = ⊤ := by
    rw [eq_top_iff]
    intro M _
    have : M = ∑ i, ∑ j, M i j • (fun i' j' => (Pi.single i (1:ℚ) : Fin r → ℚ) i' * (Pi.single j (1:ℚ) : Fin r' → ℚ) j') := by
      ext i' j'
      simp [Finset.sum_apply, Pi.single_apply]
    rw [this]
    exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (h2 _ _)
  have hrn := LinearMap.finrank_range_add_finrank_ker Φ
  have hM : finrank ℚ (Fin r → Fin r' → ℚ) = r * r' := by
    rw [Module.finrank_pi_fintype]; simp
  rw [hsurj, finrank_top, hM, Module.finrank_pi_fintype] at hrn
  -- kernel
  let Ψ : (∀ i, X i) →ₗ[ℚ] (∀ v, A v) :=
    { toFun := fun x => fun v => ⟨∑ i, z' i v • (x i).1, Submodule.sum_mem _ fun i _ => by
        by_cases hv : v ∈ I' i
        · exact Submodule.smul_mem _ _ (hXA i v hv (x i).2)
        · rw [hz0 i v hv, zero_smul]; exact Submodule.zero_mem _⟩
      map_add' := by
        intro x y; ext v
        simp [Finset.sum_add_distrib]
      map_smul' := by
        intro c x; ext v
        simp only [Pi.smul_apply, Submodule.coe_smul, Finset.sum_apply, smul_eq_mul, RingHom.id_apply,
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring }
  have hΨk : ∀ x, Ψ x ∈ LinearMap.ker Φ := by
    intro x
    rw [LinearMap.mem_ker]
    ext i j
    change ∑ v, (∑ l, z' l v • (x l).1) i * b v j = 0
    have : ∀ v, (∑ l, z' l v • (x l).1) i * b v j = ∑ l, (x l).1 i * (z' l v * b v j) := by
      intro v
      rw [Finset.sum_apply, Finset.sum_mul]
      exact Finset.sum_congr rfl fun l _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [Finset.sum_congr rfl fun v _ => this v, Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro l _
    rw [← Finset.mul_sum]
    have h3 := congrFun (hzb l) j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h3
    rw [h3, mul_zero]
  have hΨi : Function.Injective (Ψ.codRestrict (LinearMap.ker Φ) hΨk) := by
    refine (injective_iff_map_eq_zero _).2 ?_
    intro x hx
    have h4 : Ψ x = 0 := congrArg Subtype.val hx
    ext l i
    rw [Fintype.linearIndependent_iff] at hzi
    refine hzi (fun l => (x l).1 i) ?_ l
    ext v
    have h5 := congrFun (congrArg Subtype.val (congrFun h4 v)) i
    change (∑ l, z' l v • (x l).1) i = 0 at h5
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h5 ⊢
    rw [← h5]
    exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  have h6 := LinearMap.finrank_le_finrank_of_injective hΨi
  rw [Module.finrank_pi_fintype] at h6
  have h7 : k * d' ≤ ∑ i : Fin d', finrank ℚ (X i) := by
    calc k * d' = ∑ _i : Fin d', k := by simp [mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun i _ => hX i
  omega

/-- neighbourhood in the left side of a right vertex -/
def nbL {p q : ℕ} (E : Finset (Fin p × Fin q)) (v : Fin q) : Finset (Fin p) := univ.filter fun u => (u, v) ∈ E
/-- neighbourhood in the right side of a left vertex -/
def nbR {p q : ℕ} (E : Finset (Fin p × Fin q)) (u : Fin p) : Finset (Fin q) := univ.filter fun v => (u, v) ∈ E

/-- `Q` (left) is complete to `R` (right) in `E`. -/
def Complete {p q : ℕ} (E : Finset (Fin p × Fin q)) (Q : Finset (Fin p)) (R : Finset (Fin q)) : Prop :=
  ∀ u ∈ Q, ∀ v ∈ R, (u, v) ∈ E

/-- `E` contains a complete bipartite graph with `i` vertices on the left and `j` on the right. -/
def HasK {p q : ℕ} (E : Finset (Fin p × Fin q)) (i j : ℕ) : Prop :=
  ∃ Q R, Q.card = i ∧ R.card = j ∧ Complete E Q R

/-- `E` contains `K_{s,t}` in one of the two orientations. -/
def HasKst {p q : ℕ} (s t : ℕ) (E : Finset (Fin p × Fin q)) : Prop := HasK E s t ∨ HasK E t s

/-- `K_{s,t}`-saturated bipartite graph with sides `Fin p`, `Fin q`. -/
def Saturated {p q : ℕ} (s t : ℕ) (E : Finset (Fin p × Fin q)) : Prop :=
  ¬ HasKst s t E ∧ ∀ e, e ∉ E → HasKst s t (insert e E)

/-- Saturation in the sense of Moshkovitz-Shapira and Gan-Korandi-Sudakov: each missing edge `(u,v)` creates a *new* copy
of `K_{s,t}`, i.e. one that uses `(u,v)`, in one of the two orientations. `E` itself may contain `K_{s,t}`. -/
def NewCopySaturated {p q : ℕ} (s t : ℕ) (E : Finset (Fin p × Fin q)) : Prop :=
  ∀ u v, (u, v) ∉ E → ∃ Q R, u ∈ Q ∧ v ∈ R ∧ ((Q.card = s ∧ R.card = t) ∨ (Q.card = t ∧ R.card = s)) ∧
    Complete (insert (u, v) E) Q R

/-- common neighbourhoods -/
def comR {p q : ℕ} (E : Finset (Fin p × Fin q)) (Q : Finset (Fin p)) : Finset (Fin q) :=
  univ.filter fun v => Q ⊆ nbL E v
def comL {p q : ℕ} (E : Finset (Fin p × Fin q)) (R : Finset (Fin q)) : Finset (Fin p) :=
  univ.filter fun u => R ⊆ nbR E u

lemma sum_nbL {p q : ℕ} (E : Finset (Fin p × Fin q)) : ∑ v, (nbL E v).card = E.card := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (t := univ) (fun _ _ => Finset.mem_coe.2 (mem_univ _))]
  apply Finset.sum_congr rfl
  intro v _
  apply Finset.card_bij (fun u _ => (u, v))
  · intro u hu; simpa [nbL] using hu
  · intro u _ w _ h; exact (Prod.ext_iff.1 h).1
  · rintro ⟨u, w⟩ h
    simp only [mem_filter] at h
    obtain ⟨h1, rfl⟩ := h
    exact ⟨u, by simpa [nbL] using h1, rfl⟩

lemma sum_nbR {p q : ℕ} (E : Finset (Fin p × Fin q)) : ∑ u, (nbR E u).card = E.card := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := univ) (fun _ _ => Finset.mem_coe.2 (mem_univ _))]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.card_bij (fun v _ => (u, v))
  · intro v hv; simpa [nbR] using hv
  · intro v _ w _ h; exact (Prod.ext_iff.1 h).2
  · rintro ⟨w, v⟩ h
    simp only [mem_filter] at h
    obtain ⟨h1, rfl⟩ := h
    exact ⟨v, by simpa [nbR] using h1, rfl⟩

/-- Steps 2 and 3 together (`s = k+1`): one of the two edge bounds. -/
lemma half {p q r r' d d' k t : ℕ} (hkt : k + 1 ≤ t) (E : Finset (Fin p × Fin q))
    (a : Fin p → (Fin r → ℚ)) (b : Fin q → (Fin r' → ℚ))
    (I : Fin d → Finset (Fin p)) (z : Fin d → Fin p → ℚ)
    (I' : Fin d' → Finset (Fin q)) (z' : Fin d' → Fin q → ℚ)
    (ha : Submodule.span ℚ (Set.range a) = ⊤) (hb : Submodule.span ℚ (Set.range b) = ⊤)
    (hgen : ∀ X : Finset (Fin p), k ≤ X.card → k ≤ finrank ℚ (Submodule.span ℚ (a '' (X : Set (Fin p)))))
    (hI : ∀ i, t - 1 ≤ (comR E (I i)).card) (hI' : ∀ i, t - 1 ≤ (comL E (I' i)).card)
    (hz0 : ∀ i u, u ∉ I i → z i u = 0) (hzi : LinearIndependent ℚ z) (hza : ∀ i, ∑ u, z i u • a u = 0)
    (hz0' : ∀ i u, u ∉ I' i → z' i u = 0) (hzi' : LinearIndependent ℚ z') (hzb : ∀ i, ∑ v, z' i v • b v = 0)
    (hrel : ∀ u v, (u, v) ∉ E →
      a u ∈ Submodule.span ℚ (a '' (nbL E v : Set (Fin p))) ∨
      b v ∈ Submodule.span ℚ (b '' (nbR E u : Set (Fin q)))) :
    (t - 1) * d + k * d' + r * r' ≤ E.card := by
  classical
  let A : Fin q → Submodule ℚ (Fin r → ℚ) := fun v => Submodule.span ℚ (a '' (nbL E v : Set (Fin p)))
  have h3 := step3 (k := k) a b A I' z' (fun i => Submodule.span ℚ (a '' (comL E (I' i) : Set (Fin p))))
    (fun i => hgen _ (by have := hI' i; omega))
    (by
      intro i v hv
      apply Submodule.span_mono
      apply Set.image_mono
      intro u hu
      have h : I' i ⊆ nbR E u := by simpa [comL] using hu
      have := h hv
      simpa [nbL, nbR] using this)
    hz0' hzi' hzb ha hb
    (by
      intro M hM u v
      have hedge : ∀ u v, (u, v) ∈ E → (fun i j => a u i * b v j) ∈ M := by
        intro u v h
        exact hM v (a u) (Submodule.subset_span ⟨u, by simpa [nbL] using h, rfl⟩)
      by_cases h : (u, v) ∈ E
      · exact hedge u v h
      · rcases hrel u v h with h | h
        · exact hM v (a u) h
        · let F : (Fin r' → ℚ) →ₗ[ℚ] (Fin r → Fin r' → ℚ) :=
            { toFun := fun y i j => a u i * y j
              map_add' := by intro x y; ext i j; simp [mul_add]
              map_smul' := by intro c x; ext i j; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
          have h5 : Submodule.span ℚ (b '' (nbR E u : Set (Fin q))) ≤ M.comap F := by
            apply Submodule.span_le.2
            rintro _ ⟨w, hw, rfl⟩
            exact hedge u w (by simpa [nbR] using hw)
          exact h5 h)
  have h2 := Finset.sum_le_sum fun v (_ : v ∈ (univ : Finset (Fin q))) => step2 a I z hz0 hzi hza (nbL E v)
  rw [sum_nbL, Finset.sum_add_distrib] at h2
  have h4 : (t - 1) * d ≤ ∑ v, (univ.filter fun i => I i ⊆ nbL E v).card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    have : ∀ i, t - 1 ≤ (∑ v, if I i ⊆ nbL E v then 1 else 0) := by
      intro i; have := hI i; rwa [comR, Finset.card_filter] at this
    calc (t - 1) * d = ∑ _i : Fin d, (t - 1) := by simp [mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun i _ => this i
  change r * r' + k * d' ≤ ∑ v, finrank ℚ (Submodule.span ℚ (a '' (nbL E v : Set (Fin p)))) at h3
  omega

lemma complete_erase {p q : ℕ} {E : Finset (Fin p × Fin q)} {u : Fin p} {v : Fin q} {Q : Finset (Fin p)}
    {R : Finset (Fin q)} (h : Complete (insert (u, v) E) Q R) :
    Complete E Q R ∨ (u ∈ Q ∧ v ∈ R) := by
  by_cases hu : u ∈ Q ∧ v ∈ R
  · exact Or.inr hu
  · left
    intro x hx y hy
    rcases Finset.mem_insert.1 (h x hx y hy) with h1 | h1
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h1
      exact absurd ⟨hx, hy⟩ hu
    · exact h1

/-- For `K_{s,t}`-free graphs the two notions of saturation agree. -/
lemma Saturated.newCopy {p q s t : ℕ} {E : Finset (Fin p × Fin q)} (h : Saturated s t E) :
    NewCopySaturated s t E := by
  intro u v huv
  rcases h.2 (u, v) huv with ⟨Q, R, hQ, hR, hc⟩ | ⟨Q, R, hQ, hR, hc⟩
  · rcases complete_erase hc with h1 | ⟨hu, hv⟩
    · exact absurd (Or.inl ⟨Q, R, hQ, hR, h1⟩) h.1
    · exact ⟨Q, R, hu, hv, Or.inl ⟨hQ, hR⟩, hc⟩
  · rcases complete_erase hc with h1 | ⟨hu, hv⟩
    · exact absurd (Or.inr ⟨Q, R, hQ, hR, h1⟩) h.1
    · exact ⟨Q, R, hu, hv, Or.inr ⟨hQ, hR⟩, hc⟩

/-- Step 4, first half: both edge bounds hold with the same `r`, `r'` (`s = k+1`; sides may differ). -/
theorem two_bounds {p q k t : ℕ} (hkt : k + 1 ≤ t) (hp : k ≤ p) (hq : k ≤ q) (E : Finset (Fin p × Fin q))
    (hE : NewCopySaturated (k + 1) t E) :
    ∃ r r' d d', d + r = p ∧ d' + r' = q ∧ k ≤ r ∧ k ≤ r' ∧
      (t - 1) * d + k * d' + r * r' ≤ E.card ∧ (t - 1) * d' + k * d + r * r' ≤ E.card := by
  classical
  obtain ⟨d, r, a, I, z, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
    side p k hp (fun Q => Q.card = k + 1 ∧ t - 1 ≤ (comR E Q).card) (fun Q h => h.1)
  obtain ⟨d', r', b, I', z', h1', h2', h3', h4', h5', h6', h7', h8', h9'⟩ :=
    side q k hq (fun Q => Q.card = k + 1 ∧ t - 1 ≤ (comL E Q).card) (fun Q h => h.1)
  have hrel : ∀ u v, (u, v) ∉ E →
      a u ∈ Submodule.span ℚ (a '' (nbL E v : Set (Fin p))) ∨
      b v ∈ Submodule.span ℚ (b '' (nbR E u : Set (Fin q))) := by
    intro u v huv
    obtain ⟨Q, R, hu, hv, ⟨hQ, hR⟩ | ⟨hQ, hR⟩, hc⟩ := hE u v huv
    · left
      have hmem : ∀ x ∈ Q, ∀ y ∈ R, (x ≠ u ∨ y ≠ v) → (x, y) ∈ E := by
        intro x hx y hy hxy
        rcases Finset.mem_insert.1 (hc x hx y hy) with h | h
        · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
          simp at hxy
        · exact h
      have hge : t - 1 ≤ (comR E Q).card := by
        rw [← hR, ← Finset.card_erase_of_mem hv]
        apply Finset.card_le_card
        intro y hy
        simp only [comR, mem_filter, mem_univ, true_and]
        intro x hx
        simpa [nbL] using hmem x hx y (Finset.mem_of_mem_erase hy) (Or.inr (Finset.ne_of_mem_erase hy))
      refine Submodule.span_mono (Set.image_mono ?_) (h4 Q ⟨hQ, hge⟩ u hu)
      rintro x ⟨hx, hxu⟩
      simpa [nbL] using hmem x hx v hv (Or.inl hxu)
    · right
      have hmem : ∀ x ∈ Q, ∀ y ∈ R, (x ≠ u ∨ y ≠ v) → (x, y) ∈ E := by
        intro x hx y hy hxy
        rcases Finset.mem_insert.1 (hc x hx y hy) with h | h
        · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
          simp at hxy
        · exact h
      have hge : t - 1 ≤ (comL E R).card := by
        rw [← hQ, ← Finset.card_erase_of_mem hu]
        apply Finset.card_le_card
        intro x hx
        simp only [comL, mem_filter, mem_univ, true_and]
        intro y hy
        simpa [nbR] using hmem x (Finset.mem_of_mem_erase hx) y hy (Or.inl (Finset.ne_of_mem_erase hx))
      refine Submodule.span_mono (Set.image_mono ?_) (h4' R ⟨hR, hge⟩ v hv)
      rintro y ⟨hy, hyv⟩
      simpa [nbR] using hmem u hu y hy (Or.inr hyv)
  refine ⟨r, r', d, d', h1, h1', h2, h2', ?_, ?_⟩
  · exact half hkt E a b I z I' z' h3 h3' h5 (fun i => (h6 i).2) (fun i => (h6' i).2) h7 h8 h9 h7' h8' h9' hrel
  · let F : Finset (Fin q × Fin p) := E.map (Equiv.prodComm _ _).toEmbedding
    have hF : ∀ u v, (v, u) ∈ F ↔ (u, v) ∈ E := by
      intro u v; simp [F]
    have hL : ∀ u, nbL F u = nbR E u := by
      intro u; ext v; simp [nbL, nbR, hF]
    have hR : ∀ v, nbR F v = nbL E v := by
      intro u; ext v; simp [nbL, nbR, hF]
    have hcR : ∀ R, comR F R = comL E R := by
      intro R; ext u; simp [comR, comL, hL]
    have hcL : ∀ Q, comL F Q = comR E Q := by
      intro Q; ext u; simp [comR, comL, hR]
    have := half hkt F b a I' z' I z h3' h3 h5' (fun i => by rw [hcR]; exact (h6' i).2)
      (fun i => by rw [hcL]; exact (h6 i).2) h7' h8' h9' h7 h8 h9
      (fun v u hvu => by
        rw [hL, hR]
        exact (hrel u v (fun h => hvu ((hF u v).2 h))).symm)
    have hcard : F.card = E.card := by simp [F]
    rw [hcard, mul_comm r' r] at this
    exact this

/-- **Lower bound of the Moshkovitz-Shapira conjecture**: every `K_{s,t}`-saturated `n × n` bipartite graph
(not assumed to be `K_{s,t}`-free) has at least `(s+t-2)n - ⌊(s+t-2)²/4⌋` edges. -/
theorem moshkovitz_shapira {n s t : ℕ} (hs : 1 ≤ s) (hst : s ≤ t) (hn : s - 1 ≤ n)
    (E : Finset (Fin n × Fin n)) (hE : NewCopySaturated s t E) :
    (s + t - 2) * n ≤ E.card + (s + t - 2) ^ 2 / 4 := by
  obtain ⟨k, rfl⟩ : ∃ k, s = k + 1 := ⟨s - 1, by omega⟩
  obtain ⟨l, rfl⟩ : ∃ l, t = l + 1 := ⟨t - 1, by omega⟩
  obtain ⟨r, r', d, d', h1, h1', h2, h2', hA, hB⟩ := two_bounds hst (by simpa using hn) (by simpa using hn) E hE
  have hm : k + 1 + (l + 1) - 2 = k + l := by omega
  rw [hm]
  simp only [Nat.add_sub_cancel] at hA hB
  suffices h : ((k + l) * n - E.card) * 4 ≤ (k + l) ^ 2 by
    have := (Nat.le_div_iff_mul_le (by norm_num : 0 < 4)).2 h
    omega
  rcases Nat.le_total ((k + l) * n) E.card with h0 | h0
  · rw [Nat.sub_eq_zero_of_le h0]; simp
  zify [h0] at *
  have e1 : (d : ℤ) = n - r := by linarith
  have e2 : (d' : ℤ) = n - r' := by linarith
  rw [e1, e2] at hA hB
  rcases le_total (r' : ℤ) r with h | h
  · nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h2'), sq_nonneg ((k : ℤ) + l - 2 * r')]
  · nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h2), sq_nonneg ((k : ℤ) + l - 2 * r)]

/-- the function `f` of PROOF_MS.md, Theorem 2: both bounds together give `f r ≤ e` for some `r ≥ k`. -/
lemma unequal_core (p D k l e r r' : ℤ) (hkl : k ≤ l) (hD : 0 ≤ D) (hr : k ≤ r) (hr' : k ≤ r')
    (h1 : l * (p - r) + k * (p + D - r') + r * r' ≤ e) (h2 : k * (p - r) + l * (p + D - r') + r * r' ≤ e) :
    ∃ x, k ≤ x ∧ (k + l) * p + x ^ 2 + (D - (k + l)) * x ≤ e := by
  rcases le_total (r + D) r' with h | h
  · exact ⟨r, hr, by nlinarith [mul_nonneg (sub_nonneg.2 hr) (sub_nonneg.2 h)]⟩
  · by_cases hx : k ≤ r' - D
    · exact ⟨r' - D, hx, by nlinarith [mul_nonneg (sub_nonneg.2 hr') (sub_nonneg.2 h)]⟩
    · push Not at hx
      refine ⟨k, le_rfl, ?_⟩
      nlinarith [mul_nonneg (sub_nonneg.2 hr) (sub_nonneg.2 hr'),
        mul_nonneg (sub_nonneg.2 hkl) (by linarith : (0 : ℤ) ≤ k + D - r')]

/-- **Unequal sides**, `D = q - p ≤ t - s`: at least `(s+t-2)p - ⌊(s+t-2-D)²/4⌋` edges. -/
theorem unequal_small {p D s t : ℕ} (hs : 1 ≤ s) (hst : s ≤ t) (hp : s - 1 ≤ p) (_hD : D ≤ t - s)
    (E : Finset (Fin p × Fin (p + D))) (hE : NewCopySaturated s t E) :
    (s + t - 2) * p ≤ E.card + (s + t - 2 - D) ^ 2 / 4 := by
  obtain ⟨k, rfl⟩ : ∃ k, s = k + 1 := ⟨s - 1, by omega⟩
  obtain ⟨l, rfl⟩ : ∃ l, t = l + 1 := ⟨t - 1, by omega⟩
  obtain ⟨r, r', d, d', h1, h1', h2, h2', hA, hB⟩ := two_bounds hst (by omega) (by omega) E hE
  obtain ⟨j, hj⟩ : ∃ j, k + l = D + j := ⟨k + l - D, by omega⟩
  rw [show k + 1 + (l + 1) - 2 = k + l by omega, show k + l - D = j by omega]
  simp only [Nat.add_sub_cancel] at hA hB
  suffices h : ((k + l) * p - E.card) * 4 ≤ j ^ 2 by
    have := (Nat.le_div_iff_mul_le (by norm_num : 0 < 4)).2 h
    omega
  rcases Nat.le_total ((k + l) * p) E.card with h0 | h0
  · rw [Nat.sub_eq_zero_of_le h0]; simp
  zify [h0] at hA hB hj h1 h1' h2 h2' hst ⊢
  obtain ⟨x, _, hx⟩ := unequal_core p D k l E.card r r' (by linarith) (by positivity) h2 h2'
    (by rw [show (p : ℤ) - r = d by linarith, show (p : ℤ) + D - r' = d' by linarith]; exact hA)
    (by rw [show (p : ℤ) - r = d by linarith, show (p : ℤ) + D - r' = d' by linarith]; linarith)
  have : (D : ℤ) - (k + l) = - j := by linarith
  rw [this] at hx
  nlinarith [sq_nonneg ((j : ℤ) - 2 * x)]

/-- **Unequal sides**, `D = q - p ≥ t - s`: at least `(t-1)(p-s+1) + (s-1)q` edges. -/
theorem unequal_large {p D s t : ℕ} (hs : 1 ≤ s) (hst : s ≤ t) (hp : s - 1 ≤ p) (hD : t - s ≤ D)
    (E : Finset (Fin p × Fin (p + D))) (hE : NewCopySaturated s t E) :
    (t - 1) * (p - (s - 1)) + (s - 1) * (p + D) ≤ E.card := by
  obtain ⟨k, rfl⟩ : ∃ k, s = k + 1 := ⟨s - 1, by omega⟩
  obtain ⟨l, rfl⟩ : ∃ l, t = l + 1 := ⟨t - 1, by omega⟩
  obtain ⟨r, r', d, d', h1, h1', h2, h2', hA, hB⟩ := two_bounds hst (by omega) (by omega) E hE
  simp only [Nat.add_sub_cancel] at hA hB hp ⊢
  have hD' : l ≤ k + D := by omega
  zify [hp] at hA hB h1 h1' h2 h2' hst hD' ⊢
  obtain ⟨x, hx0, hx⟩ := unequal_core p D k l E.card r r' (by linarith) (by positivity) h2 h2'
    (by rw [show (p : ℤ) - r = d by linarith, show (p : ℤ) + D - r' = d' by linarith]; exact hA)
    (by rw [show (p : ℤ) - r = d by linarith, show (p : ℤ) + D - r' = d' by linarith]; linarith)
  nlinarith [mul_nonneg (sub_nonneg.2 hx0) (by linarith : (0 : ℤ) ≤ x + D - l)]

/-! ### The known construction -/

lemma count_mod (w c a b : ℕ) (hw : c ≤ w) :
    ((Finset.Ico b (b + w)).filter fun y => (a + y) % w < c).card = c := by
  have hper : Function.Periodic (fun z => z % w < c) w := by intro z; simp
  have h1 : ((Finset.Ico b (b + w)).filter fun y => (a + y) % w < c).card
      = ((Finset.Ico (a + b) (a + b + w)).filter fun z => z % w < c).card := by
    apply Finset.card_bij (fun y _ => a + y)
    · intro y hy; simp only [mem_filter, Finset.mem_Ico] at hy ⊢; omega
    · intro y _ z _ h; omega
    · intro z hz
      simp only [mem_filter, Finset.mem_Ico] at hz
      exact ⟨z - a, by
        simp only [mem_filter, Finset.mem_Ico]
        rw [show a + (z - a) = z by omega]
        exact ⟨by omega, hz.2⟩, by omega⟩
  rw [h1, Nat.filter_Ico_card_eq_of_periodic _ _ _ hper, Nat.count_eq_card_filter_range]
  have : (Finset.range w).filter (fun z => z % w < c) = Finset.range c := by
    ext z
    simp only [mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨h2, h3⟩; rwa [Nat.mod_eq_of_lt h2] at h3
    · intro h2; exact ⟨by omega, by rw [Nat.mod_eq_of_lt (by omega)]; exact h2⟩
  rw [this, Finset.card_range]

/-- adjacency rule of the construction; `k = s-1`, `c = t-s`, `w = n-v` -/
def rule (v k c w x y : ℕ) : Prop :=
  if x < v then (if y < v then True else x < k) else (if y < v then y < k else (x + y) % w < c)

instance (v k c w x y : ℕ) : Decidable (rule v k c w x y) := by unfold rule; infer_instance

def constr (v k c w n : ℕ) : Finset (Fin n × Fin n) := univ.filter fun e => rule v k c w e.1.val e.2.val

lemma rule_symm (v k c w x y : ℕ) : rule v k c w x y ↔ rule v k c w y x := by
  unfold rule; rw [add_comm x y]; split_ifs <;> simp_all

lemma card_fin_filter (n : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ((univ : Finset (Fin n)).filter fun y => P y.val).card = ((Finset.range n).filter P).card := by
  apply Finset.card_bij (fun y _ => y.val)
  · intro y hy; simpa using hy
  · intro y _ z _ h; exact Fin.ext h
  · intro z hz
    simp only [mem_filter, Finset.mem_range] at hz
    exact ⟨⟨z, hz.1⟩, by simpa using hz.2, rfl⟩

lemma deg_hi {v k c w x : ℕ} (hk : k ≤ v) (hc : c ≤ w) (hx : v ≤ x) :
    ((Finset.range (v + w)).filter fun y => rule v k c w x y).card = k + c := by
  have : (Finset.range (v + w)).filter (fun y => rule v k c w x y)
      = Finset.range k ∪ (Finset.Ico v (v + w)).filter fun y => (x + y) % w < c := by
    ext y
    simp only [mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_Ico, rule, not_lt.2 hx, ite_false]
    by_cases hy : y < v
    · simp only [hy, ite_true]; omega
    · simp only [hy, ite_false]
      constructor
      · rintro ⟨h1, h2⟩; exact Or.inr ⟨⟨by omega, h1⟩, h2⟩
      · rintro (h1 | ⟨h1, h2⟩)
        · omega
        · exact ⟨h1.2, h2⟩
  rw [this, Finset.card_union_of_disjoint, count_mod _ _ _ _ hc, Finset.card_range]
  rw [Finset.disjoint_left]
  intro y h1 h2
  simp only [mem_filter, Finset.mem_range, Finset.mem_Ico] at h1 h2
  omega

lemma deg_lo1 {v k c w x : ℕ} (hk : k ≤ v) (hx : x < k) :
    ((Finset.range (v + w)).filter fun y => rule v k c w x y).card = v + w := by
  rw [Finset.filter_true_of_mem, Finset.card_range]
  intro y _
  simp only [rule, show x < v by omega, ite_true, hx]
  split_ifs <;> trivial

lemma deg_lo2 {v k c w x : ℕ} (hx : k ≤ x) (hxv : x < v) :
    ((Finset.range (v + w)).filter fun y => rule v k c w x y).card = v := by
  have : (Finset.range (v + w)).filter (fun y => rule v k c w x y) = Finset.range v := by
    ext y
    simp only [mem_filter, Finset.mem_range, rule, hxv, ite_true, not_lt.2 hx]
    split_ifs with h <;> simp [h] ; omega
  rw [this, Finset.card_range]

lemma card_constr {v k c w : ℕ} (hk : k ≤ v) (hc : c ≤ w) :
    (constr v k c w (v + w)).card = k * (v + w) + (v - k) * v + w * (k + c) := by
  rw [← sum_nbR]
  have h1 : ∀ u : Fin (v + w), (nbR (constr v k c w (v + w)) u).card
      = ((Finset.range (v + w)).filter fun y => rule v k c w u.val y).card := by
    intro u
    rw [← card_fin_filter]
    simp [nbR, constr]
  rw [Finset.sum_congr rfl fun u _ => h1 u,
    Fin.sum_univ_eq_sum_range (fun x => ((Finset.range (v + w)).filter fun y => rule v k c w x y).card)]
  rw [Finset.sum_range_add, ← Nat.add_sub_cancel' hk, Finset.sum_range_add]
  rw [Finset.sum_congr rfl fun x hx => deg_lo1 (by omega) (Finset.mem_range.1 hx)]
  rw [Finset.sum_congr rfl fun x hx => deg_lo2 (x := k + x) (by omega) (by have := Finset.mem_range.1 hx; omega)]
  rw [Finset.sum_congr rfl fun x _ => deg_hi (x := k + (v - k) + x) (by omega) hc (by omega)]
  simp

lemma hasK_swap {n v k c w i j : ℕ} (h : HasK (constr v k c w n) i j) : HasK (constr v k c w n) j i := by
  obtain ⟨Q, R, hQ, hR, hc⟩ := h
  refine ⟨R, Q, hR, hQ, fun x hx y hy => ?_⟩
  have := hc y hy x hx
  simp only [constr, mem_filter, mem_univ, true_and] at this ⊢
  exact (rule_symm _ _ _ _ _ _).1 this

lemma constr_saturated {v k c w : ℕ} (hk : k ≤ v) (hc : c ≤ w) (hv : v ≤ k + c) :
    Saturated (k + 1) (k + c + 1) (constr v k c w (v + w)) := by
  classical
  set E := constr v k c w (v + w) with hEdef
  have hmem : ∀ x y : Fin (v + w), (x, y) ∈ E ↔ rule v k c w x.val y.val := by
    intro x y; simp [hEdef, constr]
  have hdeg : ∀ x : Fin (v + w), v ≤ x.val → (nbR E x).card = k + c := by
    intro x hx
    rw [← deg_hi hk hc hx, ← card_fin_filter]
    simp [nbR, hmem]
  have hfree : ¬ HasK E (k + 1) (k + c + 1) := by
    rintro ⟨Q, R, hQ, hR, hC⟩
    have hy : ∃ y ∈ R, v ≤ y.val := by
      by_contra hcon
      push Not at hcon
      have := Finset.card_le_card_of_injOn (s := R) (t := Finset.range v) (fun y => y.val)
        (fun y hy => by simpa using hcon y hy) (fun a _ b _ h => Fin.ext h)
      rw [Finset.card_range] at this
      omega
    obtain ⟨y, hyR, hyv⟩ := hy
    have hQk : ∀ x ∈ Q, x.val < k := by
      intro x hx
      by_cases hxv : v ≤ x.val
      · have h1 : R ⊆ nbR E x := by
          intro z hz; simpa [nbR] using hC x hx z hz
        have := Finset.card_le_card h1
        rw [hdeg x hxv] at this
        omega
      · have := (hmem x y).1 (hC x hx y hyR)
        simp only [rule, not_le.1 hxv, ite_true, not_lt.2 hyv, ite_false] at this
        exact this
    have := Finset.card_le_card_of_injOn (s := Q) (t := Finset.range k) (fun y => y.val)
        (fun y hy => by simpa using hQk y hy) (fun a _ b _ h => Fin.ext h)
    rw [Finset.card_range] at this
    omega
  -- adding a non-edge at a vertex `x ≥ v`
  have hadd : ∀ x y : Fin (v + w), (x, y) ∉ E → v ≤ x.val →
      ∃ Q R : Finset (Fin (v + w)), Q.card = k + 1 ∧ R.card = k + c + 1 ∧
        ∀ a ∈ Q, ∀ b ∈ R, (a, b) = (x, y) ∨ (a, b) ∈ E := by
    intro x y hxy hx
    let S : Finset (Fin (v + w)) := univ.filter fun a => a.val < k
    have hS : S.card = k := by
      simp only [S]
      rw [card_fin_filter (v + w) (fun a => a < k)]
      have : (Finset.range (v + w)).filter (fun a => a < k) = Finset.range k := by
        ext a; simp only [mem_filter, Finset.mem_range]; omega
      rw [this, Finset.card_range]
    refine ⟨insert x S, insert y (nbR E x), ?_, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem, hS]
      simp only [S, mem_filter, mem_univ, true_and]; omega
    · rw [Finset.card_insert_of_notMem, hdeg x hx]
      simpa [nbR] using hxy
    · intro a ha b hb
      rcases Finset.mem_insert.1 ha with rfl | ha
      · rcases Finset.mem_insert.1 hb with rfl | hb
        · left; rfl
        · right; simpa [nbR] using hb
      · right
        have ha' : a.val < k := by simpa [S] using ha
        rw [hmem]
        simp only [rule, show a.val < v by omega, ite_true, ha']
        split_ifs <;> trivial
  refine ⟨?_, ?_⟩
  · rintro (h | h)
    · exact hfree h
    · exact hfree (hasK_swap h)
  · rintro ⟨x, y⟩ hxy
    by_cases hx : v ≤ x.val
    · obtain ⟨Q, R, h1, h2, h3⟩ := hadd x y hxy hx
      exact Or.inl ⟨Q, R, h1, h2, fun a ha b hb => Finset.mem_insert.2 (h3 a ha b hb)⟩
    · have hy : v ≤ y.val := by
        by_contra hy
        apply hxy
        rw [hmem]
        simp [rule, not_le.1 hx, not_le.1 hy]
      have hyx : (y, x) ∉ E := fun h => hxy ((hmem x y).2 ((rule_symm _ _ _ _ _ _).1 ((hmem y x).1 h)))
      obtain ⟨Q, R, h1, h2, h3⟩ := hadd y x hyx hy
      refine Or.inr ⟨R, Q, h2, h1, fun a ha b hb => Finset.mem_insert.2 ?_⟩
      rcases h3 b hb a ha with h | h
      · left; exact Prod.ext (Prod.ext_iff.1 h).2 (Prod.ext_iff.1 h).1
      · right; exact (hmem a b).2 ((rule_symm _ _ _ _ _ _).1 ((hmem b a).1 h))

/-- **The Moshkovitz-Shapira conjecture**, with an explicit range: for `1 ≤ s ≤ t` and
`n ≥ ⌊(s+t-2)/2⌋ + (t-s)` the minimum number of edges of a `K_{s,t}`-saturated `n × n` bipartite graph is
`(s+t-2)n - ⌊(s+t-2)²/4⌋`. -/
theorem sat_eq {n s t : ℕ} (hs : 1 ≤ s) (hst : s ≤ t) (hn : (s + t - 2) / 2 + (t - s) ≤ n) :
    IsLeast {m | ∃ E : Finset (Fin n × Fin n), Saturated s t E ∧ E.card = m}
      ((s + t - 2) * n - (s + t - 2) ^ 2 / 4) := by
  constructor
  · obtain ⟨k, rfl⟩ : ∃ k, s = k + 1 := ⟨s - 1, by omega⟩
    obtain ⟨c, rfl⟩ : ∃ c, t = k + c + 1 := ⟨t - (k + 1), by omega⟩
    obtain ⟨v, hv⟩ : ∃ v, v = (k + 1 + (k + c + 1) - 2) / 2 := ⟨_, rfl⟩
    rw [← hv] at hn
    obtain ⟨w, rfl⟩ : ∃ w, n = v + w := ⟨n - v, by omega⟩
    refine ⟨constr v k c w (v + w), constr_saturated (by omega) (by omega) (by omega), ?_⟩
    rw [card_constr (by omega) (by omega)]
    have hm : k + 1 + (k + c + 1) - 2 = 2 * k + c := by omega
    rw [hm] at hv ⊢
    obtain ⟨i, rfl⟩ : ∃ i, v = k + i := ⟨v - k, by omega⟩
    have hi : c = 2 * i ∨ c = 2 * i + 1 := by omega
    have hq : (2 * k + c) ^ 2 / 4 = (k + i) * (k + c - i) := by
      rcases hi with rfl | rfl
      · rw [show k + 2 * i - i = k + i by omega, show (2 * k + 2 * i) ^ 2 = (k + i) * (k + i) * 4 by ring]
        exact Nat.mul_div_cancel _ (by norm_num)
      · rw [show k + (2 * i + 1) - i = k + i + 1 by omega,
          show (2 * k + (2 * i + 1)) ^ 2 = 1 + (k + i) * (k + i + 1) * 4 by ring,
          Nat.add_mul_div_right _ _ (by norm_num)]
        simp
    rw [hq]
    symm
    apply Nat.sub_eq_of_eq_add
    rw [Nat.add_sub_cancel_left]
    obtain ⟨j, hj⟩ : ∃ j, k + c - i = j := ⟨_, rfl⟩
    rw [hj]
    have : c = j + i - k := by omega
    have hj' : k + c = j + i := by omega
    zify at hj' ⊢
    have : (c : ℤ) = j + i - k := by linarith
    rw [this]; ring
  · rintro m ⟨E, hE, rfl⟩
    have := moshkovitz_shapira hs hst (by omega) E hE.newCopy
    omega

/-- The same value when `E` is allowed to contain `K_{s,t}` (the definition of the original conjecture). -/
theorem sat_eq' {n s t : ℕ} (hs : 1 ≤ s) (hst : s ≤ t) (hn : (s + t - 2) / 2 + (t - s) ≤ n) :
    IsLeast {m | ∃ E : Finset (Fin n × Fin n), NewCopySaturated s t E ∧ E.card = m}
      ((s + t - 2) * n - (s + t - 2) ^ 2 / 4) := by
  obtain ⟨⟨E, hE, hm⟩, _⟩ := sat_eq hs hst hn
  refine ⟨⟨E, hE.newCopy, hm⟩, ?_⟩
  rintro m ⟨E, hE, rfl⟩
  have := moshkovitz_shapira hs hst (by omega) E hE
  omega

end MS

#print axioms MS.moshkovitz_shapira
#print axioms MS.sat_eq
#print axioms MS.sat_eq'
#print axioms MS.unequal_small
#print axioms MS.unequal_large
