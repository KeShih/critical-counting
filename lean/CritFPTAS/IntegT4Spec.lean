import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Satisfiability of `ContactIntSpecT`: linear algebra for node SUB (proved, round 1)

Design: `formalization/reports/I4-design.md` (R1.4, SUB-a and SUB-b).  Generic statements on a
finite type `ι` with weights `μ ≥ 0`; no project definitions.

* `spectral_trunc` (**SUB-a**): for a finite family `v_S : ι → ℝ` with kernel
  `K(p,p') = ∑_S v_S(p) v_S(p')`, for every `δ' > 0` there is an `L²(μ)`-orthonormal family `φ`
  with `#φ · δ'² ≤ ∑ μ μ' K²` such that `‖(1 − Π)(∑_S z_S v_S)‖²_μ ≤ δ' ∑ z_S²` for every real
  `z`.  The family is the set of eigenvectors of `√μ K √μ` (`Matrix.IsHermitian.eigenvectorBasis`)
  with eigenvalue `> δ'`, divided by `√μ`.  This replaces the deterministic herding (I16)/(I17) of
  integration.md §3 for an **existence** proof.
* `vec_quad_le` (**SUB-b**): a weighted quadratic bound for real coefficients holds for
  coefficients in any real inner-product space (orthonormal basis of the span, as in TENSOR).
* `wP` (the projection `∑_k φ_k ⊗ ⟨μ φ_k, ·⟩`), `wP_selfadj`, `wP_resid_le`, and the weighted
  Cauchy–Schwarz inequality `abs_sum_inner_le`.
-/

set_option linter.unusedSectionVars false

open Finset Matrix
open scoped RealInnerProductSpace

namespace CritFPTAS.I4

section Spec

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem euc_inner (x y : EuclideanSpace ℝ ι) : ⟪x, y⟫ = ∑ p, x p * y p := by
  simp [PiLp.inner_apply, mul_comm]

/-- coordinates of an orthonormal basis of `EuclideanSpace ℝ ι` -/
theorem onb_ortho (U : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι)) (k l : ι) :
    ∑ p, U k p * U l p = if k = l then 1 else 0 := by
  rw [← euc_inner]
  exact orthonormal_iff_ite.1 U.orthonormal k l

theorem onb_parseval (U : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι)) (x : ι → ℝ) :
    ∑ k, (∑ p, U k p * x p) ^ 2 = ∑ p, x p ^ 2 := by
  have h := U.sum_sq_inner_right (WithLp.toLp 2 x)
  rw [EuclideanSpace.real_norm_sq_eq] at h
  simpa [euc_inner] using h

theorem onb_expand (U : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι)) (x : ι → ℝ) (p : ι) :
    x p = ∑ k, (∑ q, U k q * x q) * U k p := by
  have h := U.sum_repr' (WithLp.toLp 2 x)
  have h2 := congrArg (fun y : EuclideanSpace ℝ ι => y p) h
  simp only [euc_inner] at h2
  rw [← h2]
  simp [WithLp.ofLp_sum, Finset.sum_apply]

/-- Orthonormal expansions: `∑_p (∑_k d_k U_k p)(∑_l c_l U_l p) = ∑_k d_k c_k`. -/
theorem onb_pair (U : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι)) (c e : ι → ℝ) :
    ∑ p, (∑ k, c k * U k p) * (∑ l, e l * U l p) = ∑ k, c k * e k := by
  have key : ∀ k l, ∑ p, c k * U k p * (e l * U l p) = c k * e l * (if k = l then 1 else 0) := by
    intro k l
    rw [← onb_ortho U k l, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => by ring
  calc ∑ p, (∑ k, c k * U k p) * (∑ l, e l * U l p)
      = ∑ p, ∑ k, ∑ l, c k * U k p * (e l * U l p) := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun p _ => Finset.sum_comm
    _ = ∑ k, ∑ l, ∑ p, c k * U k p * (e l * U l p) := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ => Finset.sum_comm
    _ = ∑ k, ∑ l, c k * e l * (if k = l then 1 else 0) := by simp only [key]
    _ = ∑ k, c k * e k := by simp

theorem gram_sum {σ : Type*} [Fintype σ] (y : ι → ℝ) (B : ι → σ → ℝ) :
    ∑ S, (∑ p, y p * B p S) ^ 2 = ∑ p, y p * ∑ p', (∑ S, B p S * B p' S) * y p' := by
  have hsq : ∀ S, (∑ p, y p * B p S) ^ 2 = ∑ p, ∑ p', (y p * B p S) * (y p' * B p' S) := by
    intro S; rw [sq, Finset.sum_mul_sum]
  simp only [hsq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p' _ => ?_
  rw [Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun S _ => by ring

/-- **Spectral truncation (SUB-a).** For weights `μ ≥ 0` on a finite type and a finite family of
functions `v_S`, with kernel `K(p,p') = ∑_S v_S(p) v_S(p')` and `HS = ∑ μ μ' K²`, for every
`δ' > 0` there is an `L²(μ)`-orthonormal family `φ` of at most `HS/δ'²` functions such that the
residual of every `g = ∑_S z_S v_S` after projecting on `span φ` has `‖(1−Π) g‖²_μ ≤ δ' ∑ z_S²`.
(Eigenvectors of `√μ K √μ` with eigenvalue `> δ'`.) -/
theorem spectral_trunc {σ : Type*} [Fintype σ] (μ : ι → ℝ) (hμ : ∀ p, 0 ≤ μ p) (v : σ → ι → ℝ)
    {δ' : ℝ} (hδ : 0 < δ') :
    ∃ (m : ℕ) (φ : Fin m → ι → ℝ),
      (m : ℝ) * δ' ^ 2 ≤ ∑ p, ∑ p', μ p * μ p' * (∑ S, v S p * v S p') ^ 2 ∧
      (∀ k l, ∑ p, μ p * φ k p * φ l p = if k = l then 1 else 0) ∧
      ∀ z : σ → ℝ, ∑ p, μ p * ((∑ S, z S * v S p) -
          ∑ k, φ k p * ∑ p', μ p' * φ k p' * (∑ S, z S * v S p')) ^ 2 ≤ δ' * ∑ S, z S ^ 2 := by
  classical
  set s : ι → ℝ := fun p => Real.sqrt (μ p) with hs
  have hs2 : ∀ p, s p * s p = μ p := fun p => Real.mul_self_sqrt (hμ p)
  set B : Matrix ι σ ℝ := fun p S => s p * v S p with hB
  have hG : (B * Bᴴ).IsHermitian := isHermitian_mul_conjTranspose_self B
  set G := B * Bᴴ with hGdef
  have hGapp : ∀ p p', G p p' = ∑ S, B p S * B p' S := by
    intro p p'
    simp [hGdef, Matrix.mul_apply]
  set U := hG.eigenvectorBasis with hU
  set lam := hG.eigenvalues with hlam
  have heig : ∀ k p, ∑ p', G p p' * U k p' = lam k * U k p := by
    intro k p
    have := congrFun (hG.mulVec_eigenvectorBasis k) p
    simpa [Matrix.mulVec, dotProduct] using this
  have hBapp : ∀ p S, B p S = s p * v S p := fun p S => rfl
  -- eigenvectors of nonzero eigenvalues vanish off the support of `μ`
  have hzero : ∀ k p, lam k ≠ 0 → μ p = 0 → U k p = 0 := by
    intro k p hk hp
    have hs0 : s p = 0 := by simp [hs, hp]
    have h0 : ∑ p', G p p' * U k p' = 0 := by
      refine Finset.sum_eq_zero fun p' _ => ?_
      rw [hGapp]; simp [hBapp, hs0]
    rw [heig] at h0
    exact (mul_eq_zero.1 h0).resolve_left hk
  set Kp : Finset ι := Finset.univ.filter (fun k => δ' < lam k) with hKp
  set m := Kp.card with hm
  set κ : Fin m → ι := fun i => (Kp.equivFin.symm i : ι) with hκ
  have hκmem : ∀ i, κ i ∈ Kp := fun i => (Kp.equivFin.symm i).2
  have hκinj : Function.Injective κ := fun i j h => Kp.equivFin.symm.injective (Subtype.ext h)
  have hsumK : ∀ F : ι → ℝ, ∑ i, F (κ i) = ∑ k ∈ Kp, F k := by
    intro F
    rw [← Finset.sum_coe_sort Kp F]
    exact Equiv.sum_comp Kp.equivFin.symm (fun k : Kp => F k)
  set φ : Fin m → ι → ℝ := fun i p => U (κ i) p / s p with hφ
  have hsφ : ∀ i p, s p * φ i p = U (κ i) p := by
    intro i p
    by_cases hp : μ p = 0
    · have hs0 : s p = 0 := by simp [hs, hp]
      have hlam : lam (κ i) ≠ 0 := by
        have := (Finset.mem_filter.1 (hκmem i)).2
        exact ne_of_gt (hδ.trans this)
      rw [hs0, zero_mul, hzero _ _ hlam hp]
    · have hpos : 0 < s p := Real.sqrt_pos.2 (lt_of_le_of_ne (hμ p) (Ne.symm hp))
      simp only [hφ]
      field_simp
  refine ⟨m, φ, ?_, ?_, ?_⟩
  · -- the count
    have h1 : (m : ℝ) * δ' ^ 2 ≤ ∑ k ∈ Kp, lam k ^ 2 := by
      have hle : ∀ k ∈ Kp, δ' ^ 2 ≤ lam k ^ 2 := fun k hk => by
        have := (Finset.mem_filter.1 hk).2
        nlinarith
      calc (m : ℝ) * δ' ^ 2 = ∑ _k ∈ Kp, δ' ^ 2 := by simp [hm]
        _ ≤ _ := Finset.sum_le_sum hle
    have h2 : ∑ k ∈ Kp, lam k ^ 2 ≤ ∑ k, lam k ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
    have h3 : ∑ k, lam k ^ 2 = ∑ p, ∑ p', G p p' ^ 2 := by
      have e1 : ∀ k, lam k ^ 2 = ∑ p, (∑ p', U k p' * G p p') ^ 2 := by
        intro k
        have hk1 : ∑ p, U k p * U k p = 1 := by simpa using onb_ortho U k k
        calc lam k ^ 2 = lam k ^ 2 * ∑ p, U k p * U k p := by rw [hk1, mul_one]
          _ = ∑ p, (lam k * U k p) ^ 2 := by rw [Finset.mul_sum]; congr 1; ext p; ring
          _ = ∑ p, (∑ p', U k p' * G p p') ^ 2 := by
              refine Finset.sum_congr rfl fun p _ => ?_
              rw [← heig]
              congr 1
              exact Finset.sum_congr rfl fun p' _ => mul_comm _ _
      rw [Finset.sum_congr rfl fun k _ => e1 k, Finset.sum_comm]
      exact Finset.sum_congr rfl fun p _ => onb_parseval U (fun p' => G p p')
    have h4 : ∀ p p', G p p' ^ 2 = μ p * μ p' * (∑ S, v S p * v S p') ^ 2 := by
      intro p p'
      rw [hGapp]
      have : ∑ S, B p S * B p' S = (s p * s p') * ∑ S, v S p * v S p' := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun S _ => by rw [hBapp, hBapp]; ring
      rw [this, mul_pow, ← hs2 p, ← hs2 p']
      ring
    calc (m : ℝ) * δ' ^ 2 ≤ ∑ p, ∑ p', G p p' ^ 2 := h1.trans (h2.trans h3.le)
      _ = _ := by simp only [h4]
  · -- orthonormality
    intro i j
    have : ∀ p, μ p * φ i p * φ j p = U (κ i) p * U (κ j) p := by
      intro p
      rw [← hsφ i p, ← hsφ j p, ← hs2 p]
      ring
    simp only [this]
    rw [onb_ortho]
    simp [hκinj.eq_iff]
  · -- the residual
    intro z
    set x : ι → ℝ := fun p => s p * ∑ S, z S * v S p with hx
    set c : ι → ℝ := fun k => ∑ p, U k p * x p with hc
    set dd : ι → ℝ := fun k => if k ∈ Kp then 0 else c k with hdd
    have hexp : ∀ p, x p = ∑ k, c k * U k p := fun p => onb_expand U x p
    have hterm : ∀ p, μ p * ((∑ S, z S * v S p) -
        ∑ i, φ i p * ∑ p', μ p' * φ i p' * (∑ S, z S * v S p')) ^ 2 =
        (∑ k, dd k * U k p) ^ 2 := by
      intro p
      have e1 : ∀ i, ∑ p', μ p' * φ i p' * (∑ S, z S * v S p') = c (κ i) := by
        intro i
        refine Finset.sum_congr rfl fun p' _ => ?_
        rw [← hs2 p', ← hsφ i p']
        simp only [hx]
        ring
      have e2 : s p * ∑ i, φ i p * c (κ i) = ∑ k ∈ Kp, c k * U k p := by
        rw [Finset.mul_sum, ← hsumK (fun k => c k * U k p)]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← hsφ i p]
        ring
      have e4 : ∑ k, dd k * U k p = ∑ k, c k * U k p - ∑ k ∈ Kp, c k * U k p := by
        rw [eq_sub_iff_add_eq, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ Kp)
          (fun k => c k * U k p), Finset.filter_mem_eq_inter, Finset.univ_inter]
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ Kp) (fun k => dd k * U k p),
          Finset.filter_mem_eq_inter, Finset.univ_inter]
        have z1 : ∑ k ∈ Kp, dd k * U k p = 0 :=
          Finset.sum_eq_zero fun k hk => by simp [hdd, hk]
        have z2 : ∑ k ∈ Finset.univ.filter (fun k => k ∉ Kp), dd k * U k p =
            ∑ k ∈ Finset.univ.filter (fun k => k ∉ Kp), c k * U k p :=
          Finset.sum_congr rfl fun k hk => by
            simp [hdd, (Finset.mem_filter.1 hk).2]
        rw [z1, z2]
        ring
      simp only [e1]
      rw [e4, ← e2, ← hexp, ← hs2 p]
      simp only [hx]
      ring
    simp only [hterm]
    rw [show ∑ p, (∑ k, dd k * U k p) ^ 2 = ∑ p, (∑ k, dd k * U k p) * (∑ l, dd l * U l p) from
      Finset.sum_congr rfl fun p _ => sq _, onb_pair U dd dd]
    -- the bound `∑ dd² ≤ δ' ∑ z²`
    set A := ∑ k, dd k * dd k with hA
    have hA0 : 0 ≤ A := Finset.sum_nonneg fun k _ => mul_self_nonneg _
    have hddc : ∀ k, dd k * c k = dd k * dd k := fun k => by simp only [hdd]; split_ifs <;> simp
    -- `⟨y, x⟩ = A`
    have hyx : ∑ p, (∑ k, dd k * U k p) * x p = A := by
      simp only [hexp]
      rw [onb_pair U dd c]
      exact Finset.sum_congr rfl fun k _ => hddc k
    -- `⟨y, x⟩ = ∑_S z_S w_S`
    set w : σ → ℝ := fun S => ∑ p, (∑ k, dd k * U k p) * (s p * v S p) with hw
    have hxw : ∑ p, (∑ k, dd k * U k p) * x p = ∑ S, z S * w S := by
      simp only [hx, hw, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun p _ => by ring
    -- `‖w‖² ≤ δ' A`
    have hww : ∑ S, w S ^ 2 = ∑ k, dd k * (dd k * lam k) := by
      have e1 : ∑ S, w S ^ 2 = ∑ p, (∑ k, dd k * U k p) * ∑ p', G p p' * (∑ k, dd k * U k p') := by
        rw [gram_sum (fun p => ∑ k, dd k * U k p) B]
        simp only [hGapp]
      have e2 : ∀ p, ∑ p', G p p' * (∑ k, dd k * U k p') = ∑ k, (dd k * lam k) * U k p := by
        intro p
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        have := heig k p
        calc ∑ p', G p p' * (dd k * U k p') = dd k * ∑ p', G p p' * U k p' := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p' _ => by ring
          _ = dd k * lam k * U k p := by rw [this]; ring
      rw [e1]
      simp only [e2]
      exact onb_pair U dd (fun k => dd k * lam k)
    have hlamA : ∑ k, dd k * (dd k * lam k) ≤ δ' * A := by
      rw [hA, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      by_cases hk : k ∈ Kp
      · simp [hdd, hk]
      · have hl : lam k ≤ δ' := by
          by_contra h
          exact hk (Finset.mem_filter.2 ⟨Finset.mem_univ _, lt_of_not_ge h⟩)
        nlinarith [mul_self_nonneg (dd k)]
    have hCS : A ^ 2 ≤ (∑ S, z S ^ 2) * (δ' * A) := by
      have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ z w
      rw [← hxw, hyx] at this
      calc A ^ 2 ≤ (∑ S, z S ^ 2) * ∑ S, w S ^ 2 := this
        _ ≤ (∑ S, z S ^ 2) * (δ' * A) := by
            rw [hww]
            exact mul_le_mul_of_nonneg_left hlamA (Finset.sum_nonneg fun S _ => sq_nonneg _)
    rcases hA0.lt_or_eq with hpos | hzero'
    · have : A * A ≤ A * (δ' * ∑ S, z S ^ 2) := by nlinarith
      exact le_of_mul_le_mul_left this hpos
    · rw [← hzero']
      exact mul_nonneg hδ.le (Finset.sum_nonneg fun S _ => sq_nonneg _)

/-- **Vector-valued extension (SUB-b)**: a weighted quadratic bound for real coefficient vectors
holds for coefficients in any real inner-product space (orthonormal basis of the span). -/
theorem vec_quad_le {σ F : Type*} [Fintype σ] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (μ : ι → ℝ) (q : ι → σ → ℝ) (c : ℝ)
    (H : ∀ z : σ → ℝ, ∑ p, μ p * (∑ S, q p S * z S) ^ 2 ≤ c * ∑ S, z S ^ 2) (y : σ → F) :
    ∑ p, μ p * ‖∑ S, q p S • y S‖ ^ 2 ≤ c * ∑ S, ‖y S‖ ^ 2 := by
  set W : Submodule ℝ F := Submodule.span ℝ (Set.range y) with hW
  have : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ (Set.finite_range y)
  let b := stdOrthonormalBasis ℝ W
  have hmem : ∀ S, y S ∈ W := fun S => Submodule.subset_span ⟨S, rfl⟩
  have key : ∀ x ∈ W, ‖x‖ ^ 2 = ∑ k, ⟪(b k : F), x⟫ ^ 2 := by
    intro x hx
    have := b.sum_sq_inner_right ⟨x, hx⟩
    rw [Submodule.coe_norm] at this
    rw [← this]
    rfl
  have hz : ∀ p, ∑ S, q p S • y S ∈ W := fun p =>
    Submodule.sum_mem _ fun S _ => Submodule.smul_mem _ _ (hmem S)
  calc ∑ p, μ p * ‖∑ S, q p S • y S‖ ^ 2
      = ∑ k, ∑ p, μ p * (∑ S, q p S * ⟪(b k : F), y S⟫) ^ 2 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [key _ (hz p), Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [inner_sum]
        simp only [inner_smul_right]
    _ ≤ ∑ k, c * ∑ S, ⟪(b k : F), y S⟫ ^ 2 := Finset.sum_le_sum fun k _ => H _
    _ = c * ∑ S, ‖y S‖ ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        exact Finset.sum_congr rfl fun S _ => (key _ (hmem S)).symm

/-! ### Weighted projections -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The projection on `span φ` in `L²(μ; E)` (orthogonal when `φ` is `L²(μ)`-orthonormal). -/
noncomputable def wP (μ : ι → ℝ) {m : ℕ} (φ : Fin m → ι → ℝ) (X : ι → E) : ι → E :=
  fun p => ∑ k, φ k p • ∑ p', (μ p' * φ k p') • X p'

/-- The coefficient `∑_p μ(p) φ_k(p) X(p)`. -/
noncomputable def wC (μ : ι → ℝ) {m : ℕ} (φ : Fin m → ι → ℝ) (X : ι → E) (k : Fin m) : E :=
  ∑ p', (μ p' * φ k p') • X p'

theorem sum_inner_wP (μ : ι → ℝ) {m : ℕ} (φ : Fin m → ι → ℝ) (b X : ι → E) :
    ∑ p, μ p * ⟪b p, wP μ φ X p⟫ = ∑ k, ⟪wC μ φ b k, wC μ φ X k⟫ := by
  simp only [wP, wC, inner_sum, inner_smul_right, sum_inner, inner_smul_left, conj_trivial,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p' _ => Finset.sum_congr rfl fun p _ => by ring

/-- `Π` is self-adjoint in `L²(μ; E)`. -/
theorem wP_selfadj (μ : ι → ℝ) {m : ℕ} (φ : Fin m → ι → ℝ) (b X : ι → E) :
    ∑ p, μ p * ⟪b p, wP μ φ X p⟫ = ∑ p, μ p * ⟪wP μ φ b p, X p⟫ := by
  rw [sum_inner_wP]
  have : ∑ p, μ p * ⟪wP μ φ b p, X p⟫ = ∑ p, μ p * ⟪X p, wP μ φ b p⟫ :=
    Finset.sum_congr rfl fun p _ => by rw [real_inner_comm]
  rw [this, sum_inner_wP]
  exact Finset.sum_congr rfl fun k _ => real_inner_comm _ _

theorem sum_norm_wP_sq (μ : ι → ℝ) {m : ℕ} (φ : Fin m → ι → ℝ)
    (hφ : ∀ k l, ∑ p, μ p * φ k p * φ l p = if k = l then 1 else 0) (X : ι → E) :
    ∑ p, μ p * ‖wP μ φ X p‖ ^ 2 = ∑ k, ‖wC μ φ X k‖ ^ 2 := by
  have e : ∀ p, ‖wP μ φ X p‖ ^ 2 = ∑ k, ∑ l, φ k p * φ l p * ⟪wC μ φ X k, wC μ φ X l⟫ := by
    intro p
    have hw : wP μ φ X p = ∑ k, φ k p • wC μ φ X k := rfl
    rw [← real_inner_self_eq_norm_sq, hw]
    simp only [inner_sum, sum_inner, inner_smul_left, inner_smul_right, conj_trivial,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  simp only [e, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  have : ∀ l, ∑ p, μ p * (φ k p * φ l p * ⟪wC μ φ X k, wC μ φ X l⟫) =
      (if k = l then 1 else 0) * ⟪wC μ φ X k, wC μ φ X l⟫ := by
    intro l
    rw [← hφ k l, Finset.sum_mul]
    exact Finset.sum_congr rfl fun p _ => by ring
  simp only [this, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true,
    real_inner_self_eq_norm_sq]

/-- **The residual of an orthogonal projection is no larger.** -/
theorem wP_resid_le (μ : ι → ℝ) {m : ℕ} (φ : Fin m → ι → ℝ)
    (hφ : ∀ k l, ∑ p, μ p * φ k p * φ l p = if k = l then 1 else 0) (f : ι → E) :
    ∑ p, μ p * ‖f p - wP μ φ f p‖ ^ 2 ≤ ∑ p, μ p * ‖f p‖ ^ 2 := by
  have h1 : ∑ p, μ p * ‖f p - wP μ φ f p‖ ^ 2 = ∑ p, μ p * ‖f p‖ ^ 2 -
      2 * ∑ p, μ p * ⟪f p, wP μ φ f p⟫ + ∑ p, μ p * ‖wP μ φ f p‖ ^ 2 := by
    simp only [norm_sub_sq_real, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.mul_sum]
    congr 1; congr 1
    exact Finset.sum_congr rfl fun p _ => by ring
  rw [h1, sum_inner_wP, sum_norm_wP_sq μ φ hφ]
  have : 0 ≤ ∑ k, ‖wC μ φ f k‖ ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg _
  simp only [real_inner_self_eq_norm_sq]
  linarith

/-- Cauchy–Schwarz in `L²(μ; E)`. -/
theorem abs_sum_inner_le (μ : ι → ℝ) (hμ : ∀ p, 0 ≤ μ p) (f g : ι → E) :
    |∑ p, μ p * ⟪f p, g p⟫| ≤
      Real.sqrt (∑ p, μ p * ‖f p‖ ^ 2) * Real.sqrt (∑ p, μ p * ‖g p‖ ^ 2) := by
  calc |∑ p, μ p * ⟪f p, g p⟫| ≤ ∑ p, μ p * (‖f p‖ * ‖g p‖) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
        rw [abs_mul, abs_of_nonneg (hμ p)]
        exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (hμ p)
    _ = ∑ p, (Real.sqrt (μ p) * ‖f p‖) * (Real.sqrt (μ p) * ‖g p‖) := by
        refine Finset.sum_congr rfl fun p _ => ?_
        have := Real.mul_self_sqrt (hμ p)
        rw [show Real.sqrt (μ p) * ‖f p‖ * (Real.sqrt (μ p) * ‖g p‖) =
          (Real.sqrt (μ p) * Real.sqrt (μ p)) * (‖f p‖ * ‖g p‖) by ring, this]
    _ ≤ Real.sqrt (∑ p, (Real.sqrt (μ p) * ‖f p‖) ^ 2) *
          Real.sqrt (∑ p, (Real.sqrt (μ p) * ‖g p‖) ^ 2) := Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ = _ := by
        congr 2 <;> refine Finset.sum_congr rfl fun p _ => ?_ <;>
          rw [mul_pow, Real.sq_sqrt (hμ p)]

theorem wP_sub (μ : ι → ℝ) {m : ℕ} (φ : Fin m → ι → ℝ) (X Y : ι → E) (p : ι) :
    wP μ φ (fun q => X q - Y q) p = wP μ φ X p - wP μ φ Y p := by
  simp only [wP, smul_sub, Finset.sum_sub_distrib]

/-- **The vector-valued residual of the spectral truncation**: the scalar bound of
`spectral_trunc` gives `‖(1−Π)(∑_S v_S ⊗ y_S)‖²_μ ≤ δ' ∑_S ‖y_S‖²` for `E`-valued `y`. -/
theorem resid_vec {σ : Type*} [Fintype σ] (μ : ι → ℝ) (v : σ → ι → ℝ) {m : ℕ}
    (φ : Fin m → ι → ℝ) (c : ℝ)
    (hres : ∀ z : σ → ℝ, ∑ p, μ p * ((∑ S, z S * v S p) -
          ∑ k, φ k p * ∑ p', μ p' * φ k p' * (∑ S, z S * v S p')) ^ 2 ≤ c * ∑ S, z S ^ 2)
    (y : σ → E) :
    ∑ p, μ p * ‖(∑ S, v S p • y S) - wP μ φ (fun q => ∑ S, v S q • y S) p‖ ^ 2 ≤
      c * ∑ S, ‖y S‖ ^ 2 := by
  set q : ι → σ → ℝ := fun p S => v S p - ∑ k, φ k p * ∑ p', μ p' * φ k p' * v S p' with hq
  have hE : ∀ p, (∑ S, v S p • y S) - wP μ φ (fun q => ∑ S, v S q • y S) p =
      ∑ S, q p S • y S := by
    intro p
    simp only [hq, wP, sub_smul, Finset.sum_sub_distrib, Finset.smul_sum, Finset.sum_smul,
      smul_smul, Finset.mul_sum]
    congr 1
    calc ∑ k, ∑ p', ∑ S, (φ k p * (μ p' * φ k p' * v S p')) • y S
        = ∑ k, ∑ S, ∑ p', (φ k p * (μ p' * φ k p' * v S p')) • y S :=
          Finset.sum_congr rfl fun k _ => Finset.sum_comm
      _ = ∑ S, ∑ k, ∑ p', (φ k p * (μ p' * φ k p' * v S p')) • y S := Finset.sum_comm
  have hR : ∀ z : σ → ℝ, ∀ p, ∑ S, q p S * z S = (∑ S, z S * v S p) -
      ∑ k, φ k p * ∑ p', μ p' * φ k p' * (∑ S, z S * v S p') := by
    intro z p
    simp only [hq, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun S _ => by ring
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun p' _ => Finset.sum_congr rfl fun S _ => by ring
  simp only [hE]
  exact vec_quad_le μ q c (fun z => by simp only [hR]; exact hres z) y

end Spec

end CritFPTAS.I4
