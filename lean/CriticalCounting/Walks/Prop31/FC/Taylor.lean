import CriticalCounting.Walks.Prop31.FC.CauchyEst
import CriticalCounting.Walks.Prop31.FC.AO

/-!
# FC/Taylor: Taylor coefficient functions (S7.3)

Lane L7 of the Prop 3.1 campaign. Blueprint B2 §6, S7.3. Paper (`critical-counting-walks.tex`),
§7, "Checking the perturbation bounds":

> Suppose each entry of a row is analytic on a tube of width `r` about the real box of its inputs
> and of the Taylor segments used below … each entry is constant in `Y` at `X = 0`, and the
> derivative of its slot mean there is `O(Cl)` in `X`, uniformly also in the complex parameters
> … Use centered offsets from a moving mean, and Taylor integrals on segments between tuples in
> the box.

Setting (`TaylorData lo hi r n`): a holomorphic map `p` of `ℂ^N` with `p(R_{r/2}) ⊆ R_{r/2}`
(e.g. "replace each `x_j` by its neutral value" or "replace each `y_i` by the moving mean"), offsets
`ξ_j` and directions `v_j` with `ζ − p(ζ) = Σ_j ξ_j(ζ) v_j` on `R_{r/2}`.

* `taylor1`, `taylor2`: first- and second-order Taylor formulas with integral remainder along a
  segment inside the domain of analyticity.
* `TaylorData.taylor_row` ((A1) of S7.2): if `κ` is analytic on an open `U ⊇ R_r`, `|κ| ≤ M` on
  `R_r`, and `κ(p(ζ)) = κ⁰` (H0), then on `R_{r/2}`:
  `κ = κ⁰ + Σ_j (∫₀¹ G_j(t, ·) dt) ξ_j` with `G_j(t, ζ) = Dκ(p(ζ) + t(ζ − p(ζ)))[v_j]`, and each
  `G_j` is a coefficient family on `R_{r/2}` with bound `V · 2M/r` (`V ≥ ‖v_j‖₁`).
* `TaylorData.taylor_mean` ((A2) of S7.2): for `κ̄` analytic with `κ̄(p(ζ)) = κ̄⁰`:
  `κ̄ = κ̄⁰ + Σ_j c_j ξ_j + Σ_{j,k} ξ_j (∫₀¹ H_{jk}(t, ·) dt) ξ_k` with `c_j(ζ) = Dκ̄(p(ζ))[v_j]`
  (holomorphic near `R_{r/2}`) and `H_{jk}(t, ζ) = (1 − t) D²κ̄(p(ζ) + t(ζ − p(ζ)))[v_j][v_k]`,
  coefficient families with bound `V² · 16M/r²`.

## Deviations

* Coefficient functions are delivered in integral form (families `G(t, ·)` holomorphic for each
  `t`), which is what S7.2 (`AOThm.lean`) consumes; this avoids parametric holomorphy.
* `p` may be any holomorphic self-map of `R_{r/2}` (affineness is not needed); B2 asks
  `p(R_{r'}) ⊆ R_{r'}` for all `r' ≤ r`, only `r' = r/2` is used.
* Bounds: `|G_j| ≤ V · 2M/r` and `|H_{jk}| ≤ V² · 16M/r²` pointwise (B2 states `8M/r²` for the
  integrated `C_{jk}`; the pointwise family bound is what is used).
-/

noncomputable section

namespace CriticalCounting.Walks.Prop31.FC

open Complex Set intervalIntegral

variable {N : ℕ}

/-- The point `x + t (y − x)` of the segment from `x` to `y`. -/
def segPt (x y : Fin N → ℂ) (t : ℝ) : Fin N → ℂ := x + t • (y - x)

lemma hasDerivAt_segPt (x y : Fin N → ℂ) (t : ℝ) : HasDerivAt (segPt x y) (y - x) t := by
  have h := ((hasDerivAt_id t).smul_const (y - x)).const_add x
  rw [one_smul] at h
  exact h

/-- Expansion of a bilinear form on sums. -/
lemma bilin_expand {n : ℕ} (A : (Fin N → ℂ) →L[ℂ] (Fin N → ℂ) →L[ℂ] ℂ) (ξ : Fin n → ℂ)
    (v : Fin n → (Fin N → ℂ)) :
    A (∑ j, ξ j • v j) (∑ k, ξ k • v k) = ∑ j, ∑ k, ξ j * ξ k * A (v j) (v k) := by
  have h1 : A (∑ j, ξ j • v j) = ∑ j, ξ j • A (v j) := by
    rw [map_sum]; simp_rw [map_smul]
  rw [h1, sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_apply, map_sum, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, smul_eq_mul]
  ring

lemma continuous_segPt (x y : Fin N → ℂ) : Continuous (segPt x y) := by
  unfold segPt; fun_prop

/-- First-order Taylor formula with integral remainder. -/
theorem taylor1 {f : (Fin N → ℂ) → ℂ} {U : Set (Fin N → ℂ)} (hf : AnalyticOnNhd ℂ f U)
    {x y : Fin N → ℂ} (hseg : ∀ t ∈ Icc (0 : ℝ) 1, segPt x y t ∈ U) :
    f y = f x + ∫ t in (0 : ℝ)..1, fderiv ℂ f (segPt x y t) (y - x) := by
  have hseg' : ∀ t ∈ uIcc (0 : ℝ) 1, segPt x y t ∈ U := by
    rw [uIcc_of_le zero_le_one]; exact hseg
  have hd : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t => f (segPt x y t))
      (fderiv ℂ f (segPt x y t) (y - x)) t := by
    intro t ht
    have hfa : HasFDerivAt f (fderiv ℂ f (segPt x y t)) (segPt x y t) :=
      (hf _ (hseg' t ht)).differentiableAt.hasFDerivAt
    exact (hfa.restrictScalars ℝ).comp_hasDerivAt t (hasDerivAt_segPt x y t)
  have hint : IntervalIntegrable (fun t => fderiv ℂ f (segPt x y t) (y - x))
      MeasureTheory.volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    have hc : ContinuousOn (fun t => fderiv ℂ f (segPt x y t)) (uIcc 0 1) :=
      hf.fderiv.continuousOn.comp (continuous_segPt x y).continuousOn fun t ht => hseg' t ht
    exact hc.clm_apply continuousOn_const
  rw [integral_eq_sub_of_hasDerivAt hd hint]
  simp [segPt]

/-- Second-order Taylor formula with integral remainder. -/
theorem taylor2 {f : (Fin N → ℂ) → ℂ} {U : Set (Fin N → ℂ)} (hf : AnalyticOnNhd ℂ f U)
    {x y : Fin N → ℂ} (hseg : ∀ t ∈ Icc (0 : ℝ) 1, segPt x y t ∈ U) :
    f y = f x + fderiv ℂ f x (y - x) + ∫ t in (0 : ℝ)..1,
      ((1 - t : ℝ) : ℂ) * fderiv ℂ (fderiv ℂ f) (segPt x y t) (y - x) (y - x) := by
  have hseg' : ∀ t ∈ uIcc (0 : ℝ) 1, segPt x y t ∈ U := by
    rw [uIcc_of_le zero_le_one]; exact hseg
  have hd : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt
      (fun t => ((1 - t : ℝ) : ℂ) * fderiv ℂ f (segPt x y t) (y - x) + f (segPt x y t))
      (((1 - t : ℝ) : ℂ) * fderiv ℂ (fderiv ℂ f) (segPt x y t) (y - x) (y - x)) t := by
    intro t ht
    have hU := hseg' t ht
    have hfa : HasFDerivAt f (fderiv ℂ f (segPt x y t)) (segPt x y t) :=
      (hf _ hU).differentiableAt.hasFDerivAt
    have hDa : HasFDerivAt (fderiv ℂ f) (fderiv ℂ (fderiv ℂ f) (segPt x y t)) (segPt x y t) :=
      (hf.fderiv _ hU).differentiableAt.hasFDerivAt
    have h1 : HasDerivAt (fun t => f (segPt x y t)) (fderiv ℂ f (segPt x y t) (y - x)) t :=
      (hfa.restrictScalars ℝ).comp_hasDerivAt t (hasDerivAt_segPt x y t)
    have hc : HasDerivAt (fun t => fderiv ℂ f (segPt x y t))
        (fderiv ℂ (fderiv ℂ f) (segPt x y t) (y - x)) t :=
      (hDa.restrictScalars ℝ).comp_hasDerivAt t (hasDerivAt_segPt x y t)
    have h2 : HasDerivAt (fun t => fderiv ℂ f (segPt x y t) (y - x))
        (fderiv ℂ (fderiv ℂ f) (segPt x y t) (y - x) (y - x)) t := by
      set L : ((Fin N → ℂ) →L[ℂ] ℂ) →L[ℝ] ℂ :=
        (ContinuousLinearMap.apply ℂ ℂ (y - x)).restrictScalars ℝ
      exact L.hasFDerivAt.comp_hasDerivAt t hc
    have h3 : HasDerivAt (fun t : ℝ => ((1 - t : ℝ) : ℂ)) (((-1 : ℝ)) : ℂ) t := by
      simpa using ((hasDerivAt_id t).const_sub 1).ofReal_comp
    have h := (h3.mul h2).add h1
    have e : ((-1 : ℝ) : ℂ) * fderiv ℂ f (segPt x y t) (y - x) +
        ((1 - t : ℝ) : ℂ) * fderiv ℂ (fderiv ℂ f) (segPt x y t) (y - x) (y - x) +
        fderiv ℂ f (segPt x y t) (y - x) =
        ((1 - t : ℝ) : ℂ) * fderiv ℂ (fderiv ℂ f) (segPt x y t) (y - x) (y - x) := by
      push_cast; ring
    exact h.congr_deriv e
  have hint : IntervalIntegrable (fun t => ((1 - t : ℝ) : ℂ) *
      fderiv ℂ (fderiv ℂ f) (segPt x y t) (y - x) (y - x)) MeasureTheory.volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    have hc : ContinuousOn (fun t => fderiv ℂ (fderiv ℂ f) (segPt x y t)) (uIcc 0 1) :=
      hf.fderiv.fderiv.continuousOn.comp (continuous_segPt x y).continuousOn
        fun t ht => hseg' t ht
    exact (by fun_prop : Continuous fun t : ℝ => ((1 - t : ℝ) : ℂ)).continuousOn.mul
      ((hc.clm_apply continuousOn_const).clm_apply continuousOn_const)
  rw [integral_eq_sub_of_hasDerivAt hd hint]
  simp [segPt]
  ring

/-! ### The setting of S7.3 -/

/-- Data of S7.3: a holomorphic self-map `p` of `R_{r/2}` and offsets/directions with
`ζ − p(ζ) = Σ_j ξ_j(ζ) v_j` on `R_{r/2}`. -/
structure TaylorData (lo hi : Fin N → ℝ) (r : ℝ) (n : ℕ) where
  p : (Fin N → ℂ) → (Fin N → ℂ)
  hp : Differentiable ℂ p
  hpR : ∀ ζ ∈ polyRect lo hi (r / 2), p ζ ∈ polyRect lo hi (r / 2)
  ξ : Fin n → (Fin N → ℂ) → ℂ
  v : Fin n → (Fin N → ℂ)
  hξ : ∀ ζ ∈ polyRect lo hi (r / 2), ζ - p ζ = ∑ j, ξ j ζ • v j

namespace TaylorData

variable {lo hi : Fin N → ℝ} {r : ℝ} {n : ℕ} (T : TaylorData lo hi r n)

/-- The Taylor segment `p(ζ) + t (ζ − p(ζ))`. -/
def seg (t : ℝ) (ζ : Fin N → ℂ) : Fin N → ℂ := segPt (T.p ζ) ζ t

/-- Row coefficient family `G_j(t, ζ) = Dκ(seg t ζ)[v_j]`. -/
def G (κ : (Fin N → ℂ) → ℂ) (j : Fin n) (t : ℝ) (ζ : Fin N → ℂ) : ℂ :=
  fderiv ℂ κ (T.seg t ζ) (T.v j)

/-- Linear coefficient of the mean, `c_j(ζ) = Dκ̄(p(ζ))[v_j]`. -/
def c (κ : (Fin N → ℂ) → ℂ) (j : Fin n) (ζ : Fin N → ℂ) : ℂ := fderiv ℂ κ (T.p ζ) (T.v j)

/-- Quadratic coefficient family `H_{jk}(t, ζ) = (1 − t) D²κ̄(seg t ζ)[v_j][v_k]`. -/
def H (κ : (Fin N → ℂ) → ℂ) (j k : Fin n) (t : ℝ) (ζ : Fin N → ℂ) : ℂ :=
  ((1 - t : ℝ) : ℂ) * fderiv ℂ (fderiv ℂ κ) (T.seg t ζ) (T.v j) (T.v k)

lemma seg_mem {ζ : Fin N → ℂ} (hζ : ζ ∈ polyRect lo hi (r / 2)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    T.seg t ζ ∈ polyRect lo hi (r / 2) :=
  polyRect_convex_comb (T.hpR ζ hζ) hζ ht

lemma differentiable_seg (t : ℝ) : Differentiable ℂ (T.seg t) := by
  unfold seg segPt
  exact T.hp.add ((differentiable_id.sub T.hp).const_smul t)

lemma continuous_seg_t (ζ : Fin N → ℂ) : Continuous fun t => T.seg t ζ :=
  continuous_segPt _ _

/-- The open set where a function analytic on `U` is evaluated along `seg t`. -/
lemma seg_open {U : Set (Fin N → ℂ)} (hU : IsOpen U) (t : ℝ) :
    IsOpen {ζ | T.seg t ζ ∈ U} := hU.preimage (T.differentiable_seg t).continuous

lemma rect_sub_seg {U : Set (Fin N → ℂ)} (hr : 0 < r) (hRU : polyRect lo hi r ⊆ U) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : polyRect lo hi (r / 2) ⊆ {ζ | T.seg t ζ ∈ U} := fun ζ hζ =>
  hRU (polyRect_mono (by linarith) (T.seg_mem hζ ht))

lemma M_nonneg {lo hi : Fin N → ℝ} {r M : ℝ} (hr : 0 < r) (hlh : ∀ l, lo l ≤ hi l)
    {f : (Fin N → ℂ) → ℂ} (hM : ∀ ζ ∈ polyRect lo hi r, ‖f ζ‖ ≤ M) : 0 ≤ M := by
  refine (norm_nonneg _).trans (hM (fun l => (lo l : ℂ)) fun l => ?_)
  simp only [Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨⟨by linarith, by linarith [hlh l]⟩, ⟨by linarith, hr.le⟩⟩

/-- **S7.3, row part ((A1) of S7.2).** -/
theorem taylor_row (hr : 0 < r) (hlh : ∀ l, lo l ≤ hi l) {U : Set (Fin N → ℂ)}
    (hU : IsOpen U) (hRU : polyRect lo hi r ⊆ U) {κ : (Fin N → ℂ) → ℂ}
    (hκ : AnalyticOnNhd ℂ κ U) {M : ℝ} (hM : ∀ ζ ∈ polyRect lo hi r, ‖κ ζ‖ ≤ M) {κ0 : ℂ}
    (h0 : ∀ ζ ∈ polyRect lo hi (r / 2), κ (T.p ζ) = κ0) {V : ℝ} (hV : ∀ j, l1n (T.v j) ≤ V) :
    (∀ ζ ∈ polyRect lo hi (r / 2),
      κ ζ = κ0 + ∑ j, (∫ t in (0 : ℝ)..1, T.G κ j t ζ) * T.ξ j ζ) ∧
    ∀ j, IsCoeffFamily lo hi (r / 2) (T.G κ j) (V * (2 * M / r)) := by
  have hM0 := M_nonneg hr hlh hM
  have hcont : ∀ j, ∀ ζ ∈ polyRect lo hi (r / 2), ContinuousOn (fun t => T.G κ j t ζ) (Icc 0 1) := by
    intro j ζ hζ
    have hc : ContinuousOn (fun t => fderiv ℂ κ (T.seg t ζ)) (Icc 0 1) :=
      hκ.fderiv.continuousOn.comp (T.continuous_seg_t ζ).continuousOn fun t ht =>
        hRU (polyRect_mono (by linarith) (T.seg_mem hζ ht))
    exact hc.clm_apply continuousOn_const
  refine ⟨fun ζ hζ => ?_, fun j => ⟨fun t ht => ?_, fun t ht ζ hζ => ?_, hcont j⟩⟩
  · have hseg : ∀ t ∈ Icc (0 : ℝ) 1, segPt (T.p ζ) ζ t ∈ U := fun t ht =>
      hRU (polyRect_mono (by linarith) (T.seg_mem hζ ht))
    rw [taylor1 hκ hseg, h0 ζ hζ]
    congr 1
    have hlin : ∀ t, fderiv ℂ κ (segPt (T.p ζ) ζ t) (ζ - T.p ζ) =
        ∑ j, T.ξ j ζ * T.G κ j t ζ := by
      intro t
      rw [T.hξ ζ hζ, map_sum]
      simp [G, seg]
    simp_rw [hlin]
    rw [intervalIntegral.integral_finsetSum fun j _ =>
      (ContinuousOn.intervalIntegrable (by
        rw [uIcc_of_le zero_le_one]; exact continuousOn_const.mul (hcont j ζ hζ)))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [intervalIntegral.integral_const_mul, mul_comm]
  · refine ⟨_, T.seg_open hU t, T.rect_sub_seg hr hRU ht, ?_⟩
    exact ((analyticOnNhd_D1 hκ (T.v j)).differentiableOn).comp
      (T.differentiable_seg t).differentiableOn fun ζ hζ => hζ
  · have hy := T.seg_mem (polyBdry_subset_polyRect (by linarith) hlh hζ) ht
    have := norm_D1_le hU hκ.differentiableOn (by positivity : 0 < r / 2) (by linarith) hRU hM hy
      (T.v j)
    refine this.trans ?_
    rw [show M / (r / 2) = 2 * M / r by field_simp]
    exact mul_le_mul_of_nonneg_right (hV j) (by positivity)

/-- **S7.3, mean part ((A2) of S7.2).** -/
theorem taylor_mean (hr : 0 < r) (hlh : ∀ l, lo l ≤ hi l) {U : Set (Fin N → ℂ)}
    (hU : IsOpen U) (hRU : polyRect lo hi r ⊆ U) {κ : (Fin N → ℂ) → ℂ}
    (hκ : AnalyticOnNhd ℂ κ U) {M : ℝ} (hM : ∀ ζ ∈ polyRect lo hi r, ‖κ ζ‖ ≤ M) {κ0 : ℂ}
    (h0 : ∀ ζ ∈ polyRect lo hi (r / 2), κ (T.p ζ) = κ0) {V : ℝ} (hV : ∀ j, l1n (T.v j) ≤ V) :
    (∀ ζ ∈ polyRect lo hi (r / 2), κ ζ = κ0 + ∑ j, T.c κ j ζ * T.ξ j ζ +
      ∑ j, ∑ k, T.ξ j ζ * (∫ t in (0 : ℝ)..1, T.H κ j k t ζ) * T.ξ k ζ) ∧
    (∀ j, ∃ U', IsOpen U' ∧ polyRect lo hi (r / 2) ⊆ U' ∧ DifferentiableOn ℂ (T.c κ j) U') ∧
    ∀ j k, IsCoeffFamily lo hi (r / 2) (T.H κ j k) (V ^ 2 * (16 * M / r ^ 2)) := by
  have hM0 := M_nonneg hr hlh hM
  have hD2 : ∀ a b : Fin N → ℂ, AnalyticOnNhd ℂ (fun z => fderiv ℂ (fderiv ℂ κ) z a b) U := by
    intro a b z hz
    have h1 := ((ContinuousLinearMap.apply ℂ ((Fin N → ℂ) →L[ℂ] ℂ) a).analyticAt
      (fderiv ℂ (fderiv ℂ κ) z)).comp (hκ.fderiv.fderiv z hz)
    exact ((ContinuousLinearMap.apply ℂ ℂ b).analyticAt _).comp h1
  have hcont : ∀ j k, ∀ ζ ∈ polyRect lo hi (r / 2),
      ContinuousOn (fun t => T.H κ j k t ζ) (Icc 0 1) := by
    intro j k ζ hζ
    have hc : ContinuousOn (fun t => fderiv ℂ (fderiv ℂ κ) (T.seg t ζ) (T.v j) (T.v k))
        (Icc 0 1) :=
      (hD2 (T.v j) (T.v k)).continuousOn.comp (T.continuous_seg_t ζ).continuousOn fun t ht =>
        hRU (polyRect_mono (by linarith) (T.seg_mem hζ ht))
    exact (by fun_prop : Continuous fun t : ℝ => ((1 - t : ℝ) : ℂ)).continuousOn.mul hc
  refine ⟨fun ζ hζ => ?_, fun j => ?_, fun j k => ⟨fun t ht => ?_, fun t ht ζ hζ => ?_,
    hcont j k⟩⟩
  · have hseg : ∀ t ∈ Icc (0 : ℝ) 1, segPt (T.p ζ) ζ t ∈ U := fun t ht =>
      hRU (polyRect_mono (by linarith) (T.seg_mem hζ ht))
    rw [taylor2 hκ hseg, h0 ζ hζ]
    have hlin1 : fderiv ℂ κ (T.p ζ) (ζ - T.p ζ) = ∑ j, T.c κ j ζ * T.ξ j ζ := by
      rw [T.hξ ζ hζ, map_sum]
      simp [c, mul_comm]
    have hlin2 : ∀ t : ℝ, ((1 - t : ℝ) : ℂ) *
        fderiv ℂ (fderiv ℂ κ) (segPt (T.p ζ) ζ t) (ζ - T.p ζ) (ζ - T.p ζ) =
        ∑ j, ∑ k, T.ξ j ζ * T.ξ k ζ * T.H κ j k t ζ := by
      intro t
      rw [T.hξ ζ hζ, bilin_expand, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [H, seg]
      ring
    rw [hlin1]
    simp_rw [hlin2]
    have hint : ∀ j k, IntervalIntegrable (fun t => T.ξ j ζ * T.ξ k ζ * T.H κ j k t ζ)
        MeasureTheory.volume 0 1 := fun j k =>
      ContinuousOn.intervalIntegrable (by
        rw [uIcc_of_le zero_le_one]; exact continuousOn_const.mul (hcont j k ζ hζ))
    have hint' : ∀ j, IntervalIntegrable (fun t => ∑ k, T.ξ j ζ * T.ξ k ζ * T.H κ j k t ζ)
        MeasureTheory.volume 0 1 := fun j =>
      ContinuousOn.intervalIntegrable (by
        rw [uIcc_of_le zero_le_one]
        exact continuousOn_finsetSum _ fun k _ => continuousOn_const.mul (hcont j k ζ hζ))
    have hsplit : (∫ t in (0 : ℝ)..1, ∑ j, ∑ k, T.ξ j ζ * T.ξ k ζ * T.H κ j k t ζ) =
        ∑ j, ∑ k, T.ξ j ζ * (∫ t in (0 : ℝ)..1, T.H κ j k t ζ) * T.ξ k ζ := by
      refine (intervalIntegral.integral_finsetSum
        (f := fun j t => ∑ k, T.ξ j ζ * T.ξ k ζ * T.H κ j k t ζ) fun j _ => hint' j).trans ?_
      refine Finset.sum_congr rfl fun j _ => ?_
      refine (intervalIntegral.integral_finsetSum
        (f := fun k t => T.ξ j ζ * T.ξ k ζ * T.H κ j k t ζ) fun k _ => hint j k).trans ?_
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [intervalIntegral.integral_const_mul]
      ring
    rw [hsplit]
  · refine ⟨{ζ | T.p ζ ∈ U}, hU.preimage T.hp.continuous, fun ζ hζ =>
      hRU (polyRect_mono (by linarith) (T.hpR ζ hζ)), ?_⟩
    exact ((analyticOnNhd_D1 hκ (T.v j)).differentiableOn).comp T.hp.differentiableOn
      fun ζ hζ => hζ
  · refine ⟨_, T.seg_open hU t, T.rect_sub_seg hr hRU ht, ?_⟩
    have hd : DifferentiableOn ℂ (fun ζ => fderiv ℂ (fderiv ℂ κ) (T.seg t ζ) (T.v j) (T.v k))
        {ζ | T.seg t ζ ∈ U} :=
      (hD2 (T.v j) (T.v k)).differentiableOn.comp (T.differentiable_seg t).differentiableOn
        fun ζ hζ => hζ
    exact hd.const_mul _
  · have hy := T.seg_mem (polyBdry_subset_polyRect (by linarith) hlh hζ) ht
    have hz : T.seg t ζ ∈ U := hRU (polyRect_mono (by linarith) hy)
    have e := fderiv_D1_eq (hκ.fderiv _ hz).differentiableAt (T.v j) (T.v k)
    have hb := norm_D2_le hU hκ hr hRU hM hy (T.v j) (T.v k)
    rw [e] at hb
    have h1t : ‖((1 - t : ℝ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_le]; constructor <;> linarith [ht.1, ht.2]
    have hV0 : 0 ≤ V := (l1n_nonneg _).trans (hV j)
    unfold H
    rw [norm_mul]
    calc ‖((1 - t : ℝ) : ℂ)‖ * ‖fderiv ℂ (fderiv ℂ κ) (T.seg t ζ) (T.v j) (T.v k)‖
        ≤ 1 * (l1n (T.v j) * l1n (T.v k) * (16 * M / r ^ 2)) :=
          mul_le_mul h1t hb (norm_nonneg _) zero_le_one
      _ ≤ (V * V) * (16 * M / r ^ 2) := by
          rw [one_mul]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul (hV j) (hV k) (l1n_nonneg _) hV0) (by positivity)
      _ = V ^ 2 * (16 * M / r ^ 2) := by ring

end TaylorData

end CriticalCounting.Walks.Prop31.FC
