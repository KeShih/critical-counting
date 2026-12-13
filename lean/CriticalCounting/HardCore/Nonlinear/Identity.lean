import CriticalCounting.HardCore.Nonlinear.Iterated
import CriticalCounting.HardCore.Nonlinear.Iteration
import CriticalCounting.HardCore.Algorithm

/-!
# The empirical nonlinear identity from contour readouts

Paper, §2 ("From Gram matching to a nonlinear identity"):
"Take fixed rectangular complex contours around `[0, 2]` inside a domain of analyticity of `F`.
For `z` on their product let `R_i(z, y) = ∏_{j=i}^d (z_j − y_j)^{-1}`, `R_{d+1} = 1`. ... Write
`v_i = v_{R_i}`, with `v_{d+1} = 1` on the piece. Since `(z_i − y_i) R_i = R_{i+1}`, the product
estimate and clipping imply `‖(z_i − C(q_i)) v_i − v_{i+1}‖_{1,ν_t} ≤ C √δ`. Here the clipping
error multiplies `v_i` of bounded empirical `L²` norm. The factors `z_i − C(q_i)` have uniformly
bounded inverses. Iterating over the fixed `d` slots gives `‖v_1 − R_1(z, C(q))‖_{1,ν_t} ≤ C √δ`.
Integrate the product Cauchy formula for `F` and use linearity of the current projection, with the
readouts extended by zero on invalidity. This proves
`‖p_t − F(C(q))‖_{1,ν_t} ≤ C √δ`, `‖p_t − F(C(q))‖_{2,ν_t} ≤ C δ^{1/4}`.
For the second bound clip `p_t`, use boundedness, then undo clipping."

This file assembles target (d) from (a) `ComplexAngle.lean`, (b) `Iterated.lean` and
(c) `Iteration.lean`.

## Main results

* `sum_norm_iterRect_le`: `Σ_ω ν(ω) ‖∮⋯∮ H_ω‖ ≤ B · perimeter^d` when
  `Σ_ω ν(ω) ‖H_ω(z)‖ ≤ B` on the contour product (integrands continuous on the contour).
* `l1_sub_angF_le` (**`ℓ¹` nonlinear identity**): with `c(ω) = C(q)(ω) ∈ [0, 2]^d`, projected
  readouts `v_i(z, ·)` (`i = 0, …, d`, `v_d = 1`) satisfying the slot estimates
  `‖(z_i − c_i) v_i − v_{i+1}‖_{1,ν} ≤ ε` for `z ∈ (∂R_d)^d`, and the linearity of the projection
  `p(ω) = (2πi)^{-d} ∮⋯∮ F(z) v_0(z, ω) dz`, one has
  `‖p − F(c)‖_{1,ν} ≤ nonlinConst d · ε`, with the explicit
  `nonlinConst d = (2π)^{-d} (8 + π) (4 + 4η_d)^d Σ_{i<d} (8d)^{i+1}`.
* `wnorm_angF_sub_le_of_l1`: "clip `p`, use boundedness, then undo clipping":
  `‖F(c) − p‖_{2,ν} ≤ √(2A) + β` from `‖F(c) − p‖_{1,ν} ≤ A` and `‖p − C(p)‖_{2,ν} ≤ β`.
* `nonlin_of_contour`: the hypothesis `nonlin` of `RegressionRun` (`Algorithm.lean`) in its exact
  form `wnorm ν (response d pull g − p) ≤ κ`, with `κ = √(2 · nonlinConst d · (ε₁ + ε₂ V)) + β`,
  from: the unclipped product estimates `‖(z_i − q_i) v_i − v_{i+1}‖_{1,ν} ≤ ε₁` (`q_i` = `g`
  pulled through slot `i`), the clipping bounds `‖q_i − C(q_i)‖_{2,ν} ≤ ε₂`,
  `‖p − C(p)‖_{2,ν} ≤ β`, the readout bound `‖v_i‖_{2,ν} ≤ V`, continuity of `z ↦ v_0(z, ω)` on
  the contour, and the linearity of the projection.

## Deviations / inputs kept as hypotheses

* The paper derives the slot estimates from Gram matching ("the product estimate"
  `‖v_f v_g − v_k‖_{1,ν} ≤ C δ` for `fg = k`), the clipping bounds from comparison with the
  square of the projected readout, and the readout bound from Gram matching; these are
  hypotheses here (`hprod`, `hq`, `hβ`, `hV`).  So is the linearity of the projection
  (`hp`: `p(ω) = (2πi)^{-d} ∮⋯∮ F(z) v_0(z, ω) dz`) and the continuity of `z ↦ v_0(z, ω)` on the
  contour product (the paper's projected readouts are analytic in `z`).
* Records are a finite type with weights `ν ≥ 0`; "extended by zero on invalidity" is absorbed
  in the choice of `v` and `p`.
* Explicit constants replace `C √δ`, `C δ^{1/4}`.
* Non-vacuity of the hypotheses of `nonlin_of_contour` (exact readouts, `ε₁ = ε₂ = β = 0`) is
  checked in `Consistency.lean` (`nonlin_hypotheses_consistent`).
-/

noncomputable section

namespace CriticalCounting.Nonlinear

open Complex Finset Set

variable {Ω : Type*} [Fintype Ω]

lemma exists_phase (x : ℂ) : ∃ u : ℂ, ‖u‖ ≤ 1 ∧ u * x = (‖x‖ : ℂ) := by
  by_cases hx : x = 0
  · exact ⟨0, by simp, by simp [hx]⟩
  · have hn : (‖x‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hx
    refine ⟨(starRingEnd ℂ x) / (‖x‖ : ℂ), ?_, ?_⟩
    · rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs, abs_norm,
        div_self (norm_ne_zero_iff.mpr hx)]
    · rw [div_mul_eq_mul_div, Complex.conj_mul', div_eq_iff hn]
      ring

/-- `Σ_ω ν(ω) ‖∮⋯∮ H_ω‖ ≤ B · perimeter^d` when `Σ_ω ν(ω) ‖H_ω‖ ≤ B` on `(∂R)^d`. -/
theorem sum_norm_iterRect_le {z w : ℂ} {d : ℕ} {ν : Ω → ℝ} (hν : ∀ ω, 0 ≤ ν ω)
    (H : Ω → (Fin d → ℂ) → ℂ) (hH : ∀ ω, ContinuousOn (H ω) (bdryPi z w d)) {B : ℝ}
    (hB : ∀ x ∈ bdryPi z w d, ∑ ω, ν ω * ‖H ω x‖ ≤ B) :
    ∑ ω, ν ω * ‖iterRect z w d (H ω)‖ ≤ B * rectPerim z w ^ d := by
  choose u hu1 hu2 using fun ω => exists_phase (iterRect z w d (H ω))
  have key : ((∑ ω, ν ω * ‖iterRect z w d (H ω)‖ : ℝ) : ℂ)
      = iterRect z w d (fun x => ∑ ω, ((ν ω : ℂ) * u ω) * H ω x) := by
    rw [iterRect_sum Finset.univ (fun ω x => ((ν ω : ℂ) * u ω) * H ω x)
      (fun ω _ => continuousOn_const.fun_mul (hH ω))]
    push_cast
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [iterRect_const_mul, mul_assoc, hu2 ω]
  have hbound : ∀ x ∈ bdryPi z w d, ‖∑ ω, ((ν ω : ℂ) * u ω) * H ω x‖ ≤ B := fun x hx => by
    refine le_trans (norm_sum_le _ _) (le_trans ?_ (hB x hx))
    refine Finset.sum_le_sum fun ω _ => ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hν ω)]
    have h1 := hu1 ω
    have h0 := norm_nonneg (H ω x)
    have h2 := norm_nonneg (u ω)
    have := hν ω
    calc ν ω * ‖u ω‖ * ‖H ω x‖ = ν ω * (‖u ω‖ * ‖H ω x‖) := by ring
      _ ≤ ν ω * (1 * ‖H ω x‖) := by gcongr
      _ = ν ω * ‖H ω x‖ := by ring
  have h := norm_iterRect_le hbound
  rw [← key, Complex.norm_real, Real.norm_eq_abs] at h
  exact le_trans (le_abs_self _) h

/-- The explicit constant of the `ℓ¹` nonlinear identity:
`(2π)^{-d} (8 + π) (4 + 4η_d)^d Σ_{i<d} (8d)^{i+1}`. -/
def nonlinConst (d : ℕ) : ℝ :=
  ((2 * Real.pi) ^ d)⁻¹ * (8 + Real.pi) * (4 + 4 * etaD d) ^ d *
    ∑ i ∈ range d, (8 * (d : ℝ)) ^ (i + 1)

lemma norm_two_pi_I_pow_inv (d : ℕ) : ‖((2 * Real.pi * I) ^ d)⁻¹‖ = ((2 * Real.pi) ^ d)⁻¹ := by
  rw [norm_inv, norm_pow]
  congr 2
  rw [norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos]
  simp

/-- The readout product `R(z, y) = ∏_j (z_j − y_j)^{-1}`. -/
def readout {d : ℕ} (x : Fin d → ℂ) (y : Fin d → ℝ) : ℂ := ∏ j, (x j - (y j : ℂ))⁻¹

lemma continuousOn_readout {d : ℕ} (hd : 2 ≤ d) (y : Fin d → ℝ) (hy : ∀ j, y j ∈ Icc (0 : ℝ) 2) :
    ContinuousOn (fun x => readout x y) (bdryPi (corner0 d) (corner1 d) d) := by
  unfold readout
  apply continuousOn_finsetProd
  intro j _
  refine ((continuous_apply j).continuousOn.fun_sub continuousOn_const).inv₀ fun x hx => ?_
  intro h0
  have hη := etaD_pos hd
  have hb := hx j (mem_univ j)
  have hyj := hy j
  rw [sub_eq_zero] at h0
  rw [h0] at hb
  rcases hb with ⟨-, h2 | h2⟩ | ⟨-, h2 | h2⟩ <;>
    simp only [corner0, corner1, Complex.ofReal_re, Complex.ofReal_im] at h2 <;>
    linarith [hyj.1, hyj.2]

lemma continuousOn_angFc_bdry {d : ℕ} (hd : 2 ≤ d) :
    ContinuousOn (angFc (lamC d) (k := d)) (bdryPi (corner0 d) (corner1 d) d) :=
  (differentiableOn_angFc hd).continuousOn.mono (bdryPi_subset_stripPi hd)

/-- Step 1: iterating the slot estimates gives `‖v_0(z) − R(z, c)‖_{1,ν} ≤ (Σ_{i<d} (8d)^{i+1}) ε`
at every point of the contour product. -/
lemma l1_readout_le {d : ℕ} (hd : 2 ≤ d) {ν : Ω → ℝ} (hν : ∀ ω, 0 ≤ ν ω)
    (c : Ω → Fin d → ℝ) (hc : ∀ ω j, c ω j ∈ Icc (0 : ℝ) 2)
    (v : ℕ → (Fin d → ℂ) → Ω → ℂ) (hv : ∀ x ω, v d x ω = 1) {ε : ℝ}
    {x : Fin d → ℂ} (hx : x ∈ bdryPi (corner0 d) (corner1 d) d)
    (hslot : ∀ (i : ℕ) (hi : i < d),
      l1 ν (fun ω => (x ⟨i, hi⟩ - (c ω ⟨i, hi⟩ : ℂ)) * v i x ω - v (i + 1) x ω) ≤ ε) :
    l1 ν (fun ω => v 0 x ω - readout x (c ω))
      ≤ (∑ i ∈ range d, (8 * (d : ℝ)) ^ (i + 1)) * ε := by
  set a : ℕ → Ω → ℂ := fun i ω => if h : i < d then x ⟨i, h⟩ - (c ω ⟨i, h⟩ : ℂ) else 1 with ha
  have hd0 : (0 : ℝ) ≤ 8 * d := by positivity
  have h := l1_sub_prod_inv_le_uniform hν a (fun i ω => v i x ω) (ε := ε) hd0 (fun ω => hv x ω)
    (fun i hi ω => by
      simp only [ha, dif_pos hi]
      have hb := hx ⟨i, hi⟩ (mem_univ _)
      have hn := norm_inv_sub_le hd hb (hc ω ⟨i, hi⟩)
      refine ⟨fun h0 => ?_, hn⟩
      have hη := etaD_pos hd
      have hyj := hc ω ⟨i, hi⟩
      rw [sub_eq_zero] at h0
      rw [h0] at hb
      rcases hb with ⟨-, h2 | h2⟩ | ⟨-, h2 | h2⟩ <;>
        simp only [corner0, corner1, Complex.ofReal_re, Complex.ofReal_im] at h2 <;>
        linarith [hyj.1, hyj.2])
    (fun i hi => by simp only [ha, dif_pos hi]; exact hslot i hi)
  have hprod : ∀ ω, ∏ i ∈ range d, (a i ω)⁻¹ = readout x (c ω) := fun ω => by
    unfold readout
    rw [← Fin.prod_univ_eq_prod_range (fun i => (a i ω)⁻¹) d]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp only [ha, dif_pos j.isLt, Fin.eta]
  simp only [hprod] at h
  exact h

/-- **The `ℓ¹` nonlinear identity** (target (d)): `‖p − F(c)‖_{1,ν} ≤ nonlinConst d · ε`. -/
theorem l1_sub_angF_le {d : ℕ} (hd : 2 ≤ d) {ν : Ω → ℝ} (hν : ∀ ω, 0 ≤ ν ω)
    (c : Ω → Fin d → ℝ) (hc : ∀ ω j, c ω j ∈ Icc (0 : ℝ) 2)
    (v : ℕ → (Fin d → ℂ) → Ω → ℂ) (hv : ∀ x ω, v d x ω = 1)
    (hcont : ∀ ω, ContinuousOn (fun x => v 0 x ω) (bdryPi (corner0 d) (corner1 d) d))
    {ε : ℝ}
    (hslot : ∀ x ∈ bdryPi (corner0 d) (corner1 d) d, ∀ (i : ℕ) (hi : i < d),
      l1 ν (fun ω => (x ⟨i, hi⟩ - (c ω ⟨i, hi⟩ : ℂ)) * v i x ω - v (i + 1) x ω) ≤ ε)
    (p : Ω → ℂ)
    (hp : ∀ ω, p ω = ((2 * Real.pi * I) ^ d)⁻¹ *
      iterRect (corner0 d) (corner1 d) d (fun x => angFc (lamC d) x * v 0 x ω)) :
    l1 ν (fun ω => p ω - (angF (lamC d) (c ω) : ℂ)) ≤ nonlinConst d * ε := by
  set H : Ω → (Fin d → ℂ) → ℂ := fun ω x => angFc (lamC d) x * (v 0 x ω - readout x (c ω))
    with hHdef
  have hF := continuousOn_angFc_bdry hd
  -- Step 2: `p − F(c) = (2πi)^{-d} ∮⋯∮ H`
  have hdiff : ∀ ω, p ω - (angF (lamC d) (c ω) : ℂ)
      = ((2 * Real.pi * I) ^ d)⁻¹ * iterRect (corner0 d) (corner1 d) d (H ω) := fun ω => by
    rw [hp ω, ← angF_eq_iterRect hd (c ω) (hc ω), ← mul_sub]
    congr 1
    have hs := iterRect_sub (z := corner0 d) (w := corner1 d)
      (G₁ := fun x => angFc (lamC d) x * v 0 x ω)
      (G₂ := fun x => angFc (lamC d) x * ∏ j, (x j - (c ω j : ℂ))⁻¹)
      (hF.fun_mul (hcont ω)) (hF.fun_mul (continuousOn_readout hd (c ω) (hc ω)))
    rw [← hs]
    congr 1
    funext x
    simp only [hHdef, readout]
    ring
  -- Step 3: bound the integrand
  set E := (∑ i ∈ range d, (8 * (d : ℝ)) ^ (i + 1)) * ε
  have hB : ∀ x ∈ bdryPi (corner0 d) (corner1 d) d, ∑ ω, ν ω * ‖H ω x‖ ≤ (8 + Real.pi) * E := fun x hx => by
    have h1 := l1_readout_le hd hν c hc v hv hx (hslot x hx)
    have hFx := norm_angFc_le hd (bdryPi_subset_stripPi hd hx)
    calc ∑ ω, ν ω * ‖H ω x‖ = ‖angFc (lamC d) x‖ * l1 ν (fun ω => v 0 x ω - readout x (c ω)) := by
          unfold l1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun ω _ => ?_
          simp only [hHdef, norm_mul]
          ring
      _ ≤ (8 + Real.pi) * E :=
          mul_le_mul hFx h1 (l1_nonneg hν _) (by linarith [Real.pi_pos])
  have hH : ∀ ω, ContinuousOn (H ω) (bdryPi (corner0 d) (corner1 d) d) := fun ω =>
    hF.fun_mul ((hcont ω).fun_sub (continuousOn_readout hd (c ω) (hc ω)))
  have hsum := sum_norm_iterRect_le hν H hH hB
  rw [rectPerim_corner hd] at hsum
  unfold l1
  simp_rw [hdiff, norm_mul, norm_two_pi_I_pow_inv]
  have e : ∑ ω, ν ω * (((2 * Real.pi) ^ d)⁻¹ * ‖iterRect (corner0 d) (corner1 d) d (H ω)‖)
      = ((2 * Real.pi) ^ d)⁻¹ * ∑ ω, ν ω * ‖iterRect (corner0 d) (corner1 d) d (H ω)‖ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω _ => ?_
    ring
  rw [e]
  have hc0 : 0 ≤ ((2 * Real.pi) ^ d)⁻¹ := by positivity
  calc ((2 * Real.pi) ^ d)⁻¹ * ∑ ω, ν ω * ‖iterRect (corner0 d) (corner1 d) d (H ω)‖
      ≤ ((2 * Real.pi) ^ d)⁻¹ * ((8 + Real.pi) * E * (4 + 4 * etaD d) ^ d) :=
        mul_le_mul_of_nonneg_left hsum hc0
    _ = nonlinConst d * ε := by
        unfold nonlinConst
        ring

/-! ### From `ℓ¹` to `ℓ²`: "clip `p`, use boundedness, then undo clipping" -/

lemma clip02_eq_self {r : ℝ} (h0 : 0 ≤ r) (h2 : r ≤ 2) : clip02 r = r := by
  unfold clip02
  rw [min_eq_left h2, max_eq_right h0]

lemma clip02_mem (x : ℝ) : 0 ≤ clip02 x ∧ clip02 x ≤ 2 := by
  unfold clip02
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩

/-- `‖F(c) − p‖_{2,ν} ≤ √(2A) + β` from `‖F(c) − p‖_{1,ν} ≤ A` and `‖p − C(p)‖_{2,ν} ≤ β`. -/
theorem wnorm_angF_sub_le_of_l1 {d : ℕ} (hd : 2 ≤ d) {ν : Ω → ℝ} (hν : ∀ ω, 0 ≤ ν ω)
    (c : Ω → Fin d → ℝ) (p : Ω → ℝ) {A β : ℝ}
    (hA : ∑ ω, ν ω * |angF (lamC d) (c ω) - p ω| ≤ A)
    (hβ : wnorm ν (fun ω => p ω - clip02 (p ω)) ≤ β) :
    wnorm ν (fun ω => angF (lamC d) (c ω) - p ω) ≤ Real.sqrt (2 * A) + β := by
  set r : Ω → ℝ := fun ω => angF (lamC d) (c ω)
  have h := wnorm_sub_le hν r (fun ω => clip02 (p ω)) p
  have h2 : wnorm ν (fun ω => clip02 (p ω) - p ω) ≤ β := by
    rw [wnorm_comm]; exact hβ
  have h1 : wnorm ν (fun ω => r ω - clip02 (p ω)) ≤ Real.sqrt (2 * A) := by
    unfold wnorm
    apply Real.sqrt_le_sqrt
    calc ∑ ω, ν ω * (r ω - clip02 (p ω)) ^ 2 ≤ ∑ ω, ν ω * (2 * |r ω - p ω|) := by
          refine Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (hν ω)
          have hr := angF_mem_Ico hd (c ω)
          have hcp := clip02_mem (p ω)
          have hlip := abs_clip02_sub_le (r ω) (p ω)
          rw [clip02_eq_self hr.1 hr.2.le] at hlip
          have hb : |r ω - clip02 (p ω)| ≤ 2 := by
            rw [abs_le]; constructor <;> linarith [hr.1, hr.2]
          rw [← sq_abs]
          calc |r ω - clip02 (p ω)| ^ 2 = |r ω - clip02 (p ω)| * |r ω - clip02 (p ω)| := sq _
            _ ≤ 2 * |r ω - p ω| :=
                mul_le_mul hb hlip (abs_nonneg _) (by norm_num)
      _ = 2 * ∑ ω, ν ω * |r ω - p ω| := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun ω _ => ?_
          ring
      _ ≤ 2 * A := by linarith
  linarith

/-! ### The hypothesis `nonlin` of `RegressionRun` -/

/-- **The empirical nonlinear identity in the form of `RegressionRun.nonlin`.**
Let `g` be the next-time forecast (pulled through the slots by `pull`, zero on failure),
`q_i = g ∘ pull_i`, `c = C(q)`, and `p` the current forecast.  Assume, for projected readouts
`v_i(z, ·)` (`i = 0, …, d`, `v_d = 1`) on the contour product `(∂R_d)^d`:

* `hprod`: the product estimates `‖(z_i − q_i) v_i − v_{i+1}‖_{1,ν} ≤ ε₁`;
* `hq`, `hV`: the clipping bound `‖q_i − C(q_i)‖_{2,ν} ≤ ε₂` and `‖v_i‖_{2,ν} ≤ V`;
* `hcont`: `z ↦ v_0(z, ω)` is continuous on the contour product;
* `hp`: linearity of the current projection, `p(ω) = (2πi)^{-d} ∮⋯∮ F(z) v_0(z, ω) dz`;
* `hβ`: the clipping bound `‖p − C(p)‖_{2,ν} ≤ β`.

Then `‖F(C(q)) − p‖_{2,ν} ≤ √(2 · nonlinConst d · (ε₁ + ε₂ V)) + β`. -/
theorem nonlin_of_contour {d : ℕ} (hd : 2 ≤ d) {ν : Ω → ℝ} (hν : ∀ ω, 0 ≤ ν ω)
    (pull : Ω → Fin d → Option Ω) (g p : Ω → ℝ)
    (v : ℕ → (Fin d → ℂ) → Ω → ℂ) (hv : ∀ x ω, v d x ω = 1)
    (hcont : ∀ ω, ContinuousOn (fun x => v 0 x ω) (bdryPi (corner0 d) (corner1 d) d))
    {ε₁ ε₂ V β : ℝ}
    (hprod : ∀ x ∈ bdryPi (corner0 d) (corner1 d) d, ∀ (i : ℕ) (hi : i < d),
      l1 ν (fun ω => (x ⟨i, hi⟩ - (pullFn pull g ⟨i, hi⟩ ω : ℂ)) * v i x ω - v (i + 1) x ω)
        ≤ ε₁)
    (hq : ∀ (i : Fin d), l2 ν (fun ω =>
      ((pullFn pull g i ω - clip02 (pullFn pull g i ω) : ℝ) : ℂ)) ≤ ε₂)
    (hV : ∀ x ∈ bdryPi (corner0 d) (corner1 d) d, ∀ i < d, l2 ν (v i x) ≤ V)
    (hp : ∀ ω, (p ω : ℂ) = ((2 * Real.pi * I) ^ d)⁻¹ *
      iterRect (corner0 d) (corner1 d) d (fun x => angFc (lamC d) x * v 0 x ω))
    (hβ : wnorm ν (fun ω => p ω - clip02 (p ω)) ≤ β) :
    wnorm ν (fun ω => response d pull g ω - p ω)
      ≤ Real.sqrt (2 * (nonlinConst d * (ε₁ + ε₂ * V))) + β := by
  set c : Ω → Fin d → ℝ := fun ω k => clip02 (pullFn pull g k ω) with hcdef
  have hc : ∀ ω j, c ω j ∈ Icc (0 : ℝ) 2 := fun ω j => clip02_mem _
  -- the slot estimates with clipped values
  have hslot : ∀ x ∈ bdryPi (corner0 d) (corner1 d) d, ∀ (i : ℕ) (hi : i < d),
      l1 ν (fun ω => (x ⟨i, hi⟩ - (c ω ⟨i, hi⟩ : ℂ)) * v i x ω - v (i + 1) x ω)
        ≤ ε₁ + ε₂ * V := fun x hx i hi => by
    have h := l1_slot_clip_le hν (x ⟨i, hi⟩) (fun ω => pullFn pull g ⟨i, hi⟩ ω)
      (fun ω => c ω ⟨i, hi⟩) (v i x) (v (i + 1) x)
    have h2 := hq ⟨i, hi⟩
    have h3 := hV x hx i hi
    have hl2 : 0 ≤ l2 ν (v i x) := Real.sqrt_nonneg _
    have hl2' : 0 ≤ l2 ν (fun ω => ((pullFn pull g ⟨i, hi⟩ ω - c ω ⟨i, hi⟩ : ℝ) : ℂ)) :=
      Real.sqrt_nonneg _
    have hε2 : 0 ≤ ε₂ := le_trans hl2' h2
    have hm : l2 ν (fun ω => ((pullFn pull g ⟨i, hi⟩ ω - c ω ⟨i, hi⟩ : ℝ) : ℂ)) * l2 ν (v i x)
        ≤ ε₂ * V := mul_le_mul h2 h3 hl2 hε2
    linarith [hprod x hx i hi]
  have hl1 := l1_sub_angF_le hd hν c hc v hv hcont hslot (fun ω => (p ω : ℂ)) hp
  have hA : ∑ ω, ν ω * |angF (lamC d) (c ω) - p ω| ≤ nonlinConst d * (ε₁ + ε₂ * V) := by
    refine le_trans (le_of_eq ?_) hl1
    unfold l1
    refine Finset.sum_congr rfl fun ω _ => ?_
    beta_reduce
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
  exact wnorm_angF_sub_le_of_l1 hd hν c p hA hβ

end CriticalCounting.Nonlinear
