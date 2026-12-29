import CritFPTAS.SCAngC5T

/-!
# SC-ANG node `crit_deficit_lc` (obligation `snang`, OPTIONAL review item P4)

Node proof of the frozen statement `CritFPTAS.SCAng.crit_deficit_lc` (`SCAngNodes.lean` l. 250,
frozen v2; design log `reports/SCANG-design.md` §12.2 (C7), §13.3). `may_assume`: none; no
hypotheses added. The statement is verbatim the statement of `SCAngC5T.crit_deficit`.

Source (G1 check): "Both follow from `angular_contraction` (the deficit at 2), Hölder interpolation
in the exponent (log-convexity of moments) and compactness."

Proof (log-convexity in the exponent; `powered_contraction` and `angular_contraction` used as black
boxes). Let `x_i = d² P(λ_c) p_i`, let `s₀ > 0` be the exponent of `powered_contraction` (at
`lam = λ_c`), and for `0 ≤ s ≤ s₀/2` put `θ = s/s₀ ∈ [0, 1/2]`.
* Pointwise, `x^{1+s} = x^{1-θ} (x^{1+s₀})^θ ≤ (1-θ) x + θ x^{1+s₀}` (weighted AM–GM,
  `crit_deficit_lc_interp`).
* `E x = d P(λ_c) Σ p_i ≤ 1 − κ Q` with `Q = occDef p`, `κ = (d/(d-1))^d/6/((1-p̄)^{-d} + λ_c)`,
  from `angular_contraction` and `U = ∏(1-p_i)⁻¹ ≤ (1-p̄)^{-d}`.
* `E x^{1+s₀} ≤ 1` from `powered_contraction` at `λ_c`.
Hence `E x^{1+s} ≤ (1-θ)(1-κQ) + θ = 1 − (1-θ)κQ ≤ 1 − (κ/2) Q`. Constants: `s₁ = min 1 (s₀/2)`,
`c = κ/2`.

Constraint of §13.3 respected: besides Mathlib, the proof uses only main-line lemmas
(`powered_contraction`, `angular_contraction`, `lamc_pos`, the definition `parentOcc`) and the
`SCAngC5T` declarations above `crit_deficit` (`occDef`, `parentOcc_nonneg`, `prod_inv_ge_one`), so
its body can replace the copied proof of `crit_deficit`. It does **not** use `crit_deficit`.

Reuse: `CritFPTAS.powered_contraction`, `CritFPTAS.angular_contraction`, `CritFPTAS.lamc_pos`,
`CritFPTAS.parentOcc`, `CritFPTAS.SCAng.occDef`, `CritFPTAS.SCAng.parentOcc_nonneg`,
`CritFPTAS.SCAng.prod_inv_ge_one`; Mathlib `Real.geom_mean_le_arith_mean2_weighted`,
`Real.rpow_add'`, `Real.rpow_mul`, `Finset.prod_le_prod₀`, `inv_anti₀`.
-/

open Finset
open CritFPTAS CritFPTAS.SCAng

namespace CritFPTAS.SCAng.N

/-- **Log-convexity of `b ↦ x^b`, pointwise** (helper of node `crit_deficit_lc`): for `x ≥ 0` and
`0 ≤ s ≤ s₀`, `x^{1+s} ≤ (1 - s/s₀) x + (s/s₀) x^{1+s₀}`. Proof: weighted AM–GM with weights
`1-θ, θ` (`θ = s/s₀`) applied to `x` and `x^{1+s₀}`, since `(1-θ)·1 + θ(1+s₀) = 1+s`. -/
theorem crit_deficit_lc_interp {x s s₀ : ℝ} (hx : 0 ≤ x) (hs : 0 ≤ s) (hs₀ : 0 < s₀)
    (hss : s ≤ s₀) :
    x ^ (1 + s) ≤ (1 - s / s₀) * x + s / s₀ * x ^ (1 + s₀) := by
  have hθ0 : 0 ≤ s / s₀ := div_nonneg hs hs₀.le
  have hθ1 : s / s₀ ≤ 1 := (div_le_one hs₀).2 hss
  have h := Real.geom_mean_le_arith_mean2_weighted (by linarith : 0 ≤ 1 - s / s₀) hθ0 hx
    (Real.rpow_nonneg hx (1 + s₀)) (by ring)
  have hexp : 1 + s = (1 - s / s₀) + (1 + s₀) * (s / s₀) := by
    field_simp; ring
  have heq : x ^ (1 + s) = x ^ (1 - s / s₀) * (x ^ (1 + s₀)) ^ (s / s₀) := by
    rw [hexp, Real.rpow_add' hx (by rw [← hexp]; linarith), Real.rpow_mul hx (1 + s₀) (s / s₀)]
  rw [heq]
  exact h

/-- **Critical squared deficit for all exponents near two, by log-convexity** (node
`crit_deficit_lc`, OPTIONAL; same statement as `SCAngC5T.crit_deficit`). G1 check: "Both follow from
`angular_contraction` (the deficit at 2), Hölder interpolation in the exponent (log-convexity of
moments) and compactness." Proved from `powered_contraction` and `angular_contraction` used as
black boxes. -/
theorem crit_deficit_lc {d : ℕ} (hd : 2 ≤ d) {pbar : ℝ} (hp0 : 0 ≤ pbar) (hp1 : pbar < 1) :
    ∃ s₁ c : ℝ, 0 < s₁ ∧ s₁ ≤ 1 ∧ 0 < c ∧ ∀ s : ℝ, 0 ≤ s → s ≤ s₁ → ∀ p : Fin d → ℝ,
      (∀ i, 0 ≤ p i) → (∀ i, p i ≤ pbar) →
        (d : ℝ)⁻¹ * ∑ i, ((d : ℝ) ^ 2 * parentOcc (lamc d) p * p i) ^ (1 + s) ≤
          1 - c * occDef p := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := by linarith
  have hd1 : (0 : ℝ) < d - 1 := by linarith
  have hlc := lamc_pos hd
  obtain ⟨s₀, hs₀, hpow⟩ := powered_contraction hd hp0 hp1
  set A : ℝ := (1 - pbar)⁻¹ with hAdef
  have hApos : 0 < A := inv_pos.2 (by linarith)
  set κ : ℝ := ((d : ℝ) / (d - 1)) ^ d / 6 / (A ^ d + lamc d) with hκ
  have hκpos : 0 < κ := by positivity
  refine ⟨min 1 (s₀ / 2), κ / 2, lt_min one_pos (by positivity), min_le_left _ _, by positivity, ?_⟩
  intro s hs0 hs1 p hp0' hpb
  have hss₀ : s ≤ s₀ / 2 := le_trans hs1 (min_le_right _ _)
  have hθ0 : 0 ≤ s / s₀ := div_nonneg hs0 hs₀.le
  have hθ2 : s / s₀ ≤ 1 / 2 := by rw [div_le_iff₀ hs₀]; linarith
  have hp1' : ∀ i, p i < 1 := fun i => lt_of_le_of_lt (hpb i) hp1
  have hU : 0 < ∏ i, (1 - p i)⁻¹ := prod_pos fun i _ => inv_pos.2 (by linarith [hp1' i])
  have hU1 : 1 ≤ ∏ i, (1 - p i)⁻¹ := prod_inv_ge_one hp0' hp1'
  have hUA : ∏ i, (1 - p i)⁻¹ ≤ A ^ d := by
    calc ∏ i, (1 - p i)⁻¹ ≤ ∏ _i : Fin d, A :=
          prod_le_prod₀ (fun i _ => (inv_pos.2 (by linarith [hp1' i])).le)
            (fun i _ => inv_anti₀ (by linarith) (by linarith [hpb i]))
      _ = A ^ d := by simp
  have hP0 : 0 ≤ parentOcc (lamc d) p := parentOcc_nonneg hlc.le hp1'
  set x : Fin d → ℝ := fun i => (d : ℝ) ^ 2 * parentOcc (lamc d) p * p i with hx
  have hx0 : ∀ i, 0 ≤ x i := fun i => by simp only [hx]; have := hp0' i; positivity
  -- the moment at `1 + s₀`: `E x^{1+s₀} ≤ 1` (`powered_contraction` at `λ_c`)
  have hE0 : (d : ℝ)⁻¹ * ∑ i, x i ^ (1 + s₀) ≤ 1 := by
    simpa [one_div, hx] using hpow (lamc d) hlc.le le_rfl p hp0' hpb
  -- the first moment: `E x = d P(λ_c) Σ p_i ≤ 1 − κ Q` (`angular_contraction`)
  set Q := occDef p with hQ
  have hQ0 : 0 ≤ Q := sum_nonneg fun j _ => sq_nonneg _
  have hdef : κ * Q ≤ ((d : ℝ) / (d - 1)) ^ d / 6 * Q / ((∏ i, (1 - p i)⁻¹) + lamc d) := by
    simp only [hκ]
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have : 0 ≤ ((d : ℝ) / (d - 1)) ^ d / 6 * Q := by positivity
    nlinarith
  have hmean : (d : ℝ)⁻¹ * ∑ i, x i = d * parentOcc (lamc d) p * ∑ i, p i := by
    simp only [hx, ← mul_sum]; field_simp
  have hE1 : (d : ℝ)⁻¹ * ∑ i, x i ≤ 1 - κ * Q := by
    rw [hmean]
    have hang := angular_contraction hd p hp0' hp1'
    have : d * parentOcc (lamc d) p * ∑ i, p i +
        ((d : ℝ) / (d - 1)) ^ d / 6 * Q / ((∏ i, (1 - p i)⁻¹) + lamc d) ≤ 1 := by
      simpa [parentOcc, hQ, occDef] using hang
    linarith
  show (d : ℝ)⁻¹ * ∑ i, x i ^ (1 + s) ≤ 1 - κ / 2 * Q
  clear_value x
  -- pointwise log-convexity, summed
  have hpt : ∀ i, x i ^ (1 + s) ≤ (1 - s / s₀) * x i + s / s₀ * x i ^ (1 + s₀) := fun i =>
    crit_deficit_lc_interp (hx0 i) hs0 hs₀ (by linarith)
  have hsum : (d : ℝ)⁻¹ * ∑ i, x i ^ (1 + s) ≤
      (1 - s / s₀) * ((d : ℝ)⁻¹ * ∑ i, x i) + s / s₀ * ((d : ℝ)⁻¹ * ∑ i, x i ^ (1 + s₀)) := by
    have h := sum_le_sum fun i (_ : i ∈ univ) => hpt i
    rw [sum_add_distrib, ← mul_sum, ← mul_sum] at h
    have h' := mul_le_mul_of_nonneg_left h (inv_nonneg.2 hdpos.le)
    calc (d : ℝ)⁻¹ * ∑ i, x i ^ (1 + s)
        ≤ (d : ℝ)⁻¹ * ((1 - s / s₀) * ∑ i, x i + s / s₀ * ∑ i, x i ^ (1 + s₀)) := h'
      _ = (1 - s / s₀) * ((d : ℝ)⁻¹ * ∑ i, x i) +
            s / s₀ * ((d : ℝ)⁻¹ * ∑ i, x i ^ (1 + s₀)) := by ring
  have hfinal : (d : ℝ)⁻¹ * ∑ i, x i ^ (1 + s) ≤ 1 - κ / 2 * Q := by
    have h1 := mul_le_mul_of_nonneg_left hE1 (by linarith : 0 ≤ 1 - s / s₀)
    have h2 := mul_le_mul_of_nonneg_left hE0 hθ0
    have h3 : 0 ≤ (1 / 2 - s / s₀) * (κ * Q) :=
      mul_nonneg (by linarith) (mul_nonneg hκpos.le hQ0)
    nlinarith
  exact hfinal

/-- The frozen statement of `crit_deficit_lc`, verbatim, under the workflow name. -/
theorem crit_deficit_lc_proof {d : ℕ} (hd : 2 ≤ d) {pbar : ℝ} (hp0 : 0 ≤ pbar) (hp1 : pbar < 1) :
    ∃ s₁ c : ℝ, 0 < s₁ ∧ s₁ ≤ 1 ∧ 0 < c ∧ ∀ s : ℝ, 0 ≤ s → s ≤ s₁ → ∀ p : Fin d → ℝ,
      (∀ i, 0 ≤ p i) → (∀ i, p i ≤ pbar) →
        (d : ℝ)⁻¹ * ∑ i, ((d : ℝ) ^ 2 * parentOcc (lamc d) p * p i) ^ (1 + s) ≤
          1 - c * occDef p :=
  crit_deficit_lc hd hp0 hp1

end CritFPTAS.SCAng.N
