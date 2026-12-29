import CritFPTAS.SCPositiveSplit

/-!
# SC-POSITIVE node `[F9-EXP]` (sorry-free, conditional on the frozen split node `[F9-GAUSS]`)

Design report: `formalization/reports/SCPOSITIVE-design.md` §14.1 (node table), §14.2 (hint
"F9-EXP"). Proves
`f9_exp_proof (h_f9_gauss : PosF9GaussStmt) : PosF9ExpStmt`;
the hypothesis is the frozen statement `PosF9GaussStmt` of `SCPositiveSplit.lean`, the target is the
frozen Prop form `PosF9ExpStmt` of `SCPositiveStmts.lean`, the type of the open node `f9_exp` of
`SCPositiveNodes.lean`.

Source (positive.md §4, (F9)): "Expanding the exponential with nonnegative terms and using the
bounded norm of `J` now gives, for a small enough absolute `c>0`,
`log E_μ exp(c‖X‖²) ≤ C(Θ+Tr J)`."

Proof. Let `(c₉, C)` be the constants of `[F9-GAUSS]` at `C_J`; put `c = c₉ e^{−C₈}` (chosen from
`C₈, C_J` only, before the law, the vector and `J`: P16). For every `N`,
* (`f9_omega_partial`) `Σ_ω μ_ω Σ_{k<N} (c‖X_ω‖²)^k/k! = Σ_{k<N} c^k/k! Σ_{I : Fin k → ι} E_μ Π_a X_{I a}²`
  (`(Σ_i x_i²)^k = Σ_I Π_a x_{I a}²`, `Finset.sum_pow'`), and the product hypothesis bounds each
  term by `e^{A+C₈k} gaussMom J I`; since `c^k e^{C₈k} = c₉^k` this is
  `≤ e^A Σ_{k<N} c₉^k/k! Σ_I gaussMom J I`;
* (`f9_gauss_partial`) in `ℝ≥0∞`, `ofReal (gaussMom J I) ≤ ∫⁻ ofReal (Π_a g_{I a}²)` (no
  integrability needed: `integral_eq_lintegral_of_nonneg_ae`), the finite sums commute with `∫⁻`
  (`lintegral_finsetSum`, `lintegral_const_mul`), the integrand recombines to the partial exponential
  sum of `c₉‖g‖²`, which is `≤ exp(c₉‖g‖²)` (`Real.sum_le_exp_of_nonneg`); `[F9-GAUSS]` bounds the
  resulting lower integral by `exp(C Tr J)`.
Hence every partial sum is `≤ e^{A + C Tr J}`; the partial sums tend to `E_μ exp(c‖X‖²)`
(`NormedSpace.expSeries_div_hasSum_exp`, `Real.exp_eq_exp_ℝ`, `tendsto_finsetSum`), so
`E_μ exp(c‖X‖²) ≤ e^{A + C Tr J}` (`le_of_tendsto'`), and `Real.log_le_iff_le_exp` concludes
(the left side is `≥ Σ μ = 1 > 0`).

Reused: Mathlib `Finset.sum_pow'`, `Fintype.piFinset_univ`, `Finset.sum_comm`, `Finset.mul_sum`,
`Real.exp_nat_mul`, `Real.exp_add`, `Real.sum_le_exp_of_nonneg`,
`NormedSpace.expSeries_div_hasSum_exp`, `Real.exp_eq_exp_ℝ`, `HasSum.tendsto_sum_nat`,
`tendsto_finsetSum`, `le_of_tendsto'`, `Real.log_le_iff_le_exp`, `Real.one_le_exp`,
`MeasureTheory.integral_eq_lintegral_of_nonneg_ae`, `MeasureTheory.integral_nonneg`,
`ENNReal.ofReal_toReal_le`, `ENNReal.ofReal_sum_of_nonneg`, `ENNReal.ofReal_mul`,
`ENNReal.ofReal_le_ofReal`, `ENNReal.ofReal_le_ofReal_iff`, `MeasureTheory.lintegral_finsetSum`,
`MeasureTheory.lintegral_const_mul`, `MeasureTheory.lintegral_mono`, `MeasureTheory.lintegral_congr`;
the frozen split statement `PosF9GaussStmt` (hypothesis, not an imported proof).
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CritFPTAS.SCPositive

open Finset MeasureTheory

/-- `(Σ_i x_i²)^k = Σ_{I : Fin k → ι} Π_a x_{I a}²` (tuples with repetitions). -/
private lemma f9_sq_pow {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → ℝ) (k : ℕ) :
    (∑ i, x i ^ 2) ^ k = ∑ I : Fin k → ι, ∏ a, x (I a) ^ 2 := by
  rw [Finset.sum_pow', Fintype.piFinset_univ]

/-- One term of the exponential series of `c‖x‖²`, expanded over tuples. -/
private lemma f9_term {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → ℝ) (c : ℝ) (k : ℕ) :
    (c * ∑ i, x i ^ 2) ^ k / (k.factorial : ℝ) =
      ∑ I : Fin k → ι, c ^ k / (k.factorial : ℝ) * ∏ a, x (I a) ^ 2 := by
  rw [← Finset.mul_sum, ← f9_sq_pow, mul_pow]
  ring

/-- **Gaussian side, partial sums** (in `ℝ≥0∞`, no integrability side condition):
`Σ_{k<N} c^k/k! Σ_I gaussMom J I ≤ ∫⁻ exp(c‖g‖²)`. -/
private lemma f9_gauss_partial {ι : Type} [Fintype ι] [DecidableEq ι] (J : Matrix ι ι ℝ)
    (c : ℝ) (hc : 0 ≤ c) (N : ℕ) :
    ENNReal.ofReal (∑ k ∈ range N, c ^ k / (k.factorial : ℝ) * ∑ I : Fin k → ι, gaussMom J I) ≤
      ∫⁻ x, ENNReal.ofReal (Real.exp (c * ∑ i, x i ^ 2))
        ∂(ProbabilityTheory.multivariateGaussian 0 J) := by
  set γ := ProbabilityTheory.multivariateGaussian 0 J with hγ
  have hmeas : ∀ (k : ℕ) (I : Fin k → ι),
      Measurable (fun x : EuclideanSpace ℝ ι => ∏ a, x (I a) ^ 2) := by
    intro k I
    fun_prop
  have hmom : ∀ (k : ℕ) (I : Fin k → ι),
      ENNReal.ofReal (gaussMom J I) ≤ ∫⁻ x, ENNReal.ofReal (∏ a, x (I a) ^ 2) ∂γ := by
    intro k I
    unfold gaussMom
    rw [integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall (fun x => by positivity)) (hmeas k I).aestronglyMeasurable]
    exact ENNReal.ofReal_toReal_le
  have hnn : ∀ (k : ℕ) (I : Fin k → ι), 0 ≤ gaussMom J I :=
    fun k I => integral_nonneg (fun x => by positivity)
  calc ENNReal.ofReal (∑ k ∈ range N, c ^ k / (k.factorial : ℝ) * ∑ I : Fin k → ι, gaussMom J I)
      = ∑ k ∈ range N, ∑ I : Fin k → ι,
          ENNReal.ofReal (c ^ k / (k.factorial : ℝ)) * ENNReal.ofReal (gaussMom J I) := by
        rw [ENNReal.ofReal_sum_of_nonneg]
        · refine Finset.sum_congr rfl (fun k _ => ?_)
          rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg]
          · refine Finset.sum_congr rfl (fun I _ => ?_)
            rw [ENNReal.ofReal_mul (by positivity)]
          · intro I _
            exact mul_nonneg (by positivity) (hnn k I)
        · intro k _
          exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun I _ => hnn k I))
    _ ≤ ∑ k ∈ range N, ∑ I : Fin k → ι,
          ENNReal.ofReal (c ^ k / (k.factorial : ℝ)) *
            ∫⁻ x, ENNReal.ofReal (∏ a, x (I a) ^ 2) ∂γ := by
        gcongr with k _ I _
        exact hmom k I
    _ = ∫⁻ x, ∑ k ∈ range N, ∑ I : Fin k → ι,
          ENNReal.ofReal (c ^ k / (k.factorial : ℝ)) * ENNReal.ofReal (∏ a, x (I a) ^ 2) ∂γ := by
        rw [lintegral_finsetSum]
        · refine Finset.sum_congr rfl (fun k _ => ?_)
          rw [lintegral_finsetSum]
          · refine Finset.sum_congr rfl (fun I _ => ?_)
            rw [lintegral_const_mul _ (hmeas k I).ennreal_ofReal]
          · intro I _
            exact ((hmeas k I).ennreal_ofReal).const_mul _
        · intro k _
          exact Finset.measurable_sum _ (fun I _ => ((hmeas k I).ennreal_ofReal).const_mul _)
    _ = ∫⁻ x, ENNReal.ofReal
          (∑ k ∈ range N, (c * ∑ i, x i ^ 2) ^ k / (k.factorial : ℝ)) ∂γ := by
        refine lintegral_congr (fun x => ?_)
        rw [ENNReal.ofReal_sum_of_nonneg (fun k _ => by positivity)]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [f9_term, ENNReal.ofReal_sum_of_nonneg (fun I _ => by positivity)]
        refine Finset.sum_congr rfl (fun I _ => ?_)
        rw [ENNReal.ofReal_mul (by positivity)]
    _ ≤ ∫⁻ x, ENNReal.ofReal (Real.exp (c * ∑ i, x i ^ 2)) ∂γ := by
        refine lintegral_mono (fun x => ENNReal.ofReal_le_ofReal ?_)
        exact Real.sum_le_exp_of_nonneg (by positivity) N

/-- **Law side, partial sums**: the product hypothesis termwise,
`Σ_ω μ_ω Σ_{k<N} (c‖X_ω‖²)^k/k! ≤ e^A Σ_{k<N} (c e^{C₈})^k/k! Σ_I gaussMom J I`. -/
private lemma f9_omega_partial {Ω : Type} [Fintype Ω] (μ : Ω → ℝ)
    {ι : Type} [Fintype ι] [DecidableEq ι] (X : Ω → ι → ℝ) (J : Matrix ι ι ℝ)
    (A C₈ c : ℝ) (hc : 0 ≤ c)
    (hX : ∀ (k : ℕ) (I : Fin k → ι),
      ∑ ω, μ ω * ∏ a, X ω (I a) ^ 2 ≤ Real.exp (A + C₈ * k) * gaussMom J I)
    (N : ℕ) :
    ∑ ω, μ ω * ∑ k ∈ range N, (c * ∑ i, X ω i ^ 2) ^ k / (k.factorial : ℝ) ≤
      Real.exp A * ∑ k ∈ range N,
        (c * Real.exp C₈) ^ k / (k.factorial : ℝ) * ∑ I : Fin k → ι, gaussMom J I := by
  have e1 : ∑ ω, μ ω * ∑ k ∈ range N, (c * ∑ i, X ω i ^ 2) ^ k / (k.factorial : ℝ) =
      ∑ k ∈ range N, c ^ k / (k.factorial : ℝ) *
        ∑ I : Fin k → ι, ∑ ω, μ ω * ∏ a, X ω (I a) ^ 2 := by
    calc ∑ ω, μ ω * ∑ k ∈ range N, (c * ∑ i, X ω i ^ 2) ^ k / (k.factorial : ℝ)
        = ∑ ω, ∑ k ∈ range N, ∑ I : Fin k → ι,
            c ^ k / (k.factorial : ℝ) * (μ ω * ∏ a, X ω (I a) ^ 2) := by
          refine Finset.sum_congr rfl (fun ω _ => ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun k _ => ?_)
          rw [f9_term, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun I _ => ?_)
          ring
      _ = ∑ k ∈ range N, ∑ ω, ∑ I : Fin k → ι,
            c ^ k / (k.factorial : ℝ) * (μ ω * ∏ a, X ω (I a) ^ 2) := Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl (fun k _ => ?_)
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun I _ => ?_)
          rw [Finset.mul_sum]
  rw [e1, Finset.mul_sum]
  refine Finset.sum_le_sum (fun k _ => ?_)
  have hk : c ^ k / (k.factorial : ℝ) * ∑ I : Fin k → ι, ∑ ω, μ ω * ∏ a, X ω (I a) ^ 2 ≤
      c ^ k / (k.factorial : ℝ) * ∑ I : Fin k → ι, Real.exp (A + C₈ * k) * gaussMom J I :=
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun I _ => hX k I)) (by positivity)
  refine hk.trans (le_of_eq ?_)
  have hpow : Real.exp C₈ ^ k = Real.exp (C₈ * k) := by
    rw [← Real.exp_nat_mul, mul_comm]
  rw [← Finset.mul_sum, mul_pow, hpow, Real.exp_add]
  ring

/-- **[F9-EXP]** positive.md §4: "Expanding the exponential with nonnegative terms and using the
bounded norm of `J` now gives, for a small enough absolute `c>0`,
`log E_μ exp(c‖X‖²) ≤ C(Θ+Tr J)`." Statement: `PosF9ExpStmt` (generic), from the frozen split
node `[F9-GAUSS]` (`PosF9GaussStmt`). -/
theorem f9_exp_proof (h_f9_gauss : PosF9GaussStmt) : PosF9ExpStmt := by
  intro C₈ CJ hC₈ hCJ
  obtain ⟨c₉, C, hc₉, hC, hG⟩ := h_f9_gauss CJ hCJ
  refine ⟨c₉ * Real.exp (-C₈), C, by positivity, hC, ?_⟩
  intro Ω _ μ hμ0 hμ1 ι _ _ X J hJ hJn A hA hX
  set c := c₉ * Real.exp (-C₈) with hc_def
  have hc0 : 0 ≤ c := by positivity
  have hcc : c * Real.exp C₈ = c₉ := by
    rw [hc_def, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  -- the Gaussian side on partial sums
  have hGauss : ∀ N : ℕ, ∑ k ∈ range N, c₉ ^ k / (k.factorial : ℝ) *
      ∑ I : Fin k → ι, gaussMom J I ≤ Real.exp (C * Matrix.trace J) := by
    intro N
    have h1 := (f9_gauss_partial J c₉ hc₉.le N).trans (hG ι J hJ hJn)
    exact (ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).1 h1
  -- every partial sum of the law side is `≤ e^{A + C Tr J}`
  have hpart : ∀ N : ℕ, ∑ ω, μ ω * ∑ k ∈ range N, (c * ∑ i, X ω i ^ 2) ^ k / (k.factorial : ℝ) ≤
      Real.exp (A + C * Matrix.trace J) := by
    intro N
    have h2 := f9_omega_partial μ X J A C₈ c hc0 hX N
    rw [hcc] at h2
    rw [Real.exp_add]
    exact h2.trans (mul_le_mul_of_nonneg_left (hGauss N) (Real.exp_pos _).le)
  -- the partial sums converge to `E_μ exp(c‖X‖²)`
  have hlim : Filter.Tendsto
      (fun N : ℕ => ∑ ω, μ ω * ∑ k ∈ range N, (c * ∑ i, X ω i ^ 2) ^ k / (k.factorial : ℝ))
      Filter.atTop (nhds (∑ ω, μ ω * Real.exp (c * ∑ i, X ω i ^ 2))) := by
    refine tendsto_finsetSum _ (fun ω _ => ?_)
    refine Filter.Tendsto.const_mul _ ?_
    have h := NormedSpace.expSeries_div_hasSum_exp (c * ∑ i, X ω i ^ 2)
    rw [← Real.exp_eq_exp_ℝ] at h
    exact h.tendsto_sum_nat
  have hle : ∑ ω, μ ω * Real.exp (c * ∑ i, X ω i ^ 2) ≤ Real.exp (A + C * Matrix.trace J) :=
    le_of_tendsto' hlim hpart
  have hpos : 0 < ∑ ω, μ ω * Real.exp (c * ∑ i, X ω i ^ 2) := by
    have h3 : ∑ ω, μ ω * 1 ≤ ∑ ω, μ ω * Real.exp (c * ∑ i, X ω i ^ 2) :=
      Finset.sum_le_sum (fun ω _ =>
        mul_le_mul_of_nonneg_left (Real.one_le_exp (by positivity)) (hμ0 ω))
    simp only [mul_one, hμ1] at h3
    linarith
  exact (Real.log_le_iff_le_exp hpos).2 hle

end CritFPTAS.SCPositive
