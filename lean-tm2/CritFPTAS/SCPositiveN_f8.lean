import CritFPTAS.SCPositiveSplit

/-!
# SC-POSITIVE node `[F8]` (sorry-free, conditional on its three frozen split nodes)

Design report: `formalization/reports/SCPOSITIVE-design.md` §14.1 (node table), §14.2 (hint "F8"),
§16 (round-1 prover result). Proves
`f8_proof (h_f8_bar : PosF8BarStmt) (h_f8_up : PosF8UpStmt) (h_f8_gauss : PosF8GaussStmt) : PosF8Stmt`;
the three hypotheses are the frozen statements of `SCPositiveSplit.lean` (sha256 `0c0e53a5…`), the
target is the frozen Prop form `PosF8Stmt` of `SCPositiveStmts.lean` (sha256 `e9a9e229…`), the type
of the open node `f8` of `SCPositiveNodes.lean` (sha256 `551be345…`).

Source (positive.md §4, (F8)): "For any tuple `I=(i_1,…,i_k)` with repetitions permitted, we have
`E_μΠ_aX_{i_a}² ≤ e^{CΘ+Ck}EΠ_ag_{i_a}²`. Take the `k×k` matrix `A=(J_{i_ai_b})_{a,b}`. A zero
diagonal makes the claim immediate by (F1). Otherwise `A` is entrywise nonnegative with positive
diagonal. … Bound each square by `Cu_a^{-2}exp(u_a|X_{i_a}|)`.
… Tilt the Gaussian on the tuple … Jensen after the change of measure therefore gives
`log EΠ_ag_{i_a}² ≥ −Ck−2Σ_a log u_a`."

Proof.
* **Zero diagonal** (`J (I a) (I a) = 0` for some `a`): the moment hypothesis at `s = t·e_{I a}`
  reads `log Σ_ω μ(ω) e^{t X_ω(I a)} ≤ A` for every real `t` (the quadratic term is
  `|t|² J (I a) (I a) = 0`). If `μ(ω) > 0` and `X_ω(I a) ≠ 0`, the choice
  `t = (A + 1 − log μ(ω))/X_ω(I a)` makes the single term `μ(ω)e^{tX_ω(I a)} = e^{A+1} > e^A`
  (`f8_coord_zero_of_mgf`). Hence every summand of the left side vanishes, and the right side is
  `≥ 0` (`MeasureTheory.integral_nonneg` for `gaussMom`).
* **Positive diagonal**: the tuple matrix `J.submatrix I I` is PSD (`Matrix.PosSemidef.submatrix`),
  entrywise `≥ 0`, with positive diagonal, so `h_f8_bar` gives `u > 0` with
  `u_a (Au)_a = 1`; `h_f8_up` gives `LHS ≤ e^{A + C_up k} Π_a u_a^{-2}` and `h_f8_gauss` gives
  `e^{−C_g k} Π_a u_a^{-2} ≤ gaussMom J I`. The constant is `C = C_up + C_g` (both chosen before
  the law, the vector, `J` and the tuple: P16).

Reused: Mathlib `Matrix.PosSemidef.submatrix`, `Matrix.submatrix_apply`, `Real.log_le_iff_le_exp`,
`Real.exp_log`, `Real.exp_add`, `Real.exp_sub`, `Finset.single_le_sum`, `Finset.prod_eq_zero`,
`Finset.sum_ite_eq'`, `MeasureTheory.integral_nonneg`; the frozen split statements
`PosF8BarStmt`, `PosF8UpStmt`, `PosF8GaussStmt` (hypotheses, not imported proofs).
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CritFPTAS.SCPositive

open Finset

/-- If `log E_μ e^{tY} ≤ A` for every real `t`, then `Y = 0` on the support of `μ`. -/
private lemma f8_coord_zero_of_mgf {Ω : Type} [Fintype Ω] (μ : Ω → ℝ) (hμ0 : ∀ ω, 0 ≤ μ ω)
    (Y : Ω → ℝ) (A : ℝ) (hY : ∀ t : ℝ, Real.log (∑ ω, μ ω * Real.exp (t * Y ω)) ≤ A) :
    ∀ ω, 0 < μ ω → Y ω = 0 := by
  intro ω hω
  by_contra hne
  set t : ℝ := (A + 1 - Real.log (μ ω)) / Y ω with ht_def
  have ht : t * Y ω = A + 1 - Real.log (μ ω) := div_mul_cancel₀ _ hne
  have hsingle : μ ω * Real.exp (t * Y ω) ≤ ∑ ω', μ ω' * Real.exp (t * Y ω') :=
    Finset.single_le_sum (f := fun ω' => μ ω' * Real.exp (t * Y ω'))
      (fun ω' _ => mul_nonneg (hμ0 ω') (Real.exp_pos _).le) (Finset.mem_univ ω)
  have hpos : 0 < ∑ ω', μ ω' * Real.exp (t * Y ω') :=
    lt_of_lt_of_le (mul_pos hω (Real.exp_pos _)) hsingle
  have hle : ∑ ω', μ ω' * Real.exp (t * Y ω') ≤ Real.exp A :=
    (Real.log_le_iff_le_exp hpos).mp (hY t)
  have hterm : μ ω * Real.exp (t * Y ω) = Real.exp (A + 1) := by
    rw [ht, Real.exp_sub, Real.exp_log hω]
    field_simp
  have hlt : Real.exp A < Real.exp (A + 1) := Real.exp_lt_exp.mpr (by linarith)
  linarith

/-- **[F8]** (positive.md (F8)) from the three frozen split nodes `[F8-BAR]`, `[F8-UP]`,
`[F8-GAUSS]` (`SCPositiveSplit.lean`). Source: "For any tuple `I=(i_1,…,i_k)` with repetitions
permitted, we have `E_μΠ_aX_{i_a}² ≤ e^{CΘ+Ck}EΠ_ag_{i_a}²`. Take the `k×k` matrix
`A=(J_{i_ai_b})_{a,b}`. A zero diagonal makes the claim immediate by (F1). Otherwise `A` is
entrywise nonnegative with positive diagonal." (In the generic form the zero-diagonal case is read
off the moment hypothesis itself, at `s = t·e_{I a}`.) -/
theorem f8_proof (h_f8_bar : PosF8BarStmt) (h_f8_up : PosF8UpStmt)
    (h_f8_gauss : PosF8GaussStmt) : PosF8Stmt := by
  intro C₀ hC₀
  obtain ⟨Cu, hCu, hup⟩ := h_f8_up C₀ hC₀
  obtain ⟨Cg, hCg, hgauss⟩ := h_f8_gauss
  refine ⟨Cu + Cg, add_nonneg hCu hCg, ?_⟩
  intro Ω _ μ hμ0 hμ1 ι _ _ X J hJ hJ0 A hA hmgf k I
  by_cases hdiag : ∀ a, 0 < J (I a) (I a)
  · -- positive diagonal: barrier point, upper bound, Gaussian lower bound
    obtain ⟨u, hu0, hu⟩ :=
      h_f8_bar k (J.submatrix I I) (hJ.submatrix I) (fun a b => hJ0 _ _) hdiag
    have hu' : ∀ a, u a * ∑ b, J (I a) (I b) * u b = 1 := hu
    have h1 := hup Ω μ hμ0 hμ1 ι X J hJ0 A hA hmgf k I u hu0 hu'
    have h2 := hgauss ι J hJ hJ0 k I u hu0 hu'
    have h3 : ∏ a, (u a ^ 2)⁻¹ ≤ Real.exp (Cg * k) * gaussMom J I := by
      have h := mul_le_mul_of_nonneg_left h2 (Real.exp_pos (Cg * k)).le
      rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at h
    calc ∑ ω, μ ω * ∏ a, X ω (I a) ^ 2
        ≤ Real.exp (A + Cu * k) * ∏ a, (u a ^ 2)⁻¹ := h1
      _ ≤ Real.exp (A + Cu * k) * (Real.exp (Cg * k) * gaussMom J I) :=
          mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
      _ = Real.exp (A + (Cu + Cg) * k) * gaussMom J I := by
          rw [← mul_assoc, ← Real.exp_add]
          congr 2
          ring
  · -- zero diagonal: the coordinate vanishes on the support, the left side is zero
    simp only [not_forall, not_lt] at hdiag
    obtain ⟨a, ha⟩ := hdiag
    have hJa : J (I a) (I a) = 0 := le_antisymm ha (hJ0 _ _)
    have hzero : ∀ ω, 0 < μ ω → X ω (I a) = 0 := by
      refine f8_coord_zero_of_mgf μ hμ0 (fun ω => X ω (I a)) A ?_
      intro t
      have h := hmgf (fun i => if i = I a then t else 0)
      have hlin : ∀ ω, (∑ i, (if i = I a then t else 0) * X ω i) = t * X ω (I a) := by
        intro ω
        simp [ite_mul, Finset.sum_ite_eq']
      have hquad : (∑ i, ∑ j, |(if i = I a then t else 0)| * J i j *
          |(if j = I a then t else 0)|) = 0 := by
        simp [apply_ite abs, ite_mul, mul_ite, Finset.sum_ite_eq', hJa]
      simp only [hlin, hquad, mul_zero, add_zero] at h
      exact h
    have hL : ∑ ω, μ ω * ∏ b, X ω (I b) ^ 2 = 0 := by
      apply Finset.sum_eq_zero
      intro ω _
      rcases (hμ0 ω).lt_or_eq with h | h
      · rw [Finset.prod_eq_zero (Finset.mem_univ a) (by rw [hzero ω h]; ring), mul_zero]
      · rw [← h, zero_mul]
    rw [hL]
    refine mul_nonneg (Real.exp_pos _).le ?_
    unfold gaussMom
    exact MeasureTheory.integral_nonneg (fun x => Finset.prod_nonneg (fun b _ => sq_nonneg _))

end CritFPTAS.SCPositive
