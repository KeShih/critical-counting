import CriticalCounting.Integration.TapesGeneral.TwoObjective
import CriticalCounting.Integration.TapesGeneral.Induction

/-!
# The two-objective sweep with the fixed-arity Gram oracle

Completes `TwoObjective.lean` (two objectives in the direct sum, Tape 3) by computing the joint
Gram entries with the lower-arity procedure of `Induction.lean`, as in the paragraph "Locally
normalized component tapes" of Appendix A of *Critical Ising and Hard-Core Counting: compact
self-contained proof*:

> At a raw block use the direct sum of the touching-factor vectors for the two objectives. …
> Thus the Gram is a product of an ordinary fixed-arity raw integral and the exterior unary
> oracle, each to guarded precision. Apply (Tape 1) in the direct sum and sum raw block errors.
> … The final uniform raw list has `Q′, N′` within `δ` of `Q, N` … Since `|N′| ≤ Q′`,
> `|N/Q − N′/Q′| ≤ 2δ/Q`.   (Tape 3)

## Content

* `replacement_error_pair_abs`, `hyb_step_pair_abs`, `output_error_pair_abs`: the two-objective
  sweep with an absolutely accurate joint Gram oracle (Cauchy–Schwarz over the `|σ| + 1` parent
  states, as in `Tapes.output_error_abs`).
* `pairOracle`: the joint Gram entry `Gram₁ + Gram₂` computed as the sum of two runs of the
  level-`r` procedure `arityOut` on the hybrid forest (`GramReduce.lean`);
  `pairOracle_accurate`: it is within `2 errB` of the exact joint Gram.
* `pairOut_ratio_error`: **the deterministic two-objective procedure** (one upward sweep, one
  representative list, joint Gram by the level-`r` procedure) satisfies (Tape 3):
  `|N/Q − N′/Q′| ≤ 2δ/Q` with `δ = N_nodes (√2/√M + √(6 · 2 errB) √(|σ| + 1))`, whenever the
  factors have arity `≤ r + 1` and `|∏ fs₂| ≤ ∏ fs₁` (e.g. `fs₁` the acceptance factors,
  `fs₂` = acceptance and observations).

## Deviations from the paper

* Both objectives live on one Markov forest; the exterior law `π_x` and the superleaf expansion
  of binary observations across components are not formalized (the exterior Gram factor is not
  separated out). Absolute Gram accuracy as in `Induction.lean`. No cost model.
-/

open Finset

set_option linter.unusedSectionVars false

namespace CriticalCounting.Integration.TapesGeneral

open CriticalCounting.Integration.Tapes

/-- **Tape 1 in the direct sum, absolute Gram accuracy.** -/
theorem replacement_error_pair_abs {Z ι : Type*} [Fintype Z] [Fintype ι] (q : Z → ℝ)
    (hq : ∀ z, 0 ≤ q z) (α : ι → ℝ) (hα0 : ∀ c, 0 ≤ α c) (hα1 : ∑ c, α c = 1)
    (g₁ g₂ : ι → Z → ℝ) (hg₁ : ∀ c z, |g₁ c z| ≤ 1) (hg₂ : ∀ c z, |g₂ c z| ≤ 1)
    (K : ι → ι → ℝ) {l ζ : ℝ} (hl : 0 ≤ l)
    (hK : ∀ a b, |l * K a b - (∑ z, q z * g₁ a z * g₁ b z + ∑ z, q z * g₂ a z * g₂ b z)| ≤ ζ)
    (c : ℕ → ι) (hc : IsGreedy K α c) {M : ℕ} (hM : 1 ≤ M) (h : Z → ℝ) (hh : ∀ z, |h z| ≤ 1) :
    |∑ z, q z * (((M : ℝ)⁻¹ * ∑ i ∈ range M, g₁ (c i) z) - ∑ b, α b * g₁ b z) * h z| ≤
      √2 * (∑ z, q z) / √(M : ℝ) + √(6 * ζ) * √(∑ z, q z) := by
  set π := ∑ z, q z with hπ
  have hπ0 : 0 ≤ π := Finset.sum_nonneg fun z _ => hq z
  have hsq : ∀ (f : Z → ℝ), (∀ z, |f z| ≤ 1) → ∑ z, q z * f z ^ 2 ≤ π := by
    intro f hf
    refine Finset.sum_le_sum fun z _ => ?_
    have : f z ^ 2 ≤ 1 := by
      rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (hf z)
    calc q z * f z ^ 2 ≤ q z * 1 := mul_le_mul_of_nonneg_left this (hq z)
      _ = q z := mul_one _
  set q' : Z ⊕ Z → ℝ := Sum.elim q q with hq'
  set g' : ι → Z ⊕ Z → ℝ := fun b => Sum.elim (g₁ b) (g₂ b) with hg'
  set h' : Z ⊕ Z → ℝ := Sum.elim h 0 with hh'
  have hq'0 : ∀ z, 0 ≤ q' z := by
    intro z; cases z with
    | inl z => exact hq z
    | inr z => exact hq z
  have hg'C : ∀ b, ∑ z, q' z * g' b z ^ 2 ≤ √(2 * π) ^ 2 := by
    intro b
    rw [Real.sq_sqrt (by positivity), Fintype.sum_sum_type]
    simp only [hq', hg', Sum.elim_inl, Sum.elim_inr]
    have := hsq (g₁ b) (hg₁ b)
    have := hsq (g₂ b) (hg₂ b)
    linarith
  have hK' : ∀ a b, |l * K a b - ∑ z, q' z * g' a z * g' b z| ≤ ζ := by
    intro a b
    rw [Fintype.sum_sum_type]
    simp only [hq', hg', Sum.elim_inl, Sum.elim_inr]
    exact hK a b
  have h1 := replacement_error q' hq'0 α hα0 hα1 g' (Real.sqrt_nonneg _) hg'C K hl hK' c hc hM h'
  have eL : ∑ z, q' z * (((M : ℝ)⁻¹ * ∑ i ∈ range M, g' (c i) z) - ∑ b, α b * g' b z) * h' z =
      ∑ z, q z * (((M : ℝ)⁻¹ * ∑ i ∈ range M, g₁ (c i) z) - ∑ b, α b * g₁ b z) * h z := by
    rw [Fintype.sum_sum_type]
    simp [hq', hg', hh']
  have eH : ∑ z, q' z * h' z ^ 2 = ∑ z, q z * h z ^ 2 := by
    rw [Fintype.sum_sum_type]
    simp [hq', hh']
  rw [eL, eH] at h1
  refine h1.trans ?_
  have hsh : √(∑ z, q z * h z ^ 2) ≤ √π := Real.sqrt_le_sqrt (hsq h hh)
  have hpos : 0 ≤ √(2 * π) / √(M : ℝ) + √(6 * ζ) := by positivity
  calc (√(2 * π) / √(M : ℝ) + √(6 * ζ)) * √(∑ z, q z * h z ^ 2)
      ≤ (√(2 * π) / √(M : ℝ) + √(6 * ζ)) * √π := mul_le_mul_of_nonneg_left hsh hpos
    _ = √2 * π / √(M : ℝ) + √(6 * ζ) * √π := by
        have e2 : √(2 * π) = √2 * √π := Real.sqrt_mul (by norm_num) π
        have e3 : √π * √π = π := Real.mul_self_sqrt hπ0
        rw [e2]
        calc (√2 * √π / √(M : ℝ) + √(6 * ζ)) * √π
            = √2 * (√π * √π) / √(M : ℝ) + √(6 * ζ) * √π := by ring
          _ = √2 * π / √(M : ℝ) + √(6 * ζ) * √π := by rw [e3]

namespace TwoObj

variable {N : ℕ} {σ : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ] {M : ℕ} [NeZero M]

/-- The joint Gram oracle is `ζ`-accurate in absolute terms. -/
def OracleAccuratePairAbs {K₁ K₂ : ℕ} (T : Tapes.MarkovForest N σ) (fs₁ : Fin K₁ → Factor N σ)
    (fs₂ : Fin K₂ → Factor N σ) (O : GramOracle N σ M) (ζ : ℝ) : Prop :=
  ∀ t R y, ∃ l : ℝ, 0 ≤ l ∧ ∀ b b',
    |l * O t R y b b' - (T.gramTrue t R (T.touchedProd fs₁ t) y b b' +
      T.gramTrue t R (T.touchedProd fs₂ t) y b b')| ≤ ζ

theorem OracleAccuratePairAbs.symm {K₁ K₂ : ℕ} {T : Tapes.MarkovForest N σ}
    {fs₁ : Fin K₁ → Factor N σ} {fs₂ : Fin K₂ → Factor N σ} {O : GramOracle N σ M} {ζ : ℝ}
    (h : OracleAccuratePairAbs T fs₁ fs₂ O ζ) : OracleAccuratePairAbs T fs₂ fs₁ O ζ := by
  intro t R y
  obtain ⟨l, hl, hb⟩ := h t R y
  exact ⟨l, hl, fun b b' => by rw [add_comm]; exact hb b b'⟩

/-- One block replacement for the first objective, joint Gram with absolute accuracy. -/
theorem hyb_step_pair_abs {K₁ K₂ : ℕ} (T : Tapes.MarkovForest N σ) (fs₁ : Fin K₁ → Factor N σ)
    (fs₂ : Fin K₂ → Factor N σ) (t : Fin N) (R : Reps N σ M) (c : Option σ → ℕ → Blk N σ M)
    (hR : ∀ y (i : Fin M), R t y i = T.blockAsg t R x0 (c y i.val))
    (Kg : Option σ → Blk N σ M → Blk N σ M → ℝ) (hc : ∀ y, IsGreedy (Kg y) (T.blkLaw t y) (c y))
    {ζ : ℝ}
    (hK : ∀ y, ∃ l : ℝ, 0 ≤ l ∧ ∀ b b',
      |l * Kg y b b' - (T.gramTrue t R (T.touchedProd fs₁ t) y b b' +
        T.gramTrue t R (T.touchedProd fs₂ t) y b b')| ≤ ζ) :
    |T.hyb t.val R (prodFactors fs₁) - T.hyb (t.val + 1) R (prodFactors fs₁)| ≤
      √2 / √(M : ℝ) + √(6 * ζ) * √((Fintype.card σ : ℝ) + 1) := by
  have hM : 1 ≤ M := Nat.one_le_iff_ne_zero.2 (NeZero.ne M)
  rw [T.hyb_sub_eq fs₁ t R c hR]
  have hcm : ∀ y, 0 ≤ T.condMass t y := fun y => by
    rw [← T.sum_qW (M := M)]; exact Finset.sum_nonneg fun z _ => T.qW_nonneg t y z
  have hbound : ∀ y, |∑ z, T.qW t y z * (((M : ℝ)⁻¹ * ∑ i ∈ range M, T.blockG fs₁ t R (c y i) z) -
        ∑ b, T.blkLaw t y b * T.blockG fs₁ t R b z) * T.blockH fs₁ t R z| ≤
      √2 * T.condMass t y / √(M : ℝ) + √(6 * ζ) * √(T.condMass t y) := by
    intro y
    obtain ⟨l, hl, hKl⟩ := hK y
    have h := replacement_error_pair_abs (T.qW t y) (T.qW_nonneg t y) (T.blkLaw t y)
      (T.blkLaw_nonneg t y) (T.sum_blkLaw t y) (T.blockG fs₁ t R) (T.blockG fs₂ t R)
      (fun b z => T.abs_touchedProd_le fs₁ t _) (fun b z => T.abs_touchedProd_le fs₂ t _)
      (Kg y) hl (fun a b => by
        rw [← gramTrue_eq_blockG, ← gramTrue_eq_blockG]; exact hKl a b)
      (c y) (hc y) hM (T.blockH fs₁ t R) (fun z => T.abs_restProd_le fs₁ t _)
    rwa [T.sum_qW] at h
  have hcs : ∑ y, √(T.condMass t y) ≤ √((Fintype.card σ : ℝ) + 1) := by
    have := Real.sum_sqrt_mul_sqrt_le (univ : Finset (Option σ)) (f := fun _ => (1 : ℝ))
      (g := fun y => T.condMass t y) (fun _ => zero_le_one) hcm
    simp only [Real.sqrt_one, one_mul, T.sum_condMass, mul_one, Finset.sum_const,
      Finset.card_univ, Fintype.card_option, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at this
    exact this
  calc _ ≤ ∑ y, |∑ z, T.qW t y z * (((M : ℝ)⁻¹ * ∑ i ∈ range M, T.blockG fs₁ t R (c y i) z) -
          ∑ b, T.blkLaw t y b * T.blockG fs₁ t R b z) * T.blockH fs₁ t R z| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ y, (√2 * T.condMass t y / √(M : ℝ) + √(6 * ζ) * √(T.condMass t y)) :=
        Finset.sum_le_sum fun y _ => hbound y
    _ = √2 / √(M : ℝ) + √(6 * ζ) * ∑ y, √(T.condMass t y) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum, T.sum_condMass,
          ← Finset.mul_sum, mul_one]
    _ ≤ √2 / √(M : ℝ) + √(6 * ζ) * √((Fintype.card σ : ℝ) + 1) := by gcongr

theorem reps_step_pair_abs {K₁ K₂ : ℕ} (T : Tapes.MarkovForest N σ) (fs₁ : Fin K₁ → Factor N σ)
    (fs₂ : Fin K₂ → Factor N σ) (O : GramOracle N σ M) {ζ : ℝ}
    (hO : OracleAccuratePairAbs T fs₁ fs₂ O ζ) (t : Fin N) :
    |T.hyb t.val (T.reps O) (prodFactors fs₁) - T.hyb (t.val + 1) (T.reps O) (prodFactors fs₁)| ≤
      √2 / √(M : ℝ) + √(6 * ζ) * √((Fintype.card σ : ℝ) + 1) := by
  have hRR : ∀ u : Fin N, t < u → restrictAbove t (T.reps O) u = T.reps O u :=
    fun u hu => restrictAbove_of_lt _ hu
  refine hyb_step_pair_abs T fs₁ fs₂ t (T.reps O) (T.repsGreedy O t) ?_
    (fun y => O t (restrictAbove t (T.reps O)) y) (fun y => greedySeq_isGreedy _ _) ?_
  · intro y i
    rw [T.reps_eq, T.blockAsg_congr_reps hRR]
  · intro y
    obtain ⟨l, hl, hKl⟩ := hO t (restrictAbove t (T.reps O)) y
    refine ⟨l, hl, fun b b' => ?_⟩
    rw [← T.gramTrue_congr hRR, ← T.gramTrue_congr hRR]
    exact hKl b b'

/-- Both objectives, absolute joint Gram accuracy: errors add over the nodes. -/
theorem output_error_pair_abs {K₁ K₂ : ℕ} (T : Tapes.MarkovForest N σ)
    (fs₁ : Fin K₁ → Factor N σ) (fs₂ : Fin K₂ → Factor N σ) (O : GramOracle N σ M) {ζ : ℝ}
    (hO : OracleAccuratePairAbs T fs₁ fs₂ O ζ) :
    |T.output O (prodFactors fs₁) - T.integralFactors fs₁| ≤
        N * (√2 / √(M : ℝ) + √(6 * ζ) * √((Fintype.card σ : ℝ) + 1)) ∧
      |T.output O (prodFactors fs₂) - T.integralFactors fs₂| ≤
        N * (√2 / √(M : ℝ) + √(6 * ζ) * √((Fintype.card σ : ℝ) + 1)) :=
  ⟨output_error_of_step T O _ (reps_step_pair_abs T fs₁ fs₂ O hO),
    output_error_of_step T O _ (reps_step_pair_abs T fs₂ fs₁ O hO.symm)⟩

end TwoObj

/-! ### The joint Gram oracle by the fixed-arity procedure -/

section Arity

variable {N : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] [Nonempty σ]

/-- The joint Gram oracle at level `r`: the sum of the two Gram entries, each computed by the
level-`r` procedure on the hybrid forest. -/
noncomputable def pairOracle (Ms : ℕ → ℕ) (hMs : ∀ j, 0 < Ms j) (r M : ℕ) [NeZero M]
    {K₁ K₂ : ℕ} (T : Tapes.MarkovForest N σ) (fs₁ : Fin K₁ → Factor N σ)
    (fs₂ : Fin K₂ → Factor N σ) : GramOracle N σ M :=
  fun t R y b b' =>
    arityOut Ms hMs r (Hyb σ M) (hybF T M (t.val + 1)) (gramFs T fs₁ t R y b b') +
      arityOut Ms hMs r (Hyb σ M) (hybF T M (t.val + 1)) (gramFs T fs₂ t R y b b')

theorem pairOracle_accurate (Ms : ℕ → ℕ) (hMs : ∀ j, 0 < Ms j) {r : ℕ} (hr : 1 ≤ r) (M : ℕ)
    [NeZero M] {K₁ K₂ : ℕ} (T : Tapes.MarkovForest N σ) (fs₁ : Fin K₁ → Factor N σ)
    (fs₂ : Fin K₂ → Factor N σ) (h₁ : ∀ k, (fs₁ k).arity ≤ r + 1)
    (h₂ : ∀ k, (fs₂ k).arity ≤ r + 1) :
    TwoObj.OracleAccuratePairAbs T fs₁ fs₂ (pairOracle Ms hMs r M T fs₁ fs₂)
      (2 * errB Ms N r (Fintype.card σ + (Fintype.card σ + 1) * M)) := by
  intro t R y
  refine ⟨1, zero_le_one, fun b b' => ?_⟩
  rw [one_mul, gramTrue_eq_integralFactors, gramTrue_eq_integralFactors]
  have e1 := arityOut_error Ms hMs r (Hyb σ M) (hybF T M (t.val + 1)) (gramFs T fs₁ t R y b b')
    (gramFs_arity_le T fs₁ t R y b b' hr h₁)
  have e2 := arityOut_error Ms hMs r (Hyb σ M) (hybF T M (t.val + 1)) (gramFs T fs₂ t R y b b')
    (gramFs_arity_le T fs₂ t R y b b' hr h₂)
  rw [card_Hyb] at e1 e2
  unfold pairOracle
  calc _ = |(arityOut Ms hMs r (Hyb σ M) (hybF T M (t.val + 1)) (gramFs T fs₁ t R y b b') -
          (hybF T M (t.val + 1)).integralFactors (gramFs T fs₁ t R y b b')) +
        (arityOut Ms hMs r (Hyb σ M) (hybF T M (t.val + 1)) (gramFs T fs₂ t R y b b') -
          (hybF T M (t.val + 1)).integralFactors (gramFs T fs₂ t R y b b'))| := by ring_nf
    _ ≤ _ := (abs_add_le _ _).trans (by linarith)

/-- **The deterministic two-objective procedure and (Tape 3).** One upward sweep with `M`
representatives, joint Gram entries by the level-`r` procedure; if the factors have arity
`≤ r + 1`, `|∏ fs₂| ≤ ∏ fs₁` pointwise and `Q = E[∏ fs₁] > 0`, then
`|N/Q − N′/Q′| ≤ 2δ/Q` with `δ = N_nodes (√2/√M + √(6 · 2 errB) √(|σ| + 1))`. -/
theorem pairOut_ratio_error (Ms : ℕ → ℕ) (hMs : ∀ j, 0 < Ms j) {r : ℕ} (hr : 1 ≤ r) (M : ℕ)
    [NeZero M] {K₁ K₂ : ℕ} (T : Tapes.MarkovForest N σ) (fs₁ : Fin K₁ → Factor N σ)
    (fs₂ : Fin K₂ → Factor N σ) (h₁ : ∀ k, (fs₁ k).arity ≤ r + 1)
    (h₂ : ∀ k, (fs₂ k).arity ≤ r + 1) (hF : ∀ x, |prodFactors fs₂ x| ≤ prodFactors fs₁ x)
    (hQ : 0 < T.integralFactors fs₁) :
    |T.integralFactors fs₂ / T.integralFactors fs₁ -
        T.output (pairOracle Ms hMs r M T fs₁ fs₂) (prodFactors fs₂) /
          T.output (pairOracle Ms hMs r M T fs₁ fs₂) (prodFactors fs₁)| ≤
      2 * (N * (√2 / √(M : ℝ) +
        √(6 * (2 * errB Ms N r (Fintype.card σ + (Fintype.card σ + 1) * M))) *
          √((Fintype.card σ : ℝ) + 1))) / T.integralFactors fs₁ := by
  have hO := pairOracle_accurate Ms hMs hr M T fs₁ fs₂ h₁ h₂
  obtain ⟨e1, e2⟩ := TwoObj.output_error_pair_abs T fs₁ fs₂ _ hO
  refine abs_div_sub_div_le hQ ?_ ?_ (TwoObj.abs_output_le_output T _ _ _ hF)
  · rw [abs_sub_comm]; exact e1
  · rw [abs_sub_comm]; exact e2

end Arity

end CriticalCounting.Integration.TapesGeneral
