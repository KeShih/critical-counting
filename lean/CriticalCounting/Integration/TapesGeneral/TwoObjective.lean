import CriticalCounting.Integration.Tapes.Procedure
import CriticalCounting.Integration.Ratio

/-!
# Two objectives in the direct sum, and the normalized list (Tape 3)

Formalizes (precision only) the two-objective sweep of the paragraph "Locally normalized
component tapes" of Appendix A of *Critical Ising and Hard-Core Counting: compact
self-contained proof*:

> Sweep its raw tree by the block procedure, now preserving two unnormalized objectives:
> `Q = E_raw h` and `N = E_{raw ⊗ π_x}[h · (observation product)]`. At a raw block use the
> direct sum of the touching-factor vectors for the two objectives. Each has norm at most one
> and its non-touching factors are common. … Apply (Tape 1) in the direct sum and sum raw block
> errors. … The final uniform raw list has `Q′, N′` within `δ` of `Q, N`; take `δ ≪ Q`. Weight
> by `h` on each representative and normalize the list. Since `|N′| ≤ Q′`,
> `|N/Q − N′/Q′| ≤ 2δ/Q`.   (Tape 3)

and, from "Averaging finite vectors": "For a direct sum of a fixed number of objectives use the
same argument with their joint Hilbert norm."

## Content

Two factor lists `fs₁, fs₂` on the same Markov forest (the two objectives), one upward sweep
`MarkovForest.output O` of `Tapes/Procedure.lean` whose greedy choices use an oracle for the
**joint** Gram matrix `Gram₁ + Gram₂` (the Gram matrix of the direct sum).

* `replacement_error_pair`: Tape 1 in the direct sum `L²(q) ⊕ L²(q)` (realized on `Z ⊕ Z`
  through `Tapes.replacement_error`): one representative list controls both objectives, each with
  error `(∑ q)(√2/√M + √(6ζ))`.
* `hyb_step_pair`, `hyb_step_pair'`: one block replacement, for either objective.
* `output_error_pair₁`, `output_error_pair₂`: **the errors add over the nodes for both
  objectives**: `|output O (∏ fs_i) − E[∏ fs_i]| ≤ N (√2/√M + √(6ζ))`.
* `abs_output_le_output`: if `|∏ fs₂| ≤ ∏ fs₁` pointwise (e.g. `fs₁` the acceptance factors
  `h ≥ 0`, `fs₂ = h ·` observations of modulus `≤ 1`), then `|N′| ≤ Q′` for the list values,
  because both are averages over the **same** representative list.
* `ratio_error_pair`: hence (Tape 3) `|N/Q − N′/Q′| ≤ 2 N (√2/√M + √(6ζ)) / Q`.

## Deviations from the paper

* Both objectives are integrals against the same Markov forest. The paper's second objective is
  against `raw ⊗ π_x` with an exterior subprobability law `π_x` whose Gram entries are computed
  by the exterior unary oracle; the superleaf expansion and the exterior factorization are not
  formalized here (an exterior given as further nodes of the forest, with its mass as a constant
  factor, fits this statement).
* Gram accuracy relative to `P(parent state = y)` (the conditional Gram), as in
  `Tapes.OracleAccurate`; explicit constants. No cost model. `TwoObjectiveArity.lean` gives the
  absolute-accuracy version and discharges the oracle hypothesis with the fixed-arity procedure
  of `Induction.lean` (`pairOut_ratio_error`).
-/

open Finset

set_option linter.unusedSectionVars false

namespace CriticalCounting.Integration.TapesGeneral

open CriticalCounting.Integration.Tapes

/-- **Tape 1 in the direct sum of two objectives.** If the greedy uses a Gram matrix within
`ζ ∑ q` (up to a scale `l ≥ 0`) of `Gram₁ + Gram₂`, the representative list controls the first
objective with error `(∑ q)(√2/√M + √(6ζ))` against every common test `|h| ≤ 1`. -/
theorem replacement_error_pair {Z ι : Type*} [Fintype Z] [Fintype ι] (q : Z → ℝ)
    (hq : ∀ z, 0 ≤ q z) (α : ι → ℝ) (hα0 : ∀ c, 0 ≤ α c) (hα1 : ∑ c, α c = 1)
    (g₁ g₂ : ι → Z → ℝ) (hg₁ : ∀ c z, |g₁ c z| ≤ 1) (hg₂ : ∀ c z, |g₂ c z| ≤ 1)
    (K : ι → ι → ℝ) {l ζ : ℝ} (hl : 0 ≤ l) (hζ : 0 ≤ ζ)
    (hK : ∀ a b, |l * K a b - (∑ z, q z * g₁ a z * g₁ b z + ∑ z, q z * g₂ a z * g₂ b z)| ≤
      ζ * ∑ z, q z)
    (c : ℕ → ι) (hc : IsGreedy K α c) {M : ℕ} (hM : 1 ≤ M) (h : Z → ℝ) (hh : ∀ z, |h z| ≤ 1) :
    |∑ z, q z * (((M : ℝ)⁻¹ * ∑ i ∈ range M, g₁ (c i) z) - ∑ b, α b * g₁ b z) * h z| ≤
      (∑ z, q z) * (√2 / √(M : ℝ) + √(6 * ζ)) := by
  set π := ∑ z, q z with hπ
  have hπ0 : 0 ≤ π := Finset.sum_nonneg fun z _ => hq z
  have hsq : ∀ (f : Z → ℝ), (∀ z, |f z| ≤ 1) → ∑ z, q z * f z ^ 2 ≤ π := by
    intro f hf
    refine Finset.sum_le_sum fun z _ => ?_
    have : f z ^ 2 ≤ 1 := by
      rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (hf z)
    calc q z * f z ^ 2 ≤ q z * 1 := mul_le_mul_of_nonneg_left this (hq z)
      _ = q z := mul_one _
  -- the direct sum, realized on `Z ⊕ Z`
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
  have hK' : ∀ a b, |l * K a b - ∑ z, q' z * g' a z * g' b z| ≤ ζ * π := by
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
  have hpos : 0 ≤ √(2 * π) / √(M : ℝ) + √(6 * (ζ * π)) := by positivity
  calc (√(2 * π) / √(M : ℝ) + √(6 * (ζ * π))) * √(∑ z, q z * h z ^ 2)
      ≤ (√(2 * π) / √(M : ℝ) + √(6 * (ζ * π))) * √π := mul_le_mul_of_nonneg_left hsh hpos
    _ = π * (√2 / √(M : ℝ) + √(6 * ζ)) := by
        have e1 : √(6 * (ζ * π)) = √(6 * ζ) * √π := by
          rw [← mul_assoc, Real.sqrt_mul (by positivity)]
        have e2 : √(2 * π) = √2 * √π := Real.sqrt_mul (by norm_num) π
        have e3 : √π * √π = π := Real.mul_self_sqrt hπ0
        rw [e1, e2]
        calc (√2 * √π / √(M : ℝ) + √(6 * ζ) * √π) * √π
            = (√π * √π) * (√2 / √(M : ℝ) + √(6 * ζ)) := by ring
          _ = π * (√2 / √(M : ℝ) + √(6 * ζ)) := by rw [e3]

namespace TwoObj

variable {N : ℕ} {σ : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ] {M : ℕ} [NeZero M]

theorem gramTrue_eq_blockG {K : ℕ} (T : Tapes.MarkovForest N σ) (fs : Fin K → Factor N σ)
    (t : Fin N) (R : Reps N σ M) (y : Option σ) (b b' : Blk N σ M) :
    T.gramTrue t R (T.touchedProd fs t) y b b' =
      ∑ z, T.qW t y z * T.blockG fs t R b z * T.blockG fs t R b' z := rfl

/-- The joint Gram oracle is `ζ`-accurate (relative to `P(parent state = y)`) for the direct sum
of the two objectives. -/
def OracleAccuratePair {K₁ K₂ : ℕ} (T : Tapes.MarkovForest N σ) (fs₁ : Fin K₁ → Factor N σ)
    (fs₂ : Fin K₂ → Factor N σ) (O : GramOracle N σ M) (ζ : ℝ) : Prop :=
  ∀ t R y, ∃ l : ℝ, 0 ≤ l ∧ ∀ b b',
    |l * O t R y b b' - (T.gramTrue t R (T.touchedProd fs₁ t) y b b' +
      T.gramTrue t R (T.touchedProd fs₂ t) y b b')| ≤ ζ * T.condMass t y

theorem OracleAccuratePair.symm {K₁ K₂ : ℕ} {T : Tapes.MarkovForest N σ}
    {fs₁ : Fin K₁ → Factor N σ} {fs₂ : Fin K₂ → Factor N σ} {O : GramOracle N σ M} {ζ : ℝ}
    (h : OracleAccuratePair T fs₁ fs₂ O ζ) : OracleAccuratePair T fs₂ fs₁ O ζ := by
  intro t R y
  obtain ⟨l, hl, hb⟩ := h t R y
  exact ⟨l, hl, fun b b' => by rw [add_comm]; exact hb b b'⟩

/-- **One replacement, two objectives.** With greedy choices for the joint Gram matrix, the
first objective changes by at most `√2/√M + √(6ζ)`. -/
theorem hyb_step_pair {K₁ K₂ : ℕ} (T : Tapes.MarkovForest N σ) (fs₁ : Fin K₁ → Factor N σ)
    (fs₂ : Fin K₂ → Factor N σ) (t : Fin N) (R : Reps N σ M) (c : Option σ → ℕ → Blk N σ M)
    (hR : ∀ y (i : Fin M), R t y i = T.blockAsg t R x0 (c y i.val))
    (Kg : Option σ → Blk N σ M → Blk N σ M → ℝ) (hc : ∀ y, IsGreedy (Kg y) (T.blkLaw t y) (c y))
    {ζ : ℝ} (hζ : 0 ≤ ζ)
    (hK : ∀ y, ∃ l : ℝ, 0 ≤ l ∧ ∀ b b',
      |l * Kg y b b' - (T.gramTrue t R (T.touchedProd fs₁ t) y b b' +
        T.gramTrue t R (T.touchedProd fs₂ t) y b b')| ≤ ζ * T.condMass t y) :
    |T.hyb t.val R (prodFactors fs₁) - T.hyb (t.val + 1) R (prodFactors fs₁)| ≤
      √2 / √(M : ℝ) + √(6 * ζ) := by
  have hM : 1 ≤ M := Nat.one_le_iff_ne_zero.2 (NeZero.ne M)
  rw [T.hyb_sub_eq fs₁ t R c hR]
  have hbound : ∀ y, |∑ z, T.qW t y z * (((M : ℝ)⁻¹ * ∑ i ∈ range M, T.blockG fs₁ t R (c y i) z) -
        ∑ b, T.blkLaw t y b * T.blockG fs₁ t R b z) * T.blockH fs₁ t R z| ≤
      (∑ z : (Fin N → σ) × (Fin N → Fin M), T.qW t y z) * (√2 / √(M : ℝ) + √(6 * ζ)) := by
    intro y
    obtain ⟨l, hl, hKl⟩ := hK y
    refine replacement_error_pair (T.qW t y) (T.qW_nonneg t y) (T.blkLaw t y)
      (T.blkLaw_nonneg t y) (T.sum_blkLaw t y) (T.blockG fs₁ t R) (T.blockG fs₂ t R)
      (fun b z => T.abs_touchedProd_le fs₁ t _) (fun b z => T.abs_touchedProd_le fs₂ t _)
      (Kg y) hl hζ ?_ (c y) (hc y) hM (T.blockH fs₁ t R) (fun z => T.abs_restProd_le fs₁ t _)
    intro a b
    rw [T.sum_qW, ← gramTrue_eq_blockG, ← gramTrue_eq_blockG]
    exact hKl a b
  calc _ ≤ ∑ y, |∑ z, T.qW t y z * (((M : ℝ)⁻¹ * ∑ i ∈ range M, T.blockG fs₁ t R (c y i) z) -
          ∑ b, T.blkLaw t y b * T.blockG fs₁ t R b z) * T.blockH fs₁ t R z| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ y, (∑ z : (Fin N → σ) × (Fin N → Fin M), T.qW t y z) *
          (√2 / √(M : ℝ) + √(6 * ζ)) := Finset.sum_le_sum fun y _ => hbound y
    _ = √2 / √(M : ℝ) + √(6 * ζ) := by
        simp only [T.sum_qW, ← Finset.sum_mul, T.sum_condMass, one_mul]

/-- One step of the procedure for the first objective, joint-Gram oracle. -/
theorem reps_step_pair {K₁ K₂ : ℕ} (T : Tapes.MarkovForest N σ) (fs₁ : Fin K₁ → Factor N σ)
    (fs₂ : Fin K₂ → Factor N σ) (O : GramOracle N σ M) {ζ : ℝ} (hζ : 0 ≤ ζ)
    (hO : OracleAccuratePair T fs₁ fs₂ O ζ) (t : Fin N) :
    |T.hyb t.val (T.reps O) (prodFactors fs₁) - T.hyb (t.val + 1) (T.reps O) (prodFactors fs₁)| ≤
      √2 / √(M : ℝ) + √(6 * ζ) := by
  have hRR : ∀ u : Fin N, t < u → restrictAbove t (T.reps O) u = T.reps O u :=
    fun u hu => restrictAbove_of_lt _ hu
  refine hyb_step_pair T fs₁ fs₂ t (T.reps O) (T.repsGreedy O t) ?_
    (fun y => O t (restrictAbove t (T.reps O)) y) (fun y => greedySeq_isGreedy _ _) hζ ?_
  · intro y i
    rw [T.reps_eq, T.blockAsg_congr_reps hRR]
  · intro y
    obtain ⟨l, hl, hKl⟩ := hO t (restrictAbove t (T.reps O)) y
    refine ⟨l, hl, fun b b' => ?_⟩
    rw [← T.gramTrue_congr hRR, ← T.gramTrue_congr hRR]
    exact hKl b b'

/-- Telescoping over the nodes: per-node changes `≤ E` give output error `≤ N E`. -/
theorem output_error_of_step (T : Tapes.MarkovForest N σ) (O : GramOracle N σ M)
    (F : (Fin N → σ) → ℝ) {E : ℝ}
    (hstep : ∀ t : Fin N, |T.hyb t.val (T.reps O) F - T.hyb (t.val + 1) (T.reps O) F| ≤ E) :
    |T.output O F - T.integral F| ≤ N * E := by
  have htel : ∀ k, k ≤ N → |T.hyb 0 (T.reps O) F - T.hyb k (T.reps O) F| ≤ k * E := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 := hstep ⟨k, by omega⟩
      simp only at h2
      calc |T.hyb 0 (T.reps O) F - T.hyb (k + 1) (T.reps O) F|
          ≤ |T.hyb 0 (T.reps O) F - T.hyb k (T.reps O) F| +
            |T.hyb k (T.reps O) F - T.hyb (k + 1) (T.reps O) F| := abs_sub_le _ _ _
        _ ≤ k * E + E := add_le_add h1 h2
        _ = ((k + 1 : ℕ) : ℝ) * E := by push_cast; ring
  have := htel N le_rfl
  rwa [T.hyb_zero, T.hyb_N] at this

/-- **First objective: the errors add over the nodes.** -/
theorem output_error_pair₁ {K₁ K₂ : ℕ} (T : Tapes.MarkovForest N σ) (fs₁ : Fin K₁ → Factor N σ)
    (fs₂ : Fin K₂ → Factor N σ) (O : GramOracle N σ M) {ζ : ℝ} (hζ : 0 ≤ ζ)
    (hO : OracleAccuratePair T fs₁ fs₂ O ζ) :
    |T.output O (prodFactors fs₁) - T.integralFactors fs₁| ≤
      N * (√2 / √(M : ℝ) + √(6 * ζ)) :=
  output_error_of_step T O _ (reps_step_pair T fs₁ fs₂ O hζ hO)

/-- **Second objective, same representative list: the errors add over the nodes.** -/
theorem output_error_pair₂ {K₁ K₂ : ℕ} (T : Tapes.MarkovForest N σ) (fs₁ : Fin K₁ → Factor N σ)
    (fs₂ : Fin K₂ → Factor N σ) (O : GramOracle N σ M) {ζ : ℝ} (hζ : 0 ≤ ζ)
    (hO : OracleAccuratePair T fs₁ fs₂ O ζ) :
    |T.output O (prodFactors fs₂) - T.integralFactors fs₂| ≤
      N * (√2 / √(M : ℝ) + √(6 * ζ)) :=
  output_error_of_step T O _ (reps_step_pair T fs₂ fs₁ O hζ hO.symm)

/-- **`|N′| ≤ Q′` on the common list.** If `|F₂| ≤ F₁` pointwise, the list values satisfy
`|output O F₂| ≤ output O F₁`. -/
theorem abs_output_le_output (T : Tapes.MarkovForest N σ) (O : GramOracle N σ M)
    (F₁ F₂ : (Fin N → σ) → ℝ) (hF : ∀ x, |F₂ x| ≤ F₁ x) :
    |T.output O F₂| ≤ T.output O F₁ := by
  unfold Tapes.MarkovForest.output
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ι _ => ?_)
  rw [abs_mul, abs_of_nonneg Tapes.MarkovForest.uw_nonneg]
  exact mul_le_mul_of_nonneg_left (hF _) Tapes.MarkovForest.uw_nonneg

/-- **(Tape 3) for the two-objective list.** If `|∏ fs₂| ≤ ∏ fs₁` pointwise and
`Q = E[∏ fs₁] > 0`, the normalized list value `N′/Q′` is within `2δ/Q` of `N/Q`, with
`δ = N_nodes (√2/√M + √(6ζ))`. -/
theorem ratio_error_pair {K₁ K₂ : ℕ} (T : Tapes.MarkovForest N σ) (fs₁ : Fin K₁ → Factor N σ)
    (fs₂ : Fin K₂ → Factor N σ) (O : GramOracle N σ M) {ζ : ℝ} (hζ : 0 ≤ ζ)
    (hO : OracleAccuratePair T fs₁ fs₂ O ζ)
    (hF : ∀ x, |prodFactors fs₂ x| ≤ prodFactors fs₁ x) (hQ : 0 < T.integralFactors fs₁) :
    |T.integralFactors fs₂ / T.integralFactors fs₁ -
        T.output O (prodFactors fs₂) / T.output O (prodFactors fs₁)| ≤
      2 * (N * (√2 / √(M : ℝ) + √(6 * ζ))) / T.integralFactors fs₁ := by
  refine abs_div_sub_div_le hQ ?_ ?_ (abs_output_le_output T O _ _ hF)
  · rw [abs_sub_comm]; exact output_error_pair₁ T fs₁ fs₂ O hζ hO
  · rw [abs_sub_comm]; exact output_error_pair₂ T fs₁ fs₂ O hζ hO

end TwoObj

end CriticalCounting.Integration.TapesGeneral
