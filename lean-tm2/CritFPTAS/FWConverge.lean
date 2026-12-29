import CritFPTAS.FrankWolfe
import CritFPTAS.Main

/-!
# Convergence of the convex fitting and the bridge to HYP-FIT

Source: `proof/algorithm.md` §4.2.

* `fw_gap_bound`: iterates produced by an approximate linear oracle (within `δ/8`), a step of size
  `γ = δ/(8K²B²)`, and compression to distance `ξ = γδ/(16BK)` satisfy
  `f(x_k) - f(x*) ≤ (1-γ)^k (f(x_0) - f(x*)) + 3δ/8` for every comparison point `x*`.
* `fw_iterations`: after `k ≥ γ⁻¹ log(8 h₀/(5δ))` iterations the gap is at most `δ`; with
  `γ⁻¹ = 8K²B²/δ` this is the polynomial iteration count of §4.2.
* `hypfit_of_near_minimizer`: on a deletion tree, any predictions whose loss is within `δ` of the
  loss of a level-`s` approximation of the exact pair satisfy the loss form of HYP-FIT with
  `ρ² = 2 C N s² + δ` (`C` from `loss_le_dist`). This is how the approximation hypothesis feeds
  `conditional_counting_loss`.
-/

namespace CritFPTAS

open RealInnerProductSpace

section FW

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- **Gap bound for the fitting iteration.** -/
theorem fw_gap_bound (L : E →L[ℝ] F) (c : F) (x y : ℕ → E) (xs : E) {δ K B : ℝ}
    (hδ : 0 < δ) (hK : 0 < K) (hB : 0 < B) (hL : ‖L‖ ≤ K)
    (hγ1 : δ / (8 * K ^ 2 * B ^ 2) ≤ 1)
    (horacle : ∀ k, 2 * ⟪L (x k) + c, L (y k)⟫ ≤ 2 * ⟪L (x k) + c, L xs⟫ + δ / 8)
    (hdiam : ∀ k, ‖L (y k - x k)‖ ≤ K * B)
    (hcomp : ∀ k, ‖((1 - δ / (8 * K ^ 2 * B ^ 2)) • x k + (δ / (8 * K ^ 2 * B ^ 2)) • y k) -
        x (k + 1)‖ ≤ (δ / (8 * K ^ 2 * B ^ 2)) * δ / (16 * B * K))
    (hbd : ∀ k, ‖L (x (k + 1)) + c‖ ≤ B ∧
      ‖L ((1 - δ / (8 * K ^ 2 * B ^ 2)) • x k + (δ / (8 * K ^ 2 * B ^ 2)) • y k) + c‖ ≤ B)
    (k : ℕ) :
    sqLoss L c (x k) - sqLoss L c xs ≤
      (1 - δ / (8 * K ^ 2 * B ^ 2)) ^ k * (sqLoss L c (x 0) - sqLoss L c xs) + 3 * δ / 8 := by
  set γ := δ / (8 * K ^ 2 * B ^ 2) with hγ
  have hγ0 : 0 < γ := by positivity
  have hpar := fw_parameters (δ := δ) hK hB
  simp only at hpar
  rw [← hγ] at hpar
  have hstep : ∀ j, sqLoss L c (x (j + 1)) - sqLoss L c xs ≤
      (1 - γ) * (sqLoss L c (x j) - sqLoss L c xs) + 3 * (γ * δ) / 8 := by
    intro j
    have h1 := fw_step L c (x j) (y j) xs (horacle j) (hdiam j) hγ0.le hγ1
    have h2 := sqLoss_le_of_dist L c ((1 - γ) • x j + γ • y j) (x (j + 1)) (hbd j).2 (hbd j).1 hL
      (hcomp j)
    linarith
  have hit := gap_iterate (fun j => sqLoss L c (x j) - sqLoss L c xs) hγ0 hγ1
    (by positivity : (0 : ℝ) ≤ 3 * (γ * δ) / 8) hstep k
  have hdiv : 3 * (γ * δ) / 8 / γ = 3 * δ / 8 := by field_simp
  simpa [hdiv] using hit

/-- **Iteration count.** If `h_k ≤ (1-γ)^k h_0 + 3δ/8` with `0 < γ ≤ 1`, `0 < δ`, `0 ≤ h_0`, then
`h_k ≤ δ` as soon as `k ≥ γ⁻¹ log(8 h_0/(5δ))`. -/
theorem fw_iterations {γ δ h0 : ℝ} (h : ℕ → ℝ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hδ : 0 < δ)
    (hh0 : 0 ≤ h0) (hbound : ∀ k, h k ≤ (1 - γ) ^ k * h0 + 3 * δ / 8) (k : ℕ)
    (hk : Real.log (8 * h0 / (5 * δ)) / γ ≤ k) :
    h k ≤ δ := by
  have hpow : (1 - γ) ^ k ≤ Real.exp (-(γ * k)) := by
    have h1 : 1 - γ ≤ Real.exp (-γ) := by linarith [Real.add_one_le_exp (-γ)]
    calc (1 - γ) ^ k ≤ Real.exp (-γ) ^ k := pow_le_pow_left₀ (by linarith) h1 k
      _ = Real.exp (-(γ * k)) := by rw [← Real.exp_nat_mul]; ring_nf
  have hmain : (1 - γ) ^ k * h0 ≤ 5 * δ / 8 := by
    rcases eq_or_lt_of_le hh0 with h0z | h0p
    · rw [← h0z]; simp; positivity
    · have hx : 0 < 8 * h0 / (5 * δ) := by positivity
      have hk' : Real.log (8 * h0 / (5 * δ)) ≤ γ * k := by
        rw [div_le_iff₀ hγ0] at hk; linarith
      have hexp : Real.exp (-(γ * k)) ≤ 5 * δ / (8 * h0) := by
        calc Real.exp (-(γ * k)) ≤ Real.exp (-Real.log (8 * h0 / (5 * δ))) :=
              Real.exp_le_exp.2 (by linarith)
          _ = 5 * δ / (8 * h0) := by
              rw [Real.exp_neg, Real.exp_log hx]; field_simp
      calc (1 - γ) ^ k * h0 ≤ Real.exp (-(γ * k)) * h0 :=
            mul_le_mul_of_nonneg_right hpow hh0
        _ ≤ 5 * δ / (8 * h0) * h0 := mul_le_mul_of_nonneg_right hexp hh0
        _ = 5 * δ / 8 := by field_simp
  linarith [hbound k]

end FW

/-- **Bridge from the approximation hypothesis.** -/
theorem hypfit_of_near_minimizer {d : ℕ} (hd : 2 ≤ d) {K : ℝ} (hK : 1 ≤ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (T : DeletionTree d N) (b : Factor d),
      (∀ t w ℓ, K⁻¹ ≤ b t w ℓ) →
      ∀ (a₀ v₀ a v : Fn d) (s δ : ℝ), 0 ≤ s → LevelApprox T b a₀ v₀ s →
        T.loss b a v ≤ T.loss b a₀ v₀ + δ →
        T.loss b a v ≤ 2 * C * N * s ^ 2 + δ := by
  obtain ⟨C, hC, hL⟩ := DeletionTree.loss_le_dist hd hK
  refine ⟨C, hC, ?_⟩
  intro N T b hb a₀ v₀ a v s δ hs hA hnear
  have h1 := hL N T b hb a₀ v₀
  have h2 : ∑ t ∈ Finset.range N,
      (T.levelNormSq (a₀ - T.exactA b) t + T.levelNormSq (v₀ - T.exactV b) t) ≤
      ∑ _t ∈ Finset.range N, (s ^ 2 + s ^ 2) :=
    Finset.sum_le_sum fun t ht =>
      add_le_add (hA t (Finset.mem_range.1 ht)).1 (hA t (Finset.mem_range.1 ht)).2
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h2
  have h3 : T.loss b a₀ v₀ ≤ 2 * C * N * s ^ 2 := by
    calc T.loss b a₀ v₀ ≤ C * (N * (s ^ 2 + s ^ 2)) := h1.trans (mul_le_mul_of_nonneg_left h2 hC)
      _ = 2 * C * N * s ^ 2 := by ring
  linarith

end CritFPTAS
