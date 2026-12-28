import CritFPTAS.Imports

/-!
# Convex fitting by conditional gradient with compression

Source: `proof/algorithm.md` §4.2. The loss is `f(x) = ‖L x + c‖²` for a bounded linear `L`.
Each iteration takes `y` within `δ/8` of the minimum of the linear objective (A5)
`y ↦ 2⟨L x + c, L y⟩` over the feasible set, moves to `(1-γ)x + γ y`, and then replaces the
iterate by a feasible point within distance `ξ` ("compression").
With `γ = δ/(8K²B²)` and `ξ = γδ/(16BK)` the gap `h` above any comparison point satisfies
`h_new ≤ (1-γ) h + 3γδ/8`, hence `h_k ≤ (1-γ)^k h_0 + 3δ/8`.
-/

namespace CritFPTAS

open RealInnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Squared loss of an affine map. -/
def sqLoss (L : E →L[ℝ] F) (c : F) (x : E) : ℝ := ‖L x + c‖ ^ 2

/-- One conditional-gradient step with an approximate linear oracle. -/
theorem fw_step (L : E →L[ℝ] F) (c : F) (x y xs : E) {δ M γ : ℝ}
    (horacle : 2 * ⟪L x + c, L y⟫ ≤ 2 * ⟪L x + c, L xs⟫ + δ / 8)
    (hM : ‖L (y - x)‖ ≤ M) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    sqLoss L c ((1 - γ) • x + γ • y) - sqLoss L c xs ≤
      (1 - γ) * (sqLoss L c x - sqLoss L c xs) + γ * δ / 8 + γ ^ 2 * M ^ 2 := by
  have e1 : L ((1 - γ) • x + γ • y) + c = (L x + c) + γ • L (y - x) := by
    rw [map_add, map_smul, map_smul, map_sub, sub_smul, one_smul, smul_sub]; abel
  have e2 : L xs + c = (L x + c) + L (xs - x) := by
    rw [map_sub]; abel
  have hw0 : 0 ≤ ‖L (y - x)‖ := norm_nonneg _
  have hw2 : ‖L (y - x)‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ hw0 hM 2
  have hu2 : 0 ≤ ‖L (xs - x)‖ ^ 2 := sq_nonneg _
  unfold sqLoss
  rw [e1, e2, map_sub L y x, map_sub L xs x]
  rw [map_sub L y x] at hw2
  rw [map_sub L xs x] at hu2
  generalize L x + c = r at horacle ⊢
  rw [norm_add_sq_real r, norm_add_sq_real r, inner_smul_right, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg hγ0, mul_pow, inner_sub_right, inner_sub_right]
  have k1 : 0 ≤ γ * (2 * ⟪r, L xs⟫ + δ / 8 - 2 * ⟪r, L y⟫) :=
    mul_nonneg hγ0 (by linarith)
  have k2 : 0 ≤ γ * ‖L xs - L x‖ ^ 2 := mul_nonneg hγ0 hu2
  have k3 : 0 ≤ γ ^ 2 * (M ^ 2 - ‖L y - L x‖ ^ 2) := mul_nonneg (sq_nonneg γ) (by linarith)
  nlinarith [k1, k2, k3]

/-- Perturbation by compression. -/
theorem sqLoss_le_of_dist (L : E →L[ℝ] F) (c : F) (x x' : E) {B K ξ : ℝ}
    (hx : ‖L x + c‖ ≤ B) (hx' : ‖L x' + c‖ ≤ B) (hL : ‖L‖ ≤ K) (hξ : ‖x - x'‖ ≤ ξ) :
    sqLoss L c x' ≤ sqLoss L c x + 2 * B * K * ξ := by
  have hK : 0 ≤ K := (norm_nonneg L).trans hL
  have hξ0 : 0 ≤ ξ := (norm_nonneg _).trans hξ
  have hdiff : ‖L x' + c‖ - ‖L x + c‖ ≤ K * ξ := by
    calc ‖L x' + c‖ - ‖L x + c‖ ≤ ‖(L x' + c) - (L x + c)‖ := norm_sub_norm_le _ _
      _ = ‖L (x' - x)‖ := by rw [map_sub]; congr 1; abel
      _ ≤ ‖L‖ * ‖x' - x‖ := L.le_opNorm _
      _ = ‖L‖ * ‖x - x'‖ := by rw [norm_sub_rev]
      _ ≤ K * ξ := mul_le_mul hL hξ (norm_nonneg _) hK
  have hsum0 : 0 ≤ ‖L x' + c‖ + ‖L x + c‖ := by positivity
  have hsum : ‖L x' + c‖ + ‖L x + c‖ ≤ 2 * B := by linarith
  have hKξ : 0 ≤ K * ξ := mul_nonneg hK hξ0
  unfold sqLoss
  have := mul_le_mul hdiff hsum hsum0 hKξ
  nlinarith [this]

/-- The statement as frozen is false when `e < 0`; this is the corrected version. -/
theorem fw_gap_iterate_of_nonneg (h : ℕ → ℝ) {γ e : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (he : 0 ≤ e)
    (hstep : ∀ k, h (k + 1) ≤ (1 - γ) * h k + e) (k : ℕ) :
    h k ≤ (1 - γ) ^ k * h 0 + e / γ := by
  have h1γ : 0 ≤ 1 - γ := by linarith
  have heγ : 0 ≤ e / γ := div_nonneg he hγ0.le
  have key : e = γ * (e / γ) := by field_simp
  induction k with
  | zero => simp; exact heγ
  | succ k ih =>
    calc h (k + 1) ≤ (1 - γ) * h k + e := hstep k
      _ ≤ (1 - γ) * ((1 - γ) ^ k * h 0 + e / γ) + e := by gcongr
      _ = (1 - γ) ^ (k + 1) * h 0 + e / γ := by
        rw [pow_succ]; nth_rewrite 2 [key]; ring

/-- Counterexample to `gap_iterate` without `0 ≤ e`: `γ = 1`, `e = -1`, `h 0 = 0`, `h (k+1) = -1`. -/
theorem fw_gap_iterate_counterexample :
    ¬ ∀ (h : ℕ → ℝ) (γ e : ℝ), 0 < γ → γ ≤ 1 → (∀ k, h (k + 1) ≤ (1 - γ) * h k + e) →
      ∀ k : ℕ, h k ≤ (1 - γ) ^ k * h 0 + e / γ := by
  intro H
  have := H (fun k => if k = 0 then 0 else -1) 1 (-1) one_pos le_rfl
    (fun k => by simp) 0
  norm_num at this

/-- Linear recursion for the gap. -/
theorem gap_iterate (h : ℕ → ℝ) {γ e : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (he : 0 ≤ e)
    (hstep : ∀ k, h (k + 1) ≤ (1 - γ) * h k + e) (k : ℕ) :
    h k ≤ (1 - γ) ^ k * h 0 + e / γ :=
  -- Skeleton correction (2026-12-21): `0 ≤ e` added; without it the statement is false at `k = 0`
  -- (`fw_gap_iterate_counterexample`). In the use `e = 3γδ/8 ≥ 0`.
  fw_gap_iterate_of_nonneg h hγ0 hγ1 he hstep k

/-- The parameter choice of `proof/algorithm.md` §4.2 makes the per-step additive error `3γδ/8`. -/
theorem fw_parameters {δ K B : ℝ} (hK : 0 < K) (hB : 0 < B) :
    let γ := δ / (8 * K ^ 2 * B ^ 2)
    let ξ := γ * δ / (16 * B * K)
    γ * δ / 8 + γ ^ 2 * (K * B) ^ 2 + 2 * B * K * ξ = 3 * (γ * δ) / 8 := by
  intro γ ξ
  simp only [γ, ξ]
  field_simp
  ring

end CritFPTAS
