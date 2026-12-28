import CritFPTAS.SCAnMVHol

/-!
# SCAn node MV-E (obligation `snan`, round 1): composition-ready MVHOL

Proof of the frozen statement `CritFPTAS.SCAn.MVHol.mvhol_hasFPowerSeriesOnBall`
(`SCAnAddStmt.lean:183`, item ADD-2 of the statement review), stated here under the node name
`mvhol_hasFPowerSeriesOnBall_node` with exactly the signature of `PlanCheck.lean`
(node-file convention, `reports/SCAN-design.md` §11.2). No `may_assume` dependency.

Source, `shortening.md` §4: "Coefficients of total order `l` on a regular block cost at most
`C^{1+l}` by Cauchy's estimate in the fixed polydisc … This uses the power series with a fixed
child order"; and (Z5) "the recursion is holomorphic". Design log J5: "`HasFPowerSeriesOnBall` at
radius `R/3` follows from the two conjuncts [of `mvhol_taylor`]".

Proof: the reviewer's `SnanRev.mvhol_hasFPowerSeriesOnBall` (`scratch/snanrev/Adv.lean`), as
compiled in `scratch/snan/PlanCheck.lean`. The coefficient bound `‖P_n‖ ≤ K (3/R)^n` of
`mvhol_taylor` gives `‖P_n‖ (R/3)^n ≤ K`, hence radius `≥ R/3`
(`FormalMultilinearSeries.le_radius_of_bound`); the line-sum conjunct of `mvhol_taylor` gives the
`HasSum` on the ball of radius `R/3 < R`.

Reuse: `CritFPTAS.SCAn.MVHol.mvTaylor`, `CritFPTAS.SCAn.MVHol.mvhol_taylor` (sorry-free,
`SCAnMVHol`); Mathlib `FormalMultilinearSeries.le_radius_of_bound`, `Real.coe_toNNReal`,
`ENNReal.ofReal_pos`, `ENNReal.ofReal_lt_ofReal_iff'`, `Metric.mem_eball`, `edist_zero_right`,
`ofReal_norm`, `Metric.mem_ball_self`.
-/

namespace CritFPTAS.SCAn.MVHol

/-- **MV-E** (node of the frozen `mvhol_hasFPowerSeriesOnBall`, `SCAnAddStmt.lean:183`).
Source, `shortening.md` §4: "Coefficients of total order `l` on a regular block cost at most
`C^{1+l}` by Cauchy's estimate in the fixed polydisc … This uses the power series with a fixed
child order"; and (Z5) "the recursion is holomorphic".

A function holomorphic and bounded by `K` on the polydisc `ball c R` has its Taylor series
`mvTaylor f c` as a power series on the ball of radius `R/3`. -/
theorem mvhol_hasFPowerSeriesOnBall_node {N : ℕ} {f : (Fin N → ℂ) → ℂ} {c : Fin N → ℂ} {R K : ℝ}
    (hR : 0 < R) (hf : DifferentiableOn ℂ f (Metric.ball c R))
    (hK : ∀ z ∈ Metric.ball c R, ‖f z‖ ≤ K) :
    HasFPowerSeriesOnBall f (mvTaylor f c) c (ENNReal.ofReal (R / 3)) := by
  obtain ⟨hcoef, hsum⟩ := mvhol_taylor hR hf hK
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK c (Metric.mem_ball_self hR))
  have hR3 : 0 ≤ R / 3 := by positivity
  refine ⟨?_, ENNReal.ofReal_pos.2 (by positivity), ?_⟩
  · have hb : ∀ n : ℕ, ‖mvTaylor f c n‖ * ((Real.toNNReal (R / 3) : NNReal) : ℝ) ^ n ≤ K := by
      intro n
      rw [Real.coe_toNNReal _ hR3]
      calc ‖mvTaylor f c n‖ * (R / 3) ^ n ≤ K * (3 / R) ^ n * (R / 3) ^ n :=
            mul_le_mul_of_nonneg_right (hcoef n) (by positivity)
        _ = K := by rw [mul_assoc, ← mul_pow]; field_simp; simp
    exact FormalMultilinearSeries.le_radius_of_bound _ K hb
  · intro y hy
    have hy' : ‖y‖ < R / 3 := by
      rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm] at hy
      exact (ENNReal.ofReal_lt_ofReal_iff'.1 hy).1
    exact hsum y (by linarith)

end CritFPTAS.SCAn.MVHol
