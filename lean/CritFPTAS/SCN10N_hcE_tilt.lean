import CritFPTAS.SCN10Defs

/-!
# SCN10 node proof: `hcE_tilt`

Proves the frozen node `SCN10Nodes.hcE_tilt` (`proof/levels.md:133`).
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CritFPTAS.SCN10

open Finset CritFPTAS.SCClock

section Static

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- `proof/levels.md:133`: tilting the hard-core law by `e^{θ⟨h,σ⟩}` yields activities `b e^{θh}`. -/
theorem hcE_tilt_proof {b : V → ℝ} (hb : ∀ v, 0 ≤ b v) (T : Finset V) (h : V → ℝ) (θ : ℝ)
    (F : Finset V → ℝ) :
    hcE G b T (fun J => Real.exp (θ * linStat h J) * F J) =
      hcE G b T (fun J => Real.exp (θ * linStat h J)) * hcE G (tiltAct b h θ) T F := by
  have hwt : ∀ J : Finset V,
      (∏ v ∈ J, b v) * Real.exp (θ * linStat h J) = ∏ v ∈ J, tiltAct b h θ v := by
    intro J
    unfold linStat tiltAct
    rw [mul_sum, Real.exp_sum, ← prod_mul_distrib]
  have htb : ∀ v, 0 ≤ tiltAct b h θ v := fun v => mul_nonneg (hb v) (Real.exp_pos _).le
  have hZt : Zw G (tiltAct b h θ) T ≠ 0 := (Zw_pos htb T).ne'
  have hnum :
      ∑ J ∈ indepSets G T, (∏ v ∈ J, b v) * (Real.exp (θ * linStat h J) * F J) =
        ∑ J ∈ indepSets G T, (∏ v ∈ J, tiltAct b h θ v) * F J :=
    sum_congr rfl fun J _ => by rw [← mul_assoc, hwt J]
  have hden :
      ∑ J ∈ indepSets G T, (∏ v ∈ J, b v) * Real.exp (θ * linStat h J) =
        Zw G (tiltAct b h θ) T := by
    unfold Zw
    exact sum_congr rfl fun J _ => hwt J
  unfold hcE
  rw [hnum, hden, div_mul_div_comm, mul_comm (Zw G b T), mul_div_mul_left _ _ hZt]

end Static

end CritFPTAS.SCN10
