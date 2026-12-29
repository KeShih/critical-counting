import CritFPTAS.SCStopsLib

/-!
# scstops node `u5_static` (proved)

Frozen statement: `SCStopsNodes.lean`, `CritFPTAS.SCStops.Sys.u5_static`; proved here as
`CritFPTAS.SCStops.N.u5_static` with the verbatim type. Source `stops.md:73`; WB-stops F1:
`d^{-α(1−ω)g} = d^{-g} e^{(1−α(1−ω)) g log d} ≤ d^{-g} e^{εg}`.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS.SCStops.N

open Finset Real

variable {Ω ι Λ Y Ex P K : Type} [Fintype Ω]

theorem u5_static (X : Sys Ω ι Λ Y Ex P K) (d : ℕ) (Ce eps CK α ω : ℝ) (hd : 1 ≤ d)
    (hCK : 0 ≤ CK) (hCKe : CK ≤ Ce) (hω : (1 - α * (1 - ω)) * Real.log d ≤ eps)
    (hK5 : X.K5Bd d CK α ω) :
    ∀ i, ∀ g ∈ X.gaps i, ∀ r σ e, |X.U i g r σ e| ≤ Bm d Ce eps g := by
  intro i g hg r σ e
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have e1 : ((d : ℝ)⁻¹) ^ g = Real.exp (-(Real.log d) * g) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (inv_pos.2 hd0), Real.log_inv]
  have key : (d : ℝ) ^ (-(α * (1 - ω) * g)) ≤ ((d : ℝ)⁻¹) ^ g * Real.exp (eps * g) := by
    rw [Real.rpow_def_of_pos hd0, e1, ← Real.exp_add, Real.exp_le_exp]
    nlinarith [mul_le_mul_of_nonneg_right hω hg0]
  calc |X.U i g r σ e| ≤ CK * (d : ℝ) ^ (-(α * (1 - ω) * g)) := hK5 i g hg r σ e
    _ ≤ CK * (((d : ℝ)⁻¹) ^ g * Real.exp (eps * g)) := mul_le_mul_of_nonneg_left key hCK
    _ ≤ Ce * (((d : ℝ)⁻¹) ^ g * Real.exp (eps * g)) :=
        mul_le_mul_of_nonneg_right hCKe (by positivity)
    _ = Bm d Ce eps g := by unfold Bm; ring

end CritFPTAS.SCStops.N
