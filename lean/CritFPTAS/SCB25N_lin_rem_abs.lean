import CritFPTAS.SCB25Defs

/-!
# SC-B25 node `lin_rem_abs` (`proof/combination.md:65`)
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCB25

open Finset

/-- Proof of node `lin_rem_abs` (`proof/combination.md:65`). -/
theorem lin_rem_abs_proof {𝒞 J : Type*} [DecidableEq 𝒞] [Fintype J] (Iso : Finset 𝒞) (a0 : 𝒞 → ℂ)
    (linSum remCyc remTerm remLink : ℂ)
    (hdecomp : ∑ C ∈ Iso, a0 C = linSum + remCyc + remTerm + remLink)
    (cLink W : J → ℝ) {ξL E Z : ℝ} (hξ : 0 ≤ ξL) (hE : 0 ≤ E) (hZE : Z ≤ E) (nReq : ℕ)
    (hCyc : ‖remCyc‖ ≤ ξL * (Z + (nReq : ℝ)))
    (hTerm : ‖remTerm‖ ≤ ξL * (E + (nReq : ℝ)))
    (hLink : ‖remLink‖ ≤ ∑ j, |cLink j| * |W j|)
    (hCL : ∑ j, cLink j ^ 2 ≤ ξL ^ 2 * E)
    (hW : ∑ j, W j ^ 2 ≤ E) :
    (∑ C ∈ Iso, a0 C).re ≤ linSum.re + 3 * ξL * (E + (nReq : ℝ)) := by
  have hLinkBd : ‖remLink‖ ≤ ξL * E := by
    have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset J)
      (fun j => |cLink j|) (fun j => |W j|)
    simp only [sq_abs] at hcs
    have h1 : Real.sqrt (∑ j, cLink j ^ 2) ≤ Real.sqrt (ξL ^ 2 * E) := Real.sqrt_le_sqrt hCL
    have h2 : Real.sqrt (∑ j, W j ^ 2) ≤ Real.sqrt E := Real.sqrt_le_sqrt hW
    calc ‖remLink‖ ≤ ∑ j, |cLink j| * |W j| := hLink
      _ ≤ Real.sqrt (∑ j, cLink j ^ 2) * Real.sqrt (∑ j, W j ^ 2) := hcs
      _ ≤ Real.sqrt (ξL ^ 2 * E) * Real.sqrt E :=
          mul_le_mul h1 h2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = Real.sqrt (ξL ^ 2) * (Real.sqrt E * Real.sqrt E) := by
          rw [Real.sqrt_mul (sq_nonneg ξL)]; ring
      _ = ξL * E := by rw [Real.sqrt_sq hξ, Real.mul_self_sqrt hE]
  have hCyc' : remCyc.re ≤ ξL * (E + (nReq : ℝ)) := by
    have h1 := (Complex.re_le_norm remCyc).trans hCyc
    have h2 : ξL * (Z + (nReq : ℝ)) ≤ ξL * (E + (nReq : ℝ)) :=
      mul_le_mul_of_nonneg_left (by linarith) hξ
    exact h1.trans h2
  have hTerm' : remTerm.re ≤ ξL * (E + (nReq : ℝ)) :=
    (Complex.re_le_norm remTerm).trans hTerm
  have hLink' : remLink.re ≤ ξL * (E + (nReq : ℝ)) := by
    have h1 := (Complex.re_le_norm remLink).trans hLinkBd
    have hn : (0 : ℝ) ≤ (nReq : ℝ) := Nat.cast_nonneg _
    nlinarith
  rw [hdecomp]
  simp only [Complex.add_re]
  linarith

end CritFPTAS.SCB25
