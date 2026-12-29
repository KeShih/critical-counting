import CritFPTAS.SCB25KDefs
import CritFPTAS.SCB25N_b28_of_b27_atomic

/-!
# SC-B25 K-layer node `b28_inst` (`combination.md:78`; argument of `SCB25.target_b29`, `SCB25.lean:107`)
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCB25

open Finset
open CritFPTAS.SCProb (pathSum)

/-- Proof of node `b28_inst` (`combination.md:78`). -/
theorem b28_inst_proof {d t : ℕ} (b : B28Pt d) (w : Word d t) (lp : List (Letter d) → Fin d → ℂ)
    {ξ E : ℝ} (hb : b.Ok w lp ξ E) :
    pathSum (fun u' _ => Bj (fun _ => True) lp u' ^ 2) (wordToList w) ≤ (d : ℝ) ^ 2 * ξ * E := by
  obtain ⟨hRem, hv, hlast, hsub, henv, hS, hident, hB27⟩ := hb
  rw [pathSum_eq_sum_take (fun u => Bj (fun _ => True) lp u ^ 2) (wordToList w),
    wordToList_length]
  have heq : ∀ j ∈ range t,
      Bj (fun _ => True) lp ((wordToList w).take j) ^ 2 =
        Bjs d b.Rem b.last (fun C x => ∑ τ ∈ b.Trem C, b.τv τ x) j ^ 2 := by
    intro j hj
    unfold Bj Bjs frozen
    simp only [if_true]
    congr 2
    exact sum_congr rfl fun x _ => by rw [hident j (mem_range.mp hj) x]
  rw [sum_congr rfl heq, mul_assoc]
  exact b28_of_b27_atomic_proof d b.Its b.Rem hRem b.S b.venv hv b.last hlast b.Tm b.Trem hsub
    b.τv henv b.Sites hS hB27 (range t)

end CritFPTAS.SCB25
