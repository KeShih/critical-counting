import CritFPTAS.SCB25Defs

/-!
# SC-B25 node `b21_fix6_iface` (`proof/placement.md:36`)
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCB25

open Finset CritFPTAS.SCCube

/-- Proof of node `b21_fix6_iface` (`proof/placement.md:36`). -/
theorem b21_fix6_iface_proof {d : ℕ} (M : OptModel d) {η α : ℝ}
    (hM : M.B21Hyps η α) (X : Finset M.Site) (Del : Finset M.Item)
    (hDel : ∀ C ∈ Del, (M.sys.supp C ∩ X).Nonempty) :
    ‖M.Zopt α Del‖ ≤
      Real.exp ((∑ C, MvPolynomial.eval 0 (M.aPol C)).re +
        (b20C η + 1) * M.sys.Qsum η M.wEnv Finset.univ +
        η * X.card + (1 + (M.Ddeg : ℝ)) * α ^ 2 * ∑ i, M.markScale i ^ 2) := by
  obtain ⟨hη, hα, hw, hdiff, hdeg⟩ := hM
  exact M.sys.b21 M.aPol M.wEnv η α hη hα M.markScale M.markScale_nonneg M.Ddeg
    hw hdiff hdeg X Del hDel

end CritFPTAS.SCB25
