import CritFPTAS.SCChainDefs

/-!
# SC-CHAIN node `retain_basic` (`proof/chain.md:5–9`), proved sorry-free

Basic subset, `ChordFar`, `FarFromD`, `LabelsAdm`, and nonnegative exterior-activity properties of
`retainRoots`.
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace CritFPTAS
namespace SCChain
namespace N

open Finset SimpleGraph AH

/-- Node 1 (`proof/chain.md:5–9`): subset, `ChordFar`, `FarFromD`, `LabelsAdm`, and nonnegative `extAct` for `retainRoots`. -/
theorem retain_basic_proof {d : ℕ} (hd : 2 ≤ d) : RetainBasicStmt d := by
  classical
  intro V _ _ P t w par m L a u
  dsimp only
  set l := SCGreen.barePath P w
  set H := SCForest.exH P l
  set X := SCForest.exX P l
  set D := SCArms.crowdSet H X par L
  set Y := retainRoots P w par m
  have hYord : Y ⊆ SCInterp.ordRoots P w := filter_subset _ _
  have hYX : Y ⊆ X := hYord.trans (SCInterp.ordRoots_subset P w)
  have hCF : SCSparse.ChordFar H X par Y (m + 2) := by
    intro i hi e he x hx p
    exact (mem_filter.1 hi).2.1 i (mem_singleton_self i) e he x hx p
  have hFD : SCSparse.FarFromD H D Y := by
    intro i hi z hz
    obtain ⟨e, he, _, hze⟩ := (mem_filter.1 hz).2
    constructor
    · intro hiz
      subst hiz
      have hlen := hCF i hi e he i hze SimpleGraph.Walk.nil
      simp at hlen
    · intro hadj
      have hlen := hCF i hi e he z hze (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil)
      simp at hlen
  refine ⟨hYord, hYX, hCF, hFD, fun ha hu => ?_⟩
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hp0_pos : 0 ≤ p0 d := (p0_pos d).le
  have hp0_lt : p0 d < 1 := p0_lt_one (by omega)
  have hAdm : SCArms.LabelsAdm (min a (1 - p0 d)) X Y Y u := by
    refine ⟨fun i hi => ?_, fun i hi => by simp at hi, fun i hi => ?_⟩
    · rw [hu.1 i hi]
      exact ⟨hp0_pos, by linarith [min_le_right a (1 - p0 d)]⟩
    · left
      exact ⟨(hu.2 i hi).1, le_trans (hu.2 i hi).2 (by linarith [min_le_left a (1 - p0 d)])⟩
  have hExt : ∀ v, 0 ≤ SCArms.extAct d X u v := by
    intro v
    unfold SCArms.extAct
    split_ifs with hv
    · unfold SCArms.rootAct
      have hlam : 0 ≤ lamc d := (lamc_pos hd).le
      have huv : 0 ≤ u v ∧ u v ≤ 1 := by
        by_cases hvY : v ∈ Y
        · rw [hu.1 v hvY]; exact ⟨hp0_pos, hp0_lt.le⟩
        · have hmem : v ∈ X \ Y := mem_sdiff.2 ⟨hv, hvY⟩
          exact ⟨(hu.2 v hmem).1, le_trans (hu.2 v hmem).2 (by linarith)⟩
      have hden : 0 < 1 + u v / ((d : ℝ) - 1) := by
        have hdm : (0 : ℝ) < (d : ℝ) - 1 := by linarith
        have : 0 ≤ u v / ((d : ℝ) - 1) := div_nonneg huv.1 hdm.le
        linarith
      exact div_nonneg (mul_nonneg hlam (by linarith)) hden.le
    · exact (lamc_pos hd).le
  exact ⟨hAdm, hExt⟩

end N
end SCChain
end CritFPTAS
