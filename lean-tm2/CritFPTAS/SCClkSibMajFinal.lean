import CritFPTAS.SCClkSibMajN_presc_drift_exp
import CritFPTAS.SCClkSibMajN_presc_urow
import CritFPTAS.SCClkSibMajN_presc_utail
import CritFPTAS.SCClkSibMajN_presc_trunc
import CritFPTAS.SCClkSibMajN_presc_bulk
import CritFPTAS.SCClkSibMajN_presc_tree_sign
import CritFPTAS.SCClkSibMajN_presc_gronwall
import CritFPTAS.SCClkSibMajN_arm_neutral
import CritFPTAS.SCClkSibMajN_arm_remove
import CritFPTAS.SCClkSibMajN_arm_ret
import CritFPTAS.SCClkSibMajN_arm_closed
import CritFPTAS.SCClkSibMajN_arm_prefix
import CritFPTAS.SCClkSibMajN_arm_good
import CritFPTAS.SCClkSibMajN_arm_bad
import CritFPTAS.SCClkSibMajN_arm_max
import CritFPTAS.SCClkSibMajN_arm_cost
import CritFPTAS.SCClkSibMajN_gg_term
import CritFPTAS.SCClkSibMajN_gg_ss
import CritFPTAS.SCClkSibMajN_gg_ll
import CritFPTAS.SCClkSibMajN_bad_term
import CritFPTAS.SCClkSibMajN_bad_ss
import CritFPTAS.SCClkSibMajN_bad_ll

/-!
# SIB-MAJ (line `sibmaj`): final assembly (22 nodes, 3 targets; zero `sorry`)

Design report: `formalization/reports/SIBMAJ-design.md`. Restates all 22 frozen nodes of
`SCClkSibMajNodes.lean` verbatim in `CritFPTAS.SCClkSib.SM.N`, each proved from its node file's
`<node>_proof`, and the targets `sibTwoNorm_of_gg`, `maj_asm`, `sibMaj` of `SCClkSibMaj.lean`
verbatim in `CritFPTAS.SCClkSib.SM` with their frozen proofs. Never imports a skeleton.
-/

set_option linter.unusedVariables false

namespace CritFPTAS
namespace SCClkSib
namespace SM
namespace N

/-! ## PRESCRIBED-DISC -/

/-- Frozen node `presc_drift_exp` (`SCClkSibMajNodes.lean:36`). -/
theorem presc_drift_exp {d : ℕ} (hd : 2 ≤ d) : PrescDriftExpStmt d :=
  presc_drift_exp_proof hd

/-- Frozen node `presc_urow` (`SCClkSibMajNodes.lean:39`). -/
theorem presc_urow {d : ℕ} (hd : 2 ≤ d) : PrescURowStmt d :=
  presc_urow_proof hd

/-- Frozen node `presc_utail` (`SCClkSibMajNodes.lean:43`). -/
theorem presc_utail {d : ℕ} (hd : 2 ≤ d) : PrescUTailStmt d :=
  presc_utail_proof hd

/-- Frozen node `presc_trunc` (`SCClkSibMajNodes.lean:46`). -/
theorem presc_trunc {d : ℕ} (hd : 2 ≤ d) (H_u : PrescUBoundsStmt d) : PrescTruncStmt d :=
  presc_trunc_proof hd H_u

/-- Frozen node `presc_bulk` (`SCClkSibMajNodes.lean:50`). -/
theorem presc_bulk {d : ℕ} (hd : 2 ≤ d) : PrescBulkStmt d :=
  presc_bulk_proof hd

/-- Frozen node `presc_tree_sign` (`SCClkSibMajNodes.lean:53`). -/
theorem presc_tree_sign {d : ℕ} (hd : 2 ≤ d) (H_exp : PrescDriftExpStmt d)
    (H_trunc : PrescTruncStmt d) : PrescTreeSignStmt d :=
  presc_tree_sign_proof hd H_exp H_trunc

/-- Frozen node `presc_gronwall` (`SCClkSibMajNodes.lean:57`). -/
theorem presc_gronwall {d : ℕ} (hd : 2 ≤ d) (H_exp : PrescDriftExpStmt d)
    (H_trunc : PrescTruncStmt d) (H_bulk : PrescBulkStmt d) (H_sign : PrescTreeSignStmt d) :
    PrescStmt d :=
  presc_gronwall_proof hd H_exp H_trunc H_bulk H_sign

/-! ## Arms -/

/-- Frozen node `arm_neutral` (`SCClkSibMajNodes.lean:64`). -/
theorem arm_neutral {d : ℕ} (hd : 2 ≤ d) (H_far : ArmFarStmt d) : ArmNeutralStmt d :=
  arm_neutral_proof hd H_far

/-- Frozen node `arm_remove` (`SCClkSibMajNodes.lean:67`). -/
theorem arm_remove {d : ℕ} (hd : 2 ≤ d) (H_far : ArmFarStmt d) : ArmRemoveStmt d :=
  arm_remove_proof hd H_far

/-- Frozen node `arm_ret` (`SCClkSibMajNodes.lean:70`). -/
theorem arm_ret {d : ℕ} (hd : 2 ≤ d) (H_presc : PrescStmt d) (H_neut : ArmNeutralStmt d) :
    ArmRetStmt d :=
  arm_ret_proof hd H_presc H_neut

/-- Frozen node `arm_closed` (`SCClkSibMajNodes.lean:74`). -/
theorem arm_closed {d : ℕ} (hd : 2 ≤ d) (H_rem : ArmRemoveStmt d) : ArmClosedStmt d :=
  arm_closed_proof hd H_rem

/-- Frozen node `arm_prefix` (`SCClkSibMajNodes.lean:78`). -/
theorem arm_prefix {d : ℕ} (hd : 2 ≤ d) (H_ret : ArmRetStmt d) (H_closed : ArmClosedStmt d) :
    ArmPrefixStmt d :=
  arm_prefix_proof hd H_ret H_closed

/-- Frozen node `arm_good` (`SCClkSibMajNodes.lean:82`). -/
theorem arm_good {d : ℕ} (hd : 2 ≤ d) (H_pre : ArmPrefixStmt d) : ArmGoodStmt d :=
  arm_good_proof hd H_pre

/-- Frozen node `arm_bad` (`SCClkSibMajNodes.lean:85`). -/
theorem arm_bad {d : ℕ} (hd : 2 ≤ d) (H_pre : ArmPrefixStmt d) : ArmBadStmt d :=
  arm_bad_proof hd H_pre

/-- Frozen node `arm_max` (`SCClkSibMajNodes.lean:88`). -/
theorem arm_max {d : ℕ} (hd : 2 ≤ d) : ArmMaxStmt d :=
  arm_max_proof hd

/-- Frozen node `arm_cost` (`SCClkSibMajNodes.lean:91`). -/
theorem arm_cost {d : ℕ} (hd : 2 ≤ d) (H_rfp : RootFailPotStmt d) (H_rcp : RootContactPotStmt d) :
    ArmCostStmt d :=
  arm_cost_proof hd H_rfp H_rcp

/-! ## Summation over the matching -/

/-- Frozen node `gg_term` (`SCClkSibMajNodes.lean:97`). -/
theorem gg_term {d : ℕ} (hd : 2 ≤ d) (H_good : ArmGoodStmt d) (H_splice : SibSpliceStmt d)
    (H_cyc : SibCycleStmt d) : GGTermStmt d :=
  gg_term_proof hd H_good H_splice H_cyc

/-- Frozen node `gg_ss` (`SCClkSibMajNodes.lean:101`). -/
theorem gg_ss {d : ℕ} (hd : 2 ≤ d) (H_good : ArmGoodStmt d) (H_splice : SibSpliceStmt d)
    (H_cyc : SibCycleStmt d) : GGSSStmt d :=
  gg_ss_proof hd H_good H_splice H_cyc

/-- Frozen node `gg_ll` (`SCClkSibMajNodes.lean:105`). -/
theorem gg_ll {d : ℕ} (hd : 2 ≤ d) (H_good : ArmGoodStmt d) (H_splice : SibSpliceStmt d)
    (H_cyc : SibCycleStmt d) : GGLLStmt d :=
  gg_ll_proof hd H_good H_splice H_cyc

/-- Frozen node `bad_term` (`SCClkSibMajNodes.lean:109`). -/
theorem bad_term {d : ℕ} (hd : 2 ≤ d) (H_bad : ArmBadStmt d) (H_max : ArmMaxStmt d)
    (H_cost : ArmCostStmt d) (H_cyc : SibCycleStmt d) : BadTermStmt d :=
  bad_term_proof hd H_bad H_max H_cost H_cyc

/-- Frozen node `bad_ss` (`SCClkSibMajNodes.lean:113`). -/
theorem bad_ss {d : ℕ} (hd : 2 ≤ d) (H_bad : ArmBadStmt d) (H_max : ArmMaxStmt d)
    (H_cost : ArmCostStmt d) (H_cyc : SibCycleStmt d) : BadSSStmt d :=
  bad_ss_proof hd H_bad H_max H_cost H_cyc

/-- Frozen node `bad_ll` (`SCClkSibMajNodes.lean:117`). -/
theorem bad_ll {d : ℕ} (hd : 2 ≤ d) (H_bad : ArmBadStmt d) (H_max : ArmMaxStmt d)
    (H_cost : ArmCostStmt d) (H_cyc : SibCycleStmt d) : BadLLStmt d :=
  bad_ll_proof hd H_bad H_max H_cost H_cyc

end N

open Finset SimpleGraph SCClkRows SCClkRows.NP

/-- Frozen target helper `sibTwoNorm_of_gg` (`SCClkSibMaj.lean:33`). -/
theorem sibTwoNorm_of_gg {d : ℕ} (Q Qg : SibPairFn) {C : ℝ} (hC : 0 ≤ C)
    (hg : SibCycleForm d C Qg)
    (hb : SibTwoNorm d (fun V _ _ G _ T b j i i' => Q V G T b j i i' - Qg V G T b j i i')) :
    SibTwoNorm d Q :=
  sibTwoNorm_le_add (sibTwoNorm_of_cycle C hC hg.1 hg.2) hb
    (fun V _ _ G _ _ T b _ _ i i' _ j => by
      have h := abs_sub_abs_le_abs_sub (Q V G T b j i i') (Qg V G T b j i i')
      linarith)

/-- Frozen target `maj_asm` (`SCClkSibMaj.lean:44`). -/
theorem maj_asm {d : ℕ} (hGT : GGTermStmt d) (hGS : GGSSStmt d) (hGL : GGLLStmt d)
    (hBT : BadTermStmt d) (hBS : BadSSStmt d) (hBL : BadLLStmt d) : SibMajStmtCopy d := by
  intro c hc
  -- the test constants: `C₁`, then `D`, then `D'`
  obtain ⟨a1, hGT⟩ := hGT
  obtain ⟨a2, hGS⟩ := hGS
  obtain ⟨a3, hGL⟩ := hGL
  obtain ⟨a4, hBT⟩ := hBT c hc
  obtain ⟨a5, hBS⟩ := hBS c hc
  obtain ⟨a6, hBL⟩ := hBL c hc
  set C₁ := max (max (max a1 a2) (max a3 a4)) (max a5 a6)
  obtain ⟨b1, hGT⟩ := hGT C₁ (by omega)
  obtain ⟨b2, hGS⟩ := hGS C₁ (by omega)
  obtain ⟨b3, hGL⟩ := hGL C₁ (by omega)
  obtain ⟨b4, hBT⟩ := hBT C₁ (by omega)
  obtain ⟨b5, hBS⟩ := hBS C₁ (by omega)
  obtain ⟨b6, hBL⟩ := hBL C₁ (by omega)
  set D := max (max (max b1 b2) (max b3 b4)) (max b5 b6)
  obtain ⟨e1, hGT⟩ := hGT D (by omega)
  obtain ⟨e2, hGS⟩ := hGS D (by omega)
  obtain ⟨e3, hGL⟩ := hGL D (by omega)
  obtain ⟨e4, hBT⟩ := hBT D (by omega)
  obtain ⟨e5, hBS⟩ := hBS D (by omega)
  obtain ⟨e6, hBL⟩ := hBL D (by omega)
  set D' := max (max (max e1 e2) (max e3 e4)) (max e5 e6)
  obtain ⟨s1, hs1, hGT⟩ := hGT D' (by omega)
  obtain ⟨s2, hs2, hGS⟩ := hGS D' (by omega)
  obtain ⟨s3, hs3, hGL⟩ := hGL D' (by omega)
  obtain ⟨s4, hs4, hBT⟩ := hBT D' (by omega)
  obtain ⟨s5, hs5, hBS⟩ := hBS D' (by omega)
  obtain ⟨s6, hs6, hBL⟩ := hBL D' (by omega)
  -- the horizon `δ`
  set δ : ℝ := min (min (min s1 s2) (min s3 s4)) (min (min s5 s6) 1) with hδdef
  have hδ0 : 0 < δ := lt_min (lt_min (lt_min hs1 hs2) (lt_min hs3 hs4))
    (lt_min (lt_min hs5 hs6) one_pos)
  have hδ1 : δ ≤ s1 := le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_left _ _))
  have hδ2 : δ ≤ s2 := le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_right _ _))
  have hδ3 : δ ≤ s3 := le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have hδ4 : δ ≤ s4 := le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
  have hδ5 : δ ≤ s5 := le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_left _ _))
  have hδ6 : δ ≤ s6 := le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_right _ _))
  have hδle : δ ≤ 1 := le_trans (min_le_right _ _) (min_le_right _ _)
  obtain ⟨α1, hα1, hGT⟩ := hGT δ hδ0 hδ1
  obtain ⟨α2, hα2, hGS⟩ := hGS δ hδ0 hδ2
  obtain ⟨α3, hα3, hGL⟩ := hGL δ hδ0 hδ3
  obtain ⟨α4, hα4, hBT⟩ := hBT δ hδ0 hδ4
  obtain ⟨α5, hα5, hBS⟩ := hBS δ hδ0 hδ5
  obtain ⟨α6, hα6, hBL⟩ := hBL δ hδ0 hδ6
  -- the exponent `α`
  set α : ℝ := min (min (min α1 α2) (min α3 α4)) (min (min α5 α6) (1 / 4)) with hαdef
  have hα0 : 0 < α := lt_min (lt_min (lt_min hα1 hα2) (lt_min hα3 hα4))
    (lt_min (lt_min hα5 hα6) (by norm_num))
  have hαa1 : α ≤ α1 := le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_left _ _))
  have hαa2 : α ≤ α2 := le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_right _ _))
  have hαa3 : α ≤ α3 := le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have hαa4 : α ≤ α4 := le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
  have hαa5 : α ≤ α5 := le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_left _ _))
  have hαa6 : α ≤ α6 := le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_right _ _))
  have hα14 : α ≤ 1 / 4 := le_trans (min_le_right _ _) (min_le_right _ _)
  obtain ⟨CT, hCT, fT⟩ := hGT α hα0 hαa1
  obtain ⟨CS, hCS, fS⟩ := hGS α hα0 hαa2
  have fL := hGL α hα0 hαa3
  obtain ⟨J4, hBT⟩ := hBT α hα0 hαa4
  obtain ⟨J5, hBS⟩ := hBS α hα0 hαa5
  obtain ⟨J6, hBL⟩ := hBL α hα0 hαa6
  -- the cutoff exponent `J`, chosen last
  set J : ℝ := max (max J4 J5) (max J6 1) with hJdef
  have hJ1 : (1 : ℝ) ≤ J := le_trans (le_max_right _ _) (le_max_right _ _)
  have hJ4 : J4 ≤ J := le_trans (le_max_left _ _) (le_max_left _ _)
  have hJ5 : J5 ≤ J := le_trans (le_max_right _ _) (le_max_left _ _)
  have hJ6 : J6 ≤ J := le_trans (le_max_left _ _) (le_max_right _ _)
  refine ⟨α, δ, J, hα0, by linarith, hδ0, hδle, by linarith, ?_⟩
  intro A M' C11 CJ hA hM hC11 hCJ h1 h2 h3
  have hout : RdC11Out d c J A M' C11 CJ := ⟨hA, hM, hC11, hCJ, h1, h2, h3⟩
  obtain ⟨CL, hCL, fL⟩ := fL A M'
  refine ⟨?_, ?_, ?_⟩
  · exact sibTwoNorm_of_gg (fun _V _ _ G _ T b j i i' => sibMajT G T b α δ d j i i')
      (fun _V _ _ G _ T b j i i' => sibMajTgg G T b α δ d j C₁ D D' i i') hCT fT
      (hBT J hJ4 A M' C11 CJ hout)
  · exact sibTwoNorm_of_gg (fun _V _ _ G _ T b j i i' => sibMajS G T b α δ d j i i')
      (fun _V _ _ G _ T b j i i' => sibMajSgg G T b α δ d j C₁ D D' i i') hCS fS
      (hBS J hJ5 A M' C11 CJ hout)
  · exact sibTwoNorm_of_gg (fun _V _ _ G _ T b j i i' => sibMajL G T b α δ d A M' j i i')
      (fun _V _ _ G _ T b j i i' => sibMajLgg G T b α δ d A M' j C₁ D D' i i') hCL fL
      (hBL J hJ6 A M' C11 CJ hout)

/-- Frozen target `sibMaj` (`SCClkSibMaj.lean:134`). -/
theorem sibMaj {d : ℕ} (hd : 2 ≤ d) (H_rfp : RootFailPotStmt d)
    (H_rcp : RootContactPotStmt d) (H_splice : SibSpliceStmt d) (H_cyc : SibCycleStmt d)
    (H_far : ArmFarStmt d) : SibMajStmtCopy d := by
  have hexp := N.presc_drift_exp hd
  have htr : PrescTruncStmt d := N.presc_trunc hd ⟨N.presc_urow hd, N.presc_utail hd⟩
  have hpr : PrescStmt d := N.presc_gronwall hd hexp htr (N.presc_bulk hd)
    (N.presc_tree_sign hd hexp htr)
  have hne := N.arm_neutral hd H_far
  have hrm := N.arm_remove hd H_far
  have hpre := N.arm_prefix hd (N.arm_ret hd hpr hne) (N.arm_closed hd hrm)
  have hgood := N.arm_good hd hpre
  have hbad := N.arm_bad hd hpre
  have hmax := N.arm_max hd
  have hcost := N.arm_cost hd H_rfp H_rcp
  exact maj_asm (N.gg_term hd hgood H_splice H_cyc) (N.gg_ss hd hgood H_splice H_cyc)
    (N.gg_ll hd hgood H_splice H_cyc) (N.bad_term hd hbad hmax hcost H_cyc)
    (N.bad_ss hd hbad hmax hcost H_cyc) (N.bad_ll hd hbad hmax hcost H_cyc)

end SM
end SCClkSib
end CritFPTAS
