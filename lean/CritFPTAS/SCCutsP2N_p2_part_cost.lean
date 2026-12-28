import CritFPTAS.SCCutsP2Defs
import CritFPTAS.SCCutsPreFinal
import CritFPTAS.SCLargeFinal

/-!
# CUTS-P2 node `p2_part_cost`: proof (`p2_part_cost_proof`, type `P2PartCostStmt`)

Three-way row partition (`compSetP2 ∪ sparseSet ∪ discSetP2 = univ`) and path-cost domination
(`0 ≤ zBat`, `thetaDy ≤ zBat`, `zSp ≤ zBat`) (`proof/cuts.md:89,117,240`).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset

namespace CritFPTAS.SCCutsP2.N

open CritFPTAS.SCCutsP2

/-- Three-way row partition and `zBat` domination over `thetaDy` and `zSp` (`proof/cuts.md:89,117,240`). -/
theorem p2_part_cost_proof {d : ℕ} (hd : 2 ≤ d) : P2PartCostStmt d := by
  constructor
  · intro V _ _ G _ Kt δ A ι _ _ F f
    classical
    let P1 : ι → Prop := fun i => SCCutsPre.Retained G d Kt A
      (SCCutsPre.dyScale (SCTransport.rIdx d (F.Vi i))) (F.x i)
    let P2 : ι → Prop := fun i => SCCutsPre.Comparable G d δ
      (SCCutsUL.rowW F.x F.Vi) (F.x i) (SCTransport.rIdx d (F.Vi i))
    have e1 : SCCutsUL.compSetP2 G d Kt δ A F.x F.Vi = univ.filter (fun i => P1 i ∧ P2 i) := rfl
    have e2 : SCCutsSparse.sparseSet G d Kt δ A F = univ.filter (fun i => P1 i ∧ ¬ P2 i) := rfl
    have e3 : SCCutsUL.discSetP2 G d Kt A F.x F.Vi = univ.filter (fun i => ¬ P1 i) := rfl
    rw [e1, e2, e3, Finset.sum_filter, Finset.sum_filter, Finset.sum_filter,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h1 : P1 i <;> by_cases h2 : P2 i <;> simp [h1, h2]
  · intro V _ _ G _ hdeg P Kt c0 Cj
    obtain ⟨Ch, -, hchg⟩ := SCCutsPre.p4_charge hd
    have hcc0 : ∀ v, 0 ≤ SCCutsPre.cutCharge G d v := fun v => ((hchg V G hdeg).1 v).1
    have hth0 : 0 ≤ SCTransport.thetaDy G d Kt (SCTransport.setA G P) :=
      SCLarge.thetaDy_nonneg' G d Kt _
    have hsumV0 : 0 ≤ ∑ v ∈ SCTransport.setA G P, SCCutsPre.V0c G d v :=
      Finset.sum_nonneg fun v _ => SCLarge.V0_nonneg' G d hcc0 v
    have hpc1 : 1 ≤ SCPathCount.pcN1a d V G P := by
      obtain ⟨_, _, _, HN⟩ := SCPathCount.n1a hd
      exact (HN V G hdeg).1 P
    have hFix_nn : ∀ x : V, 0 ≤ SCTransportB.hFix G d c0 Cj (SCCutsPre.cutCharge G d) x := by
      intro x
      unfold SCTransportB.hFix
      refine Finset.sum_nonneg fun z _ => mul_nonneg ?_ ?_
      · exact div_nonneg (SCPos0.posE_nonneg G d z) (by positivity)
      · exact Finset.sum_nonneg fun j _ => SCPos0.greenLen_nonneg G d j x z
    have hTB2_nn : 0 ≤ SCTransportB.zTB2 G d Kt c0 Cj (SCCutsPre.cutCharge G d) P := by
      unfold SCTransportB.zTB2 SCTransportB.zTB1
      have h1 : 0 ≤ ∑ v ∈ SCTransport.setA G P,
          SCTransport.V0 G d (SCCutsPre.cutCharge G d) v := hsumV0
      have h2 : 0 ≤ ∑ v ∈ SCTransport.setA G P,
          SCTransportB.hFix G d c0 Cj (SCCutsPre.cutCharge G d) v :=
        Finset.sum_nonneg fun v _ => hFix_nn v
      linarith
    have hBat : SCBatches.zBat G d Kt c0 Cj P =
        1 + SCTransport.thetaDy G d Kt (SCTransport.setA G P) +
          (∑ v ∈ SCTransport.setA G P, SCCutsPre.V0c G d v) +
          SCPathCount.pcN1a d V G P +
          SCTransportB.zTB2 G d Kt c0 Cj (SCCutsPre.cutCharge G d) P := by
      unfold SCBatches.zBat SCLarge.zL SCCutsPre.V0c
      rfl
    have hSp : SCCutsSparse.zSp G d Kt P =
        1 + SCTransport.thetaDy G d Kt (SCTransport.setA G P) +
          ∑ v ∈ SCTransport.setA G P, SCCutsPre.V0c G d v := rfl
    refine ⟨?_, ?_, ?_⟩ <;> linarith

end CritFPTAS.SCCutsP2.N
