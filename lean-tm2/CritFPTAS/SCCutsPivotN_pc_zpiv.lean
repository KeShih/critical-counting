import CritFPTAS.SCCutsPivotDefs
import CritFPTAS.SCCutsPreFinal
import CritFPTAS.SCTransportFinal

/-!
# CUTS-PIVOT node `pc_zpiv` (proved)

Proves `PcZPivStmt d` (`proof/cuts.md:277–279`): `zPiv` is a `(Q1)` path cost
(`SCTransport.IsPathCost`).
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CritFPTAS.SCCutsPivot.N

open CritFPTAS.SCCutsPivot

/-- **[PC-ZPIV]** (`proof/cuts.md:277–279`): `zPiv` is a `(Q1)` path cost. -/
theorem pc_zpiv_proof {d : ℕ} (hd : 2 ≤ d) : PcZPivStmt d := by
  obtain ⟨Ch, -, hchg⟩ := SCCutsPre.p4_charge hd
  obtain ⟨Cv0, -, hV0⟩ := SCTransport.v0_bundle hd Ch
  have hpc_cc : SCTransport.IsPathCost d
      (fun V _ _ G _ P => 1 + ∑ v ∈ SCTransport.setA G P, SCCutsPre.cutCharge G d v) :=
    SCTransport.pc_charge hd Ch (fun V _ _ G _ => SCCutsPre.cutCharge G d)
      (fun V _ _ G _ hdeg v => (hchg V G hdeg).1 v |>.1)
      (fun V _ _ G _ hdeg x => (hchg V G hdeg).2.1 x)
  have hpc_v0 : SCTransport.IsPathCost d
      (fun V _ _ G _ P => 1 + ∑ v ∈ SCTransport.setA G P, SCCutsPre.V0c G d v) :=
    SCTransport.pc_charge hd Cv0 (fun V _ _ G _ => SCCutsPre.V0c G d)
      (fun V _ _ G _ hdeg v => (SCCutsPre.V0c_pos hd V G hdeg v).le)
      (fun V _ _ G _ hdeg x => by
        obtain ⟨hh, hG, -⟩ := hchg V G hdeg
        exact (hV0 V G hdeg (SCCutsPre.cutCharge G d) hh hG).2.2.1 x)
  exact SCTransport.isPathCost_add
    (SCTransport.isPathCost_add (SCPathCount.n1a hd) hpc_cc) hpc_v0

end CritFPTAS.SCCutsPivot.N
