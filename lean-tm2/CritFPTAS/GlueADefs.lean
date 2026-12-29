import CritFPTAS.SCInterpDefs
import CritFPTAS.SCCutsULDefs
import CritFPTAS.RD4LDefs
import CritFPTAS.KIDDefs
import CritFPTAS.SCB25Defs
import CritFPTAS.SCB25KDefs
import CritFPTAS.SCB26Final
import CritFPTAS.SCGeomFinal
import CritFPTAS.SCShortDefs
import CritFPTAS.SCClkSibDefs
import CritFPTAS.scclkrowsFinal

/-!
# GLUE-A, Defs part: definitional bridges and local-copy dischargers (fully proved)

Composition task GLUE-A (`reports/COMPOSITION-PLAN.md` §3, `reports/INTERFACES.md` §4 T8, T9).
Imports: root modules only (root at commit `b52ea96`): `SCB26Final`, `SCGeomFinal`,
`scclkrowsFinal` and the frozen Defs modules `SCInterpDefs`, `SCCutsULDefs`, `RD4LDefs`, `KIDDefs`,
`SCB25Defs`, `SCB25KDefs`, `SCShortDefs`, `SCClkSibDefs`. **Root-ready** (since `b52ea96`).
No hypotheses remain: every theorem is closed by `rfl` or by a root (fully proved) producer.

* T8/C1 `p3Stmt_eq`: `SCInterp.P3Stmt d = SCCutsUL.P3WordStmt d` (`rfl`).
* T8/C6 `in4_eq_mkIn3Pi`: `RD4L.In4 … = SC.KID.mkIn3Pi … (SCB25.piBare P)` (`rfl`): RD4, K-ID at
  `Pi := piBare` and SC-B25 use one Φ.
* T9/D1 `b26Iface_of_root`: SC-B25's local copy `B26IfaceStmt d` from root `SCB26.target_b26_iface`.
* T9/E1, E2 `g5RootIface_b25`, `g5SecondChainIface_b25`: SC-B25's `(G5)` copies from root SC-GEOMETRY.
* T9/D8, E3 `ifG5Root`, `ifG5SecondChain`, `ifG5Chain`: SC-SHORTENING's `(G5)` copies from root
  SC-GEOMETRY.
* T9/D9 `potLeBall`: CLOCKS-SIB's `PotLeBallStmt d` from root `SCClkRows.N.potLe_ball`.
-/

namespace CritFPTAS.GlueA

/-! ## T8: definitional bridges -/

/-- **T8/C1**: SC-INTERP's `(P3)` copy (`SCInterpDefs.lean:313`) is definitionally CUTS-UL's
`P3WordStmt` (`SCCutsULDefs.lean:459`). -/
theorem p3Stmt_eq (d : ℕ) : SCInterp.P3Stmt d = SCCutsUL.P3WordStmt d := rfl

section C6
open CritFPTAS.SC.Phi

/-- **T8/C6**: RD4's Φ inputs `RD4L.In4` (`RD4LDefs.lean:83`) are K-ID's `mkIn3Pi`
(`KIDDefs.lean:78`) at `Pi := SCB25.piBare P` (`SCB25KDefs.lean:54`). -/
theorem in4_eq_mkIn3Pi {V : Type} [Fintype V] [DecidableEq V] {d m t : ℕ} {Tag : Type}
    [Fintype Tag] [DecidableEq Tag] (K : PhiConst2) (P : DirectedProblem V d)
    (X : Hid3.HidIdx3 V d) (Gn : UnivGen d) (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V) :
    RD4L.In4 K P X Gn Vl = SC.KID.mkIn3Pi K P X Gn Vl (SCB25.piBare P) := rfl

end C6

/-! ## T9: local-copy dischargers from root producers -/

/-- **T9/D1**: SC-B25's verbatim copy `B26IfaceStmt d` (`SCB25KDefs.lean:165`) from the root
SC-B26 target `SCB26.target_b26_iface` (`SCB26Final.lean:324`). -/
theorem b26Iface_of_root (d : ℕ) : SCB25.B26IfaceStmt d := by
  intro hd Zfam hZ cU CU C₀ hcU hCU hC₀
  exact SCB26.target_b26_iface hd hZ hcU hCU hC₀

/-- **T9/E1**: SC-B25's copy `G5RootIface` (`SCB25Defs.lean:641`) from root `SCGeom.g5_root`
(`SCGeomFinal.lean:232`). -/
theorem g5RootIface_b25 : SCB25.G5RootIface := by
  apply SCGeom.g5_root

/-- **T9/E2**: SC-B25's copy `G5SecondChainIface` (`SCB25Defs.lean:656`) from root
`SCGeom.g5_second_chain` (`SCGeomFinal.lean:385`). -/
theorem g5SecondChainIface_b25 : SCB25.G5SecondChainIface := by
  apply SCGeom.g5_second_chain

/-- **T9/D8**: SC-SHORTENING's copy `IfG5Root` (`SCShortDefs.lean:634`) from root `SCGeom.g5_root`
(`SCGeomFinal.lean:232`). -/
theorem ifG5Root : SCShort.IfG5Root := by
  apply SCGeom.g5_root

/-- **T9/D8**: SC-SHORTENING's copy `IfG5SecondChain` (`SCShortDefs.lean:682`) from root
`SCGeom.g5_second_chain` (`SCGeomFinal.lean:385`). -/
theorem ifG5SecondChain : SCShort.IfG5SecondChain := by
  apply SCGeom.g5_second_chain

/-- **T9/E3**: SC-SHORTENING's copy `IfG5Chain` (`SCShortDefs.lean:649`) from root `SCGeom.g5_chain`
(`SCGeomFinal.lean:261`). -/
theorem ifG5Chain : SCShort.IfG5Chain := by
  apply SCGeom.g5_chain

/-- **T9/D9**: CLOCKS-SIB's `PotLeBallStmt d` (`SCClkSibDefs.lean:234`) from root
`SCClkRows.N.potLe_ball` (`scclkrowsFinal.lean:90`). -/
theorem potLeBall {d : ℕ} (hd : 2 ≤ d) : SCClkSib.PotLeBallStmt d :=
  fun r => SCClkRows.N.potLe_ball hd r

end CritFPTAS.GlueA
