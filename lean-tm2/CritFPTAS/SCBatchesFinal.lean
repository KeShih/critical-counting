import CritFPTAS.SCBatchesStmtsHb
import CritFPTAS.SCBatchesBasic
import CritFPTAS.SCBatchesN_hb_bridge
import CritFPTAS.SCBatchesN_j2
import CritFPTAS.SCBatchesN_j3
import CritFPTAS.SCBatchesN_j4
import CritFPTAS.SCBatchesN_j5
import CritFPTAS.SCBatchesN_j7
import CritFPTAS.SCBatchesN_j8
import CritFPTAS.SCBatchesN_j9
import CritFPTAS.SCBatchesN_j10
import CritFPTAS.SCBatchesN_j11
import CritFPTAS.SCBatchesN_decomp
import CritFPTAS.SCBatchesN_small_r
import CritFPTAS.SCBatchesN_t41
import CritFPTAS.SCBatchesN_t42
import CritFPTAS.SCBatchesN_t43
import CritFPTAS.SCBatchesN_sum_v
import CritFPTAS.SCBatchesN_coef_form
import CritFPTAS.SCBatchesN_coef_omit

/-!
# SC-BATCHES (obligation `scbatches`): assembly of the node proofs

Restates verbatim every frozen node of `SCBatchesNodes.lean` (namespace `N`) and the targets of
`SCBatches.lean` (`p12` and the SC-OVERLAP exports `j5`, `j7`, `j8`, `j11`, `hb_bridge`) with their
frozen proofs. Each node is proved by `N.<node>_proof` of `SCBatchesN_<node>.lean`; `p12` goes
through `p12_of_nodes` (`SCBatchesBasic`). [HB-BRIDGE] is typed by `HbBridgePosStmt`
(`SCBatchesStmtsHb`, statement repair 2026-12-25). Open nodes: none. Remaining hypotheses (upstream
interface props, design log §6): CUTS-PRE `P4Stmt`, `P4ChargeStmt`, `P6Stmt`, `P7Stmt`; SC-LARGE
`LgL1Stmt`; TRANSPORT-B `TrBQ6C1Stmt`, `TrBQ6C2Stmt`. Never imports a skeleton/`Nodes` file.
-/

set_option linter.unusedVariables false

namespace CritFPTAS.SCBatches.N

open CritFPTAS.SCBatches

/-- [HB-BRIDGE] frozen at `SCBatchesNodes.lean:30`; proof `SCBatchesN_hb_bridge.lean:1442`. -/
theorem hb_bridge {d : ℕ} (hd : 2 ≤ d) : HbBridgePosStmt d :=
  hb_bridge_proof hd

/-- [J2] frozen at `SCBatchesNodes.lean:33`; proof `SCBatchesN_j2.lean:2531`. -/
theorem j2 {d : ℕ} (hd : 2 ≤ d) (hP4 : SCCutsPre.P4Stmt d) (hP6 : SCCutsPre.P6Stmt d) :
    J2Stmt d :=
  j2_proof hd hP4 hP6

/-- [J3] frozen at `SCBatchesNodes.lean:37`; proof `SCBatchesN_j3.lean:807`. -/
theorem j3 {d : ℕ} (hd : 2 ≤ d) : J3Stmt d :=
  j3_proof hd

/-- [J4] frozen at `SCBatchesNodes.lean:41`; proof `SCBatchesN_j4.lean:740`. -/
theorem j4 {d : ℕ} (hd : 2 ≤ d) : J4Stmt d :=
  j4_proof hd

/-- [J5] frozen at `SCBatchesNodes.lean:45`; proof `SCBatchesN_j5.lean:1759`. -/
theorem j5 {d : ℕ} (hd : 2 ≤ d) (hJ3 : J3Stmt d) : J5Stmt d :=
  j5_proof hd hJ3

/-- [J7] frozen at `SCBatchesNodes.lean:49`; proof `SCBatchesN_j7.lean:858`. -/
theorem j7 {d : ℕ} (hd : 2 ≤ d) : J7Stmt d :=
  j7_proof hd

/-- [J8] frozen at `SCBatchesNodes.lean:53`; proof `SCBatchesN_j8.lean:4391`. -/
theorem j8 {d : ℕ} (hd : 2 ≤ d) (hP6 : SCCutsPre.P6Stmt d) (hP7 : SCCutsPre.P7Stmt d)
    (hJ7 : J7Stmt d) : J8Stmt d :=
  j8_proof hd hP6 hP7 hJ7

/-- [J9] frozen at `SCBatchesNodes.lean:57`; proof `SCBatchesN_j9.lean:401`. -/
theorem j9 {d : ℕ} (hd : 2 ≤ d) : J9Stmt d :=
  j9_proof hd

/-- [J10] frozen at `SCBatchesNodes.lean:61`; proof `SCBatchesN_j10.lean:6651`. -/
theorem j10 {d : ℕ} (hd : 2 ≤ d) (hJ7 : J7Stmt d) (hJ8 : J8Stmt d) (hJ9 : J9Stmt d) :
    J10Stmt d :=
  j10_proof hd hJ7 hJ8 hJ9

/-- [J11] frozen at `SCBatchesNodes.lean:65`; proof `SCBatchesN_j11.lean:605`. -/
theorem j11 {d : ℕ} (hd : 2 ≤ d) : J11Stmt d :=
  j11_proof hd

/-- [DECOMP] frozen at `SCBatchesNodes.lean:68`; proof `SCBatchesN_decomp.lean:3996`. -/
theorem decomp {d : ℕ} (hd : 2 ≤ d) (hJ5 : J5Stmt d) (hB : HbBridgePosStmt d) : DecompStmt d :=
  decomp_proof hd hJ5 hB

/-- [SMALL-R] frozen at `SCBatchesNodes.lean:73`; proof `SCBatchesN_small_r.lean:107`. -/
theorem small_r {d : ℕ} (hd : 2 ≤ d) : SmallRStmt d :=
  small_r_proof hd

/-- [T41] frozen at `SCBatchesNodes.lean:76`; proof `SCBatchesN_t41.lean:2217`. -/
theorem t41 {d : ℕ} (hd : 2 ≤ d) (hP4 : SCCutsPre.P4Stmt d) (hJ2 : J2Stmt d) (hJ4 : J4Stmt d)
    (hJ8 : J8Stmt d) : T41Stmt d :=
  t41_proof hd hP4 hJ2 hJ4 hJ8

/-- [T42] frozen at `SCBatchesNodes.lean:81`; proof `SCBatchesN_t42.lean:5719`. -/
theorem t42 {d : ℕ} (hd : 2 ≤ d) (hP4c : SCCutsPre.P4ChargeStmt d)
    (hQ61 : SCTransportB.TrBQ6C1Stmt d) (hQ62 : SCTransportB.TrBQ6C2Stmt d) (hJ2 : J2Stmt d)
    (hJ8 : J8Stmt d) (hJ9 : J9Stmt d) : T42Stmt d :=
  t42_proof hd hP4c hQ61 hQ62 hJ2 hJ8 hJ9

/-- [T43] frozen at `SCBatchesNodes.lean:87`; proof `SCBatchesN_t43.lean:4964`. -/
theorem t43 {d : ℕ} (hd : 2 ≤ d) (hP4 : SCCutsPre.P4Stmt d) (hP4c : SCCutsPre.P4ChargeStmt d)
    (hP6 : SCCutsPre.P6Stmt d) (hP7 : SCCutsPre.P7Stmt d) (hL1 : SCLarge.LgL1Stmt d)
    (hJ8 : J8Stmt d) (hJ10 : J10Stmt d) : T43Stmt d :=
  t43_proof hd hP4 hP4c hP6 hP7 hL1 hJ8 hJ10

/-- [SUM-V] frozen at `SCBatchesNodes.lean:92`; proof `SCBatchesN_sum_v.lean:36`. -/
theorem sum_v {d : ℕ} (hd : 2 ≤ d) : SumVStmt d :=
  sum_v_proof hd

/-- [COEF-FORM] frozen at `SCBatchesNodes.lean:95`; proof `SCBatchesN_coef_form.lean:6071`. -/
theorem coef_form {d : ℕ} (hd : 2 ≤ d) (hJ8 : J8Stmt d) (hJ9 : J9Stmt d) (hJ11 : J11Stmt d)
    (hB : HbBridgePosStmt d) : CoefFormStmt d :=
  coef_form_proof hd hJ8 hJ9 hJ11 hB

/-- [COEF-OMIT] frozen at `SCBatchesNodes.lean:99`; proof `SCBatchesN_coef_omit.lean:3115`. -/
theorem coef_omit {d : ℕ} (hd : 2 ≤ d) (hB : HbBridgePosStmt d) : CoefOmitStmt d :=
  coef_omit_proof hd hB

end CritFPTAS.SCBatches.N

namespace CritFPTAS.SCBatches

/-- Target `p12`, frozen with its proof at `SCBatches.lean:23`. -/
theorem p12 {d : ℕ} (hd : 2 ≤ d) (hP4 : SCCutsPre.P4Stmt d) (hP4c : SCCutsPre.P4ChargeStmt d)
    (hP6 : SCCutsPre.P6Stmt d) (hP7 : SCCutsPre.P7Stmt d) (hL1 : SCLarge.LgL1Stmt d)
    (hQ61 : SCTransportB.TrBQ6C1Stmt d) (hQ62 : SCTransportB.TrBQ6C2Stmt d) : P12BatStmt d :=
  have hB := N.hb_bridge hd
  have hJ7 := N.j7 hd
  have hJ8 := N.j8 hd hP6 hP7 hJ7
  have hJ9 := N.j9 hd
  have hJ2 := N.j2 hd hP4 hP6
  p12_of_nodes hd (N.decomp hd (N.j5 hd (N.j3 hd)) hB) (N.small_r hd)
    (N.t41 hd hP4 hJ2 (N.j4 hd) hJ8) (N.t42 hd hP4c hQ61 hQ62 hJ2 hJ8 hJ9)
    (N.t43 hd hP4 hP4c hP6 hP7 hL1 hJ8 (N.j10 hd hJ7 hJ8 hJ9)) (N.sum_v hd)
    (N.coef_form hd hJ8 hJ9 (N.j11 hd) hB) (N.coef_omit hd hB)

/-- Target `j5`, frozen with its proof at `SCBatches.lean:37`. -/
theorem j5 {d : ℕ} (hd : 2 ≤ d) : J5Stmt d := N.j5 hd (N.j3 hd)

/-- Target `j7`, frozen with its proof at `SCBatches.lean:40`. -/
theorem j7 {d : ℕ} (hd : 2 ≤ d) : J7Stmt d := N.j7 hd

/-- Target `j8`, frozen with its proof at `SCBatches.lean:43`. -/
theorem j8 {d : ℕ} (hd : 2 ≤ d) (hP6 : SCCutsPre.P6Stmt d) (hP7 : SCCutsPre.P7Stmt d) :
    J8Stmt d := N.j8 hd hP6 hP7 (N.j7 hd)

/-- Target `j11`, frozen with its proof at `SCBatches.lean:47`. -/
theorem j11 {d : ℕ} (hd : 2 ≤ d) : J11Stmt d := N.j11 hd

/-- Target `hb_bridge`, frozen with its proof at `SCBatches.lean:50`. -/
theorem hb_bridge {d : ℕ} (hd : 2 ≤ d) : HbBridgePosStmt d := N.hb_bridge hd

end CritFPTAS.SCBatches
