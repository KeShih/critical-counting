import CritFPTAS.SCCutsSparseAsm
import CritFPTAS.SCCutsSparseN_p16
import CritFPTAS.SCCutsSparseN_p17_msg
import CritFPTAS.SCCutsSparseN_p17_energy
import CritFPTAS.SCCutsSparseN_p18_scalar
import CritFPTAS.SCCutsSparseN_h10_ball
import CritFPTAS.SCCutsSparseN_p9_ball
import CritFPTAS.SCCutsSparseN_p18
import CritFPTAS.SCCutsSparseN_p19
import CritFPTAS.SCCutsSparseN_ball_bias
import CritFPTAS.SCCutsSparseN_q_graph
import CritFPTAS.SCCutsSparseN_q_tilt

/-!
# CUTS-SPARSE (obligation `sccutssparse`): assembly of the node proofs

Restates verbatim every frozen node of `SCCutsSparseNodes.lean` (sha256 `e3c93546…a1c1`) and proves
it by its node proof `N.<node>_proof` (`SCCutsSparseN_<node>.lean`); then the targets of
`SCCutsSparse.lean` (sha256 `b2f5c16d…8517`) follow with statements and proofs verbatim, the node
names denoting the restated (proved) theorems. Imports the fully proved `SCCutsSparseAsm` and the 11
node proof files only, never `SCCutsSparseNodes` or `SCCutsSparse`. All 11 nodes are proved.
Interface hypotheses (CUTS-PRE v1, SC-LARGE REG-NET, (L2)) as in `SCCutsSparse.lean:9-24`.
Proof status: checked by Lean; AI work, not human-reviewed.
-/

noncomputable section

namespace CritFPTAS.SCCutsSparse.N

open CritFPTAS.SCCutsSparse

/-- [P16] (`SCCutsSparseNodes.lean:27`; proof `SCCutsSparseN_p16.lean`). -/
theorem p16 {d : ℕ} (hd : 2 ≤ d) : P16Stmt d := by
  exact p16_proof hd

/-- [P17-MSG] (`SCCutsSparseNodes.lean:34`; proof `SCCutsSparseN_p17_msg.lean`). -/
theorem p17_msg {d : ℕ} (hd : 2 ≤ d) (h16 : P16Stmt d) : P17MsgStmt d := by
  exact p17_msg_proof hd h16

/-- [P17-ENERGY] (`SCCutsSparseNodes.lean:42`; proof `SCCutsSparseN_p17_energy.lean`). -/
theorem p17_energy {d : ℕ} (hd : 2 ≤ d) : P17EnergyStmt d := by
  exact p17_energy_proof hd

/-- [P18-SCALAR] (`SCCutsSparseNodes.lean:48`; proof `SCCutsSparseN_p18_scalar.lean`). -/
theorem p18_scalar {d : ℕ} (hd : 2 ≤ d) : P18ScalarStmt d := by
  exact p18_scalar_proof hd

/-- [H10-BALL] (`SCCutsSparseNodes.lean:53`; proof `SCCutsSparseN_h10_ball.lean`). -/
theorem h10_ball {d : ℕ} (hd : 2 ≤ d) : H10BallStmt d := by
  exact h10_ball_proof hd

/-- [P9-BALL] (`SCCutsSparseNodes.lean:60`; proof `SCCutsSparseN_p9_ball.lean`). -/
theorem p9_ball {d : ℕ} (hd : 2 ≤ d) (hN : SCCutsPre.P9NormStmt d)
    (hM : SCCutsPre.CutMarkovStmt d) : P9BallStmt d := by
  exact p9_ball_proof hd hN hM

/-- [P18] (`SCCutsSparseNodes.lean:68`; proof `SCCutsSparseN_p18.lean`). -/
theorem p18 {d : ℕ} (hd : 2 ≤ d) (hs : P18ScalarStmt d) (h17 : P17Stmt d) (h10 : H10BallStmt d)
    (h9 : P9BallStmt d) (hcol : SCCutsPre.P9ColStmt d) : P18Stmt d := by
  exact p18_proof hd hs h17 h10 h9 hcol

/-- [P19] (`SCCutsSparseNodes.lean:76`; proof `SCCutsSparseN_p19.lean`). -/
theorem p19 {d : ℕ} (hd : 2 ≤ d) (h4c : SCCutsPre.P4ChargeStmt d) : P19Stmt d := by
  exact p19_proof hd h4c

/-- [BALL-BIAS] (`SCCutsSparseNodes.lean:81`; proof `SCCutsSparseN_ball_bias.lean`). -/
theorem ball_bias {d : ℕ} (hd : 2 ≤ d) (h4 : SCCutsPre.P4Stmt d) (h6 : SCCutsPre.P6Stmt d)
    (h7 : SCCutsPre.P7Stmt d) : BallBiasStmt d := by
  exact ball_bias_proof hd h4 h6 h7

/-- [Q-GRAPH] (`SCCutsSparseNodes.lean:89`; proof `SCCutsSparseN_q_graph.lean`). -/
theorem q_graph {d : ℕ} (hd : 2 ≤ d) (hN : SCCutsPre.P9NormStmt d) (hcol : SCCutsPre.P9ColStmt d)
    (hM : SCCutsPre.CutMarkovStmt d) (hprof : SCCutsPre.P1ProfileStmt d) (h9b : P9BallStmt d) :
    QGraphStmt d := by
  exact q_graph_proof hd hN hcol hM hprof h9b

/-- [Q-TILT] (`SCCutsSparseNodes.lean:101`; proof `SCCutsSparseN_q_tilt.lean`). -/
theorem q_tilt : QTiltStmt := by
  exact q_tilt_proof

end CritFPTAS.SCCutsSparse.N

namespace CritFPTAS.SCCutsSparse

/-- [P16] (`SCCutsSparse.lean:34`). -/
theorem p16 {d : ℕ} (hd : 2 ≤ d) : P16Stmt d := N.p16 hd

/-- [P17] (`SCCutsSparse.lean:37`). -/
theorem p17 {d : ℕ} (hd : 2 ≤ d) : P17Stmt d :=
  p17_of_nodes hd (N.p17_msg hd (p16 hd)) (N.p17_energy hd)

/-- [P18] (`SCCutsSparse.lean:41`). -/
theorem p18 {d : ℕ} (hd : 2 ≤ d) (hN : SCCutsPre.P9NormStmt d) (hcol : SCCutsPre.P9ColStmt d)
    (hM : SCCutsPre.CutMarkovStmt d) : P18Stmt d :=
  N.p18 hd (N.p18_scalar hd) (p17 hd) (N.h10_ball hd) (N.p9_ball hd hN hM) hcol

/-- [P19] (`SCCutsSparse.lean:46`). -/
theorem p19 {d : ℕ} (hd : 2 ≤ d) (h4c : SCCutsPre.P4ChargeStmt d) : P19Stmt d := N.p19 hd h4c

/-- [P20] (`SCCutsSparse.lean:49`). -/
theorem p20 {d : ℕ} (hd : 2 ≤ d) (hRN : SCLarge.RegNetStmt d) (hL2 : SCLarge.LgL2Stmt d)
    (h4 : SCCutsPre.P4Stmt d) (h4c : SCCutsPre.P4ChargeStmt d) (h6 : SCCutsPre.P6Stmt d)
    (h7 : SCCutsPre.P7Stmt d) (hN : SCCutsPre.P9NormStmt d) (hcol : SCCutsPre.P9ColStmt d)
    (hM : SCCutsPre.CutMarkovStmt d) : P20Stmt d :=
  p20_of_nodes hd hRN hL2 (p18 hd hN hcol hM) (p19 hd h4c) (N.ball_bias hd h4 h6 h7) h4 h4c

/-- [Q44] (`SCCutsSparse.lean:57`). -/
theorem q44 {d : ℕ} (hd : 2 ≤ d) (h4 : SCCutsPre.P4Stmt d) (h4c : SCCutsPre.P4ChargeStmt d)
    (hN : SCCutsPre.P9NormStmt d) (hcol : SCCutsPre.P9ColStmt d)
    (hM : SCCutsPre.CutMarkovStmt d) (hprof : SCCutsPre.P1ProfileStmt d) : Q44Stmt d :=
  q44_of_nodes hd (N.q_graph hd hN hcol hM hprof (N.p9_ball hd hN hM)) N.q_tilt (p19 hd h4c) h4 h4c

/-- [SPARSE-P2] (`SCCutsSparse.lean:63`; the export to CUTS-P2). -/
theorem sparse_p2 {d : ℕ} (hd : 2 ≤ d) (hRN : SCLarge.RegNetStmt d) (hL2 : SCLarge.LgL2Stmt d)
    (h4 : SCCutsPre.P4Stmt d) (h4c : SCCutsPre.P4ChargeStmt d) (h6 : SCCutsPre.P6Stmt d)
    (h7 : SCCutsPre.P7Stmt d) (hN : SCCutsPre.P9NormStmt d) (hcol : SCCutsPre.P9ColStmt d)
    (hM : SCCutsPre.CutMarkovStmt d) (hprof : SCCutsPre.P1ProfileStmt d) : SparseP2Stmt d :=
  sparse_p2_of_nodes hd (p20 hd hRN hL2 h4 h4c h6 h7 hN hcol hM) (q44 hd h4 h4c hN hcol hM hprof)

end CritFPTAS.SCCutsSparse
