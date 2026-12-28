import CritFPTAS.SCLargeDefs
import CritFPTAS.SCLargeBasic
import CritFPTAS.SCLargeN_comb
import CritFPTAS.SCLargeN_large_L2
import CritFPTAS.SCLargeN_large_L3
import CritFPTAS.SCLargeN_lg_l4
import CritFPTAS.SCLargeN_lg_l6
import CritFPTAS.SCLargeN_lg_l7
import CritFPTAS.SCLargeN_lg_small
import CritFPTAS.SCLargeN_lg_ipart
import CritFPTAS.SCLargeN_reg_l8
import CritFPTAS.SCLargeN_reg_l9
import CritFPTAS.SCTransportBDefs
import CritFPTAS.SCTransportBBasic
import CritFPTAS.SCLargeN_q7_att
import CritFPTAS.SCLargeN_q7_red
import CritFPTAS.SCLargeN_q6_t1
import CritFPTAS.SCLargeN_q6_t2
import CritFPTAS.SCLargeN_hfix_green
import CritFPTAS.SCPositiveFinal

/-!
# SC-LARGE and TRANSPORT-B (line `sclarge`): assembly (`SCLargeFinal`)

Restates every frozen node of `SCLargeNodes.lean` and `SCTransportBNodes.lean`, proves each from
its `<node>_proof` theorem, restates every conditional target of `SCLarge.lean` and
`SCTransportB.lean` with its frozen proof, and discharges the POSITIVE interface hypotheses from
`SCPositiveFinal`. Design report: `reports/SCLARGE-design.md`.
-/

set_option linter.unusedVariables false

namespace CritFPTAS.SCLarge

/-! ## Frozen nodes of `SCLargeNodes.lean` -/

/-- Node `large_L2` (`SCLargeNodes.lean:34`, `proof/large.md:27-31`). -/
theorem large_L2 {d : ℕ} (hd : 2 ≤ d) : LgL2Stmt d :=
  large_L2_proof hd

/-- Node `large_L3` (`SCLargeNodes.lean:43`, `proof/large.md:33-36`). -/
theorem large_L3 {d : ℕ} (hd : 2 ≤ d) (hNL : SCPositive.PosNLStmt d) (hL2 : LgL2Stmt d) :
    LgL3Stmt d :=
  large_L3_proof hd hNL hL2

/-- Node `lg_l4` (`SCLargeNodes.lean:54`, `proof/large.md` §2). -/
theorem lg_l4 {d : ℕ} (hd : 2 ≤ d) : LgL4Stmt d :=
  lg_l4_proof hd

/-- Node `lg_l6` (`SCLargeNodes.lean:64`, `proof/large.md` §3). -/
theorem lg_l6 {d : ℕ} (hd : 2 ≤ d) (hNL : SCPositive.PosNLStmt d) (hL3 : LgL3Stmt d) :
    LgL6Stmt d :=
  lg_l6_proof hd hNL hL3

/-- Node `lg_l7` (`SCLargeNodes.lean:74`, `proof/large.md` §4). -/
theorem lg_l7 {d : ℕ} (hd : 2 ≤ d) (hPot : SCPositive.PosPotStmt d)
    (hF6 : SCPositive.PosF6C2Stmt d) (hL2 : LgL2Stmt d) (hL4 : LgL4Stmt d) : LgL7Stmt d :=
  lg_l7_proof hd hPot hF6 hL2 hL4

/-- Node `lg_small` (`SCLargeNodes.lean:81`, `proof/large.md:21`). -/
theorem lg_small {d : ℕ} (hd : 2 ≤ d) : LgSmallStmt d :=
  lg_small_proof hd

/-- Node `lg_ipart` (`SCLargeNodes.lean:89`, `proof/large.md` §5.4). -/
theorem lg_ipart {d : ℕ} (hd : 2 ≤ d) (hRN : RegNetStmt d) (hL4 : LgL4Stmt d)
    (hL7 : LgL7Stmt d) : LgIPartStmt d :=
  lg_ipart_proof hd hRN hL4 hL7

/-- Node `reg_l8` (`SCLargeNodes.lean:98`, `proof/large.md` §§5.2-5.3). -/
theorem reg_l8 {d : ℕ} (hd : 2 ≤ d) (hNL : SCPositive.PosNLStmt d) (hL3 : LgL3Stmt d)
    (hL9 : RegL9Stmt d) : RegL8Stmt d :=
  reg_l8_proof hd hNL hL3 hL9

/-- Node `reg_l9` (`SCLargeNodes.lean:109`, `proof/large.md` §5.1). -/
theorem reg_l9 {d : ℕ} (hd : 2 ≤ d) : RegL9Stmt d :=
  reg_l9_proof hd

/-! ## Frozen targets of `SCLarge.lean` -/

/-- Target `l2` (`SCLarge.lean:19`, `proof/large.md` §1). -/
theorem l2 {d : ℕ} (hd : 2 ≤ d) : LgL2Stmt d := large_L2 hd

/-- Target `l3` (`SCLarge.lean:23`, `proof/large.md` §1). -/
theorem l3 {d : ℕ} (hd : 2 ≤ d) (hNL : SCPositive.PosNLStmt d) : LgL3Stmt d :=
  large_L3 hd hNL (l2 hd)

/-- Target `reg_net` (`SCLarge.lean:29`, `proof/large.md` §§5.1-5.4). -/
theorem reg_net {d : ℕ} (hd : 2 ≤ d) (hNL : SCPositive.PosNLStmt d) : RegNetStmt d :=
  reg_net_of_nodes hd (l2 hd) (reg_l8 hd hNL (l3 hd hNL) (reg_l9 hd)) comb_proof

/-- Target `large_L1` (`SCLarge.lean:36`, `proof/large.md` §1). -/
theorem large_L1 {d : ℕ} (hd : 2 ≤ d) (hNL : SCPositive.PosNLStmt d)
    (hPot : SCPositive.PosPotStmt d) (hF6 : SCPositive.PosF6C2Stmt d) : LgL1Stmt d :=
  l1_of_nodes hd (lg_l6 hd hNL (l3 hd hNL))
    (lg_ipart hd (reg_net hd hNL) (lg_l4 hd) (lg_l7 hd hPot hF6 (l2 hd) (lg_l4 hd)))
    (lg_small hd)

/-! ## Unconditional targets (POSITIVE interface discharged from `SCPositiveFinal`) -/

/-- Unconditional (L3) (`SCLARGE-design.md` §15). -/
theorem l3_final {d : ℕ} (hd : 2 ≤ d) : LgL3Stmt d :=
  l3 hd (SCPositive.pos_nl_stmt hd)

/-- Unconditional REG-NET (`SCLARGE-design.md` §15). -/
theorem reg_net_final {d : ℕ} (hd : 2 ≤ d) : RegNetStmt d :=
  reg_net hd (SCPositive.pos_nl_stmt hd)

/-- Unconditional (L1) (`SCLARGE-design.md` §15). -/
theorem large_L1_final {d : ℕ} (hd : 2 ≤ d) : LgL1Stmt d :=
  large_L1 hd (SCPositive.pos_nl_stmt hd) (SCPositive.pos_pot_stmt hd)
    (SCPositive.pos_f6_case2_final hd)

end CritFPTAS.SCLarge

namespace CritFPTAS.SCTransportB

/-! ## Frozen nodes of `SCTransportBNodes.lean` -/

/-- Node `q7_att` (`SCTransportBNodes.lean:20`, `proof/transport.md` §4). -/
theorem q7_att {d : ℕ} (hd : 2 ≤ d) : TrBAttStmt d :=
  q7_att_proof hd

/-- Node `q7_red` (`SCTransportBNodes.lean:33`, `proof/transport.md` §4). -/
theorem q7_red {d : ℕ} (hd : 2 ≤ d) (hU : SCPositive.PosUStmt d) : TrBRedStmt d :=
  q7_red_proof hd hU

/-- Node `q6_t1` (`SCTransportBNodes.lean:40`, `proof/transport.md` §4). -/
theorem q6_t1 {d : ℕ} (hd : 2 ≤ d) : TrBT1Stmt d :=
  q6_t1_proof hd

/-- Node `q6_t2` (`SCTransportBNodes.lean:51`, `proof/transport.md` §4). -/
theorem q6_t2 {d : ℕ} (hd : 2 ≤ d) : TrBT2Stmt d :=
  q6_t2_proof hd

/-- Node `hfix_green` (`SCTransportBNodes.lean:59`, `proof/transport.md` §4). -/
theorem hfix_green {d : ℕ} (hd : 2 ≤ d) : TrBHFixStmt d :=
  hfix_green_proof hd

/-! ## Frozen targets of `SCTransportB.lean` -/

/-- Target `q7` (`SCTransportB.lean:20`, `proof/transport.md` §4). -/
theorem q7 {d : ℕ} (hd : 2 ≤ d) (hU : SCPositive.PosUStmt d) : TrBQ7Stmt d :=
  q7_of_nodes hd hU (q7_att hd) (q7_red hd hU)

/-- Target `q6_case1` (`SCTransportB.lean:26`, `proof/transport.md` §4). -/
theorem q6_case1 {d : ℕ} (hd : 2 ≤ d) (hU : SCPositive.PosUStmt d) (hSq : SCPositive.PosSqStmt d)
    (hF6 : SCPositive.PosF6C1Stmt d) : TrBQ6C1Stmt d :=
  q6_case1_of_nodes hU hSq hF6 (q7 hd hU) (q6_t1 hd)

/-- Target `q6_case2` (`SCTransportB.lean:32`, `proof/transport.md` §4). -/
theorem q6_case2 {d : ℕ} (hd : 2 ≤ d) (hU : SCPositive.PosUStmt d) (hSq : SCPositive.PosSqStmt d)
    (hF6 : SCPositive.PosF6C2Stmt d) : TrBQ6C2Stmt d :=
  q6_case2_of_nodes hU hSq hF6 (q7 hd hU) (q6_t2 hd)

/-- Target `pc_zTB2` (`SCTransportB.lean:37`, `proof/transport.md` §4). -/
theorem pc_zTB2 {d : ℕ} (hd : 2 ≤ d) :
    ∃ K₀ : ℝ, 1 ≤ K₀ ∧ ∀ K : ℝ, K₀ ≤ K → ∀ (Ch c₀ : ℝ) (Cj : ℕ), 0 ≤ Ch → 0 < c₀ →
    ∀ (h : SCTransport.ChargeFam),
    (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ x, 0 ≤ h V G x ∧ h V G x ≤ Ch) →
    (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ x, ∑ y, Walks.greenFn G d x y * h V G y ≤ Ch) →
      SCTransport.IsPathCost d (fun V _ _ G _ P => zTB2 G d K c₀ Cj (h V G) P) :=
  pc_zTB2_of_hfix hd (hfix_green hd)

/-! ## Unconditional targets (POSITIVE interface discharged from `SCPositiveFinal`) -/

/-- Unconditional (Q7) (`SCLARGE-design.md` §15). -/
theorem q7_final {d : ℕ} (hd : 2 ≤ d) : TrBQ7Stmt d :=
  q7 hd (SCPositive.pos_U_stmt hd)

/-- Unconditional (Q6), case 1 (`SCLARGE-design.md` §15). -/
theorem q6_case1_final {d : ℕ} (hd : 2 ≤ d) : TrBQ6C1Stmt d :=
  q6_case1 hd (SCPositive.pos_U_stmt hd) (SCPositive.pos_sq_stmt hd)
    (SCPositive.pos_f6_case1_final hd)

/-- Unconditional (Q6), case 2 (`SCLARGE-design.md` §15). -/
theorem q6_case2_final {d : ℕ} (hd : 2 ≤ d) : TrBQ6C2Stmt d :=
  q6_case2 hd (SCPositive.pos_U_stmt hd) (SCPositive.pos_sq_stmt hd)
    (SCPositive.pos_f6_case2_final hd)

end CritFPTAS.SCTransportB
