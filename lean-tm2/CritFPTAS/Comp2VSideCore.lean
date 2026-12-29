import CritFPTAS.PropositionLive
import CritFPTAS.SCInterpFinal
import CritFPTAS.SCStaticFinal
import CritFPTAS.SCV6Final
import CritFPTAS.SCSparseFinal
import CritFPTAS.SCSparseEmitFinal
import CritFPTAS.SCCutsULFinal
import CritFPTAS.SCBatchesFinal
import CritFPTAS.SCOverlapFinal
import CritFPTAS.SCCutsPivotFinal
import CritFPTAS.SCCutsPivotIface
import CritFPTAS.SCCutsP2Final
import CritFPTAS.SCCutsSparseFinal
import CritFPTAS.SCLargeFinal
import CritFPTAS.SCCutsPreFinal
import CritFPTAS.SCClkHardFinal
import CritFPTAS.SCArmsIntegrated
import CritFPTAS.scclkrowsFinal
import CritFPTAS.GlueADefs
import CritFPTAS.GlueAV6
import CritFPTAS.SCChainDefs

/-!
# COMP-2 V side, core: the three live inputs from root theorems (task `comp2-vside`)

Report: `reports/COMP-2-VSIDE.md`. Capstone: `CritFPTAS.proposition_accuracy_live`
(`PropositionLive.lean:25`), inputs `AH.I2Hypq`, `AH.V9Hypq`, `AH.V6ReadoutHyp2Onq … AH.admCard`.

Everything below is discharged by root theorems (root build of 2026-12-25, 5116 jobs), except the
following explicit hypotheses, each typed by its frozen upstream statement:

* `H_C3 : SCClkSib.C3Stmt d` (`SCClkSibDefs.lean:282`; owner CLOCKS-SIB, `SCClkSib.c3`; open only through
  the node [SIB-REST], see `Comp2VSideSib`);
* `H_c40 : SCClkSib.C40CostStmt d` (`SCClkSibDefs.lean:266`; owner CLOCKS-SIB, `SCClkSib.c40_cost`; same
  open node);
* `H_chain : SCV6.ChainR4R5Hyp d Qd` (`SCV6Defs.lean:521`; produced by the T4 adapter from SC-CHAIN's
  `ChainBundleStmt`; discharged in `Comp2VSide` from `SCChainFinal`, `CompT4`, `CompT13`);
* `H_read : ∃ R_rd, ∀ R ≥ R_rd, AH.ReadoutHyp2On d hd Qd R AH.admCard` (the `H_read` binder of
  `SCV6.scv6_v6ReadoutHyp2Onq`, `SCV6Final.lean:547`; owner READOUT-ASM v4).

Non-root imports: `GlueAV6` (sorry-free, T1 adapter) and the frozen `SCChainDefs` (sorry-free).
The conclusion of `live_of_core` is that of `proposition_accuracy_live`, verbatim.
-/

namespace CritFPTAS.Comp2

/-! ## Root-only producers (hypothesis-free) -/

/-- (P12) from SC-BATCHES (root), all inputs from CUTS-PRE, SC-LARGE, TRANSPORT-B (root). -/
theorem p12 {d : ℕ} (hd : 2 ≤ d) : SCBatches.P12BatStmt d :=
  SCBatches.p12 hd (SCCutsPre.p4 hd) (SCCutsPre.p4_charge hd) (SCCutsPre.p6 hd) (SCCutsPre.p7 hd)
    (SCLarge.large_L1_final hd) (SCTransportB.q6_case1_final hd) (SCTransportB.q6_case2_final hd)

/-- (P13) from SC-OVERLAP (root), inputs from CUTS-PRE and SC-BATCHES (root). -/
theorem p13 {d : ℕ} (hd : 2 ≤ d) : SCOverlap.P13OvStmt d :=
  SCOverlap.p13 hd (SCCutsPre.p4 hd) (SCCutsPre.p6 hd) (SCCutsPre.p7 hd) (SCCutsPre.cut_markov hd)
    (SCBatches.j5 hd) (SCBatches.j7 hd) (SCBatches.j8 hd (SCCutsPre.p6 hd) (SCCutsPre.p7 hd))
    (SCBatches.j11 hd) (SCBatches.hb_bridge hd)

/-- (P3) for SC-INTERP and SC-CHAIN: CUTS-UL `p3_word` (root), `rfl`-equal (GlueA C1). -/
theorem p3 {d : ℕ} (hd : 2 ≤ d) : SCInterp.P3Stmt d :=
  (GlueA.p3Stmt_eq d).mpr (SCCutsUL.p3_word hd (p12 hd) (p13 hd))

theorem sparseCore {d : ℕ} (hd : 2 ≤ d) : SCSparse.SparseCoreStmt d :=
  SCSparse.sparse_core hd (SCArms.arms_integrated hd) (SCClkRows.rootcost hd)

theorem sparseS6 {d : ℕ} (hd : 2 ≤ d) : SCSparse.SparseS6Stmt d :=
  SCSparse.sparse_S6 hd (SCClkRows.rootcost hd)

/-- (S17) for SC-V6: SPARSE-EMIT `s16_s17_local` (root) through the GlueA T1 adapter. -/
theorem s17 {d : ℕ} (hd : 2 ≤ d) : SCV6.S17LocalHyp d :=
  GlueA.s17LocalHyp_of_s16s17 d (SCSparseEmit.s16_s17_local hd)

/-- (SparseP2) from CUTS-SPARSE (root), all inputs root. -/
theorem sparseP2 {d : ℕ} (hd : 2 ≤ d) : SCCutsSparse.SparseP2Stmt d :=
  SCCutsSparse.sparse_p2 hd (SCLarge.reg_net_final hd) (SCLarge.l2 hd) (SCCutsPre.p4 hd)
    (SCCutsPre.p4_charge hd) (SCCutsPre.p6 hd) (SCCutsPre.p7 hd) (SCCutsPre.p9 hd).1
    (SCCutsPre.p9 hd).2 (SCCutsPre.cut_markov hd) (SCCutsPre.p1_profile hd)

/-- (P2F) for CUTS-PIVOT: CUTS-P2 `p2_f_full_pc` (root) through the root adapter `p2F_of_cutsp2`. -/
theorem p2F {d : ℕ} (hd : 2 ≤ d) : SCCutsPivot.P2FStmt d :=
  SCCutsPivot.p2F_of_cutsp2 (SCCutsP2.p2_f_full_pc hd (SCCutsUL.comp_p2 hd (p12 hd) (p13 hd))
    (SCCutsUL.disc_p2 hd) (sparseP2 hd))

/-- (P22) for SC-CHAIN: CUTS-PIVOT `p22_word` (root), `rfl`-equal to `SCChain.P22Stmt` (GlueA C2). -/
theorem p22 {d : ℕ} (hd : 2 ≤ d) : SCChain.P22Stmt d :=
  SCCutsPivot.p22_word hd (p2F hd)

/-- Stationary-chain Azuma for SC-CHAIN: SPARSE-EMIT `statChain_azuma` (root), `rfl`-equal (GlueA C3). -/
theorem statAzuma {d : ℕ} (hd : 2 ≤ d) : SCChain.StatAzumaHyp d :=
  SCSparseEmit.statChain_azuma hd

/-! ## (a) `AH.I2Hypq` -/

/-- **(a)** `AH.I2Hypq` from (C3) alone; every other input of `SCInterp.scinterp_I2Hypq` is root. -/
theorem i2Hypq_of_c3 {d : ℕ} (hd : 2 ≤ d) {m : ℕ} (Qd : AH.Quadrature d m)
    (H_C3 : SCClkSib.C3Stmt d) : AH.I2Hypq d Qd :=
  SCInterp.scinterp_I2Hypq hd Qd H_C3 (SCClkHard.F.hard_c39_root hd)
    (SCScores.F.scores_b9_root hd) (SCScores.F.lab_score hd) (sparseCore hd) (sparseS6 hd)
    (SCSparse.sparse_short hd) (SCSparse.sparse_Fw_cond hd) (p3 hd)

/-! ## (b) `AH.V9Hypq` -/

/-- **(b)** `AH.V9Hypq` from (C40, cost form) alone: SC-STATIC `v9Hypq` (root). -/
theorem v9Hypq_of_c40 {d : ℕ} (hd : 2 ≤ d) (H_c40 : SCClkSib.C40CostStmt d) : AH.V9Hypq d hd :=
  SCStatic.v9Hypq hd H_c40

/-! ## (c) `AH.V6ReadoutHyp2Onq` -/

/-- **(c), from the chain adapter's output.** Every input of `SCV6.scv6_v6ReadoutHyp2Onq` other than
`H_chain` and `H_read` is root. -/
theorem v6R_of_chain {d : ℕ} (hd : 2 ≤ d) {m : ℕ} (Qd : AH.Quadrature d m)
    (H_chain : SCV6.ChainR4R5Hyp d Qd)
    (H_read : ∃ R_rd : ℕ, ∀ R : ℕ, R_rd ≤ R → AH.ReadoutHyp2On d hd Qd R AH.admCard) :
    AH.V6ReadoutHyp2Onq d hd Qd AH.admCard :=
  SCV6.scv6_v6ReadoutHyp2Onq hd Qd (SCSparse.sparse_Fw_cond hd) (SCInterp.N.exc_count hd) (s17 hd)
    H_chain H_read

/-! ## The ten root inputs of `SCChain.chain_bundle` other than `H_I4N` -/

theorem chainI8 {d : ℕ} (hd : 2 ≤ d) {m : ℕ} (Qd : AH.Quadrature d m) : SCInterp.I8Stmt d Qd :=
  SCInterp.scinterp_I8 hd Qd (sparseS6 hd)

theorem chainI4 {d : ℕ} (hd : 2 ≤ d) {m : ℕ} (Qd : AH.Quadrature d m) (H_C3 : SCClkSib.C3Stmt d) :
    SCInterp.I4Stmt d Qd :=
  SCInterp.N.i4_soft hd Qd H_C3

theorem chainI6R {d : ℕ} (hd : 2 ≤ d) {m : ℕ} (Qd : AH.Quadrature d m) (H_C3 : SCClkSib.C3Stmt d) :
    SCInterp.I6RStmt d Qd :=
  SCInterp.N.i6_rect hd Qd (chainI4 hd Qd H_C3) (SCInterp.N.exc_bound hd) (SCInterp.N.gen_regroup hd Qd)
    (SCScores.F.lab_score hd)

/-! ## (d) the composed capstone, modulo (C3), (C40), the SC-CHAIN bundle and `H_read` -/

set_option linter.unusedVariables false in
/-- **(d), core form.** The conclusion is that of `proposition_accuracy_live`, verbatim. -/
theorem live_of_core {d : ℕ} (hd : 2 ≤ d) {m : ℕ} (Qd : AH.Quadrature d m)
    (H_C3 : SCClkSib.C3Stmt d) (H_c40 : SCClkSib.C40CostStmt d)
    (H_chain : SCV6.ChainR4R5Hyp d Qd)
    (H_read : ∃ R_rd : ℕ, ∀ R : ℕ, R_rd ≤ R → AH.ReadoutHyp2On d hd Qd R AH.admCard) :
    ∃ (r : ℕ) (tab : LocalTable d r) (tabsF : TableCon d) (c : AlgConsts)
      (contactInt : ContactIntProcT d) (compress : CompressProcT d),
      ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (nbl : V → List V) (hnbl : ∀ v u, u ∈ nbl v ↔ G.Adj v u) (hnodup : ∀ v, (nbl v).Nodup)
        (hdeg : ∀ v, (nbl v).length ≤ d + 1) (order : List V), (∀ v, v ∈ order) → order.Nodup →
        ∀ ε : ℚ, 0 < ε → ε ≤ 1 →
        |((fptasEstT c tabsF (dampRound (d := d)) compress (LOT.linOracleMin (d := d)) contactInt
            G nbl hnbl hnodup hdeg order ε : ℚ) : ℝ) / Z G (lamc d) Finset.univ - 1| ≤ ε :=
  proposition_accuracy_live hd Qd (i2Hypq_of_c3 hd Qd H_C3) (v9Hypq_of_c40 hd H_c40)
    (v6R_of_chain hd Qd H_chain H_read)

end CritFPTAS.Comp2
