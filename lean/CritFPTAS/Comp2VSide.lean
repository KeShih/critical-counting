import CritFPTAS.Comp2VSideCore
import CritFPTAS.Comp2VSideSib
import CritFPTAS.SCChainFinal
import CritFPTAS.CompT4ChainAdapter
import CritFPTAS.CompT13I4Neutral

/-!
# COMP-2 V side: the capstone modulo [SIB-REST] and `H_read` (task `comp2-vside`)

Report: `reports/COMP-2-VSIDE.md`. Composes `Comp2VSideCore` (root producers) with

* the SC-CHAIN assembly `SCChain.chain_bundle` (`SCChainFinal.lean:260`, sorry-free closure),
* the T4 adapter `CompT4.chainR4R5Hyp_of_bundle` (`ChainBundleStmt ⇒ ChainR4R5Hyp`),
* the T13 producer `CompT13.i4Neutral` (`I4NeutralStmt`, conditional on (C3)),
* the CLOCKS-SIB composition `Comp2VSideSib` ((C3) and (C40) from [SIB-REST]).

Remaining hypotheses (named, typed by frozen statements, owned):

* `H_C3 : SCClkSib.C3Stmt d`, `H_c40 : SCClkSib.C40CostStmt d` (forms `live_of_c3_c40`), or the single
  `H_rest : SCClkSib.SibRestNodeStmt d` (form `live_of_sibRest`); owner CLOCKS-SIB (open node [SIB-REST]).
* `H_read : ∃ R_rd, ∀ R ≥ R_rd, AH.ReadoutHyp2On d hd Qd R AH.admCard`; owner READOUT-ASM v4
  (`ReadoutAsm4.h_read4`; open: its 7 frozen nodes and the owner Props `ConcreteA4`–`ConcreteD4`).

The conclusions of `live_of_c3_c40` and `live_of_sibRest` are that of `proposition_accuracy_live`, verbatim.
-/

namespace CritFPTAS.Comp2

/-- The SC-CHAIN bundle from (C3): every input of `chain_bundle` is root, `H_I4N` is T13's producer. -/
theorem chainBundle_of_c3 {d : ℕ} (hd : 2 ≤ d) {m : ℕ} (Qd : AH.Quadrature d m)
    (H_C3 : SCClkSib.C3Stmt d) : SCChain.ChainBundleStmt d Qd :=
  SCChain.chain_bundle hd Qd (sparseCore hd) (SCSparse.sparse_short hd) (SCSparse.sparse_Fw_cond hd)
    (chainI8 hd Qd) (chainI4 hd Qd H_C3) (chainI6R hd Qd H_C3) (SCInterp.N.exc_count hd) (p3 hd)
    (statAzuma hd) (p22 hd) (CompT13.i4Neutral hd H_C3)

/-- `H_chain` of SC-V6 from (C3), through the T4 adapter. -/
theorem chainR4R5_of_c3 {d : ℕ} (hd : 2 ≤ d) {m : ℕ} (Qd : AH.Quadrature d m)
    (H_C3 : SCClkSib.C3Stmt d) : SCV6.ChainR4R5Hyp d Qd :=
  CompT4.chainR4R5Hyp_of_bundle hd Qd (chainBundle_of_c3 hd Qd H_C3)

/-- **(c)** `AH.V6ReadoutHyp2Onq … AH.admCard` from (C3) and `H_read`. -/
theorem v6R_of_c3 {d : ℕ} (hd : 2 ≤ d) {m : ℕ} (Qd : AH.Quadrature d m)
    (H_C3 : SCClkSib.C3Stmt d)
    (H_read : ∃ R_rd : ℕ, ∀ R : ℕ, R_rd ≤ R → AH.ReadoutHyp2On d hd Qd R AH.admCard) :
    AH.V6ReadoutHyp2Onq d hd Qd AH.admCard :=
  v6R_of_chain hd Qd (chainR4R5_of_c3 hd Qd H_C3) H_read

set_option linter.unusedVariables false in
/-- **(d)** The capstone modulo (C3), (C40, cost form) and `H_read`; conclusion verbatim. -/
theorem live_of_c3_c40 {d : ℕ} (hd : 2 ≤ d) {m : ℕ} (Qd : AH.Quadrature d m)
    (H_C3 : SCClkSib.C3Stmt d) (H_c40 : SCClkSib.C40CostStmt d)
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
    (v6R_of_c3 hd Qd H_C3 H_read)

set_option linter.unusedVariables false in
/-- **(d)** The capstone modulo the one open CLOCKS-SIB node [SIB-REST] and `H_read`; conclusion
verbatim. -/
theorem live_of_sibRest {d : ℕ} (hd : 2 ≤ d) {m : ℕ} (Qd : AH.Quadrature d m)
    (H_rest : SCClkSib.SibRestNodeStmt d)
    (H_read : ∃ R_rd : ℕ, ∀ R : ℕ, R_rd ≤ R → AH.ReadoutHyp2On d hd Qd R AH.admCard) :
    ∃ (r : ℕ) (tab : LocalTable d r) (tabsF : TableCon d) (c : AlgConsts)
      (contactInt : ContactIntProcT d) (compress : CompressProcT d),
      ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (nbl : V → List V) (hnbl : ∀ v u, u ∈ nbl v ↔ G.Adj v u) (hnodup : ∀ v, (nbl v).Nodup)
        (hdeg : ∀ v, (nbl v).length ≤ d + 1) (order : List V), (∀ v, v ∈ order) → order.Nodup →
        ∀ ε : ℚ, 0 < ε → ε ≤ 1 →
        |((fptasEstT c tabsF (dampRound (d := d)) compress (LOT.linOracleMin (d := d)) contactInt
            G nbl hnbl hnodup hdeg order ε : ℚ) : ℝ) / Z G (lamc d) Finset.univ - 1| ≤ ε :=
  live_of_c3_c40 hd Qd (c3_of_sibRest hd H_rest) (c40cost_of_sibRest hd H_rest) H_read

end CritFPTAS.Comp2
