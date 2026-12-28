import CritFPTAS.Comp2V41
import CritFPTAS.ShortShared4Defs
import CritFPTAS.ShortShared4Live
import CritFPTAS.ShortShared4N_refute

/-!
# READOUT-ASM v4.1 without a short half: the repaired COMP2-V41 capstone (`ShortShared4`; sorry-free)

Design log `reports/COMP2-V41-design.md` §2 (task v41).  New module; standard axioms; it imports the two node
proofs (not the skeleton `ShortShared4Nodes.lean`).

`ShortShared4 F 1` is refuted jointly with `ConcreteA4 F 1 ∧ ConcreteD4R F 1` (`ShortShared4N_refute.lean`, Lean),
so `Comp2.live_of_concrete41` is vacuous.  This
module removes the need for it: the readout export is asked only on the nonempty paths (`HReadPosStmt`, which the
long half at `tS = 1` gives), and the empty path is read below the readout interface, in `CoefReadOn`.

* (`approxHypTq_of_pos` moved to `ShortShared4Live.lean` in review round 1, same name; the AH-level capstone
  `CritFPTAS.proposition_accuracy_livePos` is there too);
* `v6RPos_of_chain` — `SCV6.scv6_v6ReadoutHyp2Onq` with `HReadPosStmt` (proof text unchanged);
* `live_of_sibRestPos` — `Comp2.live_of_sibRest` with `HReadPosStmt` (conclusion verbatim), through
  `proposition_accuracy_livePos`;
* **target** `Comp2.live_of_concrete41pos` — the capstone with binders exactly `SibRestNodeStmt d`, `F`,
  `ConcreteA4 F 1`, `ConcreteB4 F 1`, `ConcreteC4 F 1`, `ConcreteD4R F 1`; conclusion Expr-identical to that of
  `Comp2.live_of_concrete4` (scratch `Check.lean`);
* `live_of_concrete41pos_composed` — the same through `ConcreteA4.concreteAD4R_composed`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.ShortShared4

open Finset MeasureTheory CritFPTAS.AH CritFPTAS.ReadoutAsm CritFPTAS.ReadoutAsm4

/-- **The (V6) pairing, nonempty paths** (`SCV6.scv6_v6ReadoutHyp2Onq`, `SCV6.lean:443`, proof text unchanged). -/
theorem v6RPos_of_chain {d : ℕ} (hd : 2 ≤ d) {m : ℕ} (Qd : AH.Quadrature d m)
    (H_chain : SCV6.ChainR4R5Hyp d Qd) (H_read : HReadPosStmt d hd Qd) :
    V6ReadoutHyp2OnqPos d hd Qd AH.admCard := by
  obtain ⟨cZ, CZ, hcZ, hV6⟩ := SCV6.scv6_strong hd Qd (SCSparse.sparse_Fw_cond hd) (SCInterp.N.exc_count hd)
    (Comp2.s17 hd) H_chain
  obtain ⟨R_rd, hRd⟩ := H_read
  refine ⟨cZ, CZ, hcZ, fun δ hδ => ?_⟩
  obtain ⟨R₀, _, hR⟩ := hV6 δ hδ
  exact ⟨max R₀ R_rd, hR _ (le_max_left _ _), hRd _ (le_max_right _ _)⟩

set_option linter.unusedVariables false in
/-- **`Comp2.live_of_sibRest` on the nonempty paths**: the capstone modulo [SIB-REST] and `HReadPosStmt`;
conclusion verbatim. -/
theorem live_of_sibRestPos {d : ℕ} (hd : 2 ≤ d) {m : ℕ} (Qd : AH.Quadrature d m)
    (H_rest : SCClkSib.SibRestNodeStmt d) (H_read : HReadPosStmt d hd Qd) :
    ∃ (r : ℕ) (tab : LocalTable d r) (tabsF : TableCon d) (c : AlgConsts)
      (contactInt : ContactIntProcT d) (compress : CompressProcT d),
      ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (nbl : V → List V) (hnbl : ∀ v u, u ∈ nbl v ↔ G.Adj v u) (hnodup : ∀ v, (nbl v).Nodup)
        (hdeg : ∀ v, (nbl v).length ≤ d + 1) (order : List V), (∀ v, v ∈ order) → order.Nodup →
        ∀ ε : ℚ, 0 < ε → ε ≤ 1 →
        |((fptasEstT c tabsF (dampRound (d := d)) compress (LOT.linOracleMin (d := d)) contactInt
            G nbl hnbl hnodup hdeg order ε : ℚ) : ℝ) / Z G (lamc d) Finset.univ - 1| ≤ ε :=
  proposition_accuracy_livePos hd Qd (Comp2.i2Hypq_of_c3 hd Qd (Comp2.c3_of_sibRest hd H_rest))
    (Comp2.v9Hypq_of_c40 hd (Comp2.c40cost_of_sibRest hd H_rest))
    (v6RPos_of_chain hd Qd (Comp2.chainR4R5_of_c3 hd Qd (Comp2.c3_of_sibRest hd H_rest)) H_read)

/-- **The long half v4.1 from the four owner Props** (every interface binder of `Comp2.long_half41` closed by a
root theorem, as in `Comp2.hRead_of_concrete41`). -/
theorem longHalf41_of_concrete {d : ℕ} (hd : 2 ≤ d) {m : ℕ} (Qd : AH.Quadrature d m) (F : Fam4 d Qd)
    (hA : ConcreteA4 F 1) (hB : ConcreteB4 F 1) (hC : ConcreteC4 F 1)
    (hD : ConcreteD4.ConcreteD4R F 1) : LongHalf4 d hd Qd F 1 :=
  Comp2.long_half41 hd Qd RD4V4.rd4_pdlaws RD4V4.rd4_names RD4V4.rd4_xsplit RD4V4.rd4_phidef
    ConcreteD4.rd4_reqexp0 RD4V4.rd4_coef_locl SC.KID.kid4_rdhyps2 SC.Cover.N.proj_vanish_proof
    (RD14L.rd14_r10 hd (SCB26.N.rd14_entropy_det hd (SCB26.N.muPhi2_disint hd)))
    (fun hd K hK hg hB26 hH60 hW9 hKID Src hSrc rad hrad =>
      SCB25.target_kbd_phi4 hd K hK hg hB26 hH60 hW9 hKID Src hSrc rad hrad)
    (GlueA.b26Iface_of_root d) SCTies.h60_fixed_recv (fun hη c => SC.Words.w9_witness hη c)
    (by
      intro V _ _ d m t Tag _ _ K hK P X hℓ Gn Vl Pi ext q u y z hint hbare hcode
      exact SC.KID.kid4_phi_z12_direct K hK P X hℓ Gn Vl Pi ext q u y z hint hbare hcode)
    F 1 hA hB hC hD

end CritFPTAS.ShortShared4

namespace CritFPTAS.Comp2

open CritFPTAS.ReadoutAsm4

set_option linter.unusedVariables false in
/-- **COMP2-V41, repaired (no short half).** The top-level accuracy statement modulo [SIB-REST] and the READOUT-ASM
v4.1 owner Props `ConcreteA4 F 1`, `ConcreteB4 F 1`, `ConcreteC4 F 1`, `ConcreteD4R F 1`; conclusion
Expr-identical to that of `live_of_concrete4`. -/
theorem live_of_concrete41pos {d : ℕ} (hd : 2 ≤ d) {m : ℕ} (Qd : AH.Quadrature d m)
    (H_rest : SCClkSib.SibRestNodeStmt d) (F : Fam4 d Qd)
    (hA : ConcreteA4 F 1) (hB : ConcreteB4 F 1) (hC : ConcreteC4 F 1) (hD : ConcreteD4.ConcreteD4R F 1) :
    ∃ (r : ℕ) (tab : LocalTable d r) (tabsF : TableCon d) (c : AlgConsts)
      (contactInt : ContactIntProcT d) (compress : CompressProcT d),
      ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (nbl : V → List V) (hnbl : ∀ v u, u ∈ nbl v ↔ G.Adj v u) (hnodup : ∀ v, (nbl v).Nodup)
        (hdeg : ∀ v, (nbl v).length ≤ d + 1) (order : List V), (∀ v, v ∈ order) → order.Nodup →
        ∀ ε : ℚ, 0 < ε → ε ≤ 1 →
        |((fptasEstT c tabsF (dampRound (d := d)) compress (LOT.linOracleMin (d := d)) contactInt
            G nbl hnbl hnodup hdeg order ε : ℚ) : ℝ) / Z G (lamc d) Finset.univ - 1| ≤ ε :=
  ShortShared4.live_of_sibRestPos hd Qd H_rest
    (ShortShared4.hReadPos_of_longHalf4 d hd Qd F (ShortShared4.longHalf41_of_concrete hd Qd F hA hB hC hD))

set_option linter.unusedVariables false in
/-- **The repaired capstone composed with ConcreteA v4 and ConcreteD v4** (`ConcreteA4.concreteAD4R_composed`).
Remaining: `H_rest`, `hDT`, `hbun`, `hrows`, `hcont`, `hB`, `hC` (no short half). -/
theorem live_of_concrete41pos_composed {d : ℕ} (hd : 2 ≤ d) {m : ℕ} (Qd : AH.Quadrature d m)
    (H_rest : SCClkSib.SibRestNodeStmt d) (hDT : ConcreteD4.ReadoutTgt4R d Qd)
    (C : ConcreteA.RawConst) (D : ConcreteA.RestConst) (raw : ConcreteA.RawFam C d m)
    (hbun : ConcreteA4.BundleR4 Qd hd C D raw 1)
    (hrows : ConcreteD4.RowsIface4 (ConcreteA4.famAOf4 (Qd := Qd) hd C D raw) 1)
    (hcont : ∀ CD : ConcreteD.CstD,
      ConcreteD4.ConcreteD4R (ConcreteD4.famOf4 (ConcreteA4.famAOf4 (Qd := Qd) hd C D raw) CD) 1 →
        ConcreteA4.ContentA4 (ConcreteD4.famOf4 (ConcreteA4.famAOf4 (Qd := Qd) hd C D raw) CD) 1)
    (hB : ∀ CD : ConcreteD.CstD,
      ConcreteD4.ConcreteD4R (ConcreteD4.famOf4 (ConcreteA4.famAOf4 (Qd := Qd) hd C D raw) CD) 1 →
        ConcreteB4 (ConcreteD4.famOf4 (ConcreteA4.famAOf4 (Qd := Qd) hd C D raw) CD) 1)
    (hC : ∀ CD : ConcreteD.CstD,
      ConcreteD4.ConcreteD4R (ConcreteD4.famOf4 (ConcreteA4.famAOf4 (Qd := Qd) hd C D raw) CD) 1 →
        ConcreteC4 (ConcreteD4.famOf4 (ConcreteA4.famAOf4 (Qd := Qd) hd C D raw) CD) 1) :
    ∃ (r : ℕ) (tab : LocalTable d r) (tabsF : TableCon d) (c : AlgConsts)
      (contactInt : ContactIntProcT d) (compress : CompressProcT d),
      ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (nbl : V → List V) (hnbl : ∀ v u, u ∈ nbl v ↔ G.Adj v u) (hnodup : ∀ v, (nbl v).Nodup)
        (hdeg : ∀ v, (nbl v).length ≤ d + 1) (order : List V), (∀ v, v ∈ order) → order.Nodup →
        ∀ ε : ℚ, 0 < ε → ε ≤ 1 →
        |((fptasEstT c tabsF (dampRound (d := d)) compress (LOT.linOracleMin (d := d)) contactInt
            G nbl hnbl hnodup hdeg order ε : ℚ) : ℝ) / Z G (lamc d) Finset.univ - 1| ≤ ε := by
  obtain ⟨CD, hA, hD⟩ := ConcreteA4.concreteAD4R_composed hDT hd C D raw 1 le_rfl hbun hrows hcont
  exact live_of_concrete41pos hd Qd H_rest _ hA (hB CD hD) (hC CD hD) hD

end CritFPTAS.Comp2
