import CritFPTAS.RQ1Final
import CritFPTAS.AHM2v2Defs

/-!
# R-Q1 × M2 v2 (`ahm2v2`): the bridge from the v2 readout interface to the R-Q1 chain

Design: `formalization/reports/RQ1-design.md` §6.  Interface-first (LOCAL_WORKFLOW §4c): this module
imports only the upstream **sorry-free definition module** `AHM2v2Defs` (frozen copy
`frozen/ahm2v2/AHM2v2Defs.lean`, sha256
`ff8c6a5b23eaced666ee6a06b5f2dd12ee8c450b3697e86032100ba9bb2db1d4`) and takes the one upstream theorem
it needs as an **explicit hypothesis copied verbatim** from the upstream frozen statement:
`CritFPTAS.AH.v6CoefReadOn_of_v6ReadoutHyp2On` (`AHM2v2.lean:309`, frozen sha256
`339eed72d4918d91123ced7b3acd8a83867808b1f3ae3efdacce52677766d6ef`).  At integration the coordinator
passes `@AH.v6CoefReadOn_of_v6ReadoutHyp2On`.  It never imports the template `AHM2v2` or the skeleton
`AHRDv2Nodes`.

* `AH.coefReadq_of_coefReadOn_card`, `AH.coefReadOn_card_of_coefReadq`: the ahm2v2 consumer interface
  at `admCard` **is** `CoefReadq` (definitionally; both insert `Fintype.card V ≤ n` after
  `P.S.card ≤ n`).
* `AH.v6CoefReadq_of_v6CoefReadOn_card`: the paired form (ahm2v2 pairs the frozen `V6At`, R-Q1 the
  primed `V6Atq`; `V6At ⇒ V6Atq`).
* `AH.approxHypTq_of_m2_v2q`: the primed (I2), (V9) and the paired (V6) + `ReadoutHyp_v2` give
  `ApproxHypTq` (M2 v2 composed with the primed M1, `AH.m1_approxHypTq_paired`).
* `proposition_accuracy_of_m2_v2q`, `proposition_fptasT_v3_prec_endpoint_of_m2_v2q`: the accuracy
  Proposition and the MS-A endpoint form from these inputs (conclusions verbatim those of
  `proposition_accuracy_of_m2` and `proposition_fptasT_v3_prec_endpoint`).
-/

namespace CritFPTAS.AH

/-- `CoefReadOn … admCard` (`AHM2v2Defs.lean:70`) is `CoefReadq`, definitionally. -/
theorem coefReadq_of_coefReadOn_card (d : ℕ) (hd : 2 ≤ d) {m : ℕ} (Qd : Quadrature d m) (R : ℕ)
    (h : CoefReadOn d hd Qd R admCard) : CoefReadq d hd Qd R := h

/-- `CoefReadq` is `CoefReadOn … admCard`, definitionally. -/
theorem coefReadOn_card_of_coefReadq (d : ℕ) (hd : 2 ≤ d) {m : ℕ} (Qd : Quadrature d m) (R : ℕ)
    (h : CoefReadq d hd Qd R) : CoefReadOn d hd Qd R admCard := h

/-- The paired form: `V6CoefReadOn … admCard` (`AHM2v2Defs.lean:89`, frozen `V6At`) gives
`V6CoefReadq` (primed `V6Atq`), by `v6Atq_of_v6At`. -/
theorem v6CoefReadq_of_v6CoefReadOn_card (d : ℕ) (hd : 2 ≤ d) {m : ℕ} (Qd : Quadrature d m)
    (h : V6CoefReadOn d hd Qd admCard) : V6CoefReadq d hd Qd := by
  obtain ⟨cZ, CZ, hcZ, h⟩ := h
  refine ⟨cZ, CZ, hcZ, fun δ hδ => ?_⟩
  obtain ⟨R, h6, hR⟩ := h δ hδ
  exact ⟨R, v6Atq_of_v6At d Qd cZ CZ δ R h6, hR⟩

/-- **M2 v2 composed with the primed M1** (`readout.md:135`, "Thus the approximation hypothesis
follows from (V8) and (B25)"): the primed (I2), (V9) and the paired (V6) + v2 readout hypothesis with
the clause (`V6ReadoutHyp2On … admCard`) give `ApproxHypTq`.  The first hypothesis is the frozen
upstream theorem `AH.v6CoefReadOn_of_v6ReadoutHyp2On`, verbatim. -/
theorem approxHypTq_of_m2_v2q
    (H_v6CoefReadOn_of_v6ReadoutHyp2On : ∀ (d : ℕ) (hd : 2 ≤ d) {m : ℕ} (Qd : Quadrature d m)
      (Adm : ℕ → ℕ → Prop) (_h : V6ReadoutHyp2On d hd Qd Adm), V6CoefReadOn d hd Qd Adm)
    (d : ℕ) (hd : 2 ≤ d) {m : ℕ} (Qd : Quadrature d m) (hI2 : I2Hypq d Qd) (hV9 : V9Hypq d hd)
    (hV6R : V6ReadoutHyp2On d hd Qd admCard) : ApproxHypTq d hd :=
  m1_approxHypTq_paired d hd Qd hI2 hV9
    (v6CoefReadq_of_v6CoefReadOn_card d hd Qd (H_v6CoefReadOn_of_v6ReadoutHyp2On d hd Qd admCard hV6R))

end CritFPTAS.AH

namespace CritFPTAS

/-- **Accuracy from (I2), (V9) and (V6) + `ReadoutHyp_v2`, all primed** (the statement of
`proposition_accuracy_of_m2`, `PropositionM2.lean:28`, with the M2 v2 inputs; the M2 v2 analogue
of `proposition_accuracy_of_m2q`). -/
theorem proposition_accuracy_of_m2_v2q
    (H_v6CoefReadOn_of_v6ReadoutHyp2On : ∀ (d : ℕ) (hd : 2 ≤ d) {m : ℕ} (Qd : AH.Quadrature d m)
      (Adm : ℕ → ℕ → Prop) (_h : AH.V6ReadoutHyp2On d hd Qd Adm), AH.V6CoefReadOn d hd Qd Adm)
    {d : ℕ} (hd : 2 ≤ d) {m : ℕ} (Qd : AH.Quadrature d m)
    (hI2 : AH.I2Hypq d Qd) (hV9 : AH.V9Hypq d hd) (hV6R : AH.V6ReadoutHyp2On d hd Qd AH.admCard) :
    ∃ (r : ℕ) (tab : LocalTable d r) (tabsF : TableCon d) (c : AlgConsts)
      (contactInt : ContactIntProcT d) (compress : CompressProcT d),
      ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (nbl : V → List V) (hnbl : ∀ v u, u ∈ nbl v ↔ G.Adj v u) (hnodup : ∀ v, (nbl v).Nodup)
        (hdeg : ∀ v, (nbl v).length ≤ d + 1) (order : List V), (∀ v, v ∈ order) → order.Nodup →
        ∀ ε : ℚ, 0 < ε → ε ≤ 1 →
        |((fptasEstT c tabsF (dampRound (d := d)) compress (LOT.linOracleMin (d := d)) contactInt
            G nbl hnbl hnodup hdeg order ε : ℚ) : ℝ) / Z G (lamc d) Finset.univ - 1| ≤ ε :=
  proposition_accuracy_of_approxHypTq_all hd
    (AH.approxHypTq_of_m2_v2q H_v6CoefReadOn_of_v6ReadoutHyp2On d hd Qd hI2 hV9 hV6R)

section V3

variable {d : ℕ}

/-- **The MS-A endpoint form from the M2 v2 inputs, primed** (the statement of
`proposition_fptasT_v3_prec_endpoint`, `specv3Final.lean:123`, with the analytic hypothesis replaced
by the primed (I2), (V9) and the paired (V6) + `ReadoutHyp_v2`). -/
theorem proposition_fptasT_v3_prec_endpoint_of_m2_v2q
    (H_v6CoefReadOn_of_v6ReadoutHyp2On : ∀ (d : ℕ) (hd : 2 ≤ d) {m : ℕ} (Qd : AH.Quadrature d m)
      (Adm : ℕ → ℕ → Prop) (_h : AH.V6ReadoutHyp2On d hd Qd Adm), AH.V6CoefReadOn d hd Qd Adm)
    (hd : 2 ≤ d) {m : ℕ} (Qd : AH.Quadrature d m) (hI2 : AH.I2Hypq d Qd) (hV9 : AH.V9Hypq d hd)
    (hV6R : AH.V6ReadoutHyp2On d hd Qd AH.admCard) :
    ∃ (r : ℕ) (tab : LocalTable d r) (tabsF : TableCon d) (c : AlgConsts),
      ∀ (compressF : Prec → CompressProcT d) (linOracle : LinOracleProcT d)
        (contactF : Prec → ContactIntProcT d) (dampP : DampProcT d),
      PrecFamSpecV3E hd tab compressF contactF → LinOracleSpecCCP linOracle → DampSpecT dampP →
      ∃ p : Prec,
      (∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (nbl : V → List V) (hnbl : ∀ v u, u ∈ nbl v ↔ G.Adj v u) (hnodup : ∀ v, (nbl v).Nodup)
        (hdeg : ∀ v, (nbl v).length ≤ d + 1) (order : List V), (∀ v, v ∈ order) → order.Nodup →
        ∀ ε : ℚ, 0 < ε → ε ≤ 1 →
        |((fptasEstT c tabsF dampP (compressF p) linOracle (contactF p) G nbl hnbl hnodup hdeg
            order ε : ℚ) : ℝ) / Z G (lamc d) Finset.univ - 1| ≤ ε) ∧
      (∃ D : ℕ, RunPolyBoundT c tabsF (compressF p) linOracle (contactF p) D) ∧
      ∃ D : ℕ, RunEndpointBoundT c tabsF (compressF p) linOracle (contactF p) D :=
  proposition_fptasT_v3_prec_endpointq hd
    (AH.approxHypTq_of_m2_v2q H_v6CoefReadOn_of_v6ReadoutHyp2On d hd Qd hI2 hV9 hV6R)

end V3

end CritFPTAS
