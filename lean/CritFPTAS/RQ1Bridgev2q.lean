import CritFPTAS.RQ1Bridgev2

/-!
# R-Q1 × M2 v2 (`ahm2v2`), primed (V6): the v2 readout paired with `V6Atq`

Design: `formalization/reports/RQ1-design.md` §6 and §10 (statement review of 2026-12-23, problems P1
and P2).  This module is **additive**: the frozen v1 bridge `RQ1Bridgev2.lean` is unchanged and stays a
corollary (`AH.approxHypTq_of_m2_v2Card_of_v6At` below accepts its analytic input).

**Why (review P1).** `AH.V6ReadoutHyp2On` (`AHM2v2Defs.lean:62`) pairs the v2 readout with the
**frozen** (V6) window `V6At`, which carries no clause `Fintype.card V ≤ n`.  (V6) is a path-cost
moment of the (Q1)/(I12) type, which the root states in `card V` (`IntegI12.lean:319`), so the frozen
(V6) is false at instances with `card V > n ≥ |S|` (A5 finding V4; `RQ1-design.md` J3).  The v1 bridge
therefore still demanded the frozen (V6).  Here (V6) is the primed `V6Atq` (`RQ1Defs.lean:244`).

**Why (review P2).** The v1 bridge took the upstream paired theorem for **every** `Adm`, although it
uses only `admCard`.  Here the one upstream input is the `admCard`-specialised per-window theorem
`CritFPTAS.AH.coefReadCard_of_readout_v2` (`AHM2v2.lean:304`, frozen sha256
`339eed72d4918d91123ced7b3acd8a83867808b1f3ae3efdacce52677766d6ef`), taken as an **explicit
hypothesis copied verbatim** (LOCAL_WORKFLOW §4c).  At integration the coordinator passes
`@AH.coefReadCard_of_readout_v2`.  This module imports only sorry-free modules (`RQ1Bridgev2`, hence
`RQ1Final` and the frozen definition module `AHM2v2Defs`, sha256
`ff8c6a5b23eaced666ee6a06b5f2dd12ee8c450b3697e86032100ba9bb2db1d4`), never `AHM2v2` or `AHRDv2Nodes`.

Declarations:
* `AH.V6ReadoutHyp2Onq`: `AH.V6ReadoutHyp2On` verbatim with `V6At ↦ V6Atq` (the only edit).
* `AH.v6ReadoutHyp2Onq_of_v6ReadoutHyp2On`: the frozen pairing implies the primed one (the primed
  hypothesis is weaker).
* `AH.approxHypTq_of_m2_v2Card`: primed (I2), (V9) and the primed (V6) paired with `ReadoutHyp_v2`
  (clause `admCard`) give `ApproxHypTq`.
* `AH.approxHypTq_of_m2_v2Card_of_v6At`: the same from the v1 bridge's analytic input (frozen (V6)).
* `proposition_accuracy_of_m2_v2Card`, `proposition_fptasT_v3_prec_endpoint_of_m2_v2Card`: the
  accuracy Proposition and the MS-A endpoint form (conclusions verbatim those of
  `proposition_accuracy_of_m2`, `PropositionM2.lean:28`, and `proposition_fptasT_v3_prec_endpoint`,
  `specv3Final.lean:123`).

Remaining hypotheses (all named, P16): the upstream theorem `coefReadCard_of_readout_v2` (explicit,
discharged at integration), and the primed analytic source inputs `I2Hypq`, `V9Hypq`,
`V6ReadoutHyp2Onq … admCard`.  None mentions `Z`, so none implies the conclusion.
-/

namespace CritFPTAS.AH

/-- **(V6) primed, paired with the v2 readout** (`readout.md:135`, "Thus the approximation hypothesis
follows from (V8) and (B25)"; the paired shape of `V6ReadoutHyp2On`, `AHM2v2Defs.lean:62`, verbatim
with the (V6) window `V6At` replaced by the primed `V6Atq`, review P1): at every `δ`, the window of
(V6) with the clause `Fintype.card V ≤ n`, and the v2 readout hypothesis at that window. -/
def V6ReadoutHyp2Onq (d : ℕ) (hd : 2 ≤ d) {m : ℕ} (Qd : Quadrature d m) (Adm : ℕ → ℕ → Prop) :
    Prop :=
  ∃ (cZ CZ : ℝ), 0 < cZ ∧ ∀ δ : ℝ, 0 < δ → ∃ R : ℕ, V6Atq d Qd cZ CZ δ R ∧ ReadoutHyp2On d hd Qd R Adm

/-- The frozen pairing implies the primed one (`v6Atq_of_v6At`): the primed hypothesis is weaker. -/
theorem v6ReadoutHyp2Onq_of_v6ReadoutHyp2On (d : ℕ) (hd : 2 ≤ d) {m : ℕ} (Qd : Quadrature d m)
    (Adm : ℕ → ℕ → Prop) (h : V6ReadoutHyp2On d hd Qd Adm) : V6ReadoutHyp2Onq d hd Qd Adm := by
  obtain ⟨cZ, CZ, hcZ, h⟩ := h
  exact ⟨cZ, CZ, hcZ, fun δ hδ => (h δ hδ).imp fun R hR => ⟨v6Atq_of_v6At d Qd cZ CZ δ R hR.1, hR.2⟩⟩

/-- **M2 v2 composed with the primed M1, all inputs primed** (`readout.md:135`, "Thus the
approximation hypothesis follows from (V8) and (B25)"): the primed (I2), (V9) and the primed (V6)
paired with `ReadoutHyp_v2` (`V6ReadoutHyp2Onq … admCard`) give `ApproxHypTq`.  The first hypothesis
is the frozen upstream theorem `AH.coefReadCard_of_readout_v2` (`AHM2v2.lean:304`), verbatim. -/
theorem approxHypTq_of_m2_v2Card
    (H_coefReadCard_of_readout_v2 : ∀ (d : ℕ) (hd : 2 ≤ d) {m : ℕ} (Qd : Quadrature d m) (R : ℕ)
      (_h : ReadoutHyp2 d hd Qd R), CoefReadOn d hd Qd R admCard)
    (d : ℕ) (hd : 2 ≤ d) {m : ℕ} (Qd : Quadrature d m) (hI2 : I2Hypq d Qd) (hV9 : V9Hypq d hd)
    (hV6R : V6ReadoutHyp2Onq d hd Qd admCard) : ApproxHypTq d hd := by
  obtain ⟨cZ, CZ, hcZ, h⟩ := hV6R
  exact m1_approxHypTq_paired d hd Qd hI2 hV9 ⟨cZ, CZ, hcZ, fun δ hδ => (h δ hδ).imp fun R hR =>
    ⟨hR.1, coefReadq_of_coefReadOn_card d hd Qd R (H_coefReadCard_of_readout_v2 d hd Qd R hR.2)⟩⟩

/-- **The v1 bridge's analytic input suffices** (frozen `RQ1Bridgev2.approxHypTq_of_m2_v2q` has the
input `V6ReadoutHyp2On … admCard`; `readout.md:135`, "Thus the approximation hypothesis follows from
(V8) and (B25)"): with the `admCard`-specialised upstream theorem, the frozen-(V6) pairing gives
`ApproxHypTq` through the primed route. -/
theorem approxHypTq_of_m2_v2Card_of_v6At
    (H_coefReadCard_of_readout_v2 : ∀ (d : ℕ) (hd : 2 ≤ d) {m : ℕ} (Qd : Quadrature d m) (R : ℕ)
      (_h : ReadoutHyp2 d hd Qd R), CoefReadOn d hd Qd R admCard)
    (d : ℕ) (hd : 2 ≤ d) {m : ℕ} (Qd : Quadrature d m) (hI2 : I2Hypq d Qd) (hV9 : V9Hypq d hd)
    (hV6R : V6ReadoutHyp2On d hd Qd admCard) : ApproxHypTq d hd :=
  approxHypTq_of_m2_v2Card H_coefReadCard_of_readout_v2 d hd Qd hI2 hV9
    (v6ReadoutHyp2Onq_of_v6ReadoutHyp2On d hd Qd admCard hV6R)

end CritFPTAS.AH

namespace CritFPTAS

/-- **Accuracy from (I2), (V9), (V6) and `ReadoutHyp_v2`, all primed** (the statement of
`proposition_accuracy_of_m2`, `PropositionM2.lean:28`, with the M2 v2 inputs and the primed (V6);
`readout.md:135`, "Thus the approximation hypothesis follows from (V8) and (B25)"). -/
theorem proposition_accuracy_of_m2_v2Card
    (H_coefReadCard_of_readout_v2 : ∀ (d : ℕ) (hd : 2 ≤ d) {m : ℕ} (Qd : AH.Quadrature d m) (R : ℕ)
      (_h : AH.ReadoutHyp2 d hd Qd R), AH.CoefReadOn d hd Qd R AH.admCard)
    {d : ℕ} (hd : 2 ≤ d) {m : ℕ} (Qd : AH.Quadrature d m)
    (hI2 : AH.I2Hypq d Qd) (hV9 : AH.V9Hypq d hd) (hV6R : AH.V6ReadoutHyp2Onq d hd Qd AH.admCard) :
    ∃ (r : ℕ) (tab : LocalTable d r) (tabsF : TableCon d) (c : AlgConsts)
      (contactInt : ContactIntProcT d) (compress : CompressProcT d),
      ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (nbl : V → List V) (hnbl : ∀ v u, u ∈ nbl v ↔ G.Adj v u) (hnodup : ∀ v, (nbl v).Nodup)
        (hdeg : ∀ v, (nbl v).length ≤ d + 1) (order : List V), (∀ v, v ∈ order) → order.Nodup →
        ∀ ε : ℚ, 0 < ε → ε ≤ 1 →
        |((fptasEstT c tabsF (dampRound (d := d)) compress (LOT.linOracleMin (d := d)) contactInt
            G nbl hnbl hnodup hdeg order ε : ℚ) : ℝ) / Z G (lamc d) Finset.univ - 1| ≤ ε :=
  proposition_accuracy_of_approxHypTq_all hd
    (AH.approxHypTq_of_m2_v2Card H_coefReadCard_of_readout_v2 d hd Qd hI2 hV9 hV6R)

section V3

variable {d : ℕ}

/-- **The MS-A endpoint form from the M2 v2 inputs, all primed** (the statement of
`proposition_fptasT_v3_prec_endpoint`, `specv3Final.lean:123`, with the analytic hypothesis replaced
by the primed (I2), (V9) and the primed (V6) paired with `ReadoutHyp_v2`; `readout.md:135`, "Thus the
approximation hypothesis follows from (V8) and (B25)"). -/
theorem proposition_fptasT_v3_prec_endpoint_of_m2_v2Card
    (H_coefReadCard_of_readout_v2 : ∀ (d : ℕ) (hd : 2 ≤ d) {m : ℕ} (Qd : AH.Quadrature d m) (R : ℕ)
      (_h : AH.ReadoutHyp2 d hd Qd R), AH.CoefReadOn d hd Qd R AH.admCard)
    (hd : 2 ≤ d) {m : ℕ} (Qd : AH.Quadrature d m) (hI2 : AH.I2Hypq d Qd) (hV9 : AH.V9Hypq d hd)
    (hV6R : AH.V6ReadoutHyp2Onq d hd Qd AH.admCard) :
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
    (AH.approxHypTq_of_m2_v2Card H_coefReadCard_of_readout_v2 d hd Qd hI2 hV9 hV6R)

end V3

end CritFPTAS
