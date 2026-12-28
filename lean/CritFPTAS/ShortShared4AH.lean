import CritFPTAS.AHM2v2Defs
import CritFPTAS.RQ1Bridgev2q

/-!
# READOUT-ASM v4.1, nonempty-path readout interface at the AH level (`ShortShared4AH`; sorry-free)

Design log `reports/COMP2-V41-design.md` §2 and Review round 1 (task v41).  New file (review round 1, P1/P2):
the AH-level definitions of the repaired readout chain, split out of `ShortShared4Defs.lean` so that they import
only AH modules (`AHM2v2Defs`, `RQ1Bridgev2q`, both below `PropositionLive` and `MSADefs`).  A root consumer
(`MSADefs.LiveIn`, `PropositionLive`) can therefore use them without importing READOUT-ASM v4.

**Naming.** The namespace `CritFPTAS.ShortShared4` holds the *repair* of the refuted short half
`ReadoutAsm4.ShortShared4`; nothing here is a short half (review round 1, P7; the rename is deferred, report
Review round 1).

## Contents
* `ReadoutHyp2OnPos` — `AH.ReadoutHyp2On` with the extra clauses `1 ≤ CH`, `1 ≤ CQ` (V41-7 window) and `1 ≤ t`
  (weaker: `readoutHyp2OnPos_of`);
* `CoefReadOnPos` — `AH.CoefReadOn` with the extra instance clause `1 ≤ t`;
* `V6ReadoutHyp2OnqPos` — `AH.V6ReadoutHyp2Onq` with `ReadoutHyp2OnPos` (weaker: `v6ReadoutHyp2OnqPos_of`);
* `HReadPosStmt` — `ReadoutAsm.HReadStmt` with `ReadoutHyp2OnPos`;
* node statement shapes `NCoefReadPosStmt`, `NCoefReadT0Stmt` (nodes in `ShortShared4Nodes.lean`, both proved);
* proved glue: `readoutHyp2OnPos_of`, `v6ReadoutHyp2OnqPos_of`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.ShortShared4

open Finset MeasureTheory CritFPTAS.AH

/-- **`ReadoutHyp2On` on the nonempty paths and the V41-7 window** (`AHM2v2Defs.lean:43` with the clauses
`1 ≤ CH`, `1 ≤ CQ` after `ReadoutAdm` (root patch V41-7, `reports/V41ROOT-design.md`) and `1 ≤ t` after
`0 ≤ T`). -/
def ReadoutHyp2OnPos (d : ℕ) (hd : 2 ≤ d) {m : ℕ} (Qd : Quadrature d m) (R : ℕ)
    (Adm : ℕ → ℕ → Prop) : Prop :=
  ∃ rb₀ : ℕ, ∀ rb : ℕ, rb₀ ≤ rb → ∃ bexp₀ : ℕ, ∀ bexp : ℕ, bexp₀ ≤ bexp →
  ∀ ε : ℝ, 0 < ε →
  ∃ K : RDConst, K.Ok ∧
  ∀ (ξ : ℝ) (κ c : ℚ) (B : ℕ) (CH CQ Ccap : ℝ) (r₁ : ℕ),
    ReadoutAdm d K rb ξ κ c B CH CQ Ccap r₁ → 1 ≤ CH → 1 ≤ CQ →
  ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (Dp : V → ℚ) (n t : ℕ)
    (s T : ℝ), 0 < s → s < 1 / 2 → P.S.card ≤ n → Adm (Fintype.card V) n →
    P.DampSandwich (fun v => (Dp v : ℝ)) n → 0 ≤ T → 1 ≤ t →
    ∃ 𝓜 : RDModel2 P Qd t (cutL CH n s) (cutL CQ n s) r₁ κ c B,
      RDHyps2 hd 𝓜 K ε ξ Ccap (fun v => (Dp v : ℝ)) rb bexp n s T R

/-- **`CoefReadOn` on the nonempty paths** (`AHM2v2Defs.lean:70` with the clause `1 ≤ t` after the damping
sandwich). -/
def CoefReadOnPos (d : ℕ) (hd : 2 ≤ d) {m : ℕ} (Qd : Quadrature d m) (R : ℕ) (Adm : ℕ → ℕ → Prop) :
    Prop :=
  ∃ rb₀ : ℕ, ∀ rb : ℕ, rb₀ ≤ rb → ∃ bexp₀ : ℕ, ∀ bexp : ℕ, bexp₀ ≤ bexp →
  ∀ (CT Cd D₀ : ℝ),
    ∃ (κ c : ℚ) (B : ℕ) (aA2 CH CQ : ℝ) (r₁ : ℕ) (C₁ : ℝ),
      (0 < κ ∧ κ < 1) ∧ (0 < c ∧ c * ((d : ℚ) + 1) * κ ≤ (d : ℚ) * (1 - κ)) ∧ 0 < aA2 ∧
      (κ : ℝ) * Real.exp aA2 < 1 ∧ ((d : ℝ) + 2) ^ 2 * Real.exp aA2 < B ∧ 0 ≤ C₁ ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (Dp : V → ℚ)
        (n t : ℕ) (s : ℝ), 0 < s → s < 1 / 2 → P.S.card ≤ n → Adm (Fintype.card V) n →
        P.DampSandwich (fun v => (Dp v : ℝ)) n → 1 ≤ t →
        ∀ T : ℝ, 0 ≤ T → T ≤ CT * scaleL n s →
        ∀ α : ℕ × ℕ × ℕ, ((α.1 + α.2.1 + α.2.2 : ℕ) : ℝ) ≤ Cd * scaleL n s →
          ∃ f : Fn d,
            InGaugeT P (readTable P (cutL CH n s) κ c B (cutL CQ n s) r₁) (gaugeExp C₁ n s) f ∧
            (P.toTree hd).levelNormSq (fun tt w =>
                f tt w - coefFn P Qd R (fun v => (Dp v : ℝ)) rb bexp n T α tt w) t ≤
              Real.exp (-D₀ * scaleL n s) ^ 2

/-- **The paired form on the nonempty paths** (`RQ1Bridgev2q.lean:48` with `ReadoutHyp2OnPos`). -/
def V6ReadoutHyp2OnqPos (d : ℕ) (hd : 2 ≤ d) {m : ℕ} (Qd : Quadrature d m) (Adm : ℕ → ℕ → Prop) :
    Prop :=
  ∃ (cZ CZ : ℝ), 0 < cZ ∧ ∀ δ : ℝ, 0 < δ → ∃ R : ℕ, V6Atq d Qd cZ CZ δ R ∧ ReadoutHyp2OnPos d hd Qd R Adm

/-- **The readout export on the nonempty paths** (`ReadoutAsmDefs.lean` `HReadStmt` with `ReadoutHyp2OnPos`). -/
def HReadPosStmt (d : ℕ) (hd : 2 ≤ d) {m : ℕ} (Qd : Quadrature d m) : Prop :=
  ∃ R_rd : ℕ, ∀ R : ℕ, R_rd ≤ R → ReadoutHyp2OnPos d hd Qd R admCard

/-- Node `coefReadPos` (shape): the M2 v2 ledger theorem `coefReadOn_of_readout_v2` on the nonempty paths. -/
def NCoefReadPosStmt : Prop :=
  ∀ (d : ℕ) (hd : 2 ≤ d) {m : ℕ} (Qd : Quadrature d m) (R : ℕ) (Adm : ℕ → ℕ → Prop),
    ReadoutHyp2OnPos d hd Qd R Adm → CoefReadOnPos d hd Qd R Adm

/-- Node `coefReadT0` (shape): the empty path read by the scalar one (`pivots.md:111`). -/
def NCoefReadT0Stmt : Prop :=
  ∀ (d : ℕ) (hd : 2 ≤ d) {m : ℕ} (Qd : Quadrature d m) (R : ℕ) (Adm : ℕ → ℕ → Prop),
    CoefReadOnPos d hd Qd R Adm → CoefReadOn d hd Qd R Adm

/-- `ReadoutHyp2OnPos` is no stronger than `ReadoutHyp2On` (**proved**). -/
theorem readoutHyp2OnPos_of {d : ℕ} {hd : 2 ≤ d} {m : ℕ} {Qd : Quadrature d m} {R : ℕ}
    {Adm : ℕ → ℕ → Prop} (h : ReadoutHyp2On d hd Qd R Adm) : ReadoutHyp2OnPos d hd Qd R Adm := by
  obtain ⟨rb₀, h⟩ := h
  refine ⟨rb₀, fun rb hrb => ?_⟩
  obtain ⟨bexp₀, h⟩ := h rb hrb
  refine ⟨bexp₀, fun bexp hbexp ε hε => ?_⟩
  obtain ⟨K, hK, h⟩ := h bexp hbexp ε hε
  exact ⟨K, hK, fun ξ κ c B CH CQ Ccap r₁ hadm _ _ V _ _ P Dp n t s T hs hs2 hn hA hD hT _ =>
    h ξ κ c B CH CQ Ccap r₁ hadm V P Dp n t s T hs hs2 hn hA hD hT⟩

/-- `V6ReadoutHyp2OnqPos` is no stronger than `V6ReadoutHyp2Onq` (**proved**): every consumer re-pointed from the
latter to the former is a pure weakening of its hypothesis. -/
theorem v6ReadoutHyp2OnqPos_of {d : ℕ} {hd : 2 ≤ d} {m : ℕ} {Qd : Quadrature d m} {Adm : ℕ → ℕ → Prop}
    (h : V6ReadoutHyp2Onq d hd Qd Adm) : V6ReadoutHyp2OnqPos d hd Qd Adm := by
  obtain ⟨cZ, CZ, hcZ, h⟩ := h
  exact ⟨cZ, CZ, hcZ, fun δ hδ => (h δ hδ).imp fun R hR => ⟨hR.1, readoutHyp2OnPos_of hR.2⟩⟩

end CritFPTAS.ShortShared4
