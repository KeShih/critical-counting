import CritFPTAS.ReadoutAsmDefs
import CritFPTAS.RD4V4Defs
import CritFPTAS.KID4Defs
import CritFPTAS.SCB25V4Defs
import CritFPTAS.ahm2bN_rd5_identity

/-!
# READOUT-ASM on D6 v4: definitions, the frozen upstream v4 interfaces, owner Props (`ReadoutAsm4Defs`)

Line READOUT-ASM, version 4 (key `readoutasm4`, freeze v1); design report `reports/READOUTASM4-design.md`.  This
is the re-pointing of `ReadoutAsmDefs` (v3, `reports/COMP-READOUTASM.md`) to D6 v4 (`SCPhi4Valid`,
`reports/SCPHI4-design.md`; decision `GAPS.md` 2026-12-25 ~14:00, option (d) of `reports/COMP-T14.md`, FIX-4 =
variant Z3) through the **frozen** v4 lines RD4 v4 (`RD4V4Defs`, frozen `rd44`), K-ID v4 (`KID4Defs`, frozen
`kid4`) and SC-B25 v4 (`SCB25V4Defs`, frozen `scb25v4`).  **Sorry-free**: definitions, `Prop`-valued statements
and proved glue.  The sorry nodes are in `ReadoutAsm4Nodes.lean`, the targets in `ReadoutAsm4.lean`.  No
existing module is edited; the generic parts of v3 are reused by import (field bodies, T7 shapes, the split
combinator, `Par`, `Instc`, `withHc`, `HalfAt`, `HReadStmt`).

## Why a v4 line (COMP-T14 §0, §6.5)
On D6 v3 no instantiation of `RD4L.model4` satisfies `AH.RDHyps2` (`CompT14.model4_not_rdHyps2`) and v3
`ConcreteB` is unsatisfiable (`CompT14.kidHyps_fail_on_path`).  Here the model is RD4 v4's `RD4V4.model4` (Φ v4:
`mkIn4Pi`, `univ4`, `pieceSet4`, `PValidR4`, …).  Under Z3 the empty path is handled by D6 v4's sentinel wall
(`Z3Gen`, `Z3Val`) inside K-ID v4's `KID4RDHyps2Stmt`, so there is **no short half** (`tS = 0`).  The short half
survives only in the shared-constant form `ShortShared4` (variant Z1).

## Contents
* §1 the frozen upstream v4 interfaces: `KBDPhi4Iface` (the type of the frozen skeleton target
  `SCB25.target_kbd_phi4`, verbatim; `SCB25V4Nodes.lean` is a skeleton and is not imported), the RD12 record
  clause `RecHom4` (v4 form of `RD12L.BridgeRD4.RecHom`) and its proved bridge to `r18hom`.
* §2 the family `Fam4` (`Inst4`, `Fam4.model` = `RD4V4.model4` at `ext := SC.KID.extFull`, `Π = SCB25.piBare`),
  `ParAdm4`, `InstOK4`, the atoms `CertVanishV4`, `CiPCent4`, the owner Props `ConcreteA4`–`ConcreteD4`.
* §3 the long-half constants `Klong4`, `LongHalf4` (on the V41-7 window, `HalfAt4`), the shared-constant short
  half `ShortShared4` (retired), and proved
  glue (`hitsucc`, `locl`, `qdeg`, `measVals` at the v4 model; `phiB25V4_withHc`; `piBare_eq_zero`).

## Root patch V41-7 (`reports/V41ROOT-design.md`)
`ParAdm4` carries the window floor `1 ≤ CH`, `1 ≤ CQ`, so every admissible instance has `Qlen ≥ 1`
(`qlen_one_le_of_instOK4`); `LongHalf4` is stated on that window (`HalfAt4`); `hRead_of_shared` is removed.

## Named hypotheses introduced here (LOCAL_WORKFLOW §2.6)
* `KBDPhi4Iface d` — verbatim copy of the type of the frozen `SCB25.target_kbd_phi4` (frozen `scb25v4`).
* Owner Props on the family: `ConcreteA4` (PHI-INST v4, with the FIX-4 clause `Z3Gen ∧ Z3Val ∧ 1 ≤ degZ` at
  `t = 0`), `ConcreteB4` (K-ID-EXPAND v4, `KIDHyps4` at `t ≥ 1`), `ConcreteC4` (K-BD-VALS v4, `KBDValsAt4`),
  `ConcreteD4` (STOPS-READ-INST v4).  Atoms: `CertVanishV4`, `CiPCent4`, `RecHom4` (owner ConcreteA).
* `ShortShared4` (variant Z1 only; `shortShared4_zero` at `tS = 0`).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.ReadoutAsm4

open Finset MeasureTheory CritFPTAS.SC.Phi CritFPTAS.AH CritFPTAS.ReadoutAsm

/-! ## 1. The frozen upstream v4 interfaces (LOCAL_WORKFLOW §4c) -/

/-- **`SCB25.target_kbd_phi4`** (frozen `scb25v4/SCB25V4Nodes.lean:285`, sha256 `6281bdb7…`), its type verbatim
at `d` (that module is the SC-B25 v4 skeleton, so it is not importable; v3: `ReadoutAsm.KBDPhi3Iface`). -/
def KBDPhi4Iface (d : ℕ) : Prop :=
  ∀ (hd : 2 ≤ d) (K : PhiConst2), K.Ok → 1 ≤ K.g → SCB25.B26IfaceStmt d → SCTies.H60Stmt →
    SCB25.W9WitnessIface → SCB25.KIDPhiDirectStmt4 →
    ∀ (Src : SCB25.KBDSrc), Src.Ok d → ∀ (rad : SCB25.KBDTol → ℝ × ℝ × ℝ),
    (∀ τ : SCB25.KBDTol, τ.Pos → 0 < (rad τ).1 ∧ 0 < (rad τ).2.1 ∧ 0 < (rad τ).2.2) →
    ∃ CB : ℝ, 1 ≤ CB ∧ ∃ ρu ν rv : ℝ, 0 < ρu ∧ 0 < ν ∧ 0 < rv ∧
      ∀ {V : Type} [Fintype V] [DecidableEq V] {m : ℕ} (P : DirectedProblem V d)
        (Qd : AH.Quadrature d m) (Dp : V → ℝ), (∀ v, 0 ≤ Dp v ∧ Dp v ≤ 1) →
        ∀ (rb bexp n t : ℕ) (T : ℝ), 0 ≤ T →
        ∀ {Tag : Type} [Fintype Tag] [DecidableEq Tag] (X : Hid3.HidIdx3 V d)
          (hℓ : ∀ a, 1 ≤ Hid2.ℓA X.toV2 a) (Gn : UnivGen d)
          (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V),
          AH.admCard (Fintype.card V) n →
          SCB25.KBDValsAt4 K P Qd n T X Gn Vl Src rad →
          (∀ (w : Word d t) (ρ' : Fin t → Fin m), (P.bareRun w).isSome = true →
            SCB25.Z12CodeAtBare4 K P X.toV2 (Vl.toVals2 P.G) (w, ρ') (univ4 K Gn t)) →
          (∀ (w : Word d t) (ρ' : Fin t → Fin m) (u : Fin 3 → ℂ) (z v : ℂ), Integrable (fun η =>
            ∑ a : (mkIn4Pi K P X Gn Vl (SCB25.piBare P)).toIn2.A20H K,
              ((mkIn4Pi K P X Gn Vl (SCB25.piBare P)).toIn2.a20Law K a : ℂ) *
                MvPolynomial.aeval (PhiIn.evalAt u z v)
                  ((mkIn4Pi K P X Gn Vl (SCB25.piBare P)).phiPoly K t (w, ρ') η a v))
            (X.muPhi3 K P)) →
          ∀ CB' : ℝ, CB ≤ CB' →
            SCB25.KBDBody hd P Qd (SCB25.phiB25V4 K P X Gn Vl Dp rb bexp n T) ρu ν rv CB' n T

/-- Φ v4 does not read `Hc` (definitional; v3 `ReadoutAsm.phiB25V3_withHc`). -/
theorem phiB25V4_withHc {V : Type} [Fintype V] [DecidableEq V] {d m t : ℕ} {Tag : Type} [Fintype Tag]
    [DecidableEq Tag] (K : PhiConst2) (h : ℕ) (P : DirectedProblem V d) (X : Hid3.HidIdx3 V d)
    (Gn : UnivGen d) (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V) (Dp : V → ℝ) (rb bexp n : ℕ)
    (T : ℝ) :
    SCB25.phiB25V4 (withHc K h) P X Gn Vl Dp rb bexp n T = SCB25.phiB25V4 K P X Gn Vl Dp rb bexp n T :=
  rfl

/-- RD4 v4's bundle is D6's `mkIn4Pi` at `Π = SCB25.piBare` (`rfl`; `RD4V4Defs.lean:60`). -/
theorem in4_eq {V : Type} [Fintype V] [DecidableEq V] {d m t : ℕ} {Tag : Type} [Fintype Tag]
    [DecidableEq Tag] (K : PhiConst2) (P : DirectedProblem V d) (X : Hid3.HidIdx3 V d)
    (Gn : UnivGen d) (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V) :
    RD4V4.In4 K P X Gn Vl = mkIn4Pi K P X Gn Vl (SCB25.piBare P) := rfl

/-- At `t = 0` the bare permanent set is `{0}` (**proved**, from d6phi4 `permBare_zero`; the third clause of
K-ID v4's `KID4T0Conv` at `Π = SCB25.piBare`). -/
theorem piBare_eq_zero {V : Type} [Fintype V] [DecidableEq V] {d t : ℕ} (P : DirectedProblem V d)
    (ht : t = 0) (w : Word d t) : SCB25.piBare P w = {0} := by
  subst ht
  exact permBare_zero P w

section Hom

variable {V : Type} [Fintype V] [DecidableEq V] {d m : ℕ} (P : DirectedProblem V d) (t : ℕ)
  {Tag : Type} [Fintype Tag] [DecidableEq Tag] (K : PhiConst2) (X : Hid3.HidIdx3 V d)
  (Gn : UnivGen d) (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V)

open Classical in
/-- **RecHom v4** (`RD12LBridgeRD4.lean:31` on RD4 v4's `nameRecR4`; owner RD4 / D6-UNIV, delivered by
ConcreteA): the records of a name have its `u`-degree and auxiliary power `0` (`readout.md:7, 33`). -/
def RecHom4 : Prop :=
  ∀ n : RD4V4.NmT K P X Gn Vl,
    ∀ I ∈ ((RD4V4.In4 K P X Gn Vl).nameRecR4 K t).filter (fun I => I.key K = n.1),
      I.base.udeg.1 + I.base.udeg.2.1 + I.base.udeg.2.2 = n.1.shape.1 ∧ I.base.aux = 0

end Hom

/-! ## 2. The concrete family v4 and the owner Props -/

/-- **The concrete objects at one instance, v4** (`ReadoutAsmDefs.lean:562` with the RD4 v4 types). -/
structure Inst4 {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} (m : ℕ) (K2 : PhiConst2)
    (P : DirectedProblem V d) (t H Qlen r₁ : ℕ) (κ c : ℚ) (B : ℕ) where
  Hc : ℕ
  Tag : Type
  [fTag : Fintype Tag]
  [dTag : DecidableEq Tag]
  X : Hid3.HidIdx3 V d
  Gn : UnivGen d
  Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V
  Ci : RD4L.ImpCoef d m (Hid2.Hid0 X.toV2)
  certEv : Word d t × (Fin t → Fin m) → Hid2.Hid (withHc K2 Hc) X.toV2 → ℕ → ℕ → Prop
  rq : Word d t → (Fin t → Fin m) → RD4L.HdT (withHc K2 Hc) X (Tag := Tag) →
    RD4L.ReqDatum (Finset (RD4V4.PcT (withHc K2 Hc) P X Gn Vl) ×
      Finset (RD4V4.NmT (withHc K2 Hc) P X Gn Vl)) t Qlen d
  R7 : RD4L.D7Rest m P t H Qlen r₁ κ c B (Hid2.Hid0 X.toV2) (RD4L.HdT (withHc K2 Hc) X (Tag := Tag))
    (RD4V4.NmT (withHc K2 Hc) P X Gn Vl) (wK (RD4V4.N4 (withHc K2 Hc) P X Gn Vl))
  prob : IsProbabilityMeasure (RD4V4.muH4 (withHc K2 Hc) P X Gn Vl)
  /-- RD13 (`RD13LDefs.lean:361`): status space, environment, forecast data -/
  Sp13 : Type
  St13 : Type
  ι13 : Type
  [fSp13 : Fintype Sp13]
  μ13 : Sp13 → ℝ
  sp13 : RD4L.HdT (withHc K2 Hc) X (Tag := Tag) → Sp13
  env13 : RD4L.HdT (withHc K2 Hc) X (Tag := Tag) → St13
  D13 : RD13L.FcData d t Sp13 St13 ι13
  /-- RD14 (`RD14LDefs.lean:210`): spin and status maps, laws, certificate event sets -/
  Sp14 : Type
  St14 : Type
  [fSp14 : Fintype Sp14]
  σ14 : RD4L.HdT (withHc K2 Hc) X (Tag := Tag) → Sp14
  τ14 : RD4L.HdT (withHc K2 Hc) X (Tag := Tag) → St14
  μ14 : St14 → Sp14 → ℝ
  EG : Word d t → Finset (ℕ × ℕ)
  ES : Word d t → Sp14 → St14 → Finset (ℕ × ℕ)

attribute [instance] Inst4.fTag Inst4.dTag Inst4.prob Inst4.fSp13 Inst4.fSp14

section InstModel

variable {V : Type} [Fintype V] [DecidableEq V] {d m : ℕ} {K2 : PhiConst2} {P : DirectedProblem V d}
  {t H Qlen r₁ : ℕ} {κ c : ℚ} {B : ℕ}

/-- The per-instance D6 constants `withHc K2 Hc`. -/
abbrev Inst4.K (I : Inst4 m K2 P t H Qlen r₁ κ c B) : PhiConst2 := withHc K2 I.Hc

/-- **The readout model of the instance, v4**: RD4 v4's `RD4V4.model4` (`RD4V4Defs.lean:195`) at the instance
data. -/
def Inst4.model (I : Inst4 m K2 P t H Qlen r₁ κ c B) (Qd : Quadrature d m) (ext : Word d t → ℝ)
    (cap : ℕ) : RDModel2 P Qd t H Qlen r₁ κ c B :=
  RD4V4.model4 P Qd t H Qlen r₁ κ c B I.K I.X I.Gn I.Vl ext I.certEv I.Ci cap I.rq I.R7

end InstModel

/-- **The concrete family v4** (`ReadoutAsmDefs.lean:618` with `Inst4`): the owners' constants, fixed before
every instance, and the objects at every instance. -/
structure Fam4 (d : ℕ) {m : ℕ} (Qd : Quadrature d m) where
  /-- ConcreteA: the D6 constants (all fields but `Hc` are read before the instance) -/
  K2 : PhiConst2
  /-- ConcreteA: the holomorphy radius of the values (`RD4V4Defs.lean:238`) -/
  rHol : ℝ
  /-- ConcreteA: the forecast bounds (`readout.md:45, 72`) -/
  Wmax : ℝ
  Bmax : ℝ
  /-- ConcreteA: the RD12 pricing constants at loss `ε` (`RD12LFinal.lean:142`) -/
  CW : ℝ → ℝ
  ηW : ℝ → ℝ
  Cpr : ℝ → ℝ
  CU : ℝ → ℝ
  ε₁ : ℝ → ℝ
  εA : ℝ → ℝ
  Ctag : ℝ → ℝ
  εZ : ℝ → ℝ
  Cside : ℝ → ℝ
  p12 : ℝ → ℕ
  /-- ConcreteC: the K-BD source constants and radii map (`SCB25KDefs.lean:389`, `SCB25V4Defs.lean:410`) -/
  Src : SCB25.KBDSrc
  rad : SCB25.KBDTol → ℝ × ℝ × ℝ
  /-- ConcreteD: RD13 constants (`RD13LDefs.lean:361`) -/
  Z13 : SCTransport.PathFam
  κ13 : ℝ
  CW13 : ℝ
  CBs13 : ℝ
  Bdum13 : ℝ
  c17 : ℝ → ℝ
  C17 : ℝ → ℝ
  /-- ConcreteD: RD14 constants (`RD14LDefs.lean:210`) -/
  Z14 : SCTransport.PathFam
  Cs14 : ℕ
  Ch14 : ℕ
  Dn14 : ℕ
  Cg14 : ℝ
  C18 : ℝ
  /-- ConcreteD: D7-Q constants (`AHRDModel.lean:394`) -/
  Creq : ℕ
  Cball : ℕ
  rvFix : ℝ
  ru : ℕ → ℝ
  rz : ℕ → ℝ
  rvv : ℕ → ℝ
  re : ℕ → ℝ
  CQs : ℕ → ℝ → ℝ
  /-- the thresholds of window, damping radius and exponent from which the instance inputs hold -/
  R₀ : ℕ
  rb₀ : ℕ
  bexp₀ : ℕ → ℕ
  /-- the concrete objects at every instance -/
  inst : (p : Par) → (x : Instc d) →
    Inst4 m K2 x.P x.t (cutL p.CH x.n x.s) (cutL p.CQ x.n x.s) p.r₁ p.κ p.c p.B

section FamDefs

variable {d m : ℕ} {Qd : Quadrature d m} (F : Fam4 d Qd)

/-- **The model of one call, v4**: `RD4V4.model4` at `ext := SC.KID.extFull`, `cap := cutL Ccap n s`. -/
def Fam4.model (p : Par) (x : Instc d) :
    RDModel2 x.P Qd x.t (cutL p.CH x.n x.s) (cutL p.CQ x.n x.s) p.r₁ p.κ p.c p.B :=
  (F.inst p x).model Qd (SC.KID.extFull x.P x.Dr p.rb p.bexp x.n x.T x.t) (cutL p.Ccap x.n x.s)

/-- The readout parameters admissible for the family's constants (`ReadoutAsmDefs.lean:683` on `Fam4`), with the
window floor `1 ≤ CH`, `1 ≤ CQ` (V41-7, `reports/V41ROOT-design.md`): the first block is `ReadoutAdm` at
`Klong4 F …` verbatim; the floor excludes `Qlen = cutL CQ n s = 0` (R-Q0, R-Q0′; `qlen_one_le_of_instOK4`). -/
def ParAdm4 (p : Par) : Prop :=
  (0 < p.ξ ∧ p.ξ < 1 ∧ (0 < p.κ ∧ p.κ < 1) ∧ (0 < p.c ∧ p.c * ((d : ℚ) + 1) * p.κ ≤ (d : ℚ) * (1 - p.κ)) ∧
    2 * (d + 2) ≤ p.B ∧ 0 ≤ p.CH ∧ (F.Creq : ℝ) * p.CH ≤ p.CQ ∧
    ((F.K2.Caux : ℝ) + 1) * p.CH ≤ p.Ccap ∧ p.rb + 2 + F.Cball ≤ p.r₁) ∧
  1 ≤ p.CH ∧ 1 ≤ p.CQ

/-- **Non-vacuity of the parameter window** (`ReadoutAsmDefs.lean:690`, **proved**; V41-7: `CH = 1`,
`CQ = Creq + 1`, `Ccap = Caux + 1`). -/
theorem parAdm4_witness (hd : 1 ≤ d) (R rb bexp : ℕ) (ε : ℝ) :
    ParAdm4 F ⟨R, rb, bexp, ε, 1 / 2, 1 / 2, 1 / 2, 2 * (d + 2), 1, (F.Creq : ℝ) + 1, (F.K2.Caux : ℝ) + 1,
      rb + 2 + F.Cball⟩ := by
  have hd' : (1 : ℚ) ≤ d := by exact_mod_cast hd
  refine ⟨⟨by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, ?_⟩, le_rfl, zero_le_one,
    by simp, by simp, le_rfl⟩, le_rfl, ?_⟩
  · dsimp only
    nlinarith
  · dsimp only
    have : (0 : ℝ) ≤ F.Creq := Nat.cast_nonneg _
    linarith

/-- **The instance clauses** (`ReadoutAsmDefs.lean:700` on `Fam4`): window, damping and loss thresholds,
admissible parameters, the instance hypotheses of `ReadoutHyp2On`, and `tS ≤ t` (under Z3 `tS = 0`). -/
def InstOK4 (tS : ℕ) (p : Par) (x : Instc d) : Prop :=
  F.R₀ ≤ p.R ∧ F.rb₀ ≤ p.rb ∧ F.bexp₀ p.rb ≤ p.bexp ∧ 0 < p.ε ∧ ParAdm4 F p ∧
    0 < x.s ∧ x.s < 1 / 2 ∧ x.P.S.card ≤ x.n ∧ admCard (Fintype.card x.V) x.n ∧
    x.P.DampSandwich x.Dr x.n ∧ 0 ≤ x.T ∧ tS ≤ x.t

/-- **V41-7: every admissible instance has `Qlen ≥ 1` and `H ≥ 1`** (**proved**): `1 ≤ CQ`, `1 ≤ CH` and
`scaleL n s ≥ 1` give `cutL CQ n s ≥ 1`, `cutL CH n s ≥ 1`.  So the tuple `CH = CQ = 0` of R-Q0 / R-Q0′ is
outside the window. -/
theorem qlen_one_le_of_instOK4 {tS : ℕ} {p : Par} {x : Instc d} (h : InstOK4 F tS p x) :
    1 ≤ cutL p.CQ x.n x.s ∧ 1 ≤ cutL p.CH x.n x.s := by
  obtain ⟨-, -, -, -, ⟨-, hCH, hCQ⟩, hs0, hs1, -⟩ := h
  have hL : 1 ≤ scaleL x.n x.s := AH.one_le_scaleL hs0 hs1
  constructor
  · unfold cutL
    exact Nat.one_le_iff_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (Nat.ceil_pos.mpr (by nlinarith)))
  · unfold cutL
    exact Nat.one_le_iff_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (Nat.ceil_pos.mpr (by nlinarith)))

/-- The RD12 pricing side conditions at loss `ε` (`ReadoutAsmDefs.lean:742` on `Fam4`). -/
def RD12ConstOK4 (ε : ℝ) : Prop :=
  1 ≤ F.CW ε ∧ 1 ≤ F.Cpr ε ∧ 0 ≤ F.CU ε ∧ 0 ≤ F.εA ε ∧ 0 ≤ F.εZ ε ∧ 0 ≤ F.Cside ε ∧
    F.ηW ε + ε / 4 ≤ ε ∧ F.ε₁ ε + ε / 4 ≤ ε ∧ F.εA ε * F.Ctag ε ≤ ε / 2

end FamDefs

section Atoms

variable {V : Type} [Fintype V] [DecidableEq V] {d m t : ℕ} {Tag : Type} [Fintype Tag]
  [DecidableEq Tag] (K : PhiConst2) (P : DirectedProblem V d) (X : Hid3.HidIdx3 V d)
  (Gn : UnivGen d) (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V)

/-- **CERT, vanishing half, v4** (`ReadoutAsmDefs.lean:715` on RD4 v4's `pieceSet4`): a record with a
record-forcing feature whose value does not vanish identically is certified (every v4 wall has the feature
`.wall`, `SCPhiRead.lean:129`). -/
def CertVanishV4 (certEv : Word d t × (Fin t → Fin m) → Hid2.Hid K X.toV2 → ℕ → ℕ → Prop) : Prop :=
  ∀ p I η, I ∈ (RD4V4.In4 K P X Gn Vl).pieceSet4 K t → I.base.features ≠ [] →
    (∃ v, (RD4V4.In4 K P X Gn Vl).toIn2.val p I η v ≠ 0) → I.base.Certified certEv p η

open Classical in
/-- **P1 centring of the class-P static coefficients, v4** (`ReadoutAsmDefs.lean:722` on `nameRecR4`). -/
def CiPCent4 (H : ℕ) (Qd : Quadrature d m) (Ci : RD4L.ImpCoef d m (Hid2.Hid0 X.toV2)) : Prop :=
  ∀ (n : RD4V4.NmT K P X Gn Vl) (a : SchedInterval (t + 1) H), n.1.schedIv t H = some a →
    n.1.kind = NK.P →
    ∀ I ∈ ((RD4V4.In4 K P X Gn Vl).nameRecR4 K t).filter (fun I => I.key K = n.1),
    ∀ (w : Word d t) (ρ : Fin t → Fin m) (η0 : Hid2.Hid0 X.toV2),
      ∑ w' : Word d t, ∑ ρ' : Fin t → Fin m,
        (if (∀ τ : ℕ, slotChron w τ = slotChron w' τ) ∧
            (∀ k : Fin t, (k : ℕ) ∉ a.times → letterAt w k = letterAt w' k ∧
              ρ (Fin.rev k) = ρ' (Fin.rev k))
          then ((∏ k ∈ univ.filter (fun k : Fin t => (k : ℕ) ∈ a.times),
            (d : ℝ) * genLaw Qd (letterAt w' k) (ρ' (Fin.rev k)) : ℝ) : ℂ) else 0) *
          Ci.at w' ρ' η0 I n.1 = 0

end Atoms

section Owners

variable {d m : ℕ} {Qd : Quadrature d m} (F : Fam4 d Qd)

/-- **ConcreteA v4 (PHI-INST)**: the D6 v4 bundle facts of every admissible instance with `tS ≤ t`
(`ReadoutAsmDefs.lean:747` re-pointed to RD4 v4 / K-ID v4 / SC-B25 v4, same clause order), and the FIX-4 (Z3)
clause at `t = 0`: the generator meets `Z3Gen`, the values meet `Z3Val`, and the `z`-degree cap admits the
sentinel (cost `1`); with `piBare_eq_zero` this is K-ID v4's `KID4T0Conv`. -/
def ConcreteA4 (tS : ℕ) : Prop :=
  F.K2.Ok ∧ 0 ≤ F.Wmax ∧ 0 ≤ F.Bmax ∧ (∀ ε, 0 < ε → RD12ConstOK4 F ε) ∧
  ∀ (p : Par) (x : Instc d), InstOK4 F tS p x →
    (∀ a, 1 ≤ Hid2.ℓA (F.inst p x).X.toV2 a) ∧
    cutL p.CH x.n x.s ≤ (F.inst p x).Hc ∧
    RD4V4.UnivLocal (F.inst p x).K (F.inst p x).Gn x.t ∧
    RD4V4.ImpStatic (F.inst p x).K x.P (F.inst p x).X (F.inst p x).Gn (F.inst p x).Vl ∧
    (∃ M : ℝ, RD4V4.ValsHol (F.inst p x).K x.P (F.inst p x).X (F.inst p x).Gn (F.inst p x).Vl F.rHol M) ∧
    RD4L.ValsBdd x.P (F.inst p x).X (F.inst p x).Vl ∧
    RD4L.ValsMeas4 x.P (F.inst p x).X (F.inst p x).Vl ∧
    RD4V4.ImpSplitOK (F.inst p x).K x.P (F.inst p x).X (F.inst p x).Gn (F.inst p x).Vl (F.inst p x).Ci ∧
    RD4V4.ImpFacLocal (F.inst p x).K x.P (F.inst p x).X (F.inst p x).Gn (F.inst p x).Vl ∧
    CiPCent4 (F.inst p x).K x.P (F.inst p x).X (F.inst p x).Gn (F.inst p x).Vl (cutL p.CH x.n x.s) Qd
      (F.inst p x).Ci ∧
    RD12L.RepAll (F.model p x).base (F.CW p.ε) (F.ηW p.ε) (F.Cpr p.ε) (F.CU p.ε) (F.ε₁ p.ε)
      (F.εA p.ε) (F.Ctag p.ε) (F.εZ p.ε) (F.Cside p.ε) (F.p12 p.ε) ∧
    RecHom4 x.P x.t (F.inst p x).K (F.inst p x).X (F.inst p x).Gn (F.inst p x).Vl ∧
    (∀ (q : Word d x.t × (Fin x.t → Fin m)), ∀ v ∈ InterpLog.tube F.rvFix,
      SC.KID.Phi4DegBound (F.inst p x).K (RD4V4.In4 (F.inst p x).K x.P (F.inst p x).X (F.inst p x).Gn
        (F.inst p x).Vl) x.t (F.inst p x).R7.degU (F.inst p x).R7.degZ q v) ∧
    (∀ (w : Word d x.t) (ρ : Fin x.t → Fin m), x.P.live w →
      SC.KID.CpolyDegBound x.P Qd p.R (F.inst p x).R7.degU w ρ) ∧
    (∀ (w : Word d x.t) (ρ' : Fin x.t → Fin m), (x.P.bareRun w).isSome = true →
      SCB25.Z12CodeAtBare4 F.K2 x.P (F.inst p x).X.toV2 ((F.inst p x).Vl.toVals2 x.P.G) (w, ρ')
        (univ4 F.K2 (F.inst p x).Gn x.t)) ∧
    (∀ (w : Word d x.t) (ρ' : Fin x.t → Fin m) (u : Fin 3 → ℂ) (z v : ℂ), Integrable (fun η =>
      ∑ a : (mkIn4Pi F.K2 x.P (F.inst p x).X (F.inst p x).Gn (F.inst p x).Vl
          (SCB25.piBare x.P)).toIn2.A20H F.K2,
        ((mkIn4Pi F.K2 x.P (F.inst p x).X (F.inst p x).Gn (F.inst p x).Vl
          (SCB25.piBare x.P)).toIn2.a20Law F.K2 a : ℂ) *
          MvPolynomial.aeval (PhiIn.evalAt u z v)
            ((mkIn4Pi F.K2 x.P (F.inst p x).X (F.inst p x).Gn (F.inst p x).Vl
              (SCB25.piBare x.P)).phiPoly F.K2 x.t (w, ρ') η a v))
      ((F.inst p x).X.muPhi3 F.K2 x.P)) ∧
    CertVanishV4 (F.inst p x).K x.P (F.inst p x).X (F.inst p x).Gn (F.inst p x).Vl (F.inst p x).certEv ∧
    (∀ src ∈ (F.inst p x).Gn.orig, InitOK F.K2.g F.K2.c1WL src) ∧
    FieldFore (F.model p x) ∧ FieldEnvBd (F.model p x) F.Wmax ∧ FieldBslBd (F.model p x) F.Bmax ∧
    (x.t = 0 → ∀ hd0 : 0 < d, Z3Gen (F.inst p x).K (F.inst p x).Gn hd0 ∧
      Z3Val (mkIn4Pi (F.inst p x).K x.P (F.inst p x).X (F.inst p x).Gn (F.inst p x).Vl
        (SCB25.piBare x.P)) hd0 ∧
      1 ≤ (F.inst p x).R7.degZ)

/-- **ConcreteB v4 (KID-EXPAND)**: K-ID v4's `KIDHyps4` (`KID4Defs.lean:244`: `TechOK4`, `CoverOK4`,
K-ID-EXPAND) at every live path of every admissible instance with `tS ≤ t` and `1 ≤ t`, at `Π = SCB25.piBare`
(`ReadoutAsmDefs.lean:787` re-pointed; `t = 0` is FIX-4, carried by `ConcreteA4`). -/
def ConcreteB4 (tS : ℕ) : Prop :=
  ∀ (p : Par) (x : Instc d), InstOK4 F tS p x → 1 ≤ x.t →
    ∀ (w : Word d x.t) (ρ : Fin x.t → Fin m), x.P.live w →
      SC.KID.KIDHyps4 (F.inst p x).K x.P (F.inst p x).X (F.inst p x).Gn (F.inst p x).Vl
        (SCB25.piBare x.P) w ρ Qd p.R

/-- **ConcreteC v4 (K-BD-VALS)**: the K-BD source constants and SC-B25 v4's pin `KBDValsAt4`
(`SCB25V4Defs.lean:410`) at the fixed `K2` of every admissible instance with `tS ≤ t`
(`ReadoutAsmDefs.lean:795` re-pointed). -/
def ConcreteC4 (tS : ℕ) : Prop :=
  F.Src.Ok d ∧
  (∀ τ : SCB25.KBDTol, τ.Pos → 0 < (F.rad τ).1 ∧ 0 < (F.rad τ).2.1 ∧ 0 < (F.rad τ).2.2) ∧
  ∀ (p : Par) (x : Instc d), InstOK4 F tS p x →
    SCB25.KBDValsAt4 F.K2 x.P Qd x.n x.T (F.inst p x).X (F.inst p x).Gn (F.inst p x).Vl F.Src F.rad

/-- **ConcreteD v4 (STOPS-READ-INST)**: the D7-Q readout data, the RD13 forecast data and the RD14 request data
of every admissible instance with `tS ≤ t` (`ReadoutAsmDefs.lean:803` at the v4 model). -/
def ConcreteD4 (tS : ℕ) : Prop :=
  (SCTransport.IsPathCost d F.Z13 ∧ 0 < F.κ13 ∧ 0 < F.CW13 ∧ 0 < F.CBs13 ∧ 0 ≤ F.Bdum13 ∧
    (∀ b, 0 < b → 0 < F.c17 b) ∧ (∀ b, 0 < b → 0 ≤ F.C17 b)) ∧
  (SCTransport.IsPathCost d F.Z14 ∧ 0 ≤ F.Cg14 ∧ 0 ≤ F.C18) ∧
  0 < F.rvFix ∧ (∀ B, 0 < F.ru B ∧ 0 < F.rz B ∧ F.rz B ≤ 1 ∧ 0 < F.rvv B ∧ 0 < F.re B) ∧
  (∀ B C, 0 ≤ F.CQs B C) ∧
  ∀ (p : Par) (x : Instc d), InstOK4 F tS p x →
    IsOpen (F.inst p x).R7.dom ∧ InterpLog.tube F.rvFix ⊆ (F.inst p x).R7.dom ∧
    (F.inst p x).R7.dom ⊆ Metric.ball 0 F.rHol ∧
    (∀ w ρ η, RD4L.ReqDatumOK (cutL p.Ccap x.n x.s)
      (RD4V4.iss4 x.P x.t (F.inst p x).K (F.inst p x).X (F.inst p x).Gn (F.inst p x).Vl
        (F.inst p x).certEv w ρ η)
      (RD4V4.auxCl x.P x.t (F.inst p x).K (F.inst p x).X (F.inst p x).Gn (F.inst p x).Vl)
      ((F.inst p x).rq w ρ η)) ∧
    FieldOth (F.model p x) ∧
    FieldNormQ (F.model p x) F.ru F.rz F.rvv F.re F.CQs p.Ccap x.n x.s ∧
    FieldRealSD (F.model p x) p.ξ F.ru F.rz F.rvv F.re ∧
    FieldRealQ (F.model p x) F.ru F.rz F.rvv F.re ∧
    FieldMeasRest (F.model p x) p.ξ ∧
    ((∀ σ, 0 ≤ (F.inst p x).μ13 σ) ∧ ∑ σ, (F.inst p x).μ13 σ ≤ 1 ∧
      RD13L.RedrawDisint (F.model p x).base.μΦ (F.inst p x).μ13 (F.inst p x).sp13 (F.inst p x).env13 ∧
      (F.inst p x).D13.WDom x.P (F.inst p x).sp13 (F.inst p x).env13 (F.model p x).Wenv ∧
      (F.inst p x).D13.BDom x.P (F.inst p x).sp13 (F.inst p x).env13 (F.model p x).Bsl ∧
      (F.inst p x).D13.N16 x.P ∧ (F.inst p x).D13.WCover x.P F.CW13 ∧
      (F.inst p x).D13.BCover x.P F.CBs13 F.Bdum13 (Probe2A5.zWord x.P F.Z13) ∧
      Probe2A5.N17R3 x.P x.t (fun _ => (F.inst p x).μ13) (Probe2A5.zWord x.P F.Z13)
        ((F.inst p x).D13.score F.κ13) F.c17 F.C17 ∧
      (∀ w s' m', Measurable (fun η => (F.inst p x).D13.W w ((F.inst p x).sp13 η)
        ((F.inst p x).env13 η) s' m')) ∧
      (∀ w j x', Measurable (fun η => (F.inst p x).D13.Bs w ((F.inst p x).sp13 η)
        ((F.inst p x).env13 η) j x'))) ∧
    RD14L.R10Inputs ((F.model p x).base.toReqSys p.ξ) x.P (Probe2A5.zWord x.P F.Z14) F.Cs14 F.Ch14
      F.Dn14 F.Cg14 F.C18 (F.inst p x).σ14 (F.inst p x).τ14 (F.inst p x).μ14 (F.inst p x).EG
      (F.inst p x).ES

end Owners

/-! ## 3. The long-half constants, the shared-constant halves, and proved glue -/

/-- **The readout constants of the (single) long half** (`ReadoutAsmDefs.lean:846` on `Fam4`): K-BD radii and
constant (`rv` capped by `rvFix`), `Clen = c1WL + 2g + 4`, `Caux = K2.Caux`, the D7-Q constants of the family,
`Cε = rd12C` at `ε`, the RD13 and RD14 constants. -/
def Klong4 {d m : ℕ} {Qd : Quadrature d m} (F : Fam4 d Qd) (CB ρu ν rv : ℝ) (c19 C19 : ℝ → ℝ)
    (c26 C26 : ℝ) (B10 : ℝ → ℕ) (C10 : ℝ → ℕ → ℝ) (ε : ℝ) : RDConst where
  ρu := ρu
  ν := ν
  rv := min rv F.rvFix
  CB := CB
  Clen := F.K2.c1WL + 2 * F.K2.g + 4
  Caux := F.K2.Caux
  Creq := F.Creq
  Cball := F.Cball
  Wmax := F.Wmax
  Bmax := F.Bmax
  ru := F.ru
  rz := F.rz
  rvv := F.rvv
  re := F.re
  CQs := F.CQs
  Cε := RD12L.rd12C d (F.CW ε) (F.Cpr ε) (F.CU ε) (F.εZ ε) (F.Cside ε) (F.p12 ε) ε
  c19 := c19
  C19 := C19
  c26 := c26
  C26 := C26
  B10 := B10
  C10 := C10

/-- `ReadoutAdm` at `Klong4` with the window floor `1 ≤ CH`, `1 ≤ CQ` is `ParAdm4` (`rfl`-level; V41-7). -/
theorem parAdm4_of_readoutAdm {d m : ℕ} {Qd : Quadrature d m} (F : Fam4 d Qd) {CB ρu ν rv : ℝ}
    {c19 C19 : ℝ → ℝ} {c26 C26 : ℝ} {B10 : ℝ → ℕ} {C10 : ℝ → ℕ → ℝ} {ε : ℝ} (p : Par)
    (h : ReadoutAdm d (Klong4 F CB ρu ν rv c19 C19 c26 C26 B10 C10 ε) p.rb p.ξ p.κ p.c p.B p.CH p.CQ
      p.Ccap p.r₁) (hCH : 1 ≤ p.CH) (hCQ : 1 ≤ p.CQ) : ParAdm4 F p := ⟨h, hCH, hCQ⟩

section Shared

variable (d : ℕ) (hd : 2 ≤ d) {m : ℕ} (Qd : Quadrature d m)

/-- **`ReadoutAsm.HalfAt` on the V41-7 window** (`ReadoutAsmDefs.lean:166` with the clauses `1 ≤ CH`, `1 ≤ CQ`
after `ReadoutAdm`): the readout models asked for the admissible tuples of `ParAdm4` only. -/
def HalfAt4 (R : ℕ) (rb₀ : ℕ) (bexp₀ : ℕ → ℕ) (Kf : ℕ → ℕ → ℝ → RDConst) (sel : ℕ → Prop) : Prop :=
  ∀ rb : ℕ, rb₀ ≤ rb → ∀ bexp : ℕ, bexp₀ rb ≤ bexp → ∀ ε : ℝ, 0 < ε →
  ∀ (ξ : ℝ) (κ c : ℚ) (B : ℕ) (CH CQ Ccap : ℝ) (r₁ : ℕ),
    ReadoutAdm d (Kf rb bexp ε) rb ξ κ c B CH CQ Ccap r₁ → 1 ≤ CH → 1 ≤ CQ →
  ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (Dp : V → ℚ) (n t : ℕ)
    (s T : ℝ), 0 < s → s < 1 / 2 → P.S.card ≤ n → admCard (Fintype.card V) n →
    P.DampSandwich (fun v => (Dp v : ℝ)) n → 0 ≤ T → sel t →
    ∃ 𝓜 : RDModel2 P Qd t (cutL CH n s) (cutL CQ n s) r₁ κ c B,
      RDHyps2 hd 𝓜 (Kf rb bexp ε) ε ξ Ccap (fun v => (Dp v : ℝ)) rb bexp n s T R

/-- **The long half, shared-constant form**: constants `(CB, ρu, ν, rv, c19, C19, c26, C26, B10, C10)` with
`Klong4 … ε` admissible at every loss, such that for every window `R ≥ F.R₀` every admissible instance with
`tS ≤ t` has a readout model at `rb₀ = F.rb₀`, `bexp₀ = F.bexp₀` and the **single** `K = Klong4 … ε`
(no monotonicity of `RDConst` is used). -/
def LongHalf4 (F : Fam4 d Qd) (tS : ℕ) : Prop :=
  ∃ (CB ρu ν rv : ℝ) (c19 C19 : ℝ → ℝ) (c26 C26 : ℝ) (B10 : ℝ → ℕ) (C10 : ℝ → ℕ → ℝ),
    (∀ ε, 0 < ε → (Klong4 F CB ρu ν rv c19 C19 c26 C26 B10 C10 ε).Ok) ∧
    ∀ R, F.R₀ ≤ R → HalfAt4 d hd Qd R F.rb₀ F.bexp₀
      (fun _ _ ε => Klong4 F CB ρu ν rv c19 C19 c26 C26 B10 C10 ε) (fun t => tS ≤ t)

/-- **The short half at the long half's constants** (variant Z1 only; under Z3 `tS = 0`): for every admissible
choice of the long-half constants (they are produced by existentials of the K-BD, RD13 and RD14 interfaces),
the instances with `t < tS` have a readout model at the **same** `rb₀`, `bexp₀`, `K` (COMPOSITION-PLAN T14
goal 3: `RDConst` is not monotone, one `K` serves both halves). -/
def ShortShared4 (F : Fam4 d Qd) (tS : ℕ) : Prop :=
  ∀ (CB ρu ν rv : ℝ) (c19 C19 : ℝ → ℝ) (c26 C26 : ℝ) (B10 : ℝ → ℕ) (C10 : ℝ → ℕ → ℝ),
    (∀ ε, 0 < ε → (Klong4 F CB ρu ν rv c19 C19 c26 C26 B10 C10 ε).Ok) →
    ∀ R, F.R₀ ≤ R → HalfAt d hd Qd R F.rb₀ F.bexp₀
      (fun _ _ ε => Klong4 F CB ρu ν rv c19 C19 c26 C26 B10 C10 ε) (fun t => t < tS)

/-- The shared short half is not contradictory: at `tS = 0` (variant Z3) it holds trivially (**proved**). -/
theorem shortShared4_zero (F : Fam4 d Qd) : ShortShared4 d hd Qd F 0 := by
  intro CB ρu ν rv c19 C19 c26 C26 B10 C10 _ R _ rb _ bexp _ ε _ ξ κ c B CH CQ Ccap r₁ _ V _ _ P Dp n t
    s T _ _ _ _ _ _ ht
  exact absurd ht (Nat.not_lt_zero t)

/- V41-7: `hRead_of_shared` (long half + short half ⇒ `HReadStmt`) is removed.  `LongHalf4` now covers only the
window `1 ≤ CH`, `1 ≤ CQ` (`HalfAt4`), while `HReadStmt` quantifies over every `ReadoutAdm` tuple, so the split no
longer closes; the route it served (variant Z1/Z3 with `ShortShared4`) is retired (GAPS 2026-12-25 ~21:20, V41-1/2).
The repaired export is `ShortShared4.hReadPos_of_longHalf4` (`ShortShared4Defs.lean`). -/

end Shared

section Glue

variable {V : Type} [Fintype V] [DecidableEq V] {d m : ℕ} (P : DirectedProblem V d)
  (Qd : Quadrature d m) (t H Qlen r₁ : ℕ) (κ c : ℚ) (B : ℕ) {Tag : Type} [Fintype Tag]
  [DecidableEq Tag] (K : PhiConst2) (X : Hid3.HidIdx3 V d) (Gn : UnivGen d)
  (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V) [IsProbabilityMeasure (RD4V4.muH4 K P X Gn Vl)]
  (ext : Word d t → ℝ) (certEv : Word d t × (Fin t → Fin m) → Hid2.Hid K X.toV2 → ℕ → ℕ → Prop)
  (Ci : RD4L.ImpCoef d m (Hid2.Hid0 X.toV2)) (cap : ℕ)
  (rq : Word d t → (Fin t → Fin m) → RD4L.HdT K X (Tag := Tag) →
    RD4L.ReqDatum (Finset (RD4V4.PcT K P X Gn Vl) × Finset (RD4V4.NmT K P X Gn Vl)) t Qlen d)
  (R7 : RD4L.D7Rest m P t H Qlen r₁ κ c B (Hid2.Hid0 X.toV2) (RD4L.HdT K X (Tag := Tag))
    (RD4V4.NmT K P X Gn Vl) (wK (RD4V4.N4 K P X Gn Vl)))

/-- **`hitsucc` at the v4 model** (`ReadoutAsmDefs.lean:899`; root `D7Q.hitb_succ`, **proved**). -/
theorem hitsucc_model4v :
    FieldHitsucc (RD4V4.model4 P Qd t H Qlen r₁ κ c B K X Gn Vl ext certEv Ci cap rq R7) :=
  fun _ _ _ _ _ _ hx => D7Q.hitb_succ R7.succP hx

/-- **`locl` at the v4 model** (`ReadoutAsmDefs.lean:905`, **proved**): clauses 1–3 by typing, clauses 4–5
from RD4 v4's `FieldLocl45` (`RD4V4.TgtCoefLocl`). -/
theorem locl_model4v
    (h45 : RD4L.FieldLocl45 (RD4V4.model4 P Qd t H Qlen r₁ κ c B K X Gn Vl ext certEv Ci cap rq R7)) :
    FieldLocl (RD4V4.model4 P Qd t H Qlen r₁ κ c B K X Gn Vl ext certEv Ci cap rq R7) := by
  intro w w' ρ ρ' η
  refine ⟨fun hs n => ?_, fun hs s' m' => ?_, fun j hj x => ?_, (h45 w w' ρ ρ' η).1,
    (h45 w w' ρ ρ' η).2⟩
  · exact Vals2.Vals.fore_locl (Vl.toVals2 P.G) hs _ _
  · exact Vals2.Vals.wenv_locl (Vl.toVals2 P.G) hs _ _ _
  · exact Vals2.Vals.bsl_locl (Vl.toVals2 P.G) hj _ _

/-- **`RecHom4` gives `HomRep` for the v4 model** (`RD12LBridgeRD4.lean:39` re-proved on `RD4V4.coef4`,
**proved**). -/
theorem homRep_model4v (h : RecHom4 P t K X Gn Vl) :
    RD12L.HomRep (RD4V4.model4 P Qd t H Qlen r₁ κ c B K X Gn Vl ext certEv Ci cap rq R7).base := by
  classical
  intro w ρ η n
  refine ⟨IRec2 d, ((RD4V4.In4 K P X Gn Vl).nameRecR4 K t).filter (fun I => I.key K = n.1),
    fun I => PhiIn.sgnC I.base.sgn * (Ci.at w ρ (Hid2.drop K X.toV2 η.1) I n.1 *
      RD4L.z12Rec K P X Vl (w, ρ) I η.1) * (RD4V4.In4 K P X Gn Vl).toIn2.a20Fac K (w, ρ) I η.1 η.2,
    fun I => I.base.udeg, fun I => I.base.cost K.toV1, fun _ => 0, fun I => I.base.aux, ?_, ?_⟩
  · show RD4V4.coef4 K P X Gn Vl Ci w ρ η n = _
    unfold RD4V4.coef4
    refine sum_congr ?_ fun I _ => ?_
    · rfl
    · simp only [RD4V4.impMono, RD12L.d7Mono]
      ring
  · intro I hI
    obtain ⟨h1, h2⟩ := h n I hI
    exact ⟨h1, rfl, h2⟩

/-- **The field `r18hom` for the v4 model** (`RD12LBridgeRD4.lean:65` re-proved, **proved**). -/
theorem r18hom_model4v (h : RecHom4 P t K X Gn Vl) :
    RD12L.R18HomShape (RD4V4.model4 P Qd t H Qlen r₁ κ c B K X Gn Vl ext certEv Ci cap rq R7).base := by
  intro w ρ η n μ hμ
  obtain ⟨ι, s, cf, δ, cost, β, aux, hc, hk⟩ :=
    homRep_model4v P Qd t H Qlen r₁ κ c B K X Gn Vl ext certEv Ci cap rq R7 h w ρ η n
  rw [hc] at hμ
  exact RD12L.N.hom_sum_proof s cf δ cost β aux _ hk μ hμ

/-- **QDEG at the v4 model** (v3 node `qdeg_model4`, `ReadoutAsmNodes.lean`; **proved**): the request product
is truncated at auxiliary degree `cap = cutL Ccap n s` (root `rd5i_coeff_truncE`). -/
theorem qdeg_model4v (Ccap : ℝ) (n : ℕ) (s : ℝ) :
    FieldQdeg (RD4V4.model4 P Qd t H Qlen r₁ κ c B K X Gn Vl ext certEv Ci (cutL Ccap n s) rq R7)
      Ccap n s := by
  intro w ρ η h x μ hμ
  by_contra hc
  rw [MvPolynomial.mem_support_iff] at hμ
  apply hμ
  show AddMonoidAlgebra.coeff (RD4L.qbReq (cutL Ccap n s) B _ _ _ x) μ = 0
  unfold RD4L.qbReq
  rw [AH.N.rd5i_coeff_truncE, if_neg hc]

/-- `drop` is measurable (`RD4LN_phi_reg.lean:83`, a private lemma there; re-proved). -/
theorem measurable_drop4 : Measurable (Hid2.drop K X.toV2) := by
  unfold Hid2.drop
  exact measurable_fst.prodMk
    ((measurable_fst.comp measurable_snd).prodMk
      ((measurable_fst.comp (measurable_snd.comp measurable_snd)).prodMk
        (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))))

/-- **MEAS, envelopes and slot values, at the v4 model** (v3 node `measVals_model4`; **proved**): `Wenv`, `Bsl`
are the D6-VALS ones composed with `drop ∘ fst` (`SCPhi2Vals.lean:338` `ValsMeas`). -/
theorem measVals_model4v (hM : RD4L.ValsMeas4 P X Vl) :
    FieldMeasVals (RD4V4.model4 P Qd t H Qlen r₁ κ c B K X Gn Vl ext certEv Ci cap rq R7) := by
  have hdrop : Measurable (fun η : RD4L.HdT K X (Tag := Tag) => Hid2.drop K X.toV2 η.1) :=
    (measurable_drop4 K X).comp measurable_fst
  refine ⟨fun w s' m' => ?_, fun w j x => ?_⟩
  · exact (hM.1.2.2.2.1 (Vals2.slotAll w) s' m').comp hdrop
  · exact (hM.1.2.2.2.2.1 (Vals2.slotPre w j) x).comp hdrop

end Glue

end CritFPTAS.ReadoutAsm4
