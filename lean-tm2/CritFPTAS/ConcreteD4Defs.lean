import CritFPTAS.ConcreteDDefs
import CritFPTAS.ReadoutAsm4Defs

/-!
# ConcreteD v4 (STOPS-READ-INST on D6 v4): definitions and statement shapes (`ConcreteD4Defs`, sorry-free)

Line ConcreteD, version 4 (key `concreted4`); design report `reports/CONCRETED4-design.md`. Re-pointing of the
readout half of `ConcreteDDefs` (v3, `reports/CONCRETED-design.md`) to READOUT-ASM v4 (`ReadoutAsm4Defs`,
frozen `readoutasm4` v1): the model is RD4 v4's `RD4V4.model4`, the family is `ReadoutAsm4.Fam4`. The stops half
(`StopsRed`) is not re-pointed: no v4 consumer reads it (`Comp2.live_of_concrete4` takes `ConcreteD4` only).

## Why the target is the repaired Prop `ConcreteD4R`, not `ReadoutAsm4.ConcreteD4` (design report §0)
* **R-T0 (Lean, `ConcreteD4N_refute.lean`, `not_concreteA4_and_D4`):** for every `d ≥ 2` and every family,
  `¬ (ConcreteA4 F 0 ∧ ConcreteD4 F 0)`. At an admissible instance with `t = 0`, `ConcreteA4`'s FIX-4 clause and
  `CertVanishV4` make the sentinel cluster `({W₀}, ∅)` issued, while `ReqDatumOK` asks for a site in
  `Fin 0 × Fin 8`. So the `tS = 0` form is unsatisfiable; this design takes `1 ≤ tS` (variant Z1 of READOUT-ASM v4).
* **R-Q0 (Lean, v3 `ConcreteD.N.not_d7_exists` and v4 `ConcreteD4.N.concreteD4_req_Q0`):** `ParAdm4` admitted (before V41-7)
  `CH = CQ = 0` with any `Ccap ≥ 0`; then `Qlen = 0`, no label has length `≥ 1`, and `ReqDatumOK` forces every
  issued cluster above the cap — false for a permanent-forbiddance singleton. At `Qlen = 0` the empty label has
  law `1 = B⁰` (`reqMass d B 0 = 0`), so the request expansion still holds with it: `ReqDatumOK0` allows the empty
  label exactly when `Qlen = 0` (`ConcreteD4N_req_expand0.lean`: `req_expand0_proof`, `rd4_reqexp0`).

`ConcreteD4R F tS` is `ReadoutAsm4.ConcreteD4 F tS` verbatim with `RD4L.ReqDatumOK` replaced by `ReqDatumOK0`
(`concreteD4R_of_concreteD4`).  **Root patch V41-7** (`reports/V41ROOT-design.md`): `ParAdm4` now carries the window
floor `1 ≤ CH`, `1 ≤ CQ`, so `Qlen ≥ 1` at every admissible instance, R-Q0 is outside the window, and the converse
holds (`concreteD4_of_concreteD4R`, `concreteD4R_iff_concreteD4`); the node shape `D7Exists4Stmt` asks for the D7
data on that window only.

## Contents
* §1 `ReqDatumOK0`, `ConcreteD4R`, the bridge from the frozen Prop, the `ReqDatumOK0` witness at `1 ≤ t` (non-vacuity);
  the repaired request-expansion statements `NReqExpand0`, `TgtReqexp0`.
* §2 the v4 D7 data `D7Obj4`, `R7Of4`, the instance model `modelA4` (= `Fam4.model` by `rfl`), `D7Spec4`, `d7D4`.
* §3 the rows on v4: `EllOnS4` (the `P.S`-locality of the first retained level, found missing by the v3 `n17_rows`
  prover), `RepOK4 = RepOK ∧ EllOnS4`, `EnvDom4` (the model's `Wenv`/`Bsl` are the D6 values' envelopes, read
  directly), `PerLevelN18` (the tilted static-gate count (N18) at the rows, SC-LEVELS LV-N18), `RepSpec4`,
  `RowsIface4`, `repD4`.
* §4 `instOf4`, `famOf4 : Fam4`, the glue, `AFactsAt4`/`AFacts4`, the target shape `ReadoutTgt4R`.
* §5 the new node shapes; the reused v3 node shapes are `ConcreteD.*Stmt` (identical statements).

## Reused from v3 by import (unchanged)
`InstA`, `FamA` (identical to the A-part of `Fam4`), `RowCst`, `D7Cst`, `CstD`, `sp13`, `env13`, `μ13`, `μ14`,
`bbOf`, `EGD`, `datOf`, `RowRep`, `ofRows`, `RepOK`, `PerLevelN15`, `InstOKA`, `ParAdmD` (= `ParAdm4` at `famOf4`,
`Iff.rfl`). `RD4V4.muH4 = RD4L.muH4` by `rfl`, so v3's `InstA.prob` serves `RD4V4.model4`.

## Named hypotheses introduced here (LOCAL_WORKFLOW §2.6)
* `AFacts4 FA tS` — INTERFACE-PENDING (owner ConcreteA v4): the per-instance clauses of `ReadoutAsm4.ConcreteA4`
  that read neither the model nor a ConcreteD constant, verbatim, and `1 < rHol`.
* `RowsIface4 FA tS` — INTERFACE-PENDING coupling: v3 `RowsIface` with `RepOK4` (adds `EllOnS4`), `EnvDom4` and
  `PerLevelN18`. Owners by conjunct: the rows, `RepOK4`, `EnvDom4` — ConcreteA v4 (CA-1, D6-VALS);
  `PerLevelN15` — SC-LEVELS LV-N15 (`levels.md:227–240`); `PerLevelN18` — SC-LEVELS LV-N18 (`levels.md:259–263`,
  no producer). The two SC-LEVELS bounds sit inside the existential over the rows because the D6 rows are not yet
  a fixed Lean definition (design report §9, P6).
* `ReqDatumOK0`, `ConcreteD4R` — **proposed READOUT-ASM v4.1 repair** (design report §0, §6), not owner data.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.ConcreteD4

open Finset MeasureTheory CritFPTAS.SC.Phi CritFPTAS.AH
open CritFPTAS.ReadoutAsm (withHc Par Instc FieldOth FieldNormQ FieldRealSD FieldRealQ FieldMeasRest)
open CritFPTAS.ReadoutAsm4 (Fam4 Inst4 InstOK4 ParAdm4 CertVanishV4 CiPCent4 RecHom4)
open CritFPTAS.ConcreteD (InstA FamA RowCst D7Cst CstD HdA AtomA St13 sp13 env13 μ13 μ14 bbOf EGD
  StopsDat datOf RowRep ofRows RepOK PerLevelN15 InstOKA ParAdmD rowsL ellC)

/-! ## 1. The repaired request datum and the repaired owner Prop -/

section Req

variable {Cl : Type} [DecidableEq Cl] {t Qlen d : ℕ}

/-- **Well-formed request datum, repaired at `Qlen = 0`** (`RD4LDefs.lean:191` with clause 2 weakened): sites,
strings of length `≥ 1` **or** the empty string when no longer string exists (`Qlen = 0`; then the empty label
has law `1 = B⁰`, `AHReqTable.lean:567`), unencoded sets above the cap. -/
def ReqDatumOK0 (cap : ℕ) (iss : Finset Cl) (auxOf : Cl → ℕ) (R : RD4L.ReqDatum Cl t Qlen d) : Prop :=
  (∀ c ∈ iss, (R.site c).isSome) ∧
  (∀ j i S s, R.enc j i S = some s → 1 ≤ (s.1 : ℕ) ∨ Qlen = 0) ∧
  (∀ j i S, S ⊆ R.at iss j i → S.Nonempty → R.enc j i S = none → cap < ∑ c ∈ S, auxOf c)

theorem reqDatumOK0_of_reqDatumOK {cap : ℕ} {iss : Finset Cl} {auxOf : Cl → ℕ}
    {R : RD4L.ReqDatum Cl t Qlen d} (h : RD4L.ReqDatumOK cap iss auxOf R) :
    ReqDatumOK0 cap iss auxOf R :=
  ⟨h.1, fun j i S s hs => Or.inl (h.2.1 j i S s hs), h.2.2⟩

theorem reqDatumOK_of_reqDatumOK0 {cap : ℕ} {iss : Finset Cl} {auxOf : Cl → ℕ}
    {R : RD4L.ReqDatum Cl t Qlen d} (hQ : 1 ≤ Qlen) (h : ReqDatumOK0 cap iss auxOf R) :
    RD4L.ReqDatumOK cap iss auxOf R :=
  ⟨h.1, fun j i S s hs => (h.2.1 j i S s hs).resolve_right (by omega), h.2.2⟩

/-- **Non-vacuity of `ReqDatumOK0`** (LOCAL_WORKFLOW §2 rule 5): at `1 ≤ t` the constant datum (every cluster at
departure `0`, table `0`; every set encoded by the length-`min 1 Qlen` string `0…0`) is well formed. -/
def rqConst (ht : 1 ≤ t) : RD4L.ReqDatum Cl t Qlen d where
  site := fun _ => some (⟨0, ht⟩, 0)
  enc := fun _ _ _ => some ⟨⟨min 1 Qlen, by omega⟩, fun _ => 0⟩

theorem reqDatumOK0_rqConst (ht : 1 ≤ t) (cap : ℕ) (iss : Finset Cl) (auxOf : Cl → ℕ) :
    ReqDatumOK0 cap iss auxOf (rqConst (Cl := Cl) (Qlen := Qlen) (d := d) ht) := by
  refine ⟨fun c _ => rfl, fun j i S s hs => ?_, fun j i S _ _ h => by simp [rqConst] at h⟩
  simp only [rqConst, Option.some.injEq] at hs
  subst hs
  by_cases hQ : Qlen = 0
  · exact Or.inr hQ
  · left; simp only; omega

end Req

section Owner

variable {d m : ℕ} {Qd : Quadrature d m} (F : Fam4 d Qd)

/-- **ConcreteD v4, repaired (proposed READOUT-ASM v4.1)**: `ReadoutAsm4.ConcreteD4` (`ReadoutAsm4Defs.lean:369`)
verbatim, with `RD4L.ReqDatumOK` replaced by `ReqDatumOK0`. -/
def ConcreteD4R (tS : ℕ) : Prop :=
  (SCTransport.IsPathCost d F.Z13 ∧ 0 < F.κ13 ∧ 0 < F.CW13 ∧ 0 < F.CBs13 ∧ 0 ≤ F.Bdum13 ∧
    (∀ b, 0 < b → 0 < F.c17 b) ∧ (∀ b, 0 < b → 0 ≤ F.C17 b)) ∧
  (SCTransport.IsPathCost d F.Z14 ∧ 0 ≤ F.Cg14 ∧ 0 ≤ F.C18) ∧
  0 < F.rvFix ∧ (∀ B, 0 < F.ru B ∧ 0 < F.rz B ∧ F.rz B ≤ 1 ∧ 0 < F.rvv B ∧ 0 < F.re B) ∧
  (∀ B C, 0 ≤ F.CQs B C) ∧
  ∀ (p : Par) (x : Instc d), InstOK4 F tS p x →
    IsOpen (F.inst p x).R7.dom ∧ InterpLog.tube F.rvFix ⊆ (F.inst p x).R7.dom ∧
    (F.inst p x).R7.dom ⊆ Metric.ball 0 F.rHol ∧
    (∀ w ρ η, ReqDatumOK0 (cutL p.Ccap x.n x.s)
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

/-- The frozen v4 owner Prop implies the repaired one (**proved**). -/
theorem concreteD4R_of_concreteD4 {tS : ℕ} (h : ReadoutAsm4.ConcreteD4 F tS) : ConcreteD4R F tS := by
  obtain ⟨h13, h14, hrv, hrad, hCQs, hi⟩ := h
  refine ⟨h13, h14, hrv, hrad, hCQs, fun p x hok => ?_⟩
  obtain ⟨hO, hT, hB, hreq, hrest⟩ := hi p x hok
  exact ⟨hO, hT, hB, fun w ρ η => reqDatumOK0_of_reqDatumOK (hreq w ρ η), hrest⟩

/-- **V41-7: the repaired owner Prop is the frozen one** (**proved**; root patch V41-7,
`reports/V41ROOT-design.md`).  The window floor of `ParAdm4` gives `Qlen = cutL CQ n s ≥ 1` at every admissible
instance (`ReadoutAsm4.qlen_one_le_of_instOK4`), where `ReqDatumOK0` is `RD4L.ReqDatumOK`
(`reqDatumOK_of_reqDatumOK0`).  (Before V41-7 this converse was out of reach: `ParAdm4` admitted `CQ = 0`,
review round 2026-12-25.) -/
theorem concreteD4_of_concreteD4R {tS : ℕ} (h : ConcreteD4R F tS) : ReadoutAsm4.ConcreteD4 F tS := by
  obtain ⟨h13, h14, hrv, hrad, hCQs, hi⟩ := h
  refine ⟨h13, h14, hrv, hrad, hCQs, fun p x hok => ?_⟩
  obtain ⟨hO, hT, hB, hreq, hrest⟩ := hi p x hok
  exact ⟨hO, hT, hB, fun w ρ η => reqDatumOK_of_reqDatumOK0
    (ReadoutAsm4.qlen_one_le_of_instOK4 F hok).1 (hreq w ρ η), hrest⟩

/-- `ConcreteD4R F tS ↔ ReadoutAsm4.ConcreteD4 F tS` under V41-7 (**proved**). -/
theorem concreteD4R_iff_concreteD4 {tS : ℕ} : ConcreteD4R F tS ↔ ReadoutAsm4.ConcreteD4 F tS :=
  ⟨concreteD4_of_concreteD4R F, concreteD4R_of_concreteD4 F⟩

end Owner

/-- **E1 repaired** (`RD4LDefs.lean:665` `NReqExpand` with clause 2 of `ReqDatumOK0`): the request expansion. -/
def NReqExpand0 : Prop :=
  ∀ {Cl : Type} [DecidableEq Cl] {t' Qlen d' : ℕ} (cap B : ℕ) (iss : Finset Cl) (Wt : Cl → RPol)
    (R : RD4L.ReqDatum Cl t' Qlen d'), 2 * (d' + 2) ≤ B →
    (∀ c ∈ iss, (R.site c).isSome) → (∀ j i S s, R.enc j i S = some s → 1 ≤ (s.1 : ℕ) ∨ Qlen = 0) →
    (∀ j i S, S ⊆ R.at iss j i → S.Nonempty → R.enc j i S = none →
      ∀ μ ∈ (∏ c ∈ S, Wt c).support, cap < μ 5) →
    ∑ x : Fin t' → Fin (4 + 4) → ReqLab Qlen d',
        (((∏ j, ∏ i, (reqLabLaw d' B Qlen (x j i) : ℝ)) : ℝ) : ℂ) • RD4L.qbReq cap B iss Wt R x =
      truncE cap (∏ c ∈ iss, (1 + Wt c))

/-- **T-REQEXP v4 repaired** (`RD4V4Defs.lean:499` `TgtReqexp` with `ReqDatumOK0`). -/
def TgtReqexp0 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] {d m : ℕ} (P : DirectedProblem V d) (Qd : Quadrature d m)
    (t H Qlen r₁ : ℕ) (κ c : ℚ) (B : ℕ) {Tag : Type} [Fintype Tag] [DecidableEq Tag]
    (K : PhiConst2) (X : Hid3.HidIdx3 V d) (Gn : UnivGen d)
    (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V) [IsProbabilityMeasure (RD4V4.muH4 K P X Gn Vl)]
    (ext : Word d t → ℝ) (certEv : Word d t × (Fin t → Fin m) → Hid2.Hid K X.toV2 → ℕ → ℕ → Prop)
    (Ci : RD4L.ImpCoef d m (Hid2.Hid0 X.toV2)) (cap : ℕ)
    (rq : Word d t → (Fin t → Fin m) → RD4L.HdT K X (Tag := Tag) →
      RD4L.ReqDatum (Finset (RD4V4.PcT K P X Gn Vl) × Finset (RD4V4.NmT K P X Gn Vl)) t Qlen d)
    (R7 : RD4L.D7Rest m P t H Qlen r₁ κ c B (Hid2.Hid0 X.toV2) (RD4L.HdT K X (Tag := Tag))
      (RD4V4.NmT K P X Gn Vl) (wK (RD4V4.N4 K P X Gn Vl))) (ξ Ccap : ℝ) (n : ℕ) (s : ℝ),
    2 * (d + 2) ≤ B → cap = cutL Ccap n s →
    (∀ w ρ η, ReqDatumOK0 cap (RD4V4.iss4 P t K X Gn Vl certEv w ρ η) (RD4V4.auxCl P t K X Gn Vl) (rq w ρ η)) →
    RD4L.FieldReqexp (RD4V4.model4 P Qd t H Qlen r₁ κ c B K X Gn Vl ext certEv Ci cap rq R7) ξ Ccap n s

/-! ## 2. The v4 D7-Q and CERT objects of one instance -/

section D7

variable {V : Type} [Fintype V] [DecidableEq V] {d m : ℕ} {K2 : PhiConst2} {P : DirectedProblem V d}
  {t : ℕ}

/-- v3's `InstA.prob` is the v4 hidden-law instance (`RD4V4.muH4 = RD4L.muH4`, `rfl`). -/
instance InstA.prob4 (A : InstA m K2 P t) : IsProbabilityMeasure (RD4V4.muH4 A.K P A.X A.Gn A.Vl) :=
  A.prob

/-- The retained pieces, names and readout hidden type of an instance, v4. -/
abbrev PcA (A : InstA m K2 P t) : Type := RD4V4.PcT A.K P A.X A.Gn A.Vl
abbrev NmA (A : InstA m K2 P t) : Type := RD4V4.NmT A.K P A.X A.Gn A.Vl
abbrev RHA4 (A : InstA m K2 P t) (H : ℕ) : Type :=
  RHidT t H (wK (RD4V4.N4 A.K P A.X A.Gn A.Vl)) 2 (NmA A) Unit

/-- **The D7-Q and CERT data of one instance, v4** (`ConcreteDDefs.lean:448` on the RD4 v4 types). -/
structure D7Obj4 (A : InstA m K2 P t) (H Qlen r₁ : ℕ) (κ c : ℚ) (B : ℕ) where
  succP : Hid2.Hid0 A.X.toV2 → RHA4 A H → List (Letter d × Fin m) → Fin (4 + 4) →
    List (Fin (d + 2)) → Prop
  yS : HdA A → (V × MoveType V d → Fin m) → RHA4 A H → (Fin 6 → ℂ) →
    LocalScalar V d (readTable P H κ c B Qlen r₁).k ℂ
  yD : HdA A → (V × MoveType V d → Fin m) → RHA4 A H → (Fin 6 → ℂ) →
    LocalScalar V d (readTable P H κ c B Qlen r₁).k ℂ
  EQ : Type
  [nEQ : NormedAddCommGroup EQ]
  [iEQ : InnerProductSpace ℂ EQ]
  uQ : EQ
  vQ : EQ
  MQ : HdA A → (V × MoveType V d → Fin m) → RHA4 A H → (Fin 6 → ℂ) →
    LabMatsK ℂ V d (readTable P H κ c B Qlen r₁).k (readLabKernel P H κ c B Qlen r₁).Lab EQ
  hitQ : HdA A → (V × MoveType V d → Fin m) → RHA4 A H →
    LabHitPred V d (readTable P H κ c B Qlen r₁).k (readLabKernel P H κ c B Qlen r₁).Lab
  scaleQ : ℝ
  rq : Word d t → (Fin t → Fin m) → HdA A →
    RD4L.ReqDatum (Finset (PcA A) × Finset (NmA A)) t Qlen d
  ES : Word d t → Finset V → St13 A → Finset (ℕ × ℕ)

attribute [instance] D7Obj4.nEQ D7Obj4.iEQ

/-- **`R7` of an instance, v4** (`ConcreteDDefs.lean:473`): degree caps from ConcreteA, domain `ball 0 rHol`,
the register law `1` on `Unit`. -/
def R7Of4 (A : InstA m K2 P t) (rHol : ℝ) {H Qlen r₁ : ℕ} {κ c : ℚ} {B : ℕ}
    (o : D7Obj4 A H Qlen r₁ κ c B) :
    RD4L.D7Rest m P t H Qlen r₁ κ c B (Hid2.Hid0 A.X.toV2) (HdA A) (NmA A)
      (wK (RD4V4.N4 A.K P A.X A.Gn A.Vl)) where
  degU := A.degU
  degZ := A.degZ
  dom := Metric.ball 0 rHol
  Oth := Unit
  othLaw := fun _ => 1
  succP := o.succP
  yS := o.yS
  yD := o.yD
  EQ := o.EQ
  uQ := o.uQ
  vQ := o.vQ
  MQ := o.MQ
  hitQ := o.hitQ
  scaleQ := o.scaleQ

/-- The default v4 D7 data (used only when `D7Spec4` has no solution). -/
def D7Obj4.default (A : InstA m K2 P t) (H Qlen r₁ : ℕ) (κ c : ℚ) (B : ℕ) :
    D7Obj4 A H Qlen r₁ κ c B where
  succP := fun _ _ _ _ _ => False
  yS := fun _ _ _ _ => fun _ _ _ _ _ => 0
  yD := fun _ _ _ _ => fun _ _ _ _ _ => 0
  EQ := ℂ
  uQ := 0
  vQ := 0
  MQ := fun _ _ _ _ => fun _ _ _ _ _ _ => 0
  hitQ := fun _ _ _ => fun _ _ _ _ _ _ => false
  scaleQ := 0
  rq := fun _ _ _ => ⟨fun _ => none, fun _ _ _ => none⟩
  ES := fun _ _ _ => ∅

variable {Qd : Quadrature d m}

/-- **The model of an instance, v4** (`RD4V4.model4` at `ext := extFull`, `cap := cutL Ccap n s`; equal to
`ReadoutAsm4.Fam4.model` at `famOf4` by `rfl`). -/
def modelA4 (A : InstA m K2 P t) (p : Par) (Dp : V → ℝ) (n : ℕ) (s T : ℝ)
    (rq : Word d t → (Fin t → Fin m) → HdA A →
      RD4L.ReqDatum (Finset (PcA A) × Finset (NmA A)) t (cutL p.CQ n s) d)
    (R7 : RD4L.D7Rest m P t (cutL p.CH n s) (cutL p.CQ n s) p.r₁ p.κ p.c p.B (Hid2.Hid0 A.X.toV2) (HdA A)
      (NmA A) (wK (RD4V4.N4 A.K P A.X A.Gn A.Vl))) :
    RDModel2 P Qd t (cutL p.CH n s) (cutL p.CQ n s) p.r₁ p.κ p.c p.B :=
  RD4V4.model4 P Qd t (cutL p.CH n s) (cutL p.CQ n s) p.r₁ p.κ p.c p.B A.K A.X A.Gn A.Vl
    (SC.KID.extFull P Dp p.rb p.bexp n T t) A.certEv A.Ci (cutL p.Ccap n s) rq R7

/-- **The D7-Q and CERT specification of an instance, v4** (`ConcreteDDefs.lean:511` at `modelA4`, with
`ReqDatumOK0`). -/
def D7Spec4 (A : InstA m K2 P t) (rHol : ℝ) (CD : D7Cst) (p : Par) (Dp : V → ℝ) (n : ℕ) (s T : ℝ)
    (o : D7Obj4 A (cutL p.CH n s) (cutL p.CQ n s) p.r₁ p.κ p.c p.B) : Prop :=
  (∀ w ρ η, ReqDatumOK0 (cutL p.Ccap n s) (RD4V4.iss4 P t A.K A.X A.Gn A.Vl A.certEv w ρ η)
    (RD4V4.auxCl P t A.K A.X A.Gn A.Vl) (o.rq w ρ η)) ∧
  FieldNormQ (modelA4 (Qd := Qd) A p Dp n s T o.rq (R7Of4 A rHol o)) CD.ru CD.rz CD.rvv CD.re
    CD.CQs p.Ccap n s ∧
  FieldRealSD (modelA4 (Qd := Qd) A p Dp n s T o.rq (R7Of4 A rHol o)) p.ξ CD.ru CD.rz CD.rvv CD.re ∧
  FieldRealQ (modelA4 (Qd := Qd) A p Dp n s T o.rq (R7Of4 A rHol o)) CD.ru CD.rz CD.rvv CD.re ∧
  FieldMeasRest (modelA4 (Qd := Qd) A p Dp n s T o.rq (R7Of4 A rHol o)) p.ξ ∧
  RD14L.SuccMeas ((modelA4 (Qd := Qd) A p Dp n s T o.rq (R7Of4 A rHol o)).base.toReqSys p.ξ) ∧
  RD14L.SuccCharge ((modelA4 (Qd := Qd) A p Dp n s T o.rq (R7Of4 A rHol o)).base.toReqSys p.ξ) P
    CD.Cs14 CD.Ch14 CD.Dn14 (sp13 A) (env13 A) (EGD P CD.Ch14 (cutL p.CQ n s)) o.ES ∧
  RD14L.StatN18 P (Probe2A5.zWord P CD.Z14) CD.C18 (μ14 A) o.ES ∧
  RD14L.StatMeas (sp13 A) (env13 A) o.ES

open Classical in
/-- **The v4 D7 data of an instance**: a choice satisfying `D7Spec4` (default if none; node `d7_exists4`). -/
def d7D4 (A : InstA m K2 P t) (rHol : ℝ) (CD : D7Cst) (p : Par) (Dp : V → ℝ) (n : ℕ) (s T : ℝ) :
    D7Obj4 A (cutL p.CH n s) (cutL p.CQ n s) p.r₁ p.κ p.c p.B :=
  if h : ∃ o, D7Spec4 (Qd := Qd) A rHol CD p Dp n s T o then h.choose
  else D7Obj4.default A _ _ _ _ _ _

theorem d7D4_spec {A : InstA m K2 P t} {rHol : ℝ} {k : D7Cst} {p : Par} {Dp : V → ℝ} {n : ℕ} {s T : ℝ}
    (h : ∃ o, D7Spec4 (Qd := Qd) A rHol k p Dp n s T o) :
    D7Spec4 (Qd := Qd) A rHol k p Dp n s T (d7D4 (Qd := Qd) A rHol k p Dp n s T) := by
  unfold d7D4
  rw [dif_pos h]
  exact h.choose_spec

end D7

/-! ## 3. The D6 forecast rows on v4 -/

section Rows

variable {V : Type} [Fintype V] [DecidableEq V] {d m : ℕ} {K2 : PhiConst2} {P : DirectedProblem V d}
  {t : ℕ}

/-- Restrict a Boolean configuration to `S` (sites outside `S` set to `false`; `ConcreteDN_n17_rows.lean:40`). -/
def restrictS4 (S : Finset V) (σ : V → Bool) : V → Bool :=
  fun u => if u ∈ S then σ u else false

/-- **`P.S`-locality of the first retained level** on the long levels rows (`levels.md:242`: `ℓ_i` is read on the
operating sample, which lives on `S`; the v3 `n17_rows` prover found it missing, `ConcreteDN_n17_rows.lean:15`;
text identical to `ConcreteD.N.EllOnS`). -/
def EllOnS4 (P : DirectedProblem V d) {co nR : ℕ} (rp : RowRep V d t co nR) : Prop :=
  ∀ i ∈ rowsL rp, rp.short i = false → ∀ σ : V → Bool,
    ellC rp i σ = ellC rp i (restrictS4 P.S σ)

/-- **The structural spec of a row representation, v4**: v3 `RepOK` and `EllOnS4`. -/
def RepOK4 (rc : RowCst) (w : Word d t) (rp : RowRep V d t rc.co rc.nR) : Prop :=
  RepOK (P := P) rc w rp ∧ EllOnS4 P rp

/-- **The envelope coupling, v4**: the D6 values' envelopes and slot values (the model's `Wenv`, `Bsl`,
`RD4V4Defs.lean:199–200`, which read neither `rq` nor `R7`) are dominated by those of the rows. -/
def EnvDom4 (A : InstA m K2 P t) (Cm Cp : ℕ) {co nR : ℕ}
    (rep : Word d t → StopsDat A.K A.X.toV2 → AtomA A → RowRep V d t co nR) : Prop :=
  (ofRows A Cm Cp rep).WDom P (sp13 A) (env13 A)
      (fun w η s' m' => (A.Vl.toVals2 P.G).Wenv w (Hid2.drop A.K A.X.toV2 η.1) s' m') ∧
    (ofRows A Cm Cp rep).BDom P (sp13 A) (env13 A)
      (fun w η j x => (A.Vl.toVals2 P.G).Bsl w (Hid2.drop A.K A.X.toV2 η.1) j x)

open Classical in
/-- **(N18) at the D6 rows** — INTERFACE-PENDING (owner SC-LEVELS LV-N18; `levels.md:259–263`, no producer; only
the record-to-count step `SCLevels.n18_count_of_record`, `SCLevelsBasic.lean:212`): for a fixed length and offset,
the tilted mean number of long levels rows whose static gate `ℓ_i ≤ r < R_i` is open is at most
`C e^{C r}(Z + K)`, `K = KL(ν‖μ)`. Same law class, path cost and spin law as `ConcreteD.PerLevelN15`
(`ConcreteDDefs.lean:391`), so one prefactor `C` (the row constant `C15`, taken as the larger of the two (N15) and
(N18) constants; both bounds are monotone in it) serves both. -/
def PerLevelN18 (P : DirectedProblem V d) (C : ℝ) (w : Word d t) {co nR : ℕ} (rp : RowRep V d t co nR) : Prop :=
  ∀ ν : (V → Bool) → ℝ, (∀ σ, 0 ≤ ν σ) → ∑ σ, ν σ = 1 →
    (∀ σ, SCCutsPre.muC P.GS d σ = 0 → ν σ = 0) → ∀ (m₁ o₁ r : ℕ),
    ∑ σ, ν σ * ((((rowsL rp).filter (fun i => i.len = m₁ ∧ i.off = o₁ ∧ rp.short i = false ∧
        ellC rp i σ ≤ r ∧ r < rp.F.R i)).card : ℕ) : ℝ) ≤
      C * Real.exp (C * r) *
        (SCLevels.zN5 P.GS d (SCLevels.bbList (bbOf P w) t) + SCProb.kl ν (SCCutsPre.muC P.GS d))

end Rows

section Fam

variable {d m : ℕ} {Qd : Quadrature d m}

/-- **The spec of the D6 forecast rows of an instance, v4** (`ConcreteDDefs.lean:556` with `RepOK4`, `EnvDom4`,
and the (N18) bound `PerLevelN18` at prefactor `C15`). Owners: `RepOK4`, `EnvDom4` ConcreteA v4; `PerLevelN15`
SC-LEVELS LV-N15; `PerLevelN18` SC-LEVELS LV-N18. -/
def RepSpec4 (FA : FamA d Qd) (rc : RowCst) (p : Par) (x : Instc d)
    (rep : Word d x.t → StopsDat (FA.instA p x).K (FA.instA p x).X.toV2 → AtomA (FA.instA p x) →
      RowRep x.V d x.t rc.co rc.nR) : Prop :=
  (∀ w, (x.P.bareRun w).isSome → ∀ dat a, RepOK4 (P := x.P) rc w (rep w dat a)) ∧
  (∀ w, (x.P.bareRun w).isSome → ∀ dat a,
    PerLevelN15 (P := x.P) rc.C15 rc.κ w (rep w dat a) rc.Cm rc.Cp) ∧
  (∀ w, (x.P.bareRun w).isSome → ∀ dat a, PerLevelN18 x.P rc.C15 w (rep w dat a)) ∧
  EnvDom4 (FA.instA p x) rc.Cm rc.Cp rep

/-- **The coupling interface, v4** — INTERFACE-PENDING (`ConcreteDDefs.lean:568` with `RepSpec4`; owners by
conjunct as in `RepSpec4`: ConcreteA v4 CA-1 for the rows, SC-LEVELS LV-N15 / LV-N18 for the two bounds). -/
def RowsIface4 (FA : FamA d Qd) (tS : ℕ) : Prop :=
  ∃ rc : RowCst, 3 ≤ rc.Cm ∧ 3 ≤ rc.Cp ∧ SCTransport.IsPathCost d rc.Z₃ ∧ 0 ≤ rc.mult ∧ 0 < rc.C15 ∧
    0 < rc.κ ∧ 1 ≤ rc.co ∧
    ∀ (p : Par) (x : Instc d), InstOKA FA tS p x →
      ∃ rep : Word d x.t → StopsDat (FA.instA p x).K (FA.instA p x).X.toV2 → AtomA (FA.instA p x) →
        RowRep x.V d x.t rc.co rc.nR, RepSpec4 FA rc p x rep

open Classical in
/-- The D6 forecast rows of an instance, v4 (choice from `RepSpec4`, default if none). -/
def repD4 (FA : FamA d Qd) (rc : RowCst) (p : Par) (x : Instc d) :
    Word d x.t → StopsDat (FA.instA p x).K (FA.instA p x).X.toV2 → AtomA (FA.instA p x) →
      RowRep x.V d x.t rc.co rc.nR :=
  if h : ∃ rep : Word d x.t → StopsDat (FA.instA p x).K (FA.instA p x).X.toV2 → AtomA (FA.instA p x) →
      RowRep x.V d x.t rc.co rc.nR, RepSpec4 FA rc p x rep then h.choose
  else fun _ _ _ => ConcreteD.RowRep.default x.P

theorem repD4_spec {FA : FamA d Qd} {rc : RowCst} {p : Par} {x : Instc d}
    (h : ∃ rep : Word d x.t → StopsDat (FA.instA p x).K (FA.instA p x).X.toV2 → AtomA (FA.instA p x) →
      RowRep x.V d x.t rc.co rc.nR, RepSpec4 FA rc p x rep) : RepSpec4 FA rc p x (repD4 FA rc p x) := by
  unfold repD4
  rw [dif_pos h]
  exact h.choose_spec

/-! ## 4. The concrete instance and family, v4 -/

/-- **The concrete instance, v4** (`ReadoutAsm4.Inst4`; `ConcreteDDefs.lean:588` with `d7D4`, `repD4`). -/
def instOf4 (FA : FamA d Qd) (CD : CstD) (p : Par) (x : Instc d) :
    Inst4 m FA.K2 x.P x.t (cutL p.CH x.n x.s) (cutL p.CQ x.n x.s) p.r₁ p.κ p.c p.B where
  Hc := (FA.instA p x).Hc
  Tag := (FA.instA p x).Tag
  X := (FA.instA p x).X
  Gn := (FA.instA p x).Gn
  Vl := (FA.instA p x).Vl
  Ci := (FA.instA p x).Ci
  certEv := (FA.instA p x).certEv
  rq := (d7D4 (Qd := Qd) (FA.instA p x) FA.rHol CD.k7 p x.Dr x.n x.s x.T).rq
  R7 := R7Of4 (FA.instA p x) FA.rHol (d7D4 (Qd := Qd) (FA.instA p x) FA.rHol CD.k7 p x.Dr x.n x.s x.T)
  prob := (FA.instA p x).prob
  Sp13 := Finset x.V
  St13 := St13 (FA.instA p x)
  ι13 := ConcreteD.Idx13 d x.t CD.rc.co CD.rc.nR
  μ13 := μ13 x.P
  sp13 := sp13 (FA.instA p x)
  env13 := env13 (FA.instA p x)
  D13 := ofRows (FA.instA p x) CD.rc.Cm CD.rc.Cp (repD4 FA CD.rc p x)
  Sp14 := Finset x.V
  St14 := St13 (FA.instA p x)
  σ14 := sp13 (FA.instA p x)
  τ14 := env13 (FA.instA p x)
  μ14 := μ14 (FA.instA p x)
  EG := EGD x.P CD.k7.Ch14 (cutL p.CQ x.n x.s)
  ES := (d7D4 (Qd := Qd) (FA.instA p x) FA.rHol CD.k7 p x.Dr x.n x.s x.T).ES

/-- **The concrete family, v4** (`ReadoutAsm4.Fam4`; `ConcreteDDefs.lean:616` with `instOf4`). -/
def famOf4 (FA : FamA d Qd) (CD : CstD) : Fam4 d Qd where
  K2 := FA.K2
  rHol := FA.rHol
  Wmax := FA.Wmax
  Bmax := FA.Bmax
  CW := FA.CW
  ηW := FA.ηW
  Cpr := FA.Cpr
  CU := FA.CU
  ε₁ := FA.ε₁
  εA := FA.εA
  Ctag := FA.Ctag
  εZ := FA.εZ
  Cside := FA.Cside
  p12 := FA.p12
  Src := FA.Src
  rad := FA.rad
  Z13 := CD.Z13
  κ13 := CD.κ13
  CW13 := CD.CW13
  CBs13 := CD.CBs13
  Bdum13 := CD.Bdum13
  c17 := CD.c17
  C17 := CD.C17
  Z14 := CD.k7.Z14
  Cs14 := CD.k7.Cs14
  Ch14 := CD.k7.Ch14
  Dn14 := CD.k7.Dn14
  Cg14 := CD.k7.Cg14
  C18 := CD.k7.C18
  Creq := CD.k7.Creq
  Cball := CD.k7.Cball
  rvFix := CD.k7.rvFix
  ru := CD.k7.ru
  rz := CD.k7.rz
  rvv := CD.k7.rvv
  re := CD.k7.re
  CQs := CD.k7.CQs
  R₀ := FA.R₀
  rb₀ := FA.rb₀
  bexp₀ := FA.bexp₀
  inst := instOf4 FA CD

/-- `ParAdm4` of the concrete family is v3's `ParAdmD` with the V41-7 window floor (definitional). -/
theorem parAdm4_famOf4 (FA : FamA d Qd) (CD : CstD) (p : Par) :
    ParAdm4 (famOf4 FA CD) p ↔ ParAdmD FA CD.k7 p ∧ 1 ≤ p.CH ∧ 1 ≤ p.CQ := Iff.rfl

/-- `InstOK4` of the concrete family splits into `InstOKA` and `ParAdmD`. -/
theorem instOK4_famOf4 {FA : FamA d Qd} {CD : CstD} {tS : ℕ} {p : Par} {x : Instc d}
    (h : InstOK4 (famOf4 FA CD) tS p x) : InstOKA FA tS p x ∧ ParAdmD FA CD.k7 p := by
  obtain ⟨a, b, c, e, f, g1, g2, g3, g4, g5, g6, g7⟩ := h
  exact ⟨⟨a, b, c, e, g1, g2, g3, g4, g5, g6, g7⟩, f.1⟩

/-- **The ConcreteA v4 facts at one instance** — the per-instance clauses of `ReadoutAsm4.ConcreteA4`
(`ReadoutAsm4Defs.lean:307`) that read neither the model nor a ConcreteD constant, verbatim and in order
(`ConcreteDDefs.lean:663` re-pointed). Excluded: `RepAll`, `FieldFore`, `FieldEnvBd`, `FieldBslBd` (on the model),
`Phi4DegBound` (reads `rvFix`), FIX-4 (`t = 0` only; here `1 ≤ tS`). -/
def AFactsAt4 (FA : FamA d Qd) (p : Par) (x : Instc d) : Prop :=
  (∀ a, 1 ≤ Hid2.ℓA (FA.instA p x).X.toV2 a) ∧
  cutL p.CH x.n x.s ≤ (FA.instA p x).Hc ∧
  RD4V4.UnivLocal (FA.instA p x).K (FA.instA p x).Gn x.t ∧
  RD4V4.ImpStatic (FA.instA p x).K x.P (FA.instA p x).X (FA.instA p x).Gn (FA.instA p x).Vl ∧
  (∃ M : ℝ, RD4V4.ValsHol (FA.instA p x).K x.P (FA.instA p x).X (FA.instA p x).Gn (FA.instA p x).Vl
    FA.rHol M) ∧
  RD4L.ValsBdd x.P (FA.instA p x).X (FA.instA p x).Vl ∧
  RD4L.ValsMeas4 x.P (FA.instA p x).X (FA.instA p x).Vl ∧
  RD4V4.ImpSplitOK (FA.instA p x).K x.P (FA.instA p x).X (FA.instA p x).Gn (FA.instA p x).Vl
    (FA.instA p x).Ci ∧
  RD4V4.ImpFacLocal (FA.instA p x).K x.P (FA.instA p x).X (FA.instA p x).Gn (FA.instA p x).Vl ∧
  CiPCent4 (FA.instA p x).K x.P (FA.instA p x).X (FA.instA p x).Gn (FA.instA p x).Vl
    (cutL p.CH x.n x.s) Qd (FA.instA p x).Ci ∧
  RecHom4 x.P x.t (FA.instA p x).K (FA.instA p x).X (FA.instA p x).Gn (FA.instA p x).Vl ∧
  (∀ (w : Word d x.t) (ρ : Fin x.t → Fin m), x.P.live w →
    SC.KID.CpolyDegBound x.P Qd p.R (FA.instA p x).degU w ρ) ∧
  (∀ (w : Word d x.t) (ρ' : Fin x.t → Fin m), (x.P.bareRun w).isSome = true →
    SCB25.Z12CodeAtBare4 FA.K2 x.P (FA.instA p x).X.toV2 ((FA.instA p x).Vl.toVals2 x.P.G) (w, ρ')
      (univ4 FA.K2 (FA.instA p x).Gn x.t)) ∧
  (∀ (w : Word d x.t) (ρ' : Fin x.t → Fin m) (u : Fin 3 → ℂ) (z v : ℂ), Integrable (fun η =>
    ∑ a : (mkIn4Pi FA.K2 x.P (FA.instA p x).X (FA.instA p x).Gn (FA.instA p x).Vl
        (SCB25.piBare x.P)).toIn2.A20H FA.K2,
      ((mkIn4Pi FA.K2 x.P (FA.instA p x).X (FA.instA p x).Gn (FA.instA p x).Vl
        (SCB25.piBare x.P)).toIn2.a20Law FA.K2 a : ℂ) *
        MvPolynomial.aeval (PhiIn.evalAt u z v)
          ((mkIn4Pi FA.K2 x.P (FA.instA p x).X (FA.instA p x).Gn (FA.instA p x).Vl
            (SCB25.piBare x.P)).phiPoly FA.K2 x.t (w, ρ') η a v))
    ((FA.instA p x).X.muPhi3 FA.K2 x.P)) ∧
  CertVanishV4 (FA.instA p x).K x.P (FA.instA p x).X (FA.instA p x).Gn (FA.instA p x).Vl
    (FA.instA p x).certEv ∧
  (∀ src ∈ (FA.instA p x).Gn.orig, InitOK FA.K2.g FA.K2.c1WL src)

/-- **The ConcreteA v4 facts ConcreteD reads** — INTERFACE-PENDING (owner ConcreteA v4): `K₂.Ok`, `1 < rHol`
(the tube `rvFix := (rHol − 1)/2` lies in `ball 0 rHol`), and `AFactsAt4` at every `InstOKA` instance. -/
def AFacts4 (FA : FamA d Qd) (tS : ℕ) : Prop :=
  FA.K2.Ok ∧ 1 < FA.rHol ∧ ∀ (p : Par) (x : Instc d), InstOKA FA tS p x → AFactsAt4 FA p x

/-- **The readout target of ConcreteD v4** (repaired owner Prop, `1 ≤ tS`). -/
def ReadoutTgt4R (d : ℕ) (Qd : Quadrature d m) : Prop :=
  ∀ (FA : FamA d Qd) (tS : ℕ), 1 ≤ tS → AFacts4 FA tS → RowsIface4 FA tS →
    ∃ CD : CstD, ConcreteD4R (famOf4 FA CD) tS

end Fam

/-! ## 5. New node statement shapes (the reused ones are `ConcreteD.*Stmt`) -/

/-- Node `oth_inst4` (`RDHyps2.oth`): the register law `1` on `Unit`, at the v4 model. -/
def OthInst4Stmt (d : ℕ) {m : ℕ} (Qd : Quadrature d m) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] {K2 : PhiConst2} {P : DirectedProblem V d} {t : ℕ}
    (A : InstA m K2 P t) (rHol : ℝ) (p : Par) (Dp : V → ℝ) (n : ℕ) (s T : ℝ)
    (o : D7Obj4 A (cutL p.CH n s) (cutL p.CQ n s) p.r₁ p.κ p.c p.B),
    FieldOth (modelA4 (Qd := Qd) A p Dp n s T o.rq (R7Of4 A rHol o))

/-- Node `hlaw_inst4` (`R10Inputs.hlaw`; `packets.md:15`): the readout hidden law is a sub-probability for
`0 ≤ ξ ≤ 1`, at the v4 model. -/
def HlawInst4Stmt (d : ℕ) {m : ℕ} (Qd : Quadrature d m) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] {K2 : PhiConst2} {P : DirectedProblem V d} {t : ℕ}
    (A : InstA m K2 P t) (rHol : ℝ) (p : Par) (Dp : V → ℝ) (n : ℕ) (s T : ℝ)
    (o : D7Obj4 A (cutL p.CH n s) (cutL p.CQ n s) p.r₁ p.κ p.c p.B), 0 ≤ p.ξ → p.ξ ≤ 1 →
    (∀ h, 0 ≤ ((modelA4 (Qd := Qd) A p Dp n s T o.rq (R7Of4 A rHol o)).base.toReqSys p.ξ).hLaw h) ∧
      ∑ h, ((modelA4 (Qd := Qd) A p Dp n s T o.rq (R7Of4 A rHol o)).base.toReqSys p.ξ).hLaw h ≤ 1

/-- Node `n17_rows4` (`levels.md:249–255`): v3 `N17RowsStmt` with the `P.S`-locality `EllOnS4` of the rows
(the statement proved by the v3 prover as `ConcreteD.N.n17_rows_of_ellOnS`). -/
def N17Rows4Stmt (d : ℕ) : Prop :=
  SCLevels.LVN17Stmt d →
  ∀ (rc : RowCst), 3 ≤ rc.Cm → 3 ≤ rc.Cp → SCTransport.IsPathCost d rc.Z₃ → 0 ≤ rc.mult →
    0 < rc.C15 → 0 < rc.κ → 1 ≤ rc.co →
  ∃ (Z : SCTransport.PathFam) (κ' : ℝ) (c17 C17 : ℝ → ℝ), SCTransport.IsPathCost d Z ∧
    (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ L : List V, SCB26.zN5Fam d V G L ≤ Z V G L) ∧
    0 < κ' ∧ (∀ b, 0 < b → 0 < c17 b) ∧ (∀ b, 0 < b → 0 ≤ C17 b) ∧
    ∀ {V : Type} [Fintype V] [DecidableEq V] {m : ℕ} {K2 : PhiConst2} {P : DirectedProblem V d} {t : ℕ}
      (A : InstA m K2 P t)
      (rep : Word d t → StopsDat A.K A.X.toV2 → AtomA A → RowRep V d t rc.co rc.nR),
      (∀ w, (P.bareRun w).isSome → ∀ dat a, RepOK (P := P) rc w (rep w dat a)) →
      (∀ w, (P.bareRun w).isSome → ∀ dat a,
        PerLevelN15 (P := P) rc.C15 rc.κ w (rep w dat a) rc.Cm rc.Cp) →
      (∀ w, (P.bareRun w).isSome → ∀ dat a, EllOnS4 P (rep w dat a)) →
      Probe2A5.N17R3 P t (fun _ => μ13 P) (Probe2A5.zWord P Z) ((ofRows A rc.Cm rc.Cp rep).score κ')
        c17 C17

/-- Node `d7_exists4` (COMPOSITE; D31, D32, D34, D36–D38) — **DESIGN-BLOCKED, not for provers** (design report
§9, P1): constants first, then at every admissible instance with `1 ≤ tS ≤ t` the v4 D7-Q and CERT data with
`D7Spec4` (repaired request datum `ReqDatumOK0`). Premises: the D6 rows `rc` with `RepSpec4` (which carries the
SC-LEVELS (N18) bound `PerLevelN18`, the input of `StatN18`), and a path cost `Z14` dominating `zN5Fam` (the
consumer's `Z` from `n17_rows4`). To be split against a fixed `succP` (the (R12) canonical description,
`packets.md:37–42`, SC-WORDS) into realSD, realQ+normQ+rq, cert_charge, stat (from `PerLevelN18`) and meas. -/
def D7Exists4Stmt (d : ℕ) {m : ℕ} (Qd : Quadrature d m) : Prop :=
  ∀ (FA : FamA d Qd) (tS : ℕ), 1 ≤ tS → AFacts4 FA tS →
  ∀ (rc : RowCst), (∀ (p : Par) (x : Instc d), InstOKA FA tS p x →
    ∃ rep : Word d x.t → StopsDat (FA.instA p x).K (FA.instA p x).X.toV2 → AtomA (FA.instA p x) →
      RowRep x.V d x.t rc.co rc.nR, RepSpec4 FA rc p x rep) →
  ∀ (Z14 : SCTransport.PathFam), SCTransport.IsPathCost d Z14 →
    (∀ (V' : Type) [Fintype V'] [DecidableEq V'] (G : SimpleGraph V') [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ L : List V', SCB26.zN5Fam d V' G L ≤ Z14 V' G L) →
  ∀ (Cg14 rvF : ℝ),
  ∃ (Cs Ch Dn : ℕ) (C18 : ℝ) (Creq Cball : ℕ) (ru rz rvv re : ℕ → ℝ) (CQs : ℕ → ℝ → ℝ),
    0 ≤ C18 ∧ (∀ B, 0 < ru B ∧ 0 < rz B ∧ rz B ≤ 1 ∧ 0 < rvv B ∧ 0 < re B) ∧ (∀ B C, 0 ≤ CQs B C) ∧
    ∀ (p : Par) (x : Instc d), InstOKA FA tS p x →
      ParAdmD FA ⟨Z14, Cs, Ch, Dn, Cg14, C18, Creq, Cball, rvF, ru, rz, rvv, re, CQs⟩ p → 1 ≤ p.CH → 1 ≤ p.CQ →
      ∃ o, D7Spec4 (Qd := Qd) (FA.instA p x) FA.rHol
        ⟨Z14, Cs, Ch, Dn, Cg14, C18, Creq, Cball, rvF, ru, rz, rvv, re, CQs⟩ p x.Dr x.n x.s x.T o

end CritFPTAS.ConcreteD4
