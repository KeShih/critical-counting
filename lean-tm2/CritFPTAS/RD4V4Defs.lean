import CritFPTAS.RD4LDefs
import CritFPTAS.d6phi4Defs

/-!
# RD4 on D6 v4 (PD-INST v4): the concrete readout model on Φ v4 and the statement abbreviations
(`RD4V4Defs`, sorry-free)

Obligation `rd44` (RD4 re-pointed to D6 v4; `GAPS.md` 2026-12-25 ~14:00, option (d) of
`reports/COMP-T14.md` §§3, 6.3).  Design log: `formalization/reports/RD4V4-design.md`.  This module
contains definitions and `Prop`-valued abbreviations only.  Node statements: `RD4V4Nodes.lean`
(skeleton); node proofs `RD4V4N_<node>.lean`.

## What changes against v3 (`RD4LDefs.lean`, frozen `rd4` v1 `bc6edabe…`)

Every object that reads the Φ bundle is re-pointed from `PhiIn3`/`univ2`/`PValidR3` to the D6 v4
objects of `SCPhi4Valid` (frozen `d6phi4` v1 `3c3a55d3…`):
* `In4 := mkIn4Pi K P X Gn Vl (permBare)` (`SCPhi4Valid.lean:445`; universe `univ4`, `WF4`, Φ v4);
* `pieceSet → pieceSet4`, `nameSet → nameSet4`, `pieceSetR → pieceSetR4`, `nameRecR → nameRecR4`,
  `nameSetR → nameSetR4`, `xImpKey → xImpKey4`, `PValidR3 → PValidR4`, `univ2 → univ4`;
* the specs `UnivLocal`, `ImpStatic`, `ImpSplitOK`, `ValsHol`, `ImpFacLocal`, `ReadChargeCode` are
  the v3 texts over the v4 sets.
Every statement keeps its v3 shape and name (namespace `RD4V4` instead of `RD4L`).

## Reused from v3 unchanged (`open CritFPTAS.RD4L (…)`, exact names)

`piC`, `PiCountIface`, `GraphBallCardIface`, `toNKind`, `ImpCoef` (`.at`), `foreFac`, `z12Rec`,
`ReqDatum` (`.at`), `qbReq`, `ReqDatumOK`, `D7Rest`, `HdT`, `ValsBdd`, `ValsMeas4`, `ReadCodeOK`,
`ImpAgree`, `Ccode`, the six field bodies `FieldRd4`, `FieldPhidef`, `FieldNames`, `FieldXsplit`,
`FieldReqexp`, `FieldLocl45` (verbatim `RDHyps2` fields, generic in the model), the generic node
statements `NForeFacD`, `NWithA20Int`, `NTaylorInt`, `NReqExpand`, `NWLaw`, `NReqWitness`,
`NReadCodeWitness`, and `P1v`, `X1v`.  `TgtZ12Counts` and `TgtNperm` do not read the Φ bundle; their
v3 proofs (`RD4L.rd4_z12_counts`, `RD4L.rd4_nperm`, root) serve v4 unchanged.

## Named hypotheses (live owners as in `RD4-design.md` §6)

`UnivLocal` (SC-COVER), `ImpStatic`, `ValsHol` (SC-SHORTENING), `ImpSplitOK` (SC-WORDS with
SC-PROJECTION), `ImpFacLocal`, `ValsBdd`, `ValsMeas4`, `ReqDatumOK` (RD14), `ReadCodeOK`,
`ReadChargeCode` (SC-SHORTENING §4), `PiCountIface` (SC-B25), `GraphBallCardIface` (SC-SHORTENING).
-/

noncomputable section

namespace CritFPTAS.RD4V4

open Finset MeasureTheory CritFPTAS.SC.Phi CritFPTAS.AH
open CritFPTAS.RD4L (piC PiCountIface GraphBallCardIface toNKind ImpCoef foreFac z12Rec ReqDatum
  qbReq ReqDatumOK D7Rest HdT ValsBdd ValsMeas4 ReadCodeOK ImpAgree Ccode FieldRd4 FieldPhidef
  FieldNames FieldXsplit FieldReqexp FieldLocl45 NForeFacD NWithA20Int NTaylorInt NReqExpand NWLaw
  NReqWitness NReadCodeWitness P1v X1v)

/-! ## 2. The Φ v4 bundle with the bare-path permanent set -/

section Bundle

variable {V : Type} [Fintype V] [DecidableEq V] {d m t : ℕ} {Tag : Type} [Fintype Tag]
  [DecidableEq Tag] (K : PhiConst2) (P : DirectedProblem V d) (X : Hid3.HidIdx3 V d)
  (Gn : UnivGen d) (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V)

/-- Φ v4 inputs with `Π = SCB25.permBare` (`SCPhi4Valid.lean:445` `mkIn4Pi`; v3 `RD4LDefs.lean:83`). -/
def In4 : PhiIn4 d (Word d t × (Fin t → Fin m)) :=
  mkIn4Pi K P X Gn Vl fun w => SCB25.permBare P w

/-- Retained pieces (record, Taylor order), v4 (`SCPhi4Valid.lean:333`). -/
abbrev PcT := {x // x ∈ (In4 K P X Gn Vl).pieceSetR4 K t}

/-- Retained names = keys, v4 (`SCPhi4Valid.lean:341`). -/
abbrev NmT := {n // n ∈ (In4 K P X Gn Vl).nameSetR4 K t}

/-- M2's `μΦ`, v4 (the hidden law is unchanged; `RD4LDefs.lean:97`). -/
abbrev muH4 : Measure (HdT K X (Tag := Tag)) :=
  Hid2.withA20 (X.muPhi3 K P) ((In4 K P X Gn Vl).toIn2.a20Law K)

/-- The `W`-law order, v4 (`RD4LDefs.lean:101`). -/
abbrev N4 : ℕ := Fintype.card (Finset (PcT K P X Gn Vl) × Finset (NmT K P X Gn Vl))

end Bundle

/-! ## 3. The faithful static coefficient of a name, v4 (`RD4LDefs.lean:146–158`) -/

section Coef

variable {V : Type} [Fintype V] [DecidableEq V] {d m t : ℕ} {Tag : Type} [Fintype Tag]
  [DecidableEq Tag] (K : PhiConst2) (P : DirectedProblem V d) (X : Hid3.HidIdx3 V d)
  (Gn : UnivGen d) (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V)

/-- Record-level coefficient monomial, v4 (`RD4LDefs.lean:146`). -/
def impMono (p : Word d t × (Fin t → Fin m)) (I : IRec2 d) (η : Hid2.Hid K X.toV2)
    (a : (In4 K P X Gn Vl).toIn2.A20H K) (cI : ℂ) : RPol :=
  MvPolynomial.C (PhiIn.sgnC I.base.sgn * (cI * z12Rec K P X Vl p I η) *
      (In4 K P X Gn Vl).toIn2.a20Fac K p I η a) *
    PhiIn.monoU I.base.udeg * MvPolynomial.X 3 ^ I.base.cost K.toV1 * MvPolynomial.X 4 ^ 0 *
      MvPolynomial.X 5 ^ I.base.aux

open Classical in
/-- **The static coefficient of a name**, v4 (`readout.md:33`; `RD4LDefs.lean:155`). -/
def coef4 (C : ImpCoef d m (Hid2.Hid0 X.toV2)) (w : Word d t) (ρ : Fin t → Fin m)
    (η : HdT K X (Tag := Tag)) (n : NmT K P X Gn Vl) : RPol :=
  ∑ I ∈ ((In4 K P X Gn Vl).nameRecR4 K t).filter (fun I => I.key K = n.1),
    impMono K P X Gn Vl (w, ρ) I η.1 η.2 (C.at w ρ (Hid2.drop K X.toV2 η.1) I n.1)

end Coef

/-! ## 5. The concrete model, v4 (`RD4LDefs.lean:235–329`) -/

section Model

variable {V : Type} [Fintype V] [DecidableEq V] {d m : ℕ} (P : DirectedProblem V d)
  (Qd : Quadrature d m) (t H Qlen r₁ : ℕ) (κ c : ℚ) (B : ℕ) {Tag : Type} [Fintype Tag]
  [DecidableEq Tag] (K : PhiConst2) (X : Hid3.HidIdx3 V d) (Gn : UnivGen d)
  (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V)

/-- The PD core data v4 at a path and hidden datum (`SCPhi4Valid.lean:409`). -/
abbrev pd4 (w : Word d t) (ρ : Fin t → Fin m) (η : HdT K X (Tag := Tag)) :
    PlacementData RPol :=
  (In4 K P X Gn Vl).pdCore K t (w, ρ) η.1 η.2

/-- The issued clusters v4 (`SCPhi4Valid.lean:415`; certificates `certEv`, owner CERT). -/
abbrev iss4 (certEv : Word d t × (Fin t → Fin m) → Hid2.Hid K X.toV2 → ℕ → ℕ → Prop)
    (w : Word d t) (ρ : Fin t → Fin m) (η : HdT K X (Tag := Tag)) :
    Finset (Finset (PcT K P X Gn Vl) × Finset (NmT K P X Gn Vl)) :=
  (In4 K P X Gn Vl).issued K certEv t (w, ρ) η.1 η.2

/-- The issued-cluster weight of `Qiss`, v4 (`RD4LDefs.lean:247`). -/
def wtCl (w : Word d t) (ρ : Fin t → Fin m) (η : HdT K X (Tag := Tag)) (W : Fin (t + 1) → ℂ)
    (ξ' : NmT K P X Gn Vl → ℂ) (cl : Finset (PcT K P X Gn Vl) × Finset (NmT K P X Gn Vl)) :
    RPol :=
  (pd4 P t K X Gn Vl w ρ η).wrec cl.1 *
    (∏ a ∈ cl.2, (-(MvPolynomial.C ((starRingEnd ℂ) (ξ' a))) *
      MvPolynomial.X 5 ^ (siteSet t a.1.padPos).card)) *
    ∏ s ∈ cl.1.biUnion (fun x => siteSet t (x.1.1.base.supp K.toV1)) ∪
        cl.2.biUnion (fun n => siteSet t n.1.padPos), MvPolynomial.C (W s)

/-- Auxiliary degree of a cluster weight, v4 (`RD4LDefs.lean:257`). -/
def auxCl (cl : Finset (PcT K P X Gn Vl) × Finset (NmT K P X Gn Vl)) : ℕ :=
  (∑ x ∈ cl.1, x.1.1.base.aux) + ∑ a ∈ cl.2, (siteSet t a.1.padPos).card

/-- **The concrete readout model, v1 part, on Φ v4** (`RD4LDefs.lean:261`, re-pointed). -/
def base4 [IsProbabilityMeasure (muH4 K P X Gn Vl)] (ext : Word d t → ℝ)
    (certEv : Word d t × (Fin t → Fin m) → Hid2.Hid K X.toV2 → ℕ → ℕ → Prop)
    (Ci : ImpCoef d m (Hid2.Hid0 X.toV2)) (cap : ℕ)
    (rq : Word d t → (Fin t → Fin m) → HdT K X (Tag := Tag) →
      ReqDatum (Finset (PcT K P X Gn Vl) × Finset (NmT K P X Gn Vl)) t Qlen d)
    (R7 : D7Rest m P t H Qlen r₁ κ c B (Hid2.Hid0 X.toV2) (HdT K X (Tag := Tag))
      (NmT K P X Gn Vl) (wK (N4 K P X Gn Vl))) :
    RDModel P Qd t H Qlen r₁ κ c B where
  ΦHid := HdT K X (Tag := Tag)
  μΦ := muH4 K P X Gn Vl
  Piece := PcT K P X Gn Vl
  Name := NmT K P X Gn Vl
  supp := fun x => siteSet t (x.1.1.base.supp K.toV1)
  pad := fun n => siteSet t n.1.padPos
  csupp := fun n => siteSet t n.1.padPos
  Pl := Finset (PcT K P X Gn Vl) × Finset (NmT K P X Gn Vl)
  split := id
  valid := fun w ρ η R => (pd4 P t K X Gn Vl w ρ η).valid R
  wrec := fun w ρ η R => (pd4 P t K X Gn Vl w ρ η).wrec R
  xImp := fun w ρ η n => (pd4 P t K X Gn Vl w ρ η).xImp n
  forbids := fun w ρ η x n => (pd4 P t K X Gn Vl w ρ η).forbids x n
  permForb := fun w ρ η n => (pd4 P t K X Gn Vl w ρ η).permForb n
  wPl := fun w ρ η 𝔭 => (pd4 P t K X Gn Vl w ρ η).wPl 𝔭
  PValid := fun w ρ η 𝔭 => (pd4 P t K X Gn Vl w ρ η).PValid 𝔭
  Φv := fun w ρ α k v => (In4 K P X Gn Vl).phiCoef K t (ext w) (w, ρ) α k v
  degU := R7.degU
  degZ := R7.degZ
  dom := R7.dom
  nIv := fun n => n.1.schedIv t H
  nKind := fun n => toNKind n.1.kind
  nShape := fun n => n.1.shape
  coef := coef4 K P X Gn Vl Ci
  fore := fun _ _ => 0
  Wenv := fun _ _ _ => 0
  Bsl := fun _ _ _ => 0
  WK := wK (N4 K P X Gn Vl)
  Wp := wP (N4 K P X Gn Vl)
  Wv := wV (N4 K P X Gn Vl)
  mξ := 2
  Oth := R7.Oth
  othLaw := R7.othLaw
  issued := fun w ρ η => iss4 P t K X Gn Vl certEv w ρ η
  succ := fun w ρ η h j i s => D7Q.succ R7.succP w ρ (Hid2.drop K X.toV2 η.1) h j i s
  hitb := fun w ρ η h j x => D7Q.hitb R7.succP Qlen w ρ (Hid2.drop K X.toV2 η.1) h j x
  Qb := fun w ρ η h x => qbReq cap B (iss4 P t K X Gn Vl certEv w ρ η)
    (wtCl P t K X Gn Vl w ρ η (fun s => wV (N4 K P X Gn Vl) (h.2.1 s))
      (fun n => unitRoot 2 (h.2.2.1 n))) (rq w ρ η) x
  yS := R7.yS
  yD := R7.yD
  EQ := R7.EQ
  uQ := R7.uQ
  vQ := R7.vQ
  MQ := R7.MQ
  hitQ := R7.hitQ
  scaleQ := R7.scaleQ

/-- **The concrete M2 v2 readout model on Φ v4** (`AHRDv2Model.lean:93`; `RD4LDefs.lean:318`, re-pointed). -/
def model4 [IsProbabilityMeasure (muH4 K P X Gn Vl)] (ext : Word d t → ℝ)
    (certEv : Word d t × (Fin t → Fin m) → Hid2.Hid K X.toV2 → ℕ → ℕ → Prop)
    (Ci : ImpCoef d m (Hid2.Hid0 X.toV2)) (cap : ℕ)
    (rq : Word d t → (Fin t → Fin m) → HdT K X (Tag := Tag) →
      ReqDatum (Finset (PcT K P X Gn Vl) × Finset (NmT K P X Gn Vl)) t Qlen d)
    (R7 : D7Rest m P t H Qlen r₁ κ c B (Hid2.Hid0 X.toV2) (HdT K X (Tag := Tag))
      (NmT K P X Gn Vl) (wK (N4 K P X Gn Vl))) :
    RDModel2 P Qd t H Qlen r₁ κ c B :=
  ⟨base4 P Qd t H Qlen r₁ κ c B K X Gn Vl ext certEv Ci cap rq R7,
    fun w η n => (Vl.toVals2 P.G).fore w (Hid2.drop K X.toV2 η.1) n.1,
    fun w η s' m' => (Vl.toVals2 P.G).Wenv w (Hid2.drop K X.toV2 η.1) s' m',
    fun w η j x => (Vl.toVals2 P.G).Bsl w (Hid2.drop K X.toV2 η.1) j x⟩

end Model

/-! ## 6. Named input specifications over the v4 sets (`RD4LDefs.lean:341–407`) -/

section Specs

variable {V : Type} [Fintype V] [DecidableEq V] {d m t : ℕ} {Tag : Type} [Fintype Tag]
  [DecidableEq Tag] (K : PhiConst2) (P : DirectedProblem V d) (X : Hid3.HidIdx3 V d)
  (Gn : UnivGen d) (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V)

/-- **Generator coding** over `univ4` (owner SC-COVER; `cover.md:8`; `RD4LDefs.lean:342`). -/
def UnivLocal (tt : ℕ) : Prop :=
  (∀ I ∈ univ4 K Gn tt, ∀ x ∈ I.base.marks, I.base.first - ell0 ≤ x ∧ x ≤ I.base.last) ∧
  (∀ I ∈ univ4 K Gn tt, ∀ J ∈ univ4 K Gn tt, Disjoint (I.base.pad K.toV1) (J.base.pad K.toV1) →
    Disjoint I.rids.toFinset J.rids.toFinset)

/-- **D6-VALS**: implicit values are static in `v`, v4 (`readout.md:7`; `RD4LDefs.lean:348`). -/
def ImpStatic : Prop :=
  ∀ (p : Word d t × (Fin t → Fin m)), ∀ I ∈ (In4 K P X Gn Vl).nameRecR4 K t,
    ∀ (η0 : Hid2.Hid0 X.toV2) (v : ℂ),
      Vals2.val0 X.toV2 (Vl.toVals2 P.G) p I η0 v = Vals2.val0 X.toV2 (Vl.toVals2 P.G) p I η0 0

/-- **D6-VALS split**, v4 (`readout.md:33, 100`; `RD4LDefs.lean:354`). -/
def ImpSplitOK (Ci : ImpCoef d m (Hid2.Hid0 X.toV2)) : Prop :=
  ∀ (w : Word d t) (ρ : Fin t → Fin m), ∀ I ∈ (In4 K P X Gn Vl).nameRecR4 K t,
    ∀ η0 : Hid2.Hid0 X.toV2,
      Vals2.val0 X.toV2 (Vl.toVals2 P.G) (w, ρ) I η0 0 =
        foreFac P X Vl w η0 (I.key K) * Ci.at w ρ η0 I (I.key K)

/-- **D6-VALS holomorphy** over `pieceSet4` (`shortening.md:46`; `RD4LDefs.lean:361`). -/
def ValsHol (r M : ℝ) : Prop :=
  0 < r ∧ ∀ (p : Word d t × (Fin t → Fin m)), ∀ I ∈ (In4 K P X Gn Vl).pieceSet4 K t,
    ∀ η0 : Hid2.Hid0 X.toV2,
      DifferentiableOn ℂ (Vals2.val0 X.toV2 (Vl.toVals2 P.G) p I η0) (Metric.ball 0 r) ∧
      ∀ v ∈ Metric.ball (0 : ℂ) r, ‖Vals2.val0 X.toV2 (Vl.toVals2 P.G) p I η0 v‖ ≤ M

/-- **Read charge budget** over `univ4` (`shortening.md:145`; `RD4LDefs.lean:388`). -/
def ReadChargeCode (C0 : ℝ) : Prop :=
  ∀ (p : Word d t × (Fin t → Fin m)), ∀ I ∈ univ4 K Gn t,
    (∑ δ ∈ I.reads, (X.ℓZ ((Vl.toVals2 P.G).rdEnc p I δ) : ℝ)) ≤ C0 * I.base.cost K.toV1

/-- **D6-VALS locality of implicit (A20)/(Z12) data**, v4 (`readout.md:57`; `RD4LDefs.lean:399`). -/
def ImpFacLocal : Prop :=
  ∀ I ∈ (In4 K P X Gn Vl).nameRecR4 K t, ∀ p p' : Word d t × (Fin t → Fin m),
    ImpAgree (I.key K) p p' →
      (Vl.toVals2 P.G).emCode p I = (Vl.toVals2 P.G).emCode p' I ∧
      ∀ η0 : Hid2.Hid0 X.toV2,
        (∀ a ∈ X.Ard, ∀ j ∈ (Vl.toVals2 P.G).emCode p I,
          (Vl.toVals2 P.G).uZ p η0 a j = (Vl.toVals2 P.G).uZ p' η0 a j) ∧
        ∀ τ, (Vl.toVals2 P.G).dem p η0 I τ = (Vl.toVals2 P.G).dem p' η0 I τ ∧
          (Vl.toVals2 P.G).oth p η0 I τ = (Vl.toVals2 P.G).oth p' η0 I τ

end Specs

/-! ## 7. Intermediate placement sums for `phidef`, v4 (`RD4LDefs.lean:425–443`) -/

section Poly

variable {V : Type} [Fintype V] [DecidableEq V] {d m t : ℕ} {Tag : Type} [Fintype Tag]
  [DecidableEq Tag] (K : PhiConst2) (P : DirectedProblem V d) (X : Hid3.HidIdx3 V d)
  (Gn : UnivGen d) (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V)

open Classical in
/-- Record-level placement sum with each value Taylor-expanded to order `H_c`, v4. -/
def phiPolyT (p : Word d t × (Fin t → Fin m)) (η : Hid2.Hid K X.toV2)
    (a : (In4 K P X Gn Vl).toIn2.A20H K) : RPol :=
  ∑ R ∈ ((In4 K P X Gn Vl).pieceSet4 K t).powerset,
    ∑ D ∈ ((In4 K P X Gn Vl).nameSet4 K t).powerset,
      if PValidR4 K id id ((In4 K P X Gn Vl).toIn2.filt p η) ((In4 K P X Gn Vl).perm p) R D then
        (∏ I ∈ R, ∑ b ∈ range (K.Hc + 1), (In4 K P X Gn Vl).toIn2.wRet K p I b η a) *
          ∏ J ∈ D, ∑ b ∈ range (K.Hc + 1), (In4 K P X Gn Vl).toIn2.wRet K p J b η a
      else 0

open Classical in
/-- Retained record-level sum, v4: costs `≤ H_c`, names at Taylor order `0` (`packets.md:83`). -/
def phiPolyR (p : Word d t × (Fin t → Fin m)) (η : Hid2.Hid K X.toV2)
    (a : (In4 K P X Gn Vl).toIn2.A20H K) : RPol :=
  ∑ R ∈ (((In4 K P X Gn Vl).pieceSet4 K t).filter fun I => I.base.cost K.toV1 ≤ K.Hc).powerset,
    ∑ D ∈ ((In4 K P X Gn Vl).nameRecR4 K t).powerset,
      if PValidR4 K id id ((In4 K P X Gn Vl).toIn2.filt p η) ((In4 K P X Gn Vl).perm p) R D then
        (∏ I ∈ R, ∑ b ∈ range (K.Hc + 1), (In4 K P X Gn Vl).toIn2.wRet K p I b η a) *
          ∏ J ∈ D, (In4 K P X Gn Vl).toIn2.wRet K p J 0 η a
      else 0

end Poly

/-! ## 9. Node statements, v4 (`RD4V4Nodes.lean`; the v3 texts of `RD4LDefs.lean:524–700`) -/

section NodeStmts

variable {V : Type} [Fintype V] [DecidableEq V] {d m t : ℕ} {Tag : Type} [Fintype Tag]
  [DecidableEq Tag] (K : PhiConst2) (P : DirectedProblem V d) (X : Hid3.HidIdx3 V d)
  (Gn : UnivGen d) (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V)

/-- A1: piece supports are nonempty (overhanging wall pads are clamped by `siteSet t`). -/
def NSuppNe : Prop := ∀ x : PcT K P X Gn Vl, (siteSet t (x.1.1.base.supp K.toV1)).Nonempty

/-- A2: name (correction) supports are nonempty. -/
def NCsuppNe : Prop := ∀ n : NmT K P X Gn Vl, (siteSet t n.1.padPos).Nonempty

/-- A3 (L1): the record weight factorizes over support-disjoint parts (`packets.md:46`). -/
def NWrecUnion : Prop :=
  ∀ (w : Word d t) (ρ : Fin t → Fin m) (η : HdT K X (Tag := Tag)) (R₁ R₂ : Finset (PcT K P X Gn Vl)),
    (pd4 P t K X Gn Vl w ρ η).SuppDisjoint R₁ R₂ →
      (pd4 P t K X Gn Vl w ρ η).wrec (R₁ ∪ R₂) =
        (pd4 P t K X Gn Vl w ρ η).wrec R₁ * (pd4 P t K X Gn Vl w ρ η).wrec R₂

/-- A4 (L2): the empty recorded configuration is valid. -/
def NValidEmpty : Prop :=
  ∀ (w : Word d t) (ρ : Fin t → Fin m) (η : HdT K X (Tag := Tag)), (pd4 P t K X Gn Vl w ρ η).valid ∅

/-- A5 (L2): validity is local across support-disjoint parts (W-D §3.2 L2; `packets.md:35`). -/
def NValidUnion : Prop :=
  ∀ (w : Word d t) (ρ : Fin t → Fin m) (η : HdT K X (Tag := Tag)) (R₁ R₂ : Finset (PcT K P X Gn Vl)),
    (pd4 P t K X Gn Vl w ρ η).SuppDisjoint R₁ R₂ →
      ((pd4 P t K X Gn Vl w ρ η).valid (R₁ ∪ R₂) ↔
        (pd4 P t K X Gn Vl w ρ η).valid R₁ ∧ (pd4 P t K X Gn Vl w ρ η).valid R₂)

/-- A6 (L2): placement validity splits (`packets.md:110`). -/
def NPValidIff : Prop :=
  ∀ (w : Word d t) (ρ : Fin t → Fin m) (η : HdT K X (Tag := Tag))
    (𝔭 : Finset (PcT K P X Gn Vl) × Finset (NmT K P X Gn Vl)),
    (pd4 P t K X Gn Vl w ρ η).PValid 𝔭 ↔
      (pd4 P t K X Gn Vl w ρ η).valid ((pd4 P t K X Gn Vl w ρ η).split 𝔭).1 ∧
      (pd4 P t K X Gn Vl w ρ η).PadDisjoint ((pd4 P t K X Gn Vl w ρ η).split 𝔭).2 ∧
      ∀ a ∈ ((pd4 P t K X Gn Vl w ρ η).split 𝔭).2,
        ¬ (pd4 P t K X Gn Vl w ρ η).Forb ((pd4 P t K X Gn Vl w ρ η).split 𝔭).1 a

/-- A7 (L4): an exclusion meets its cause (`packets.md:121`). -/
def NForbidsMeets : Prop :=
  ∀ (w : Word d t) (ρ : Fin t → Fin m) (η : HdT K X (Tag := Tag)) (x : PcT K P X Gn Vl)
    (n : NmT K P X Gn Vl), (pd4 P t K X Gn Vl w ρ η).forbids x n →
      ¬ Disjoint ((pd4 P t K X Gn Vl w ρ η).csupp n) ((pd4 P t K X Gn Vl w ρ η).supp x)

/-- B1: a scheduled name: padded positions = interval times; offsets and classes (`readout.md:11`). -/
def NNamesSome (H : ℕ) : Prop :=
  ∀ (n : NmT K P X Gn Vl) (a : SchedInterval (t + 1) H), n.1.schedIv t H = some a →
    siteSet t n.1.padPos = univ.filter (fun τ : Fin (t + 1) => (τ : ℕ) ∈ a.times) ∧
    (a.cls = false → a.off + 1 = a.len) ∧
    (a.cls = true ↔ ∃ x, toNKind n.1.kind = NKind.D x) ∧
    (a.cls = true → ((procTime a : Fin (t + 1)) : ℕ) < t)

/-- B2: an unscheduled name is longer than the cutoff (`readout.md:7`). -/
def NNamesNone (H : ℕ) : Prop :=
  ∀ n : NmT K P X Gn Vl, n.1.schedIv t H = none → H < (siteSet t n.1.padPos).card

/-- C1: `xImp = C(terminal forecast factor) · coef` (`readout.md:33`). -/
def NXImpEq (Ci : ImpCoef d m (Hid2.Hid0 X.toV2)) : Prop :=
  ∀ (w : Word d t) (ρ : Fin t → Fin m) (η : HdT K X (Tag := Tag)) (n : NmT K P X Gn Vl),
    (pd4 P t K X Gn Vl w ρ η).xImp n =
      MvPolynomial.C (foreFac P X Vl w (Hid2.drop K X.toV2 η.1) n.1) * coef4 K P X Gn Vl Ci w ρ η n

/-- C3: `coef4` is local (the `locl` clauses 4–5; `readout.md:57, 72`). -/
def NCoef4Locl (H : ℕ) (Ci : ImpCoef d m (Hid2.Hid0 X.toV2)) : Prop :=
  ∀ (w w' : Word d t) (ρ ρ' : Fin t → Fin m) (η : HdT K X (Tag := Tag)) (n : NmT K P X Gn Vl)
    (a : SchedInterval (t + 1) H), n.1.schedIv t H = some a →
    (a.cls = false → (∀ τ : ℕ, slotChron w τ = slotChron w' τ) →
      (∀ k : Fin t, (k : ℕ) ∈ a.times → letterAt w k = letterAt w' k ∧ ρ (Fin.rev k) = ρ' (Fin.rev k)) →
      coef4 K P X Gn Vl Ci w ρ η n = coef4 K P X Gn Vl Ci w' ρ' η n) ∧
    (a.cls = true → (∀ k : Fin t, (k : ℕ) < procTime a → letterAt w k = letterAt w' k ∧
        ρ (Fin.rev k) = ρ' (Fin.rev k)) →
      coef4 K P X Gn Vl Ci w ρ η n = coef4 K P X Gn Vl Ci w' ρ' η n)

/-- D3: pointwise Taylor expansion of the v4 placement sum (`packets.md:83`). -/
def NTaylorPoly : Prop :=
  ∀ (p : Word d t × (Fin t → Fin m)) (η : Hid2.Hid K X.toV2) (a : (In4 K P X Gn Vl).toIn2.A20H K)
    (α : ℕ × ℕ × ℕ) (k β : ℕ), β ≤ K.Hc →
    taylorCoef β (fun v => AddMonoidAlgebra.coeff
        (PhiIn.setE1 ((In4 K P X Gn Vl).phiPoly K t p η a v)) (PhiIn.expUZ α k)) =
      coefRet α k β (phiPolyT K P X Gn Vl p η a)

/-- D4: retained cutoffs (`packets.md:83`; `readout.md:7`). -/
def NCostCut (H : ℕ) : Prop :=
  ∀ (p : Word d t × (Fin t → Fin m)) (η : Hid2.Hid K X.toV2) (a : (In4 K P X Gn Vl).toIn2.A20H K)
    (α : ℕ × ℕ × ℕ) (k β : ℕ), k ≤ H →
    coefRet α k β (phiPolyT K P X Gn Vl p η a) = coefRet α k β (phiPolyR K P X Gn Vl p η a)

open Classical in
/-- D5: regrouping records into pieces and implicit records into name keys (`packets.md:108`). -/
def NRegroup : Prop :=
  ∀ (p : Word d t × (Fin t → Fin m)) (η : Hid2.Hid K X.toV2) (a : (In4 K P X Gn Vl).toIn2.A20H K),
    phiPolyR K P X Gn Vl p η a =
      ∑ 𝔭 ∈ univ.filter ((In4 K P X Gn Vl).pdCore K t p η a).PValid,
        ((In4 K P X Gn Vl).pdCore K t p η a).wPl 𝔭

/-- D6: regularity of the `[u^α z^k]` coefficient of the v4 placement sum in `(η, v)`. -/
def NPhiReg (r : ℝ) : Prop :=
  ∀ (p : Word d t × (Fin t → Fin m)) (a : (In4 K P X Gn Vl).toIn2.A20H K) (α : ℕ × ℕ × ℕ) (k : ℕ),
    (∀ v ∈ Metric.ball (0 : ℂ) r, AEStronglyMeasurable (fun η => AddMonoidAlgebra.coeff
        (PhiIn.setE1 ((In4 K P X Gn Vl).phiPoly K t p η a v)) (PhiIn.expUZ α k)) (X.muPhi3 K P)) ∧
    (∃ M' : ℝ, ∀ η, ∀ v ∈ Metric.ball (0 : ℂ) r, ‖AddMonoidAlgebra.coeff
        (PhiIn.setE1 ((In4 K P X Gn Vl).phiPoly K t p η a v)) (PhiIn.expUZ α k)‖ ≤ M') ∧
    ∀ η, DifferentiableOn ℂ (fun v => AddMonoidAlgebra.coeff
        (PhiIn.setE1 ((In4 K P X Gn Vl).phiPoly K t p η a v)) (PhiIn.expUZ α k)) (Metric.ball 0 r)

/-- E2: an issued-cluster weight is a scalar times one monomial of auxiliary degree `auxCl`. -/
def NWtAux : Prop :=
  ∀ (w : Word d t) (ρ : Fin t → Fin m) (η : HdT K X (Tag := Tag)) (W : Fin (t + 1) → ℂ)
    (ξ' : NmT K P X Gn Vl → ℂ) (S : Finset (Finset (PcT K P X Gn Vl) × Finset (NmT K P X Gn Vl))),
    ∀ μ ∈ (∏ c ∈ S, wtCl P t K X Gn Vl w ρ η W ξ' c).support,
      μ 5 = ∑ c ∈ S, auxCl P t K X Gn Vl c

/-- F4: the (Z12) factor of a record of `univ4` has modulus `e^{ε|D_I| + C_ε C₀ q(I)}` (FIX-1). -/
def NZ12Record (C0 : ℝ) : Prop :=
  ∀ (p : Word d t × (Fin t → Fin m)), ∀ I ∈ univ4 K Gn t, ∀ (η0 : Hid2.Hid0 X.toV2)
    (ω : Hid2.Z12Om K X.toV2),
    ‖Vals2.z12Fac K X.toV2 ((Vl.toVals2 P.G).uZ p η0) ((Vl.toVals2 P.G).rdCode p I)
        ((Vl.toVals2 P.G).emCode p I) ω‖ ≤
      Real.exp (K.epsZ12 * ((Vl.toVals2 P.G).emCode p I).card +
        SC.Z12.z12Ceps K.epsZ12 K.CZ12 * (C0 * I.base.cost K.toV1))

/-- H3: all v4 D6-VALS specs of the targets hold together over every universe (P16 rule 5). -/
def NValsWitness : Prop :=
  ∃ (Vl' : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V) (Ci : ImpCoef d m (Hid2.Hid0 X.toV2)) (M : ℝ),
    ImpSplitOK K P X Gn Vl' Ci ∧ ImpStatic K P X Gn Vl' ∧ ValsHol K P X Gn Vl' 1 M ∧
      ValsBdd P X Vl' ∧ ValsMeas4 P X Vl' ∧ ImpFacLocal K P X Gn Vl'

end NodeStmts

/-- H4: a generator (degree `d ≥ 2`) whose v4 universe is nonempty, satisfies `UnivLocal` and holds a
record that v3 cannot record (`¬ WF2`; v4 addition, so the witness exercises FIX-1/FIX-2) exists. -/
def NUnivWitness : Prop :=
  ∃ (d t : ℕ) (K : PhiConst2) (Gn : UnivGen d), K.Ok ∧ 2 ≤ d ∧ UnivLocal K Gn t ∧
    (univ4 K Gn t).Nonempty ∧ ∃ I ∈ univ4 K Gn t, ¬ WF2 K t I

/-! ## 10. Target statements, v4 (the v3 texts of `RD4LDefs.lean:745–884`, re-pointed) -/

/-- **T-RD4 v4** (`RDHyps2.rd4`): the placement laws (L1)–(L4), (L6) for the concrete model on Φ v4. -/
def TgtPDLaws : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] {d m : ℕ} (P : DirectedProblem V d) (Qd : Quadrature d m)
    (t H Qlen r₁ : ℕ) (κ c : ℚ) (B : ℕ) {Tag : Type} [Fintype Tag] [DecidableEq Tag]
    (K : PhiConst2) (X : Hid3.HidIdx3 V d) (Gn : UnivGen d)
    (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V) [IsProbabilityMeasure (muH4 K P X Gn Vl)]
    (ext : Word d t → ℝ) (certEv : Word d t × (Fin t → Fin m) → Hid2.Hid K X.toV2 → ℕ → ℕ → Prop)
    (Ci : ImpCoef d m (Hid2.Hid0 X.toV2)) (cap : ℕ)
    (rq : Word d t → (Fin t → Fin m) → HdT K X (Tag := Tag) →
      ReqDatum (Finset (PcT K P X Gn Vl) × Finset (NmT K P X Gn Vl)) t Qlen d)
    (R7 : D7Rest m P t H Qlen r₁ κ c B (Hid2.Hid0 X.toV2) (HdT K X (Tag := Tag))
      (NmT K P X Gn Vl) (wK (N4 K P X Gn Vl))) (ξ : ℝ),
    K.Ok → UnivLocal K Gn t →
    FieldRd4 (model4 P Qd t H Qlen r₁ κ c B K X Gn Vl ext certEv Ci cap rq R7) ξ

/-- **T-NAMES v4** (`RDHyps2.names`). -/
def TgtNames : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] {d m : ℕ} (P : DirectedProblem V d) (Qd : Quadrature d m)
    (t H Qlen r₁ : ℕ) (κ c : ℚ) (B : ℕ) {Tag : Type} [Fintype Tag] [DecidableEq Tag]
    (K : PhiConst2) (X : Hid3.HidIdx3 V d) (Gn : UnivGen d)
    (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V) [IsProbabilityMeasure (muH4 K P X Gn Vl)]
    (ext : Word d t → ℝ) (certEv : Word d t × (Fin t → Fin m) → Hid2.Hid K X.toV2 → ℕ → ℕ → Prop)
    (Ci : ImpCoef d m (Hid2.Hid0 X.toV2)) (cap : ℕ)
    (rq : Word d t → (Fin t → Fin m) → HdT K X (Tag := Tag) →
      ReqDatum (Finset (PcT K P X Gn Vl) × Finset (NmT K P X Gn Vl)) t Qlen d)
    (R7 : D7Rest m P t H Qlen r₁ κ c B (Hid2.Hid0 X.toV2) (HdT K X (Tag := Tag))
      (NmT K P X Gn Vl) (wK (N4 K P X Gn Vl))),
    K.Ok → UnivLocal K Gn t →
    FieldNames (model4 P Qd t H Qlen r₁ κ c B K X Gn Vl ext certEv Ci cap rq R7)

/-- **T-XSPLIT v4** (`RDHyps2.xsplit`). -/
def TgtXsplit : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] {d m : ℕ} (P : DirectedProblem V d) (Qd : Quadrature d m)
    (t H Qlen r₁ : ℕ) (κ c : ℚ) (B : ℕ) {Tag : Type} [Fintype Tag] [DecidableEq Tag]
    (K : PhiConst2) (X : Hid3.HidIdx3 V d) (Gn : UnivGen d)
    (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V) [IsProbabilityMeasure (muH4 K P X Gn Vl)]
    (ext : Word d t → ℝ) (certEv : Word d t × (Fin t → Fin m) → Hid2.Hid K X.toV2 → ℕ → ℕ → Prop)
    (Ci : ImpCoef d m (Hid2.Hid0 X.toV2)) (cap : ℕ)
    (rq : Word d t → (Fin t → Fin m) → HdT K X (Tag := Tag) →
      ReqDatum (Finset (PcT K P X Gn Vl) × Finset (NmT K P X Gn Vl)) t Qlen d)
    (R7 : D7Rest m P t H Qlen r₁ κ c B (Hid2.Hid0 X.toV2) (HdT K X (Tag := Tag))
      (NmT K P X Gn Vl) (wK (N4 K P X Gn Vl))),
    ImpSplitOK K P X Gn Vl Ci →
    FieldXsplit (model4 P Qd t H Qlen r₁ κ c B K X Gn Vl ext certEv Ci cap rq R7)

/-- **T-PHIDEF v4** (`RDHyps2.phidef`); the exterior factor is the frozen `M_T c_* U`. -/
def TgtPhidef : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] {d m : ℕ} (P : DirectedProblem V d) (Qd : Quadrature d m)
    (t H Qlen r₁ : ℕ) (κ c : ℚ) (B : ℕ) {Tag : Type} [Fintype Tag] [DecidableEq Tag]
    (K : PhiConst2) (X : Hid3.HidIdx3 V d) (Gn : UnivGen d)
    (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V) [IsProbabilityMeasure (muH4 K P X Gn Vl)]
    (ext : Word d t → ℝ) (certEv : Word d t × (Fin t → Fin m) → Hid2.Hid K X.toV2 → ℕ → ℕ → Prop)
    (Ci : ImpCoef d m (Hid2.Hid0 X.toV2)) (cap : ℕ)
    (rq : Word d t → (Fin t → Fin m) → HdT K X (Tag := Tag) →
      ReqDatum (Finset (PcT K P X Gn Vl) × Finset (NmT K P X Gn Vl)) t Qlen d)
    (R7 : D7Rest m P t H Qlen r₁ κ c B (Hid2.Hid0 X.toV2) (HdT K X (Tag := Tag))
      (NmT K P X Gn Vl) (wK (N4 K P X Gn Vl)))
    (Dp : V → ℝ) (rb bexp n : ℕ) (T r M : ℝ),
    K.Ok → 2 ≤ d → (∀ a, 1 ≤ Hid2.ℓA X.toV2 a) → H ≤ K.Hc →
    (∀ w, ext w = maskV P n T t w * cstar d * P.dampU Dp rb bexp t w) →
    ImpStatic K P X Gn Vl → ValsHol K P X Gn Vl r M → ValsBdd P X Vl → ValsMeas4 P X Vl →
    FieldPhidef (model4 P Qd t H Qlen r₁ κ c B K X Gn Vl ext certEv Ci cap rq R7) Dp rb bexp n T

/-- **T-REQEXP v4** (`RDHyps2.reqexp`). -/
def TgtReqexp : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] {d m : ℕ} (P : DirectedProblem V d) (Qd : Quadrature d m)
    (t H Qlen r₁ : ℕ) (κ c : ℚ) (B : ℕ) {Tag : Type} [Fintype Tag] [DecidableEq Tag]
    (K : PhiConst2) (X : Hid3.HidIdx3 V d) (Gn : UnivGen d)
    (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V) [IsProbabilityMeasure (muH4 K P X Gn Vl)]
    (ext : Word d t → ℝ) (certEv : Word d t × (Fin t → Fin m) → Hid2.Hid K X.toV2 → ℕ → ℕ → Prop)
    (Ci : ImpCoef d m (Hid2.Hid0 X.toV2)) (cap : ℕ)
    (rq : Word d t → (Fin t → Fin m) → HdT K X (Tag := Tag) →
      ReqDatum (Finset (PcT K P X Gn Vl) × Finset (NmT K P X Gn Vl)) t Qlen d)
    (R7 : D7Rest m P t H Qlen r₁ κ c B (Hid2.Hid0 X.toV2) (HdT K X (Tag := Tag))
      (NmT K P X Gn Vl) (wK (N4 K P X Gn Vl))) (ξ Ccap : ℝ) (n : ℕ) (s : ℝ),
    2 * (d + 2) ≤ B → cap = cutL Ccap n s →
    (∀ w ρ η, ReqDatumOK cap (iss4 P t K X Gn Vl certEv w ρ η) (auxCl P t K X Gn Vl) (rq w ρ η)) →
    FieldReqexp (model4 P Qd t H Qlen r₁ κ c B K X Gn Vl ext certEv Ci cap rq R7) ξ Ccap n s

/-- **T-CHARGE v4** (`Vals2.ReadCharge2` on `univ4`, FIX-1). -/
def TgtReadCharge : Prop :=
  ∀ (C0 : ℝ), 0 ≤ C0 →
    ∀ {V : Type} [Fintype V] [DecidableEq V] {d m t : ℕ} {Tag : Type} [Fintype Tag]
      [DecidableEq Tag] (K : PhiConst2) (P : DirectedProblem V d) (X : Hid3.HidIdx3 V d)
      (Gn : UnivGen d) (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V),
      ReadChargeCode K P X Gn Vl C0 →
      Vals2.ReadCharge2 K X.toV2 (Vl.toVals2 P.G) C0 (univ4 K Gn t)

/-- **T-Z12REC v4**: the per-record (Z12) modulus on `univ4` from the coding. -/
def TgtZ12Record : Prop :=
  ∀ (d A R0 ρ0 : ℕ) (C0 : ℝ), 0 ≤ C0 → GraphBallCardIface d →
    ∀ {V : Type} [Fintype V] [DecidableEq V] {m t : ℕ} {Tag : Type} [Fintype Tag]
      [DecidableEq Tag] (K : PhiConst2) (P : DirectedProblem V d) (X : Hid3.HidIdx3 V d)
      (Gn : UnivGen d) (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V),
      K.Ok → (∀ u, P.G.degree u ≤ d + 2) → ReadCodeOK X P.G A R0 ρ0 → Ccode d A R0 ρ0 ≤ K.CZ12 →
      ReadChargeCode K P X Gn Vl C0 → ValsBdd P X Vl →
      NZ12Record K P X Gn Vl C0

/-- **T-LOCL45 v4** (`RDHyps2.locl` clauses 4–5 for `model4` v4; `readout.md:57, 72`). -/
def TgtCoefLocl : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] {d m : ℕ} (P : DirectedProblem V d) (Qd : Quadrature d m)
    (t H Qlen r₁ : ℕ) (κ c : ℚ) (B : ℕ) {Tag : Type} [Fintype Tag] [DecidableEq Tag]
    (K : PhiConst2) (X : Hid3.HidIdx3 V d) (Gn : UnivGen d)
    (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V) [IsProbabilityMeasure (muH4 K P X Gn Vl)]
    (ext : Word d t → ℝ) (certEv : Word d t × (Fin t → Fin m) → Hid2.Hid K X.toV2 → ℕ → ℕ → Prop)
    (Ci : ImpCoef d m (Hid2.Hid0 X.toV2)) (cap : ℕ)
    (rq : Word d t → (Fin t → Fin m) → HdT K X (Tag := Tag) →
      ReqDatum (Finset (PcT K P X Gn Vl) × Finset (NmT K P X Gn Vl)) t Qlen d)
    (R7 : D7Rest m P t H Qlen r₁ κ c B (Hid2.Hid0 X.toV2) (HdT K X (Tag := Tag))
      (NmT K P X Gn Vl) (wK (N4 K P X Gn Vl))),
    ImpFacLocal K P X Gn Vl →
    FieldLocl45 (model4 P Qd t H Qlen r₁ κ c B K X Gn Vl ext certEv Ci cap rq R7)

/-- **T-JOINT v4** (P16 rule 5): one instance meets every hypothesis of the v4 field targets at once,
with a nonempty v4 universe holding a record v3 cannot record, and the model's probability instance. -/
def TgtJointWitness : Prop :=
  ∃ (d t : ℕ) (K : PhiConst2) (Gn : UnivGen d),
    K.Ok ∧ 2 ≤ d ∧ (∀ a, 1 ≤ Hid2.ℓA (X1v d).toV2 a) ∧ UnivLocal K Gn t ∧ (univ4 K Gn t).Nonempty ∧
    (∃ I ∈ univ4 K Gn t, ¬ WF2 K t I) ∧
    ∀ m : ℕ, ∃ (Vl : Vals3.Vals d m t (Hid2.Hid0 (X1v d).toV2) Empty Unit)
      (Ci : ImpCoef d m (Hid2.Hid0 (X1v d).toV2)) (M : ℝ),
      ImpSplitOK K (P1v d) (X1v d) Gn Vl Ci ∧ ImpStatic K (P1v d) (X1v d) Gn Vl ∧
      ValsHol K (P1v d) (X1v d) Gn Vl 1 M ∧ ValsBdd (P1v d) (X1v d) Vl ∧
      ValsMeas4 (P1v d) (X1v d) Vl ∧ ImpFacLocal K (P1v d) (X1v d) Gn Vl ∧
      IsProbabilityMeasure (muH4 K (P1v d) (X1v d) Gn Vl)

/-- **T-END v4 (new; COMP-T14 §4 regression check at the model).**  For every path problem, with the
run generator `GnRun t δ` (one end-sentinel run wall `[0, t]`) and the trivial values `valsOne`, the
v4 model's `Φv` has `[u^δ z^{|δ|+1}] = ext w` at every path `w`.  At `P = Path4.pathP N d`,
`w = Path4.wC d t`, `δ = (0,0,1)` this is the coefficient that `CompT14S.phiCoef_eq_zero` forced to
vanish for `RD4L.model4` (v3), the root of `CompT14.model4_not_rdHyps2`. -/
def TgtEndRegression : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] {d m : ℕ} (hd : 0 < d) (P : DirectedProblem V d) (Qd : Quadrature d m) (t H Qlen r₁ : ℕ) (κ c : ℚ) (B : ℕ)
    {Tag : Type} [Fintype Tag] [DecidableEq Tag] (K : PhiConst2) (X : Hid3.HidIdx3 V d)
    (δ : ℕ × ℕ × ℕ)
    [IsProbabilityMeasure (muH4 K P X (GnRun hd t δ) (valsOne m t (Hid2.Hid0 X.toV2) Tag V))]
    (ext : Word d t → ℝ) (certEv : Word d t × (Fin t → Fin m) → Hid2.Hid K X.toV2 → ℕ → ℕ → Prop)
    (Ci : ImpCoef d m (Hid2.Hid0 X.toV2)) (cap : ℕ)
    (rq : Word d t → (Fin t → Fin m) → HdT K X (Tag := Tag) →
      ReqDatum (Finset (PcT K P X (GnRun hd t δ) (valsOne m t (Hid2.Hid0 X.toV2) Tag V)) ×
        Finset (NmT K P X (GnRun hd t δ) (valsOne m t (Hid2.Hid0 X.toV2) Tag V))) t Qlen d)
    (R7 : D7Rest m P t H Qlen r₁ κ c B (Hid2.Hid0 X.toV2) (HdT K X (Tag := Tag))
      (NmT K P X (GnRun hd t δ) (valsOne m t (Hid2.Hid0 X.toV2) Tag V))
      (wK (N4 K P X (GnRun hd t δ) (valsOne m t (Hid2.Hid0 X.toV2) Tag V)))),
    2 ≤ d → K.Ok → (∀ a, 1 ≤ Hid2.ℓA X.toV2 a) →
    ∀ (w : Word d t) (ρ : Fin t → Fin m) (v : ℂ),
      (model4 P Qd t H Qlen r₁ κ c B K X (GnRun hd t δ) (valsOne m t (Hid2.Hid0 X.toV2) Tag V)
          ext certEv Ci cap rq R7).base.Φv w ρ δ (δ.1 + δ.2.1 + δ.2.2 + 1) v = (ext w : ℂ)

end CritFPTAS.RD4V4
