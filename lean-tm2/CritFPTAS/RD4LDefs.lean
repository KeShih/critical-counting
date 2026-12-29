import CritFPTAS.SCB25Defs

/-!
# RD4 (PD-INST): definitions, the concrete readout model and statement abbreviations (`RD4LDefs`)

Obligation `rd4` (DAG node `RD4`, `reports/simplify/phase0/CORRECTED-DAG.md:116`). Design log:
`formalization/reports/RD4-design.md`. This module is **sorry-free**: definitions and `Prop`-valued
statement abbreviations only. Node statements live in `RD4LNodes.lean`, targets in `RD4L.lean`.

## What RD4 delivers (consumer: `AH.RDHyps2`, `AHRDv2Model.lean:143`, fields `rd4`, `phidef`,
`names`, `xsplit`, `reqexp`; then RD5 `rd5_identity_v2`)

* `model4` — **the concrete M2 v2 readout model** built from Φ v3 (`SCPhi3Valid.PhiIn3`) with the
  permanent set `SCB25.permBare` (frozen SC-B25; `SCPhi3Valid.permD` reads the off-by-one
  `Vals2.pathVtx`, `SCB25-design.md` §0), the D6-VALS bundle `Vals3.Vals`, and the D7 objects:
  names = `NameKey`s, the **faithful static coefficient** `coef4` (the implicit weight omitting the
  terminal forecast factor, keeping the (A20) and (Z12) factors, `readout.md:33, 39`), the `W` law
  `wK/wP/wV N4`, and the D7-Q request product `qbReq` (`packets.md:15–27`).
* the five field statements at `model4` (`FieldRd4`, `FieldPhidef`, `FieldNames`, `FieldXsplit`,
  `FieldReqexp`, verbatim bodies of the `RDHyps2` fields);
* the (Z12) consumer statements on the read universe (`Vals2.HJ2`, `Vals2.HCount2`,
  `Vals2.ReadCharge2`, `SCPhi2Vals.lean:300–322`) and the per-record (Z12) modulus
  (`Z12RecBoundStmt`);
* `NpermStmt`: the obstacle count `|obs| ≤ (g+1)(2 + C_d R^obs)` from PI-COUNT.

## Named hypotheses (all listed; live DAG owners in the design log §6)

* `PiCountIface` — SC-B25 `target_pi_count` (frozen, `SCB25.lean:56`), verbatim with
  `SCB25.piCountC` unfolded to `piC` (`SCB25.lean` is not importable: it imports a skeleton).
* `GraphBallCardIface` — SC-SHORTENING `GraphBallCardStmt` (frozen, `SCShortDefs.lean:1508`),
  verbatim (it mentions no SC-SHORTENING definition).
* `UnivLocal` (SC-COVER: ConvP.2 `marks ⊆ [f−1, l]`, incidence ids local), `ImpStatic`, `ValsHol`
  (SC-SHORTENING), `ImpSplitOK` (SC-WORDS with SC-PROJECTION), `ImpFacLocal`, `ValsBdd`, `ValsMeas4`
  (SC-COVER for the tags, SC-SHORTENING for the (Z12) data, SC-WORDS/SC-PROJECTION for values and
  forecasts), `ReqDatumOK` (RD14), `ReadCodeOK`, `ReadChargeCode` (SC-SHORTENING §4).

## v1 (statement review 2026-12-25, design log "Statement review and changes")

`K.Ok` added to `valid_union`, `forbids_meets`, `names_none` and `TgtPDLaws` (false at `g = 0`);
`ReadChargeCode` is the per-record budget; new `ImpFacLocal`, `FieldLocl45`, `TgtCoefLocl`,
`TgtJointWitness`; `NValsWitness` covers all Vals specs; `NUnivWitness` gives `2 ≤ d`.
-/

noncomputable section


namespace CritFPTAS.RD4L

open Finset MeasureTheory CritFPTAS.SC.Phi CritFPTAS.AH

/-! ## 1. Upstream interfaces copied verbatim (LOCAL_WORKFLOW §4c) -/

/-- `SCB25.piCountC` (`SCB25.lean:48`), restated (SCB25.lean imports the SC-B25 skeleton). -/
def piC (d : ℕ) : ℕ := 1 + 2 * (1 + (d + 1) + (d + 1) * (d + 1))

/-- **PI-COUNT** (frozen `SCB25.target_pi_count`, `SCB25.lean:52`; `words.md:15`). -/
def PiCountIface : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] {d t : ℕ} (hd : 1 ≤ d) (P : DirectedProblem V d)
    (w : Word d t), (P.bareRun w).isSome = true →
    (SCB25.permBare P w).card ≤
      2 + (SCB25.missBare P w).card + (1 + (d + 1) + (d + 1) * (d + 1)) *
        (SCB25.laterEndsBare P w).card ∧
    (SCB25.missBare P w).card ≤ SCB25.Robs P w ∧
    (SCB25.laterEndsBare P w).card ≤ 2 * SCB25.Robs P w ∧
    (SCB25.permBare P w).card ≤ 2 + piC d * SCB25.Robs P w

/-- **Graph ball count** (frozen `SCShort.GraphBallCardStmt`, `SCShortDefs.lean:1508`; `shortening.md:162`). -/
def GraphBallCardIface (n : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ u, G.degree u ≤ (n + 1) + 1) → ∀ (z : V) (rad : ℕ),
      ((univ.filter (fun u : V => G.edist z u ≤ rad)).card : ℝ) ≤
        (((n + 1) + 1 : ℕ) : ℝ) ^ (rad + 1)

/-! ## 2. The Φ v3 bundle with the bare-path permanent set -/

section Bundle

variable {V : Type} [Fintype V] [DecidableEq V] {d m t : ℕ} {Tag : Type} [Fintype Tag]
  [DecidableEq Tag] (K : PhiConst2) (P : DirectedProblem V d) (X : Hid3.HidIdx3 V d)
  (Gn : UnivGen d) (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V)

/-- Φ v3 inputs with `Π = SCB25.permBare` (`SCPhi3Valid.lean:423`, `SCB25Defs.lean:122`). -/
def In4 : PhiIn3 d (Word d t × (Fin t → Fin m)) where
  toIn2 := Vals2.mkIn K P X.toV2 Gn (Vl.toVals2 P.G) fun p => obsOf K.g (SCB25.permBare P p.1)
  perm := fun p => SCB25.permBare P p.1

/-- Retained pieces (record, Taylor order) (`SCPhi2Read.lean:65`). -/
abbrev PcT := {x // x ∈ (In4 K P X Gn Vl).toIn2.pieceSetR K t}

/-- Retained names = keys (`SCPhi2Read.lean:73`). -/
abbrev NmT := {n // n ∈ (In4 K P X Gn Vl).toIn2.nameSetR K t}

/-- M2's `ΦHid` = Φ's hidden data × (A20) atoms (`d6phi3/Comp3.lean`, `SCPhi2Hid.lean:198`). -/
abbrev HdT := Hid2.Hid K X.toV2 × (Tag → Fin (2 * K.M20 + 1) × Fin (2 * K.M20 + 1))

/-- M2's `μΦ` (`SCPhi2Hid.lean:198`, `SCPhi3Hid.lean:166`). -/
abbrev muH4 : Measure (HdT K X (Tag := Tag)) :=
  Hid2.withA20 (X.muPhi3 K P) ((In4 K P X Gn Vl).toIn2.a20Law K)

/-- The `W`-law order: the number of candidate clusters (`AHRDModel.lean:465`, `W_mom`). -/
abbrev N4 : ℕ := Fintype.card (Finset (PcT K P X Gn Vl) × Finset (NmT K P X Gn Vl))

/-- The names of `NK` as M2's `NKind` (`d6phi3/Comp3.lean`). -/
def toNKind : NK d → NKind d
  | .O => .O
  | .P => .P
  | .D x => .D x

end Bundle

/-! ## 3. The faithful static coefficient of a name (D7; `readout.md:33, 39, 72, 100`) -/

/-- D6-VALS split datum: static coefficient of an implicit record, typed (`readout.md:57, 72`). -/
structure ImpCoef (d m : ℕ) (Hd : Type) where
  /-- class S (`O`, `P`): slot path and the letter–priority window of the padded interval -/
  cS : Hd → List (Option (Fin d)) → List (Letter d × Fin m) → IRec2 d → ℂ
  /-- class D: letter–priority prefix before the pivot -/
  cD : Hd → List (Letter d × Fin m) → IRec2 d → ℂ

section Coef

variable {V : Type} [Fintype V] [DecidableEq V] {d m t : ℕ} {Tag : Type} [Fintype Tag]
  [DecidableEq Tag] (K : PhiConst2) (P : DirectedProblem V d) (X : Hid3.HidIdx3 V d)
  (Gn : UnivGen d) (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V)

/-- The static coefficient value of an implicit record `I` at name key `n` (`readout.md:57, 72`). -/
def ImpCoef.at {Hd : Type} (C : ImpCoef d m Hd) (w : Word d t) (ρ : Fin t → Fin m) (η0 : Hd)
    (I : IRec2 d) (n : NameKey d) : ℂ :=
  match n.kind with
  | .D _ => C.cD η0 (Vals2.lpPre w ρ (n.st + n.off)) I
  | _ => C.cS η0 (Vals2.slotAll w) (Vals2.lpWin w ρ (Ico n.st (n.st + n.len))) I

/-- Terminal forecast factor of a key: `fore` (O, P) or `(1 − d 1{J=x}) B_{jx}` (D) (`readout.md:33, 100`). -/
def foreFac (w : Word d t) (η0 : Hid2.Hid0 X.toV2) (n : NameKey d) : ℂ :=
  match n.kind with
  | .D x => (1 - (d : ℂ) * (if slotChron w (n.st + n.off) = some x then 1 else 0)) *
      (Vl.toVals2 P.G).Bsl w η0 (n.st + n.off) x
  | _ => (Vl.toVals2 P.G).fore w η0 n

/-- The (Z12) factor of a record at the trials of `η` (`SCPhi2Vals.lean:270`, `shortening.md:153`). -/
def z12Rec (p : Word d t × (Fin t → Fin m)) (I : IRec2 d) (η : Hid2.Hid K X.toV2) : ℂ :=
  Vals2.z12Fac K X.toV2 ((Vl.toVals2 P.G).uZ p (Hid2.drop K X.toV2 η))
    ((Vl.toVals2 P.G).rdCode p I) ((Vl.toVals2 P.G).emCode p I) (Hid2.trials K X.toV2 η)

/-- Record-level coefficient monomial: `wRet I 0` with `val(0)` replaced by `c` (`SCPhi2Read.lean:77`). -/
def impMono (p : Word d t × (Fin t → Fin m)) (I : IRec2 d) (η : Hid2.Hid K X.toV2)
    (a : (In4 K P X Gn Vl).toIn2.A20H K) (cI : ℂ) : RPol :=
  MvPolynomial.C (PhiIn.sgnC I.base.sgn * (cI * z12Rec K P X Vl p I η) *
      (In4 K P X Gn Vl).toIn2.a20Fac K p I η a) *
    PhiIn.monoU I.base.udeg * MvPolynomial.X 3 ^ I.base.cost K.toV1 * MvPolynomial.X 4 ^ 0 *
      MvPolynomial.X 5 ^ I.base.aux

open Classical in
/-- **The static coefficient of a name** (`readout.md:33`: "omitting terminal forecast factors"). -/
def coef4 (C : ImpCoef d m (Hid2.Hid0 X.toV2)) (w : Word d t) (ρ : Fin t → Fin m)
    (η : HdT K X (Tag := Tag)) (n : NmT K P X Gn Vl) : RPol :=
  ∑ I ∈ ((In4 K P X Gn Vl).toIn2.nameRecR K t).filter (fun I => I.key K = n.1),
    impMono K P X Gn Vl (w, ρ) I η.1 η.2 (C.at w ρ (Hid2.drop K X.toV2 η.1) I n.1)

end Coef

/-! ## 4. D7-Q: the request product (`packets.md:15–29`; W-D §3.8 one table per kind) -/

/-- **D7-Q request datum**: issuing departure/table of a cluster, canonical string of a set (`packets.md:15, 37`). -/
structure ReqDatum (Cl : Type) (t Qlen d : ℕ) where
  site : Cl → Option (Fin t × Fin (4 + 4))
  enc : Fin t → Fin (4 + 4) → Finset Cl → Option (ReqLab Qlen d)

section Req

variable {Cl : Type} [DecidableEq Cl] {t Qlen d : ℕ}

/-- The clusters issued at departure `j`, table `i`. -/
def ReqDatum.at (R : ReqDatum Cl t Qlen d) (iss : Finset Cl) (j : Fin t) (i : Fin (4 + 4)) :
    Finset Cl :=
  iss.filter fun c => R.site c = some (j, i)

open Classical in
/-- **The pathwise request product `Q_b`** (`packets.md:15, 27`: one trial per table and departure,
`B^q` on the selected set, truncated at auxiliary degree `cap`, `packets.md:29`). -/
def qbReq (cap B : ℕ) (iss : Finset Cl) (Wt : Cl → RPol) (R : ReqDatum Cl t Qlen d)
    (x : Fin t → Fin (4 + 4) → ReqLab Qlen d) : RPol :=
  truncE cap (∏ j : Fin t, ∏ i : Fin (4 + 4),
    (1 + ∑ S ∈ (R.at iss j i).powerset.filter (fun S => S.Nonempty),
      if R.enc j i S = some (x j i) then
        MvPolynomial.C ((B : ℂ) ^ ((x j i).1 : ℕ)) * ∏ c ∈ S, Wt c
      else 0))

/-- **Well-formed request datum** (`packets.md:15, 27, 29`): sites, nonempty strings, unencoded sets above
the cap; met by a constant `enc` (shortness, injectivity, hits = encoded sets: RD11 `realQ`/`normQ`/`qdeg`). -/
def ReqDatumOK (cap : ℕ) (iss : Finset Cl) (auxOf : Cl → ℕ) (R : ReqDatum Cl t Qlen d) : Prop :=
  (∀ c ∈ iss, (R.site c).isSome) ∧
  (∀ j i S s, R.enc j i S = some s → 1 ≤ (s.1 : ℕ)) ∧
  (∀ j i S, S ⊆ R.at iss j i → S.Nonempty → R.enc j i S = none → cap < ∑ c ∈ S, auxOf c)

end Req

/-! ## 5. The concrete model -/

/-- The D7 data RD4 does not read (`d6phi3/Comp3.lean` `mkRDModelV1` arguments; owners D7-Q/RD11). -/
structure D7Rest {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} (m : ℕ) (P : DirectedProblem V d)
    (t H Qlen r₁ : ℕ) (κ c : ℚ) (B : ℕ) (Hd0 Hd Nm : Type) (WKn : ℕ) where
  degU : ℕ
  degZ : ℕ
  dom : Set ℂ
  Oth : Type
  [fOth : Fintype Oth]
  othLaw : Oth → ℝ
  succP : Hd0 → RHidT t H WKn 2 Nm Oth → List (Letter d × Fin m) → Fin (4 + 4) →
    List (Fin (d + 2)) → Prop
  yS : Hd → (V × MoveType V d → Fin m) → RHidT t H WKn 2 Nm Oth → (Fin 6 → ℂ) →
    LocalScalar V d (readTable P H κ c B Qlen r₁).k ℂ
  yD : Hd → (V × MoveType V d → Fin m) → RHidT t H WKn 2 Nm Oth → (Fin 6 → ℂ) →
    LocalScalar V d (readTable P H κ c B Qlen r₁).k ℂ
  EQ : Type
  [nEQ : NormedAddCommGroup EQ]
  [iEQ : InnerProductSpace ℂ EQ]
  uQ : EQ
  vQ : EQ
  MQ : Hd → (V × MoveType V d → Fin m) → RHidT t H WKn 2 Nm Oth → (Fin 6 → ℂ) →
    LabMatsK ℂ V d (readTable P H κ c B Qlen r₁).k (readLabKernel P H κ c B Qlen r₁).Lab EQ
  hitQ : Hd → (V × MoveType V d → Fin m) → RHidT t H WKn 2 Nm Oth →
    LabHitPred V d (readTable P H κ c B Qlen r₁).k (readLabKernel P H κ c B Qlen r₁).Lab
  scaleQ : ℝ

attribute [instance] D7Rest.fOth D7Rest.nEQ D7Rest.iEQ

section Model

variable {V : Type} [Fintype V] [DecidableEq V] {d m : ℕ} (P : DirectedProblem V d)
  (Qd : Quadrature d m) (t H Qlen r₁ : ℕ) (κ c : ℚ) (B : ℕ) {Tag : Type} [Fintype Tag]
  [DecidableEq Tag] (K : PhiConst2) (X : Hid3.HidIdx3 V d) (Gn : UnivGen d)
  (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V)

/-- The PD core data at a path and hidden datum (`SCPhi3Valid.lean:399`). -/
abbrev pd4 (w : Word d t) (ρ : Fin t → Fin m) (η : HdT K X (Tag := Tag)) :
    PlacementData RPol :=
  (In4 K P X Gn Vl).pdCore K t (w, ρ) η.1 η.2

/-- The issued clusters (`SCPhi3Valid.lean:404`; certificates `certEv`, owner CERT). -/
abbrev iss4 (certEv : Word d t × (Fin t → Fin m) → Hid2.Hid K X.toV2 → ℕ → ℕ → Prop)
    (w : Word d t) (ρ : Fin t → Fin m) (η : HdT K X (Tag := Tag)) :
    Finset (Finset (PcT K P X Gn Vl) × Finset (NmT K P X Gn Vl)) :=
  (In4 K P X Gn Vl).issued K certEv t (w, ρ) η.1 η.2

/-- The issued-cluster weight of `Qiss` (`AHRDModel.lean:394`), with `W`, `ξ'` given. -/
def wtCl (w : Word d t) (ρ : Fin t → Fin m) (η : HdT K X (Tag := Tag)) (W : Fin (t + 1) → ℂ)
    (ξ' : NmT K P X Gn Vl → ℂ) (cl : Finset (PcT K P X Gn Vl) × Finset (NmT K P X Gn Vl)) :
    RPol :=
  (pd4 P t K X Gn Vl w ρ η).wrec cl.1 *
    (∏ a ∈ cl.2, (-(MvPolynomial.C ((starRingEnd ℂ) (ξ' a))) *
      MvPolynomial.X 5 ^ (siteSet t a.1.padPos).card)) *
    ∏ s ∈ cl.1.biUnion (fun x => siteSet t (x.1.1.base.supp K.toV1)) ∪
        cl.2.biUnion (fun n => siteSet t n.1.padPos), MvPolynomial.C (W s)

/-- Auxiliary degree of a cluster weight: `Σ aux + Σ |pad|` (`packets.md:27, 110`). -/
def auxCl (cl : Finset (PcT K P X Gn Vl) × Finset (NmT K P X Gn Vl)) : ℕ :=
  (∑ x ∈ cl.1, x.1.1.base.aux) + ∑ a ∈ cl.2, (siteSet t a.1.padPos).card

/-- **The concrete readout model, v1 part** (`d6phi3/Comp3.lean` `mkRDModelV1`, RD4 repairs §5). -/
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

/-- **The concrete M2 v2 readout model** (`AHRDv2Model.lean:93`; forecasts from D6-VALS, `d6phi3/Comp3.lean` `mkV2`). -/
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

/-! ## 6. Named input specifications (D6-UNIV, D6-VALS, D7-Q, D6-HID; design log §6) -/

section Specs

variable {V : Type} [Fintype V] [DecidableEq V] {d m t : ℕ} {Tag : Type} [Fintype Tag]
  [DecidableEq Tag] (K : PhiConst2) (P : DirectedProblem V d) (X : Hid3.HidIdx3 V d)
  (Gn : UnivGen d) (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V)

/-- **Generator coding** (owner SC-COVER): marks in `[f − ℓ₀, l]` (ConvP.2, `cover.md:8`); incidence ids local (INV-0, A2 P-5). -/
def UnivLocal (tt : ℕ) : Prop :=
  (∀ I ∈ univ2 K Gn tt, ∀ x ∈ I.base.marks, I.base.first - ell0 ≤ x ∧ x ≤ I.base.last) ∧
  (∀ I ∈ univ2 K Gn tt, ∀ J ∈ univ2 K Gn tt, Disjoint (I.base.pad K.toV1) (J.base.pad K.toV1) →
    Disjoint I.rids.toFinset J.rids.toFinset)

/-- **D6-VALS**: implicit values are static in `v` (`readout.md:7`; SCPHI-design §12.4 P4 (d)). -/
def ImpStatic : Prop :=
  ∀ (p : Word d t × (Fin t → Fin m)), ∀ I ∈ (In4 K P X Gn Vl).toIn2.nameRecR K t,
    ∀ (η0 : Hid2.Hid0 X.toV2) (v : ℂ),
      Vals2.val0 X.toV2 (Vl.toVals2 P.G) p I η0 v = Vals2.val0 X.toV2 (Vl.toVals2 P.G) p I η0 0

/-- **D6-VALS split**: implicit value = terminal forecast factor × static coefficient (`readout.md:33, 100`). -/
def ImpSplitOK (Ci : ImpCoef d m (Hid2.Hid0 X.toV2)) : Prop :=
  ∀ (w : Word d t) (ρ : Fin t → Fin m), ∀ I ∈ (In4 K P X Gn Vl).toIn2.nameRecR K t,
    ∀ η0 : Hid2.Hid0 X.toV2,
      Vals2.val0 X.toV2 (Vl.toVals2 P.G) (w, ρ) I η0 0 =
        foreFac P X Vl w η0 (I.key K) * Ci.at w ρ η0 I (I.key K)

/-- **D6-VALS holomorphy**: record values holomorphic and bounded on a disc (`shortening.md:46`, (Z5)). -/
def ValsHol (r M : ℝ) : Prop :=
  0 < r ∧ ∀ (p : Word d t × (Fin t → Fin m)), ∀ I ∈ (In4 K P X Gn Vl).toIn2.pieceSet K t,
    ∀ η0 : Hid2.Hid0 X.toV2,
      DifferentiableOn ℂ (Vals2.val0 X.toV2 (Vl.toVals2 P.G) p I η0) (Metric.ball 0 r) ∧
      ∀ v ∈ Metric.ball (0 : ℂ) r, ‖Vals2.val0 X.toV2 (Vl.toVals2 P.G) p I η0 v‖ ≤ M

/-- **D6-VALS bounds**: `|u_{aj}| ≤ 1` (`shortening.md:152`); (A20) multiplicities bounded in `η`. -/
def ValsBdd : Prop :=
  (∀ p η0 a j, ‖(Vl.toVals2 P.G).uZ p η0 a j‖ ≤ 1) ∧
  ∀ p I τ, ∃ D : ℕ, ∀ η0, (Vl.toVals2 P.G).dem p η0 I τ ≤ D ∧ (Vl.toVals2 P.G).oth p η0 I τ ≤ D

/-- **D6-VALS measurability** (`SCPhi2Vals.lean:338` `ValsMeas` + tags and filters; implicit in the expectations). -/
def ValsMeas4 : Prop :=
  Vals2.ValsMeas X.toV2 (Vl.toVals2 P.G) ∧
  (∀ p I τ, Measurable (fun η0 => (Vl.toVals2 P.G).dem p η0 I τ) ∧
    Measurable (fun η0 => (Vl.toVals2 P.G).oth p η0 I τ)) ∧
  ∀ p I J, MeasurableSet {η0 : Hid2.Hid0 X.toV2 | (Vl.toVals2 P.G).filt p η0 I J}

/-- **(Z12) read coding** (`shortening.md:145–149`): charges `≥ 1`, labels within `R₀ℓ` of the issuer,
`≤ ρ₀` labels per vertex, `≤ A^ℓ` reads of charge `ℓ` per issuer. -/
def ReadCodeOK (G : SimpleGraph V) (A R0 ρ0 : ℕ) : Prop :=
  (∀ a ∈ X.Ard, 1 ≤ X.ℓZ a) ∧
  (∀ a ∈ X.Ard, ∀ j ∈ X.JZ a, G.edist (X.rdIss a) (X.emIss j) ≤ (R0 * X.ℓZ a : ℕ)) ∧
  (∀ a ∈ X.Ard, ∀ z : V, ((X.JZ a).filter fun j => X.emIss j = z).card ≤ ρ0) ∧
  (∀ (z : V) (l : ℕ), (X.Ard.filter fun a => X.rdIss a = z ∧ X.ℓZ a = l).card ≤ A ^ l)

/-- **Read charge budget** (SC-SHORTENING §4; `shortening.md:145`, charge ≈ description length incl. `1+R+k` and word interval; FIX-1): per record. -/
def ReadChargeCode (C0 : ℝ) : Prop :=
  ∀ (p : Word d t × (Fin t → Fin m)), ∀ I ∈ univ2 K Gn t,
    (∑ δ ∈ I.reads, (X.ℓZ ((Vl.toVals2 P.G).rdEnc p I δ) : ℝ)) ≤ C0 * I.base.cost K.toV1

/-- The path data an implicit factor may read: slot path (class S, `readout.md:57`) or prefix before the pivot (class D, `:72`). -/
def ImpAgree (n : NameKey d) (p p' : Word d t × (Fin t → Fin m)) : Prop :=
  match n.kind with
  | .D _ => Vals2.lpPre p.1 p.2 (n.st + n.off) = Vals2.lpPre p'.1 p'.2 (n.st + n.off)
  | _ => Vals2.slotAll p.1 = Vals2.slotAll p'.1

/-- **D6-VALS locality of implicit (A20)/(Z12) data** (`readout.md:57`, "All other multipliers … are independent of those priorities"). -/
def ImpFacLocal : Prop :=
  ∀ I ∈ (In4 K P X Gn Vl).toIn2.nameRecR K t, ∀ p p' : Word d t × (Fin t → Fin m),
    ImpAgree (I.key K) p p' →
      (Vl.toVals2 P.G).emCode p I = (Vl.toVals2 P.G).emCode p' I ∧
      ∀ η0 : Hid2.Hid0 X.toV2,
        (∀ a ∈ X.Ard, ∀ j ∈ (Vl.toVals2 P.G).emCode p I,
          (Vl.toVals2 P.G).uZ p η0 a j = (Vl.toVals2 P.G).uZ p' η0 a j) ∧
        ∀ τ, (Vl.toVals2 P.G).dem p η0 I τ = (Vl.toVals2 P.G).dem p' η0 I τ ∧
          (Vl.toVals2 P.G).oth p η0 I τ = (Vl.toVals2 P.G).oth p' η0 I τ

end Specs

/-- **The (Z12) counting constant** `Z12.C` (PARAMS-SC row 47e), from the code parameters and `d`. -/
def Ccode (d A R0 ρ0 : ℕ) : ℝ :=
  Real.log (A + 1) + Real.log (ρ0 + 1) + (R0 + 1) * Real.log (d + 2)

/-! ## 7. Intermediate placement sums for `phidef` (record level, Taylor-expanded, retained) -/

section Poly

variable {V : Type} [Fintype V] [DecidableEq V] {d m t : ℕ} {Tag : Type} [Fintype Tag]
  [DecidableEq Tag] (K : PhiConst2) (P : DirectedProblem V d) (X : Hid3.HidIdx3 V d)
  (Gn : UnivGen d) (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V)

open Classical in
/-- Record-level placement sum with each value Taylor-expanded to order `H_c` (`SCPhi3Valid.lean:350`). -/
def phiPolyT (p : Word d t × (Fin t → Fin m)) (η : Hid2.Hid K X.toV2)
    (a : (In4 K P X Gn Vl).toIn2.A20H K) : RPol :=
  ∑ R ∈ ((In4 K P X Gn Vl).toIn2.pieceSet K t).powerset,
    ∑ D ∈ ((In4 K P X Gn Vl).toIn2.nameSet K t).powerset,
      if PValidR3 K id id ((In4 K P X Gn Vl).toIn2.filt p η) ((In4 K P X Gn Vl).perm p) R D then
        (∏ I ∈ R, ∑ b ∈ range (K.Hc + 1), (In4 K P X Gn Vl).toIn2.wRet K p I b η a) *
          ∏ J ∈ D, ∑ b ∈ range (K.Hc + 1), (In4 K P X Gn Vl).toIn2.wRet K p J b η a
      else 0

open Classical in
/-- Retained record-level sum: costs `≤ H_c`, names at Taylor order `0` (`packets.md:83`). -/
def phiPolyR (p : Word d t × (Fin t → Fin m)) (η : Hid2.Hid K X.toV2)
    (a : (In4 K P X Gn Vl).toIn2.A20H K) : RPol :=
  ∑ R ∈ (((In4 K P X Gn Vl).toIn2.pieceSet K t).filter fun I => I.base.cost K.toV1 ≤ K.Hc).powerset,
    ∑ D ∈ ((In4 K P X Gn Vl).toIn2.nameRecR K t).powerset,
      if PValidR3 K id id ((In4 K P X Gn Vl).toIn2.filt p η) ((In4 K P X Gn Vl).perm p) R D then
        (∏ I ∈ R, ∑ b ∈ range (K.Hc + 1), (In4 K P X Gn Vl).toIn2.wRet K p I b η a) *
          ∏ J ∈ D, (In4 K P X Gn Vl).toIn2.wRet K p J 0 η a
      else 0

end Poly

/-! ## 8. The five `RDHyps2` field bodies (verbatim, `AHRDv2Model.lean:178–201`) -/

section Fields

variable {V : Type} [Fintype V] [DecidableEq V] {d m : ℕ} {P : DirectedProblem V d}
  {Qd : Quadrature d m} {t H Qlen r₁ : ℕ} {κ c : ℚ} {B : ℕ}
  (𝓜 : RDModel2 P Qd t H Qlen r₁ κ c B)

open Classical in
/-- `RDHyps2.phidef` (`AHRDv2Model.lean:178`). -/
def FieldPhidef (Dp : V → ℝ) (rb bexp n : ℕ) (T : ℝ) : Prop :=
  ∀ (w : Word d t), P.live w → ∀ ρ (α : ℕ × ℕ × ℕ) (k β : ℕ),
    α.1 + α.2.1 + α.2.2 ≤ H → k ≤ H → β ≤ H →
    Integrable (fun η => coefRet α k β
      (∑ 𝔭 ∈ univ.filter (𝓜.base.PValid w ρ η), 𝓜.base.wPl w ρ η 𝔭)) 𝓜.base.μΦ ∧
    taylorCoef β (𝓜.base.Φv w ρ α k) =
      ((maskV P n T t w * cstar d * P.dampU Dp rb bexp t w : ℝ) : ℂ) *
        ∫ η, coefRet α k β (∑ 𝔭 ∈ univ.filter (𝓜.base.PValid w ρ η), 𝓜.base.wPl w ρ η 𝔭)
          ∂𝓜.base.μΦ

open Classical in
/-- `RDHyps2.rd4` (`AHRDv2Model.lean:190`). -/
def FieldRd4 (ξ : ℝ) : Prop := ∀ w ρ η, PlacementLawsCore (𝓜.base.toPD ξ w ρ η)

open Classical in
/-- `RDHyps2.names` (`AHRDv2Model.lean:192`). -/
def FieldNames : Prop :=
  ∀ n, (∀ a, 𝓜.base.nIv n = some a →
      𝓜.base.pad n = univ.filter (fun τ : Fin (t + 1) => (τ : ℕ) ∈ a.times) ∧
      (a.cls = false → a.off + 1 = a.len) ∧
      (a.cls = true ↔ ∃ x, 𝓜.base.nKind n = NKind.D x) ∧
      (a.cls = true → ((procTime a : Fin (t + 1)) : ℕ) < t)) ∧
    (𝓜.base.nIv n = none → H < (𝓜.base.pad n).card)

open Classical in
/-- `RDHyps2.xsplit` (`AHRDv2Model.lean:204`). -/
def FieldXsplit : Prop :=
  ∀ w ρ η n,
    (∀ x, 𝓜.base.nKind n = NKind.D x → ∀ a, 𝓜.base.nIv n = some a →
      𝓜.base.xImp w ρ η n = MvPolynomial.C ((1 - (d : ℂ) *
        (if slotChron w (procTime a) = some x then 1 else 0)) * 𝓜.Bsl w η (procTime a) x) *
        𝓜.base.coef w ρ η n) ∧
    ((𝓜.base.nKind n = NKind.O ∨ 𝓜.base.nKind n = NKind.P) →
      𝓜.base.xImp w ρ η n = MvPolynomial.C (𝓜.fore w η n) * 𝓜.base.coef w ρ η n)

open Classical in
/-- `RDHyps2.reqexp` (`AHRDv2Model.lean:213`). -/
def FieldReqexp (ξ Ccap : ℝ) (n : ℕ) (s : ℝ) : Prop :=
  ∀ (w : Word d t), P.live w → ∀ ρ η (h : 𝓜.base.Hd),
    (∑ x : Fin t → Fin (4 + 4) → ReqLab Qlen d,
        (((∏ j, ∏ i, (reqLabLaw d B Qlen (x j i) : ℝ)) : ℝ) : ℂ) • 𝓜.base.Qb w ρ η h x =
      truncE (cutL Ccap n s) (𝓜.base.Qiss w ρ η (𝓜.base.Wof h) (𝓜.base.ξof h))) ∧
    𝓜.base.issued w ρ η ⊆ (𝓜.base.toPD ξ w ρ η).candidates

/-- `RDHyps2.locl` clauses 4–5, the static coefficients (`AHRDv2Model.lean:248`; `readout.md:57, 72`). -/
def FieldLocl45 : Prop :=
  ∀ w w' (ρ ρ' : Fin t → Fin m) η,
    (∀ n a, 𝓜.base.nIv n = some a → a.cls = false → (∀ τ : ℕ, slotChron w τ = slotChron w' τ) →
      (∀ k : Fin t, (k : ℕ) ∈ a.times → letterAt w k = letterAt w' k ∧ ρ (Fin.rev k) = ρ' (Fin.rev k)) →
      𝓜.base.coef w ρ η n = 𝓜.base.coef w' ρ' η n) ∧
    (∀ n a, 𝓜.base.nIv n = some a → a.cls = true →
      (∀ k : Fin t, (k : ℕ) < procTime a → letterAt w k = letterAt w' k ∧
        ρ (Fin.rev k) = ρ' (Fin.rev k)) →
      𝓜.base.coef w ρ η n = 𝓜.base.coef w' ρ' η n)

end Fields

/-! ## 9. Node statements (`RD4LNodes.lean`; each one clear lemma) -/

section NodeStmts

variable {V : Type} [Fintype V] [DecidableEq V] {d m t : ℕ} {Tag : Type} [Fintype Tag]
  [DecidableEq Tag] (K : PhiConst2) (P : DirectedProblem V d) (X : Hid3.HidIdx3 V d)
  (Gn : UnivGen d) (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V)

/-! ### A. The placement laws (L1)–(L4), (L6) (W-D §2.3) -/

/-- A1: piece supports are nonempty (padded span ⊆ support, `SCPhiPlace.lean:286`). -/
def NSuppNe : Prop := ∀ x : PcT K P X Gn Vl, (siteSet t (x.1.1.base.supp K.toV1)).Nonempty

/-- A2: name (correction) supports are nonempty (`SCPhi2Place.lean:539`). -/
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

/-- A6 (L2): placement validity splits (`packets.md:110`; sites vs positions, SCPHI §12.4 P4). -/
def NPValidIff : Prop :=
  ∀ (w : Word d t) (ρ : Fin t → Fin m) (η : HdT K X (Tag := Tag))
    (𝔭 : Finset (PcT K P X Gn Vl) × Finset (NmT K P X Gn Vl)),
    (pd4 P t K X Gn Vl w ρ η).PValid 𝔭 ↔
      (pd4 P t K X Gn Vl w ρ η).valid ((pd4 P t K X Gn Vl w ρ η).split 𝔭).1 ∧
      (pd4 P t K X Gn Vl w ρ η).PadDisjoint ((pd4 P t K X Gn Vl w ρ η).split 𝔭).2 ∧
      ∀ a ∈ ((pd4 P t K X Gn Vl w ρ η).split 𝔭).2,
        ¬ (pd4 P t K X Gn Vl w ρ η).Forb ((pd4 P t K X Gn Vl w ρ η).split 𝔭).1 a

/-- A7 (L4): an exclusion meets its cause (`packets.md:121`; W-D §3.2 L4). -/
def NForbidsMeets : Prop :=
  ∀ (w : Word d t) (ρ : Fin t → Fin m) (η : HdT K X (Tag := Tag)) (x : PcT K P X Gn Vl)
    (n : NmT K P X Gn Vl), (pd4 P t K X Gn Vl w ρ η).forbids x n →
      ¬ Disjoint ((pd4 P t K X Gn Vl w ρ η).csupp n) ((pd4 P t K X Gn Vl w ρ η).supp x)

/-! ### B. Names and scheduled intervals (`readout.md:11, 108`; `packets.md:108`) -/

/-- B1: a scheduled name: padded positions = interval times; offsets and classes (`readout.md:11`). -/
def NNamesSome (H : ℕ) : Prop :=
  ∀ (n : NmT K P X Gn Vl) (a : SchedInterval (t + 1) H), n.1.schedIv t H = some a →
    siteSet t n.1.padPos = univ.filter (fun τ : Fin (t + 1) => (τ : ℕ) ∈ a.times) ∧
    (a.cls = false → a.off + 1 = a.len) ∧
    (a.cls = true ↔ ∃ x, toNKind n.1.kind = NKind.D x) ∧
    (a.cls = true → ((procTime a : Fin (t + 1)) : ℕ) < t)

/-- B2: an unscheduled name is longer than the cutoff (`readout.md:7`, "Exclude single intervals longer than H"). -/
def NNamesNone (H : ℕ) : Prop :=
  ∀ n : NmT K P X Gn Vl, n.1.schedIv t H = none → H < (siteSet t n.1.padPos).card

/-! ### C. The implicit weight splits (`readout.md:33, 72, 100`) -/

/-- C1: `xImp = C(terminal forecast factor) · coef` (`readout.md:33`). -/
def NXImpEq (Ci : ImpCoef d m (Hid2.Hid0 X.toV2)) : Prop :=
  ∀ (w : Word d t) (ρ : Fin t → Fin m) (η : HdT K X (Tag := Tag)) (n : NmT K P X Gn Vl),
    (pd4 P t K X Gn Vl w ρ η).xImp n =
      MvPolynomial.C (foreFac P X Vl w (Hid2.drop K X.toV2 η.1) n.1) * coef4 K P X Gn Vl Ci w ρ η n

/-- C3: `coef4` is local (the `locl` clauses 4–5; `readout.md:57, 72`): slot path and window (S), prefix before the pivot (D). -/
def NCoef4Locl (H : ℕ) (Ci : ImpCoef d m (Hid2.Hid0 X.toV2)) : Prop :=
  ∀ (w w' : Word d t) (ρ ρ' : Fin t → Fin m) (η : HdT K X (Tag := Tag)) (n : NmT K P X Gn Vl)
    (a : SchedInterval (t + 1) H), n.1.schedIv t H = some a →
    (a.cls = false → (∀ τ : ℕ, slotChron w τ = slotChron w' τ) →
      (∀ k : Fin t, (k : ℕ) ∈ a.times → letterAt w k = letterAt w' k ∧ ρ (Fin.rev k) = ρ' (Fin.rev k)) →
      coef4 K P X Gn Vl Ci w ρ η n = coef4 K P X Gn Vl Ci w' ρ' η n) ∧
    (a.cls = true → (∀ k : Fin t, (k : ℕ) < procTime a → letterAt w k = letterAt w' k ∧
        ρ (Fin.rev k) = ρ' (Fin.rev k)) →
      coef4 K P X Gn Vl Ci w ρ η n = coef4 K P X Gn Vl Ci w' ρ' η n)

/-- C2: at a class-D name the factor is `(1 − d 1{J_j = x}) B_{jx}` at `j = procTime a` (`readout.md:100`). -/
def NForeFacD (H : ℕ) : Prop :=
  ∀ (w : Word d t) (η0 : Hid2.Hid0 X.toV2) (n : NameKey d) (x : Fin d)
    (a : SchedInterval (t + 1) H), n.kind = NK.D x → n.schedIv t H = some a →
    foreFac P X Vl w η0 n = (1 - (d : ℂ) *
      (if slotChron w (procTime a) = some x then 1 else 0)) *
        (Vl.toVals2 P.G).Bsl w η0 (procTime a) x

/-! ### D. Φ in placement form (`combination.md:9`; `packets.md:83`) -/

/-- D1 (generic): integrals against the (A20)-fin product law (`SCPhi2Hid.lean:198`). -/
def NWithA20Int : Prop :=
  ∀ {Hh A : Type} [MeasurableSpace Hh] [MeasurableSpace A] [Fintype A] [MeasurableSingletonClass A]
    (μ : Measure Hh) (wt : A → ℝ), (∀ a, 0 ≤ wt a) → ∀ f : Hh × A → ℂ,
    (∀ a, Integrable (fun η => f (η, a)) μ) →
      Integrable f (Hid2.withA20 μ wt) ∧
        ∫ x, f x ∂(Hid2.withA20 μ wt) = ∑ a, (wt a : ℂ) * ∫ η, f (η, a) ∂μ

/-- D2 (generic, analytic): Taylor coefficients of a parametric integral of uniformly bounded
holomorphic functions (`AHRDModel.lean:94`; Cauchy estimates). -/
def NTaylorInt : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (F : Ω → ℂ → ℂ) (r M : ℝ),
    0 < r → (∀ ω, DifferentiableOn ℂ (F ω) (Metric.ball 0 r)) →
    (∀ ω, ∀ v ∈ Metric.ball (0 : ℂ) r, ‖F ω v‖ ≤ M) →
    (∀ v ∈ Metric.ball (0 : ℂ) r, AEStronglyMeasurable (fun ω => F ω v) μ) →
    ∀ β, Integrable (fun ω => taylorCoef β (F ω)) μ ∧
      taylorCoef β (fun v => ∫ ω, F ω v ∂μ) = ∫ ω, taylorCoef β (F ω) ∂μ

/-- D3: pointwise Taylor expansion of the placement sum (Leibniz; `packets.md:83`, Taylor order at `v = 0`). -/
def NTaylorPoly : Prop :=
  ∀ (p : Word d t × (Fin t → Fin m)) (η : Hid2.Hid K X.toV2) (a : (In4 K P X Gn Vl).toIn2.A20H K)
    (α : ℕ × ℕ × ℕ) (k β : ℕ), β ≤ K.Hc →
    taylorCoef β (fun v => AddMonoidAlgebra.coeff
        (PhiIn.setE1 ((In4 K P X Gn Vl).phiPoly K t p η a v)) (PhiIn.expUZ α k)) =
      coefRet α k β (phiPolyT K P X Gn Vl p η a)

/-- D4: retained cutoffs: costs above `H_c ≥ H` and higher Taylor orders of names do not reach `z^k`, `k ≤ H`
(`packets.md:83`; `readout.md:7`). -/
def NCostCut (H : ℕ) : Prop :=
  ∀ (p : Word d t × (Fin t → Fin m)) (η : Hid2.Hid K X.toV2) (a : (In4 K P X Gn Vl).toIn2.A20H K)
    (α : ℕ × ℕ × ℕ) (k β : ℕ), k ≤ H →
    coefRet α k β (phiPolyT K P X Gn Vl p η a) = coefRet α k β (phiPolyR K P X Gn Vl p η a)

open Classical in
/-- D5: regrouping records into (record, Taylor order) pieces and implicit records into name keys
(`packets.md:108`, "one correction per such name"; W-D §2.1). -/
def NRegroup : Prop :=
  ∀ (p : Word d t × (Fin t → Fin m)) (η : Hid2.Hid K X.toV2) (a : (In4 K P X Gn Vl).toIn2.A20H K),
    phiPolyR K P X Gn Vl p η a =
      ∑ 𝔭 ∈ univ.filter ((In4 K P X Gn Vl).pdCore K t p η a).PValid,
        ((In4 K P X Gn Vl).pdCore K t p η a).wPl 𝔭

/-- D6: regularity of the `[u^α z^k]` coefficient of the placement sum in `(η, v)` (measurable,
uniformly bounded, holomorphic on the disc). -/
def NPhiReg (r : ℝ) : Prop :=
  ∀ (p : Word d t × (Fin t → Fin m)) (a : (In4 K P X Gn Vl).toIn2.A20H K) (α : ℕ × ℕ × ℕ) (k : ℕ),
    (∀ v ∈ Metric.ball (0 : ℂ) r, AEStronglyMeasurable (fun η => AddMonoidAlgebra.coeff
        (PhiIn.setE1 ((In4 K P X Gn Vl).phiPoly K t p η a v)) (PhiIn.expUZ α k)) (X.muPhi3 K P)) ∧
    (∃ M' : ℝ, ∀ η, ∀ v ∈ Metric.ball (0 : ℂ) r, ‖AddMonoidAlgebra.coeff
        (PhiIn.setE1 ((In4 K P X Gn Vl).phiPoly K t p η a v)) (PhiIn.expUZ α k)‖ ≤ M') ∧
    ∀ η, DifferentiableOn ℂ (fun v => AddMonoidAlgebra.coeff
        (PhiIn.setE1 ((In4 K P X Gn Vl).phiPoly K t p η a v)) (PhiIn.expUZ α k)) (Metric.ball 0 r)

/-! ### E. The request expansion (L5 input; `packets.md:15–29`) -/

/-- E1 (generic): expanding and averaging the request trials gives the truncated issued product
(`packets.md:27`: "Expanding and averaging cancels the probabilities for precisely the simultaneous
sets selected at each step"). -/
def NReqExpand : Prop :=
  ∀ {Cl : Type} [DecidableEq Cl] {t' Qlen d' : ℕ} (cap B : ℕ) (iss : Finset Cl) (Wt : Cl → RPol)
    (R : ReqDatum Cl t' Qlen d'), 2 * (d' + 2) ≤ B →
    (∀ c ∈ iss, (R.site c).isSome) → (∀ j i S s, R.enc j i S = some s → 1 ≤ (s.1 : ℕ)) →
    (∀ j i S, S ⊆ R.at iss j i → S.Nonempty → R.enc j i S = none →
      ∀ μ ∈ (∏ c ∈ S, Wt c).support, cap < μ 5) →
    ∑ x : Fin t' → Fin (4 + 4) → ReqLab Qlen d',
        (((∏ j, ∏ i, (reqLabLaw d' B Qlen (x j i) : ℝ)) : ℝ) : ℂ) • qbReq cap B iss Wt R x =
      truncE cap (∏ c ∈ iss, (1 + Wt c))

/-- E2: an issued-cluster weight is a scalar times one monomial of auxiliary degree `auxCl`
(`packets.md:27, 110`). -/
def NWtAux : Prop :=
  ∀ (w : Word d t) (ρ : Fin t → Fin m) (η : HdT K X (Tag := Tag)) (W : Fin (t + 1) → ℂ)
    (ξ' : NmT K P X Gn Vl → ℂ) (S : Finset (Finset (PcT K P X Gn Vl) × Finset (NmT K P X Gn Vl))),
    ∀ μ ∈ (∏ c ∈ S, wtCl P t K X Gn Vl w ρ η W ξ' c).support,
      μ 5 = ∑ c ∈ S, auxCl P t K X Gn Vl c

/-! ### F. (Z12) consumer statements (`shortening.md:145–159`; GAPS "(Z12) consumer obligations") -/

/-- F4: the (Z12) factor of a record has modulus `e^{ε|D_I| + C_ε C₀ q(I)}` (FIX-1; `packets.md:44`). -/
def NZ12Record (C0 : ℝ) : Prop :=
  ∀ (p : Word d t × (Fin t → Fin m)), ∀ I ∈ univ2 K Gn t, ∀ (η0 : Hid2.Hid0 X.toV2)
    (ω : Hid2.Z12Om K X.toV2),
    ‖Vals2.z12Fac K X.toV2 ((Vl.toVals2 P.G).uZ p η0) ((Vl.toVals2 P.G).rdCode p I)
        ((Vl.toVals2 P.G).emCode p I) ω‖ ≤
      Real.exp (K.epsZ12 * ((Vl.toVals2 P.G).emCode p I).card +
        SC.Z12.z12Ceps K.epsZ12 K.CZ12 * (C0 * I.base.cost K.toV1))

/-! ### H. Non-vacuity witnesses (P16 rule 5) -/

/-- H3: all D6-VALS specs of the targets hold together over **every** universe (`readout.md:33`; P16 rule 5). -/
def NValsWitness : Prop :=
  ∃ (Vl' : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V) (Ci : ImpCoef d m (Hid2.Hid0 X.toV2)) (M : ℝ),
    ImpSplitOK K P X Gn Vl' Ci ∧ ImpStatic K P X Gn Vl' ∧ ValsHol K P X Gn Vl' 1 M ∧
      ValsBdd P X Vl' ∧ ValsMeas4 P X Vl' ∧ ImpFacLocal K P X Gn Vl'

end NodeStmts

/-- A8 (L6, generic): the explicit `W` law has mean one and vanishing moments `2 ≤ b ≤ N`
(`packets.md:46`; witness of `AHPacket.exists_finite_W_law`). -/
def NWLaw : Prop :=
  ∀ N : ℕ, (∀ k, 0 ≤ wP N k) ∧ ∑ k, wP N k = 1 ∧ ∑ k, (wP N k : ℂ) * wV N k = 1 ∧
    ∀ b, 2 ≤ b → b ≤ N → ∑ k, (wP N k : ℂ) * wV N k ^ b = 0

/-- H1: a well-formed request datum issuing one cluster by a nonempty string exists. -/
def NReqWitness : Prop :=
  ∀ {Cl : Type} [DecidableEq Cl] (c₀ : Cl) {t Qlen d : ℕ} (j : Fin t), 1 ≤ Qlen →
    ∀ (cap : ℕ) (auxOf : Cl → ℕ), ∃ R : ReqDatum Cl t Qlen d,
      ReqDatumOK cap {c₀} auxOf R ∧ R.site c₀ = some (j, 0) ∧ (R.enc j 0 {c₀}).isSome

/-- H2: a (Z12) read coding with a nonempty read universe exists on any graph. -/
def NReadCodeWitness : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (_v : V) (d : ℕ),
    ∃ X : Hid3.HidIdx3 V d, X.Ard.Nonempty ∧ ReadCodeOK X G 1 0 1

/-- H4: a generator (degree `d ≥ 2`) whose universe is nonempty and satisfies `UnivLocal` exists (`cover.md:7`). -/
def NUnivWitness : Prop :=
  ∃ (d t : ℕ) (K : PhiConst2) (Gn : UnivGen d), K.Ok ∧ 2 ≤ d ∧ UnivLocal K Gn t ∧
    (univ2 K Gn t).Nonempty

/-- The one-vertex problem (no edges), the instance of the joint witness (P16 rule 5). -/
def P1v (d : ℕ) : DirectedProblem Unit d where
  G := ⊥
  decAdj := fun _ _ => isFalse (by simp)
  S := {()}
  root := ()
  root_mem := by simp
  slots := fun _ _ _ => none
  slot_adj := by intro v p j u h; cases h
  slot_inj := by intro v p j k u h; cases h
  slot_cover := by intro v p u _ hadj; exact absurd hadj (by simp)

/-- The index with no status keys and no reads, the instance of the joint witness. -/
def X1v (d : ℕ) : Hid3.HidIdx3 Unit d :=
  ⟨0, ∅, fun _ _ => 0, ∅, fun _ => ∅, fun _ => 1, fun _ => (), fun _ => ()⟩

/-! ## 10. Target statements (`RD4L.lean`); constants before inputs (LOCAL_WORKFLOW §2.1) -/

/-- **T-RD4** (`RDHyps2.rd4`): the placement laws (L1)–(L4), (L6) for the concrete model. -/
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

/-- **T-NAMES** (`RDHyps2.names`). -/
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

/-- **T-XSPLIT** (`RDHyps2.xsplit`). -/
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

/-- **T-PHIDEF** (`RDHyps2.phidef`): Φ in placement form at retained degrees; the exterior factor is
the frozen `M_T c_* U` (`AHRDv2Model.lean:181`). -/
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

/-- **T-REQEXP** (`RDHyps2.reqexp`): the request expansion at the cap `⌈C_cap L⌉`. -/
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

/-- **T-Z12C** (`Vals2.HJ2`, `Vals2.HCount2`): the (Z12) counts with `Z12.C ≥ Ccode d A R₀ ρ₀`;
the code constants come before the graph and the read universe. -/
def TgtZ12Counts : Prop :=
  ∀ (d A R0 ρ0 : ℕ), GraphBallCardIface d →
    ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ u, G.degree u ≤ d + 2) → ∀ (X : Hid3.HidIdx3 V d) (K : PhiConst2),
      ReadCodeOK X G A R0 ρ0 → Ccode d A R0 ρ0 ≤ K.CZ12 →
      Vals2.HJ2 K X.toV2 ∧ Vals2.HCount2 K X.toV2

/-- **T-CHARGE** (`Vals2.ReadCharge2`, FIX-1): read charges per record `Σ ℓ_a ≤ C₀ q(rec)`. -/
def TgtReadCharge : Prop :=
  ∀ (C0 : ℝ), 0 ≤ C0 →
    ∀ {V : Type} [Fintype V] [DecidableEq V] {d m t : ℕ} {Tag : Type} [Fintype Tag]
      [DecidableEq Tag] (K : PhiConst2) (P : DirectedProblem V d) (X : Hid3.HidIdx3 V d)
      (Gn : UnivGen d) (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V),
      ReadChargeCode K P X Gn Vl C0 →
      Vals2.ReadCharge2 K X.toV2 (Vl.toVals2 P.G) C0 (univ2 K Gn t)

/-- **T-Z12REC**: the per-record (Z12) modulus `e^{ε|D_I| + C_ε C₀ q(I)}` from the coding. -/
def TgtZ12Record : Prop :=
  ∀ (d A R0 ρ0 : ℕ) (C0 : ℝ), 0 ≤ C0 → GraphBallCardIface d →
    ∀ {V : Type} [Fintype V] [DecidableEq V] {m t : ℕ} {Tag : Type} [Fintype Tag]
      [DecidableEq Tag] (K : PhiConst2) (P : DirectedProblem V d) (X : Hid3.HidIdx3 V d)
      (Gn : UnivGen d) (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V),
      K.Ok → (∀ u, P.G.degree u ≤ d + 2) → ReadCodeOK X P.G A R0 ρ0 → Ccode d A R0 ρ0 ≤ K.CZ12 →
      ReadChargeCode K P X Gn Vl C0 → ValsBdd P X Vl →
      NZ12Record K P X Gn Vl C0

/-- **T-NPERM** (PR3 §4.3 RD4): the permanent-obstacle sites `|obs| ≤ (g+1)(2 + C_d R^obs)`. -/
def TgtNperm : Prop :=
  PiCountIface →
    ∀ {V : Type} [Fintype V] [DecidableEq V] {d t : ℕ}, 1 ≤ d → ∀ (g : ℕ) (P : DirectedProblem V d)
      (w : Word d t), (P.bareRun w).isSome = true →
      (obsOf g (SCB25.permBare P w)).card ≤ (g + 1) * (2 + piC d * SCB25.Robs P w)

/-- **T-LOCL45** (`RDHyps2.locl` clauses 4–5 for `model4`; `readout.md:57, 72`): the static coefficient is local. -/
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

/-- **T-JOINT** (P16 rule 5): one instance meets every hypothesis of `TgtPDLaws`, `TgtNames`, `TgtXsplit`,
`TgtPhidef`, `TgtCoefLocl` at once, with a nonempty universe and the model's probability instance. -/
def TgtJointWitness : Prop :=
  ∃ (d t : ℕ) (K : PhiConst2) (Gn : UnivGen d),
    K.Ok ∧ 2 ≤ d ∧ (∀ a, 1 ≤ Hid2.ℓA (X1v d).toV2 a) ∧ UnivLocal K Gn t ∧ (univ2 K Gn t).Nonempty ∧
    ∀ m : ℕ, ∃ (Vl : Vals3.Vals d m t (Hid2.Hid0 (X1v d).toV2) Empty Unit)
      (Ci : ImpCoef d m (Hid2.Hid0 (X1v d).toV2)) (M : ℝ),
      ImpSplitOK K (P1v d) (X1v d) Gn Vl Ci ∧ ImpStatic K (P1v d) (X1v d) Gn Vl ∧
      ValsHol K (P1v d) (X1v d) Gn Vl 1 M ∧ ValsBdd (P1v d) (X1v d) Vl ∧
      ValsMeas4 (P1v d) (X1v d) Vl ∧ ImpFacLocal K (P1v d) (X1v d) Gn Vl ∧
      IsProbabilityMeasure (muH4 K (P1v d) (X1v d) Gn Vl)

end CritFPTAS.RD4L
