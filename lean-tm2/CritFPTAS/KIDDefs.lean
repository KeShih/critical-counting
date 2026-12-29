import CritFPTAS.d6phi3Final
import CritFPTAS.AHRDv2Model
import CritFPTAS.sncubeFinal
import CritFPTAS.SCProbTele
import CritFPTAS.SCAnPoisson
import CritFPTAS.SCCoverDefs
import CritFPTAS.SCWordsDefs

/-!
# K-ID: definitions, the pinning of Φ, and target statements (`KIDDefs`, sorry-free)

Obligation `kid` (DAG node `K-ID`, `reports/simplify/phase0/CORRECTED-DAG.md:115`); design log
`reports/KID-design.md` (statement review v1: §10).  Source: `combination.md:3–12`.

## Shape of K-ID (design v2.1, after the statement review of 2026-12-25)

Φ v3 (`PhiIn3`, D6) is ONE definition over an abstract value bundle (`SCPHI-design.md` J1).  What
K-ID **delivers** is a Φ-side **normal form** (`KIDNormalFormStmt`): on a bare path, for every pin
`pn` satisfying the Φ-side conditions below, `Φ(u,1,1) = ext · E[unmatched + Σ covered classes]`.
It is proved from the K-ID nodes ((Z12) direct form, the `(R,D)` split, (A20) cancellation, class
regrouping, projection §4 vanishing).  Its named hypotheses, all stated on Φ's own records:

* `TechOK`: (Z12) coding of the universe on the bare path, the `(R, D) ↔ F` split
  well-formedness, integrability (D6-UNIV / D6-VALS well-formedness).
* `CoverOK pn`: cover §§2–3 pre-arrow classes of the valid configurations of Φ, their (A20)
  multiplicities and the arrow-fiber count on nonzero classes (SC-COVER counting + D6-UNIV).
* `UnmOK pn`: the unmatched remainder is in projection §4 centred form (physical outputs `D_z` on the
  original spins at an active site, auxiliary outputs `ρ_q − 1` with phase-free coefficient).

The **(B25)(i) identity itself is NOT delivered here**: it is the open obligation **K-ID-EXPAND**
(`ExpandOK` = `UnmOK ∧ 𝒞 = E[unmatched + covered]`, `combination.md:3–9`), INTERFACE-PENDING,
owner: a new D6-VALS-INST line carrying the DAG inputs (D6A-LEM Lemma B, SC-WORDS (W5)–(W8),
SC-PROJECTION (K3), TELESCOPE, FILTER(f)/hI4, SC-SHORTENING (Z4) at `v = 1`).  `kidHyps_iff`
(`KID.lean`) shows `KIDHyps ⇔ TechOK ∧ (∃ CoverOK pin) ∧ (B25)(i)`, so `kid_poly_of_expand` and
`kid_rdhyps2_of_expand` are plumbing.  `LayerData`/`RouteOK` is an optional M-20 route to
K-ID-EXPAND.  Upstream frozen statement used verbatim: `SC.Cover.ProjVanishStmt`
(`SCCoverDefs.lean:279`, sha256 `ba856154…`); `LRunIface` is frozen `SCWordsNodes.l_run`'s type.

The permanent set is a parameter `Pi` (root `mkIn3` is `mkIn3Pi` at `Pi = permD`; SC-B25 uses its
`permBare`), so K-ID holds for whichever Π the integration fixes.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SC.KID

open Finset MeasureTheory
open CritFPTAS.SC.Phi

/-! ## 1. Bare-path vertices, the Φ v3 bundle with a general Π, and the exterior factor -/

section BarePath

variable {V : Type} [Fintype V] [DecidableEq V] {d m t : ℕ}

/-- Vertex at position `i` along the bare path of `w` (`ScaleLocal.lean:1159`, `words.md:15`). -/
def bareVtx (P : DirectedProblem V d) (w : Word d t) (i : ℕ) : V :=
  if h : i < t then AH.pivAt P w ⟨i, h⟩
  else if i = t then (P.bareRun w).elim P.root (·.cur)
  else P.root

/-- Simplicity of the bare path on `[0, t]` (`words.md:15`, `ScaleLocal.lean:1159`). -/
def BarePathSimple (P : DirectedProblem V d) (w : Word d t) : Prop :=
  ∀ i j : ℕ, i ≤ t → j ≤ t → bareVtx P w i = bareVtx P w j → i = j

/-- Physical (Z12) coding along `bareVtx` (`shortening.md:145`, `SCPhi2Vals.lean:257`). -/
def Z12CodeAtBare {Tag : Type} (K : PhiConst2) (P : DirectedProblem V d) (X : Hid2.HidIdx V d)
    (Vl : Vals2.Vals d m t (Hid2.Hid0 X) Tag) (p : Word d t × (Fin t → Fin m))
    (U : Finset (IRec2 d)) : Prop :=
  ∀ I ∈ U, Vl.rdCode p I ⊆ X.Ard ∧
    (∀ a ∈ Vl.rdCode p I, ∃ i ∈ I.base.pad K.toV1, X.rdIss a = bareVtx P p.1 i) ∧
    (∀ j ∈ Vl.emCode p I, ∃ i ∈ I.base.pad K.toV1, X.emIss j = bareVtx P p.1 i)

/-- Φ v3 input bundle with permanent set `Pi`, v3 values and keyed index (`SCPhi3Valid.lean:423`). -/
def mkIn3Pi {Tag : Type} [Fintype Tag] [DecidableEq Tag] (K : PhiConst2)
    (P : DirectedProblem V d) (X : Hid3.HidIdx3 V d) (Gn : UnivGen d)
    (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V) (Pi : Word d t → Finset ℕ) :
    PhiIn3 d (Word d t × (Fin t → Fin m)) where
  toIn2 := Vals2.mkIn K P X.toV2 Gn (Vl.toVals2 P.G) fun p => obsOf K.g (Pi p.1)
  perm := fun p => Pi p.1

/-- Full exterior factor `M_T c_* U` of `RDHyps2.phidef` (`combination.md:12`, `AHRDv2Model.lean:174`). -/
def extFull (P : DirectedProblem V d) (Dp : V → ℝ) (rb bexp n : ℕ) (T : ℝ) (t : ℕ)
    (w : Word d t) : ℝ :=
  AH.maskV P n T t w * AH.cstar d * P.dampU Dp rb bexp t w

/-- Exterior factor with the empty-path scalar convention of `Cpoly` (`AHPivotData.lean:207`). -/
def extFac (P : DirectedProblem V d) (Dp : V → ℝ) (rb bexp n : ℕ) (T : ℝ) (t : ℕ)
    (w : Word d t) : ℝ :=
  AH.maskV P n T t w * (if t = 0 then 1 else AH.cstar d) * P.dampU Dp rb bexp t w

theorem extFac_of_pos (P : DirectedProblem V d) (Dp : V → ℝ) (rb bexp n : ℕ) (T : ℝ) {t : ℕ}
    (ht : 1 ≤ t) (w : Word d t) :
    extFac P Dp rb bexp n T t w = extFull P Dp rb bexp n T t w := by
  unfold extFac extFull
  rw [if_neg (by omega)]

theorem extFac_zero_eq (hd : 2 ≤ d) (P : DirectedProblem V d) (Dp : V → ℝ) (rb bexp n : ℕ) (T : ℝ)
    (w : Word d 0) :
    extFac P Dp rb bexp n T 0 w = extFull P Dp rb bexp n T 0 w * (AH.cstar d)⁻¹ := by
  have hc : AH.cstar d ≠ 0 := by
    intro h; have h1 := AH.cstar_mul_eq hd; rw [h] at h1; norm_num at h1
  unfold extFac extFull
  simp only [↓reduceIte, mul_one]
  field_simp

end BarePath

/-! ## 2. Full v3 validity (before the (L3) split) -/

section Valid3Full

variable {d : ℕ}

/-- `ValidR2` without clause 5 (L3) (`SCPhi2Place.lean:581`, `placement.md:49`). -/
def ValidR2NoL3 {ι : Type*} (K : PhiConst2) (π : ι → IRec2 d) (filt : IRec2 d → IRec2 d → Prop)
    (R : Finset ι) : Prop :=
  (∀ i ∈ R, ∀ j ∈ R, i ≠ j → Disjoint ((π i).base.pad K.toV1) ((π j).base.pad K.toV1)) ∧
    (∀ i ∈ R, ∀ j ∈ R, Disjoint (π j).base.marks (π i).base.forb) ∧
    (∀ i ∈ R, ∀ r ∈ (π i).base.rows, r.ch = .phys ∨ r.ch = .aux ∨ r.ch = .mat → r.tgt.isSome) ∧
    (∀ i ∈ R, ∀ a ∈ (π i).base.tgts, ∃ j ∈ R, (π j).base.tmark = a) ∧
    (∀ i ∈ R, ∀ j ∈ R, (i = j ∨ (π j).base.tmark ∈ (π i).base.tgts) → filt (π i) (π j)) ∧
    (∀ i ∈ R, (π i).rids.Nodup) ∧
    (∀ i ∈ R, ∀ j ∈ R, i ≠ j → Disjoint (π i).rids.toFinset (π j).rids.toFinset) ∧
    (∀ i ∈ R, ∀ j ∈ R, i ≠ j → Disjoint (π i).words (π j).words) ∧
    (∀ i ∈ R, ∀ j ∈ R, (π i).base.tmark = (π j).base.tmark → i = j) ∧
    (∀ i ∈ R, ∀ q ∈ (π i).base.rows.zip (π i).rx, ∀ r' : ℕ, q.2.rcv = some r' →
      ∃ j ∈ R, r' ∈ (π j).rids ∧ q.1.tgt = some (π j).base.tmark) ∧
    (∀ i ∈ R, ∀ q ∈ (π i).base.rows.zip (π i).rx, ∀ j ∈ R, q.1.tgt = some (π j).base.tmark →
      (q.2.out = OutK.wall ↔ (π j).base.tkind = OKind.wall)) ∧
    ConvRows (rowsOf π R)

/-- Full v3 validity before separating unhit implicit records into `D` (`SCPhi3Valid.lean:187`). -/
def ValidR3Full {ι : Type*} (K : PhiConst2) (π : ι → IRec2 d) (filt : IRec2 d → IRec2 d → Prop)
    (Pi : Finset ℕ) (F : Finset ι) : Prop :=
  ValidR2NoL3 K π filt F ∧ SelfNarrow π F ∧ ObsTests K Pi π F

theorem validR3_iff_full_and_l3 {ι : Type*} (K : PhiConst2) (π : ι → IRec2 d)
    (filt : IRec2 d → IRec2 d → Prop) (Pi : Finset ℕ) (R : Finset ι) :
    ValidR3 K π filt Pi R ↔
      ValidR3Full K π filt Pi R ∧
        ∀ i ∈ R, (π i).base.implicitShape = true → ∃ j ∈ R, (π i).base.tmark ∈ (π j).base.tgts := by
  constructor
  · rintro ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩, hsn, hobs⟩
    exact ⟨⟨⟨h1, h2, h3, h4, h6, h7, h8, h9, h10, h11, h12, h13⟩, hsn, hobs⟩, h5⟩
  · rintro ⟨⟨⟨h1, h2, h3, h4, h6, h7, h8, h9, h10, h11, h12, h13⟩, hsn, hobs⟩, h5⟩
    exact ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩, hsn, hobs⟩

/-- Universe well-formedness for the `(R, D) ↔ F` split, rid clauses only at implicit `J` (`SCPhi2Place.lean:396`, `placement.md:49`). -/
def SplitUnivOK (K : PhiConst2) (filt : IRec2 d → IRec2 d → Prop)
    (U : Finset (IRec2 d)) : Prop :=
  (∀ I ∈ U, I.base.tmark ∈ I.base.pad K.toV1 ∧
    ∀ r ∈ I.base.rows, I.base.rowWord r ∈ I.base.pad K.toV1) ∧
  (∀ I ∈ U, ∀ J ∈ U, J.base.implicitShape = true →
    Disjoint (I.base.pad K.toV1) (J.base.pad K.toV1) →
    Disjoint I.rids.toFinset J.rids.toFinset) ∧
  (∀ J ∈ U, J.base.implicitShape = true → J.rids.Nodup ∧ filt J J ∧ ∀ x ∈ J.rx, x.rcv = none)

end Valid3Full

/-! ## 3. (Z12) forms of Φ v3 with a general Π -/

section Z12V3

variable {V : Type} [Fintype V] [DecidableEq V] {d m t : ℕ} {Tag : Type} [Fintype Tag]
  [DecidableEq Tag] (K : PhiConst2) (P : DirectedProblem V d) (X : Hid3.HidIdx3 V d)
  (Gn : UnivGen d) (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V) (Pi : Word d t → Finset ℕ)

/-- (Z12)-free record weight of Φ v3 (`d6phi2Defs.lean:268`). -/
def wFun03 (p : Word d t × (Fin t → Fin m)) (I : IRec2 d) (η : Hid2.Hid K X.toV2)
    (a : (mkIn3Pi K P X Gn Vl Pi).toIn2.A20H K) (v : ℂ) : MvPolynomial (Fin 6) ℂ :=
  wFun0 K P X.toV2 Gn (Vl.toVals2 P.G) (fun q => obsOf K.g (Pi q.1)) p I η a v

/-- Trial average of the (Z12) factors of a placement (`d6phi2Defs.lean:275`). -/
def z12Avg3 (p : Word d t × (Fin t → Fin m)) (η : Hid2.Hid K X.toV2)
    (R D : Finset (IRec2 d)) : ℂ :=
  z12Avg K X.toV2 (Vl.toVals2 P.G) p η R D

/-- `O_*`-direct (Z12) value of a placement (`d6phi2Defs.lean:283`, `shortening.md:145`). -/
def zDirect3 (p : Word d t × (Fin t → Fin m)) (η : Hid2.Hid K X.toV2)
    (R D : Finset (IRec2 d)) : ℂ :=
  zDirect K X.toV2 (Vl.toVals2 P.G) p η R D

open Classical in
/-- Φ v3 placement polynomial with placement coefficient `c` (`SCPhi3Valid.lean:349`). -/
def phiPolyW3 (c : Finset (IRec2 d) → Finset (IRec2 d) → ℂ) (tt : ℕ)
    (p : Word d t × (Fin t → Fin m)) (η : Hid2.Hid K X.toV2)
    (a : (mkIn3Pi K P X Gn Vl Pi).toIn2.A20H K) (v : ℂ) : MvPolynomial (Fin 6) ℂ :=
  ∑ R ∈ ((mkIn3Pi K P X Gn Vl Pi).toIn2.pieceSet K tt).powerset,
    ∑ D ∈ ((mkIn3Pi K P X Gn Vl Pi).toIn2.nameSet K tt).powerset,
      if PValidR3 K id id ((mkIn3Pi K P X Gn Vl Pi).toIn2.filt p η) (Pi p.1) R D then
        MvPolynomial.C (c R D) *
          ((∏ I ∈ R, wFun03 K P X Gn Vl Pi p I η a v) * ∏ J ∈ D, wFun03 K P X Gn Vl Pi p J η a v)
      else 0

open Classical in
/-- Full (pre-(L3)-split) placement polynomial with coefficient `c` (`SCPhi3Valid.lean:349`). -/
def phiPolyFullW3 (c : Finset (IRec2 d) → ℂ) (tt : ℕ) (p : Word d t × (Fin t → Fin m))
    (η : Hid2.Hid K X.toV2) (a : (mkIn3Pi K P X Gn Vl Pi).toIn2.A20H K) (v : ℂ) :
    MvPolynomial (Fin 6) ℂ :=
  ∑ F ∈ ((mkIn3Pi K P X Gn Vl Pi).toIn2.pieceSet K tt).powerset,
    if ValidR3Full K id ((mkIn3Pi K P X Gn Vl Pi).toIn2.filt p η) (Pi p.1) F then
      MvPolynomial.C (c F) * ∏ I ∈ F, wFun03 K P X Gn Vl Pi p I η a v
    else 0

/-- Φ v3 with placement coefficient `c` (`d6phi2Defs.lean:301`, `SCPhi3Valid.lean:357`). -/
def phiW3 (c : Hid2.Hid K X.toV2 → Finset (IRec2 d) → Finset (IRec2 d) → ℂ) (tt : ℕ)
    (ext : ℝ) (p : Word d t × (Fin t → Fin m)) (u : Fin 3 → ℂ) (z v : ℂ) : ℂ :=
  (ext : ℂ) * ∫ η, ∑ a : (mkIn3Pi K P X Gn Vl Pi).toIn2.A20H K,
    ((mkIn3Pi K P X Gn Vl Pi).toIn2.a20Law K a : ℂ) *
      MvPolynomial.aeval (PhiIn.evalAt u z v) (phiPolyW3 K P X Gn Vl Pi (c η) tt p η a v)
    ∂(X.muPhi3 K P)

/-- Φ v3 in the (Z12)-integrated form (`d6phi2Defs.lean:310`). -/
def phiZ3 (tt : ℕ) (ext : ℝ) (p : Word d t × (Fin t → Fin m)) (u : Fin 3 → ℂ) (z v : ℂ) : ℂ :=
  phiW3 K P X Gn Vl Pi (fun η => z12Avg3 K P X Vl p η) tt ext p u z v

/-- Φ v3 in the `O_*`-direct form (`d6phi2Defs.lean:316`, `shortening.md:145`). -/
def phiD3 (tt : ℕ) (ext : ℝ) (p : Word d t × (Fin t → Fin m)) (u : Fin 3 → ℂ) (z v : ℂ) : ℂ :=
  phiW3 K P X Gn Vl Pi (fun η => zDirect3 K P X Vl p η) tt ext p u z v

/-- The `O_*`-direct full integrand at `(u, 1, 1)` and hidden datum `η` (`combination.md:9`). -/
def fullInt (p : Word d t × (Fin t → Fin m)) (u : Fin 3 → ℂ) (η : Hid2.Hid K X.toV2) : ℂ :=
  ∑ a : (mkIn3Pi K P X Gn Vl Pi).toIn2.A20H K,
    ((mkIn3Pi K P X Gn Vl Pi).toIn2.a20Law K a : ℂ) *
      MvPolynomial.aeval (PhiIn.evalAt u 1 1)
        (phiPolyFullW3 K P X Gn Vl Pi (fun F => zDirect3 K P X Vl p η F ∅) t p η a 1)

/-- Full (pre-(L3)-split) `O_*`-direct Φ v3 at `(u, 1, 1)` (`combination.md:9–12`). -/
def phiFullD3 (ext : ℝ) (p : Word d t × (Fin t → Fin m)) (u : Fin 3 → ℂ) : ℂ :=
  (ext : ℂ) * ∫ η, fullInt K P X Gn Vl Pi p u η ∂(X.muPhi3 K P)

end Z12V3

/-! ## 4. Frozen upstream statements (verbatim copies; skeletons are never imported) -/

/-- Type of frozen `SCWordsNodes.l_run`, universe-polymorphic (sha256 `07b03cca72e9d2699f9aa25f9d168cc14ef3213661a5bd63bbc92896353c1ffa`, `words.md:104`). -/
def LRunIface : Prop :=
  ∀ {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)
    (S : Finset V) (xs : List V),
    SC.Words.InducedPath G xs → (∀ x ∈ xs, x ∈ S) →
    ∀ (τ : Finset V), τ ∈ indepSets G (S \ xs.toFinset) →
      SC.Words.condSum G (lamc d) S xs τ =
        lamc d ^ τ.card * SC.Words.pathZb d (SC.Words.blockedPat G xs τ)

/-! ## 5. Generic helpers: (B22), (K10), (A20), `Cpoly` (side patterns: `SC.Words.sidePat`) -/

/-- (B22) forbidden window at position `pos` and alternative `alt` (`SCPhiPlace.lean:194`). -/
def forbWinAlt (pos : ℕ) : Option (ℕ × Bool) → Finset ℕ
  | some (h, true) => Icc (pos + 1) (pos + h - 1)
  | some (h, false) => Icc (pos + 1) (pos + h)
  | none => ∅

theorem forbWinAlt_eq (r : RowD) : forbWinAlt r.pos r.alt = r.forbWin := by
  cases h : r.alt with
  | none => simp [forbWinAlt, RowD.forbWin, h]
  | some p => cases p with | mk a b => cases b <;> simp [forbWinAlt, RowD.forbWin, h]

/-- First mark gap in `[1, n]` after `pos`, or `n + 1` if none (`placement.md:52`). -/
def firstGap (pos n : ℕ) (M : Finset ℕ) : ℕ :=
  if h : ((Icc 1 n).filter fun g => pos + g ∈ M).Nonempty then
    ((Icc 1 n).filter fun g => pos + g ∈ M).min' h
  else n + 1

/-- Short-label coefficient evaluated at the first mark after `pos` (`placement.md:52`). -/
def kAtFirstMark (pos n : ℕ) (M : Finset ℕ) (Kf : ℕ → ℂ) (Kinf : ℂ) : ℂ :=
  if firstGap pos n M ≤ n then Kf (firstGap pos n M) else Kinf

/-- Inner `(b : Fin (t + R) → Bool)` sum of `Cpoly` at the spin set `σ` (`AHPivotData.lean:207`). -/
def cPolAt {V : Type*} [DecidableEq V] {d m t : ℕ} (P : DirectedProblem V d) (Qd : AH.Quadrature d m)
    (R : ℕ) (w : Word d t) (ρ : Fin t → Fin m) (u : Fin 3 → ℂ) (σ : Finset V) : ℂ :=
  ∑ b : Fin (t + R) → Bool,
    AH.evalC3 (u 0) (u 1) (u 2) ((∏ q, AH.bitW (b q)) * AH.cIntegrand P Qd R w ρ σ b)

/-- Continuous-phase monomial moments (`d6phi2Final.lean:146`, `projection.md:145`). -/
def PhaseContMomStmt : Prop :=
  ∀ {Q : Type} [Fintype Q] [DecidableEq Q] (m : Q → ℕ),
    (∫ φ : Q → ℝ, (∏ q : Q, Hid2.phaseVal (φ q) ^ m q) ∂(Measure.pi fun _ : Q => Hid2.phaseLaw1)) =
      if ∀ q, m q ≤ 1 then 1 else 0

/-- Continuous-phase (K10) on the cube, without `W_q` (`projection.md:163`; R-21). -/
def K10ContStmt : Prop :=
  ∀ {Q ι : Type} [Fintype Q] [DecidableEq Q] [DecidableEq ι]
    (I : Finset ι) (Y : ι → ℂ) (V : ι → Q → (Q → ℝ) → ℂ),
    (∀ i q, ContDiff ℝ 2 (V i q)) →
    (∀ i q u, u ∈ SCCube.unitCube Q → (u q = 0 ∨ u q = 1) → V i q u = 0) →
    ∏ i ∈ I, Y i =
      ∫ u : Q → ℝ, ∫ φ : Q → ℝ,
        SCCube.k10Sum I Y (fun i q e => SCCube.Bmat V i q e u) (fun q => Hid2.phaseVal (φ q))
        ∂(Measure.pi fun _ : Q => Hid2.phaseLaw1) ∂(Measure.pi fun _ : Q => Hid2.unitLaw)

/-- (B22) expansion of a first-mark coefficient into `forbWinAlt` alternatives (`placement.md:52–55`). -/
def B22ExpandStmt : Prop :=
  ∀ (pos n : ℕ) (M : Finset ℕ) (Kf : ℕ → ℂ) (Kinf : ℂ),
    kAtFirstMark pos n M Kf Kinf =
      Kinf + ∑ h ∈ Icc 1 n, (Kf h - Kinf) *
        ((if Disjoint M (forbWinAlt pos (some (h, true))) then (1 : ℂ) else 0) -
          (if Disjoint M (forbWinAlt pos (some (h, false))) then (1 : ℂ) else 0))

/-- Multi-tag (A20) grid expectation and arrow-count cancellation (`cover.md:38–43`, `SCAnA20.lean:340`). -/
def A20ExactStmt : Prop :=
  (∀ (K : PhiConst2), K.Ok → ∀ {Tag : Type} [Fintype Tag] [DecidableEq Tag] (m n : Tag → ℕ),
    (∀ τ, m τ ≤ K.M20 ∧ n τ ≤ K.M20) →
    (∑ a : Tag → Fin (2 * K.M20 + 1) × Fin (2 * K.M20 + 1),
      ((∏ τ, SCAn.A20.a20Wt K.ε0 (SCAn.A20.a20C K.ε0) K.M20 (a τ) : ℝ) : ℂ) *
        ∏ τ, SCAn.A20.a20X (SCAn.A20.a20C K.ε0) K.M20 (a τ) ^ m τ *
          SCAn.A20.a20Y K.ε0 K.M20 (a τ) ^ n τ) =
      ∏ τ, (SCAn.A20.a20Mom (m τ) (n τ) : ℂ)) ∧
  ∀ (m n : ℕ),
    (if m = 0 then (1 : ℂ) else (((m + n - 1 : ℕ) : ℂ) ^ m)) * (SCAn.A20.a20Mom m n : ℂ) =
      if m = 1 ∧ n = 0 then 0 else 1

/-! ## 6. The pinning of Φ (cover §§2–4 classes, projection §4 remainder) -/

section Pin

variable {V : Type} [Fintype V] [DecidableEq V] {d m t : ℕ}

/-- Pinning data at one path: pre-arrow classes and the unmatched remainder (`cover.md:30–43`, `projection.md:176`). -/
structure KIDPin (K : PhiConst2) (X : Hid3.HidIdx3 V d) (Tag : Type) where
  /-- Pre-arrow classes of valid configurations (cover §3: the term before drawing arrows). -/
  preTerms : Finset ℕ
  preOf : Hid2.Hid K X.toV2 → Finset (IRec2 d) → ℕ
  preVal : (Fin 3 → ℂ) → Hid2.Hid K X.toV2 → ℕ → ℂ
  preDem : Hid2.Hid K X.toV2 → ℕ → Tag → ℕ
  preOth : Hid2.Hid K X.toV2 → ℕ → Tag → ℕ
  /-- Physical outputs: centred `D_z` on the original spins at `unmSite j`, coefficient reading all of `η` (`projection.md:175–176`). -/
  unmTerms : Finset ℕ
  unmSite : ℕ → V
  unmCoef : (Fin 3 → ℂ) → ℕ → Hid2.Hid K X.toV2 → ℂ
  /-- Auxiliary outputs: centred `ρ_q − 1` at `auxEdge j`, coefficient reading all of `η` (`projection.md:167`, `:176`). -/
  auxTerms : Finset ℕ
  auxEdge : ℕ → V × V
  auxCoef : (Fin 3 → ℂ) → ℕ → Hid2.Hid K X.toV2 → ℂ

/-- `η` with its original spin configuration replaced by `J` (`projection.md:175`). -/
def withSpin {K : PhiConst2} {X : Hid3.HidIdx3 V d} (η : Hid2.Hid K X.toV2) (J : Finset V) :
    Hid2.Hid K X.toV2 :=
  (J, η.2)

/-- `η` with the phase angle on the ordered edge `q` replaced by `x` (`projection.md:167`). -/
def withPhase {K : PhiConst2} {X : Hid3.HidIdx3 V d} (η : Hid2.Hid K X.toV2) (q : V × V) (x : ℝ) :
    Hid2.Hid K X.toV2 :=
  (η.1, η.2.1, η.2.2.1, η.2.2.2.1, η.2.2.2.2.1, Function.update η.2.2.2.2.2.1 q x, η.2.2.2.2.2.2)

variable {Tag : Type} [Fintype Tag] [DecidableEq Tag]

namespace KIDPin

variable {K : PhiConst2} {X : Hid3.HidIdx3 V d} (pn : KIDPin K X Tag)

/-- A class is covered when no tag has exactly one demand and no other set (`cover.md:43`). -/
def Covered (η : Hid2.Hid K X.toV2) (p : ℕ) : Prop :=
  ∀ τ : Tag, ¬ (pn.preDem η p τ = 1 ∧ pn.preOth η p τ = 0)

open Classical in
/-- Sum of the covered class values at `(u, η)` (`cover.md:43–52`). -/
def coveredSum (u : Fin 3 → ℂ) (η : Hid2.Hid K X.toV2) : ℂ :=
  ∑ p ∈ pn.preTerms, if pn.Covered η p then pn.preVal u η p else 0

/-- Unmatched remainder: physical `D_z(σ)·C` plus auxiliary `(ρ_q − 1)·C` outputs (`projection.md:176`, `cover.md:30`). -/
def unmatched (P : DirectedProblem V d) (u : Fin 3 → ℂ) (η : Hid2.Hid K X.toV2) : ℂ :=
  (∑ j ∈ pn.unmTerms,
    (SCAn.Poisson.hcD P.G (fun _ => lamc d) (pn.unmSite j) (Hid2.spin K X.toV2 η) : ℂ) *
      pn.unmCoef u j η) +
  ∑ j ∈ pn.auxTerms, (Hid2.phases K X.toV2 η (pn.auxEdge j) - 1) * pn.auxCoef u j η

end KIDPin

variable (K : PhiConst2) (P : DirectedProblem V d) (X : Hid3.HidIdx3 V d) (Gn : UnivGen d)
  (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V) (Pi : Word d t → Finset ℕ)
  (w : Word d t) (ρ : Fin t → Fin m)

/-- Total (A20) demand multiplicity of `F` at tag `τ` (`cover.md:43`). -/
def demSum (η : Hid2.Hid K X.toV2) (F : Finset (IRec2 d)) (τ : Tag) : ℕ :=
  ∑ I ∈ F, (mkIn3Pi K P X Gn Vl Pi).toIn2.dem (w, ρ) η I τ

/-- Total (A20) other-set multiplicity of `F` at tag `τ` (`cover.md:43`). -/
def othSum (η : Hid2.Hid K X.toV2) (F : Finset (IRec2 d)) (τ : Tag) : ℕ :=
  ∑ I ∈ F, (mkIn3Pi K P X Gn Vl Pi).toIn2.oth (w, ρ) η I τ

/-- (A20)-free value of `∏_{I ∈ F} wFun03` at `(u, 1, 1)` (`SCPhi2Place.lean:668`). -/
def wProdNoA20 (u : Fin 3 → ℂ) (η : Hid2.Hid K X.toV2) (F : Finset (IRec2 d)) : ℂ :=
  ∏ I ∈ F,
    (PhiIn.sgnC I.base.sgn *
      Vals2.val0 X.toV2 (Vl.toVals2 P.G) (w, ρ) I (Hid2.drop K X.toV2 η) 1) *
    (u 0 ^ I.base.udeg.1 * u 1 ^ I.base.udeg.2.1 * u 2 ^ I.base.udeg.2.2)

/-- Valid full configurations of class `p` (the arrow fiber, `cover.md:30`). -/
def arrFiber (pn : KIDPin K X Tag) (η : Hid2.Hid K X.toV2) (p : ℕ) : Finset (Finset (IRec2 d)) := by
  classical
  exact ((mkIn3Pi K P X Gn Vl Pi).toIn2.pieceSet K t).powerset.filter fun F =>
    ValidR3Full K id ((mkIn3Pi K P X Gn Vl Pi).toIn2.filt (w, ρ) η) (Pi w) F ∧ pn.preOf η F = p

/-- **Pinning, technical part** (D6-UNIV/VALS well-formedness on the bare path; `shortening.md:145`). -/
def TechOK : Prop :=
  Z12CodeAtBare K P X.toV2 (Vl.toVals2 P.G) (w, ρ) (univ2 K Gn t) ∧
  (∀ η, SplitUnivOK K ((mkIn3Pi K P X Gn Vl Pi).toIn2.filt (w, ρ) η)
    ((mkIn3Pi K P X Gn Vl Pi).toIn2.pieceSet K t)) ∧
  (∀ u, Integrable (fun η =>
    ∑ a : (mkIn3Pi K P X Gn Vl Pi).toIn2.A20H K,
      ((mkIn3Pi K P X Gn Vl Pi).toIn2.a20Law K a : ℂ) *
        MvPolynomial.aeval (PhiIn.evalAt u 1 1)
          ((mkIn3Pi K P X Gn Vl Pi).phiPoly K t (w, ρ) η a 1)) (X.muPhi3 K P))

/-- **Pinning, cover part**: classes, multiplicities, class values, fiber count on nonzero classes (`cover.md:30–52`). -/
def CoverOK (pn : KIDPin K X Tag) : Prop :=
  (∀ η F, F ⊆ (mkIn3Pi K P X Gn Vl Pi).toIn2.pieceSet K t →
    ValidR3Full K id ((mkIn3Pi K P X Gn Vl Pi).toIn2.filt (w, ρ) η) (Pi w) F →
    pn.preOf η F ∈ pn.preTerms ∧
    (∀ τ : Tag, demSum K P X Gn Vl Pi w ρ η F τ = pn.preDem η (pn.preOf η F) τ ∧
      othSum K P X Gn Vl Pi w ρ η F τ = pn.preOth η (pn.preOf η F) τ) ∧
    ∀ u, zDirect3 K P X Vl (w, ρ) η F ∅ * wProdNoA20 K P X Vl w ρ u η F =
      pn.preVal u η (pn.preOf η F)) ∧
  (∀ η, ∀ p ∈ pn.preTerms,
    (∀ τ : Tag, pn.preDem η p τ ≤ K.M20 ∧ pn.preOth η p τ ≤ K.M20) ∧
    (pn.Covered η p → ∀ u : Fin 3 → ℂ,
      ((arrFiber K P X Gn Vl Pi w ρ pn η p).card : ℂ) * pn.preVal u η p =
        (∏ τ : Tag, (if pn.preDem η p τ = 0 then (1 : ℂ)
          else (((pn.preDem η p τ + pn.preOth η p τ - 1 : ℕ) : ℂ) ^ pn.preDem η p τ))) *
          pn.preVal u η p)) ∧
  (∀ u, Integrable (pn.coveredSum u) (X.muPhi3 K P))

/-- **Pinning, centred form of the unmatched remainder** (projection §4; `projection.md:167–177`, `cover.md:30`). -/
def UnmOK (pn : KIDPin K X Tag) : Prop :=
  (∀ j ∈ pn.unmTerms, pn.unmSite j ∈ P.S) ∧
  (∀ u, ∀ j ∈ pn.unmTerms, ∀ η, pn.unmCoef u j η ≠ 0 →
    pn.unmSite j ∈ Hid2.act P K.hProm (Hid2.cube K X.toV2 η)) ∧
  (∀ u, ∀ j ∈ pn.unmTerms, ∀ η (J : Finset V),
    pn.unmCoef u j (withSpin η (insert (pn.unmSite j) J)) =
      pn.unmCoef u j (withSpin η (J.erase (pn.unmSite j)))) ∧
  (∀ u, ∀ j ∈ pn.auxTerms, ∀ η (x : ℝ),
    pn.auxCoef u j (withPhase η (pn.auxEdge j) x) = pn.auxCoef u j η) ∧
  (∀ u, ∀ j ∈ pn.unmTerms, Integrable (pn.unmCoef u j) (X.muPhi3 K P)) ∧
  (∀ u, ∀ j ∈ pn.auxTerms, Integrable (pn.auxCoef u j) (X.muPhi3 K P)) ∧
  (∀ u, Integrable (pn.unmatched P u) (X.muPhi3 K P))

/-- **K-ID-EXPAND** (open, INTERFACE-PENDING, owner D6-VALS-INST): centred form and `𝒞 = E[unmatched + covered]` (`combination.md:3–12`). -/
def ExpandOK (Qd : AH.Quadrature d m) (R : ℕ) (pn : KIDPin K X Tag) : Prop :=
  UnmOK K P X pn ∧
  ∀ u : Fin 3 → ℂ, AH.evalC3 (u 0) (u 1) (u 2) (AH.Cpoly P Qd R t w ρ) =
    ∫ η, (pn.unmatched P u η + pn.coveredSum u η) ∂(X.muPhi3 K P)

/-- **The plumbing hypothesis at one path**: `TechOK`, a `CoverOK` pin, and K-ID-EXPAND for it (`combination.md:3–12`; see `kidHyps_iff`). -/
def KIDHyps (Qd : AH.Quadrature d m) (R : ℕ) : Prop :=
  ∃ pn : KIDPin K X Tag, TechOK K P X Gn Vl Pi w ρ ∧ CoverOK K P X Gn Vl Pi w ρ pn ∧
    ExpandOK K P X w ρ Qd R pn

end Pin

/-! ## 7. Optional M-20 route to K-ID-EXPAND (layered carrier; `combination.md:3–9`, G8 S8) -/

/-- One row's pre-shortening coefficient split kind (`levels.md:244`, `stops.md:24–51`). -/
inductive RowSplitKind
  | n16 (t : ℕ → ℂ) (p : ℂ) (ℓ R H F : ℕ)
  | u2 (A : ℕ → ℂ) (ρ S ℓ N R : ℕ)
  | u4 (U : ℕ → ℂ) (ρ ℓ R : ℕ)

/-- Pre-shortening target value of a `RowSplitKind` (`SCProbTele.lean:51`). -/
def RowSplitKind.val : RowSplitKind → ℂ
  | .n16 t p _ R H F => p - t (min R (min H F))
  | .u2 A ρ _ _ _ _ => A ρ
  | .u4 U ρ _ _ => U ρ

/-- Parameter admissibility of a `RowSplitKind` (`SCProbTele.lean:51–116`). -/
def RowSplitKind.Ok : RowSplitKind → Prop
  | .n16 _ _ ℓ R _ _ => ℓ ≤ R
  | .u2 _ ρ S ℓ N R => ρ ≤ S ∧ ρ ≤ R ∧ min N R ≤ ℓ ∧ ℓ ≤ R
  | .u4 _ ρ ℓ R => ρ ≤ R ∧ ℓ ≤ R

/-- Split-term index set of a `RowSplitKind` plus one (Z4) change term (`shortening.md:27`). -/
def RowSplitKind.terms : RowSplitKind → Finset CTerm
  | .n16 _ _ _ R _ _ =>
      insert .z4 (insert .static ((range R).image CTerm.n16A ∪ (range R).image CTerm.n16E))
  | .u2 _ _ _ _ N R =>
      insert .z4 (insert .static (insert .u2lo ((Ico N R).image CTerm.u2hi)))
  | .u4 _ _ _ R =>
      insert .z4 (insert .static ((range R).image (CTerm.u4E 0)))

/-- Split-term value at `v = 1` with (Z4) change `dZ4` (`levels.md:244`, `stops.md:24–51`, `shortening.md:27`). -/
def RowSplitKind.termVal (k : RowSplitKind) (dZ4 : ℂ) (c : CTerm) : ℂ :=
  match k, c with
  | _, .z4 => dZ4
  | .n16 t p ℓ _ _ _, .static => p - t ℓ
  | .n16 t _ ℓ _ H _, .n16A r =>
      (if ℓ ≤ r then t r - t (r + 1) else 0) - (if H ≤ r then t r - t (r + 1) else 0)
  | .n16 t _ _ _ H F, .n16E r => -(if F ≤ r ∧ r < H then t r - t (r + 1) else 0)
  | .u2 A _ S ℓ N _, .static => if S < N then A S else A ℓ
  | .u2 A ρ S ℓ N _, .u2lo => if ρ < N then A ρ - (if S < N then A S else A ℓ) else 0
  | .u2 A ρ _ ℓ N _, .u2hi r =>
      if N ≤ ρ then
        (if ρ ≤ r then A r - A (r + 1) else 0) - (if ℓ ≤ r then A r - A (r + 1) else 0)
      else 0
  | .u4 U _ ℓ _, .static => U ℓ
  | .u4 U ρ ℓ _, .u4E 0 r =>
      (if ρ ≤ r then U r - U (r + 1) else 0) - (if ℓ ≤ r then U r - U (r + 1) else 0)
  | _, _ => 0

section Route

variable {V : Type} [Fintype V] [DecidableEq V] {d m t : ℕ}

/-- Route carrier of the M-20 layers for one path `(w, ρ)` (`combination.md:3–9`, G8 S8). -/
structure LayerData (K : PhiConst2) (P : DirectedProblem V d) (w : Word d t)
    (X : Hid3.HidIdx3 V d) where
  /-- Layer 1: D6a configuration spin function at `(u, σ)` (`words.md` §§2–4). -/
  cfgVal : (Fin 3 → ℂ) → Finset V → List (Item d) → ℂ
  /-- Layer 1→2: row index set, base factor, inputs `Y_i` and `C²` cube fields `V_i` (`projection.md` §§1–3). -/
  rowIdx : List (Item d) → Finset ℕ
  baseFac : (Fin 3 → ℂ) → Finset V → List (Item d) → ℂ
  rowY : Finset V → List (Item d) → ℕ → ℂ
  rowV : Finset V → List (Item d) → ℕ → (V × V) → ((V × V) → ℝ) → ℂ
  /-- Layer 2: (K10) term family at `(u, η)` with per-row actual values (`projection.md:163`). -/
  terms2 : Finset ℕ
  w2 : (Fin 3 → ℂ) → Hid2.Hid K X.toV2 → ℕ → ℂ
  rows2 : ℕ → Finset ℕ
  actVal : (Fin 3 → ℂ) → Hid2.Hid K X.toV2 → ℕ → ℕ → ℂ
  splitKind : (Fin 3 → ℂ) → Hid2.Hid K X.toV2 → ℕ → ℕ → RowSplitKind
  z4Diff : (Fin 3 → ℂ) → Hid2.Hid K X.toV2 → ℕ → ℕ → ℂ
  /-- Layer 3→4: post-split, pre-(B22) family with short-label rows (`placement.md:52`). -/
  terms3 : Finset ℕ
  w3 : (Fin 3 → ℂ) → Hid2.Hid K X.toV2 → ℕ → ℂ
  marks3 : ℕ → Finset ℕ
  srows3 : ℕ → Finset ℕ
  sPos : ℕ → ℕ → ℕ
  sNmax : ℕ → ℕ → ℕ
  sKf : (Fin 3 → ℂ) → Hid2.Hid K X.toV2 → ℕ → ℕ → ℕ → ℂ
  sKinf : (Fin 3 → ℂ) → Hid2.Hid K X.toV2 → ℕ → ℕ → ℂ
  /-- Layer 4: pre-arrow integrand at `(u, η)` (`cover.md` §§1–4). -/
  layer4Integrand : (Fin 3 → ℂ) → Hid2.Hid K X.toV2 → ℂ

namespace LayerData

variable {K : PhiConst2} {P : DirectedProblem V d} {w : Word d t} {X : Hid3.HidIdx3 V d}
  (L : LayerData K P w X)

/-- Layer 1: Gibbs average of D6a finals of the originals `Gn.orig` (`words.md` §4, `pivots.md` §4). -/
def layer1 (Gn : UnivGen d) (u : Fin 3 → ℂ) : ℂ :=
  ∑ src ∈ Gn.orig, (((finals K.g src).filterMap id).map fun f =>
    ∑ σ ∈ indepSets P.G P.S, (AH.gibbsW P σ : ℂ) * L.cfgVal u σ f).sum

/-- Layer 2 integrand: sum of products of actual row values (`projection.md:163`). -/
def layer2Integrand (u : Fin 3 → ℂ) (η : Hid2.Hid K X.toV2) : ℂ :=
  ∑ γ ∈ L.terms2, L.w2 u η γ * ∏ r ∈ L.rows2 γ, L.actVal u η γ r

/-- Layer 2: `muPhi3` expectation of `layer2Integrand` (`combination.md:9`). -/
def layer2 (u : Fin 3 → ℂ) : ℂ :=
  ∫ η, L.layer2Integrand u η ∂(X.muPhi3 K P)

/-- Layer 3 integrand: coefficient-split expansion of Layer 2 (`levels.md:244`, `stops.md:24–51`). -/
def layer3Integrand (u : Fin 3 → ℂ) (η : Hid2.Hid K X.toV2) : ℂ :=
  ∑ γ ∈ L.terms2, L.w2 u η γ *
    ∏ r ∈ L.rows2 γ, ∑ c ∈ (L.splitKind u η γ r).terms,
      (L.splitKind u η γ r).termVal (L.z4Diff u η γ r) c

/-- Layer 3: `muPhi3` expectation of `layer3Integrand`. -/
def layer3 (u : Fin 3 → ℂ) : ℂ :=
  ∫ η, L.layer3Integrand u η ∂(X.muPhi3 K P)

/-- Pre-(B22) integrand evaluated at first marks, walls of `Pi w` included (`placement.md:52`). -/
def preB22Integrand (Pi : Word d t → Finset ℕ) (u : Fin 3 → ℂ) (η : Hid2.Hid K X.toV2) : ℂ :=
  ∑ γ ∈ L.terms3, L.w3 u η γ *
    ∏ r ∈ L.srows3 γ, kAtFirstMark (L.sPos γ r) (L.sNmax γ r)
      (L.marks3 γ ∪ wallMk (Pi w)) (L.sKf u η γ r) (L.sKinf u η γ r)

/-- Layer 4: `muPhi3` expectation of `layer4Integrand`. -/
def layer4 (u : Fin 3 → ℂ) : ℂ :=
  ∫ η, L.layer4Integrand u η ∂(X.muPhi3 K P)

/-- Route step 0→1: pivots §4 grouping into `InitOK` originals (`pivots.md` §4). -/
def PivotsGroupIface (Qd : AH.Quadrature d m) (R : ℕ) (ρ : Fin t → Fin m) (Gn : UnivGen d) : Prop :=
  (∀ src ∈ Gn.orig, InitOK K.g K.c1WL src) ∧
  ∀ u σ, σ ∈ indepSets P.G P.S →
    cPolAt P Qd R w ρ u σ = ∑ src ∈ Gn.orig, L.cfgVal u σ src

/-- Route step 0→1: one-stage Gibbs preservation under `Phi.step` (`words.md` §§2–4, (W5)–(W8)). -/
def StageGibbsIface : Prop :=
  ∀ u (c : List (Item d)), Phi.Inv K.g c → unfinishedAny c = true →
    (∑ σ ∈ indepSets P.G P.S, (AH.gibbsW P σ : ℂ) * L.cfgVal u σ c) =
      (((Phi.step K.g c).filterMap id).map fun c' =>
        ∑ σ ∈ indepSets P.G P.S, (AH.gibbsW P σ : ℂ) * L.cfgVal u σ c').sum

/-- Route step 1→2: (K3)/(K4)/(K7)/(K8) cube fields and redraw unpacking P-7 (`projection.md` §§1–3). -/
def ProjExpandIface (Gn : UnivGen d) : Prop :=
  (∀ u σ src f, src ∈ Gn.orig → some f ∈ finals K.g src → σ ∈ indepSets P.G P.S →
    L.cfgVal u σ f = L.baseFac u σ f * ∏ i ∈ L.rowIdx f, L.rowY σ f i) ∧
  (∀ σ f i q, ContDiff ℝ 2 (L.rowV σ f i q)) ∧
  (∀ σ f i q u, u ∈ SCCube.unitCube (V × V) → (u q = 0 ∨ u q = 1) → L.rowV σ f i q u = 0) ∧
  (∀ u, L.layer2 u =
    ∑ σ ∈ indepSets P.G P.S, (AH.gibbsW P σ : ℂ) *
      ∑ src ∈ Gn.orig, (((finals K.g src).filterMap id).map fun f =>
        L.baseFac u σ f *
          ∫ uc : V × V → ℝ, ∫ φ : V × V → ℝ,
            SCCube.k10Sum (L.rowIdx f) (L.rowY σ f)
              (fun i q e => SCCube.Bmat (L.rowV σ f) i q e uc) (fun q => Hid2.phaseVal (φ q))
            ∂Hid2.phaseLaw ∂Hid2.cubeLaw).sum)

/-- Route step 2→3: (Z4) at `v = 1` plus split admissibility (`shortening.md:40–44`, `levels.md:244`, `stops.md:24–51`). -/
def Z4AtOneIface : Prop :=
  ∀ u η, ∀ γ ∈ L.terms2, ∀ r ∈ L.rows2 γ,
    (L.splitKind u η γ r).Ok ∧
    L.actVal u η γ r = (L.splitKind u η γ r).val + L.z4Diff u η γ r

/-- Route step 3→4: re-indexing and stretch concatenation into `IRec2` (`placement.md:52–60`, `cover.md` §1). -/
def StretchConcatIface (Pi : Word d t → Finset ℕ) : Prop :=
  (∀ u η, L.layer3Integrand u η = L.preB22Integrand Pi u η) ∧
  (∀ u η,
    ∑ γ ∈ L.terms3, L.w3 u η γ *
      ∏ r ∈ L.srows3 γ,
        (L.sKinf u η γ r + ∑ h ∈ Icc 1 (L.sNmax γ r), (L.sKf u η γ r h - L.sKinf u η γ r) *
          ((if Disjoint (L.marks3 γ ∪ wallMk (Pi w)) (forbWinAlt (L.sPos γ r) (some (h, true)))
            then (1 : ℂ) else 0) -
           (if Disjoint (L.marks3 γ ∪ wallMk (Pi w)) (forbWinAlt (L.sPos γ r) (some (h, false)))
            then (1 : ℂ) else 0))) =
      L.layer4Integrand u η)

/-- Route step 4→pin: the pre-arrow integrand is the unmatched remainder plus covered classes (`cover.md:30–43`). -/
def TieIface {Tag : Type} [Fintype Tag] [DecidableEq Tag] (pn : KIDPin K X Tag) : Prop :=
  ∀ u η, L.layer4Integrand u η = pn.unmatched P u η + pn.coveredSum u η

/-- The bundled route hypotheses (M-20 layers 0→4 and the tie to the pin). -/
def RouteOK {Tag : Type} [Fintype Tag] [DecidableEq Tag] (Qd : AH.Quadrature d m) (R : ℕ)
    (ρ : Fin t → Fin m) (Gn : UnivGen d) (Pi : Word d t → Finset ℕ) (pn : KIDPin K X Tag) : Prop :=
  L.PivotsGroupIface Qd R ρ Gn ∧ L.StageGibbsIface ∧ L.ProjExpandIface Gn ∧ L.Z4AtOneIface ∧
    L.StretchConcatIface Pi ∧ L.TieIface pn

end LayerData

end Route

/-! ## 8. Degree bounds and target statement abbreviations (P16: constants before inputs) -/

section Targets

/-- Degree and integrability bounds linking `PhiIn3.phi` to `PhiIn3.phiCoef` (`SCPhi3Valid.lean:357–365`). -/
def Phi3DegBound {d : ℕ} {Pth : Type} (K : PhiConst2) (In : PhiIn3 d Pth) (t degU degZ : ℕ)
    (p : Pth) (v : ℂ) : Prop :=
  (∀ η R D, R ⊆ In.toIn2.pieceSet K t → D ⊆ In.toIn2.nameSet K t →
    PValidR3 K id id (In.toIn2.filt p η) (In.perm p) R D →
    (∑ I ∈ R, I.base.udeg.1) + (∑ J ∈ D, J.base.udeg.1) ≤ degU ∧
    (∑ I ∈ R, I.base.udeg.2.1) + (∑ J ∈ D, J.base.udeg.2.1) ≤ degU ∧
    (∑ I ∈ R, I.base.udeg.2.2) + (∑ J ∈ D, J.base.udeg.2.2) ≤ degU ∧
    (∑ I ∈ R, I.base.cost K.toV1) + (∑ J ∈ D, J.base.cost K.toV1) ≤ degZ) ∧
  ∀ α ∈ AH.boxU degU, ∀ k ∈ range (degZ + 1),
    Integrable (fun η => ∑ a : In.toIn2.A20H K, (In.toIn2.a20Law K a : ℂ) *
      AddMonoidAlgebra.coeff (PhiIn.setE1 (In.phiPoly K t p η a v)) (PhiIn.expUZ α k)) In.toIn2.μH

/-- `Cpoly` support lies inside `AH.boxU degU` (`AHPivotData.lean:207`). -/
def CpolyDegBound {V : Type*} [DecidableEq V] {d m t : ℕ} (P : DirectedProblem V d)
    (Qd : AH.Quadrature d m) (R degU : ℕ) (w : Word d t) (ρ : Fin t → Fin m) : Prop :=
  ∀ μ ∈ (AH.Cpoly P Qd R t w ρ).support, μ 0 ≤ degU ∧ μ 1 ≤ degU ∧ μ 2 ≤ degU

/-- **Target (`kid_normal_form`)**: on a bare path `Φ(u,1,1) = ext · E[unmatched + covered]` for every Φ-side pin (`combination.md:9–19`, `cover.md:41–54`). -/
def KIDNormalFormStmt : Prop :=
  ∀ (d : ℕ) (hd : 2 ≤ d) (m : ℕ) (K : PhiConst2) (hK : K.Ok), SC.Cover.ProjVanishStmt →
    ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (t : ℕ) (w : Word d t)
      (ρ : Fin t → Fin m), (P.bareRun w).isSome →
      ∀ (Tag : Type) [Fintype Tag] [DecidableEq Tag] (X : Hid3.HidIdx3 V d) (Gn : UnivGen d)
        (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V) (Pi : Word d t → Finset ℕ),
        (∀ a, 1 ≤ Hid2.ℓA X.toV2 a) → TechOK K P X Gn Vl Pi w ρ →
        ∀ pn : KIDPin K X Tag, CoverOK K P X Gn Vl Pi w ρ pn → UnmOK K P X pn →
        ∀ (ext : ℝ) (u : Fin 3 → ℂ),
          (mkIn3Pi K P X Gn Vl Pi).phi K t ext (w, ρ) u 1 1 =
            (ext : ℂ) * ∫ η, (pn.unmatched P u η + pn.coveredSum u η) ∂(X.muPhi3 K P)

/-- **Plumbing (`kid_poly_of_expand`)**: `KIDHyps` (so K-ID-EXPAND) gives `(B25)(i)` `Φ(u,1,1) = M_T c_* U 𝒞(u)` (`combination.md:12`). -/
def KIDPolyOfExpandStmt : Prop :=
  ∀ (d : ℕ) (hd : 2 ≤ d) (m : ℕ) (Qd : AH.Quadrature d m) (R : ℕ) (K : PhiConst2) (hK : K.Ok),
    SC.Cover.ProjVanishStmt →
    ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (Dp : V → ℝ)
      (rb bexp n t : ℕ) (T : ℝ) (w : Word d t) (ρ : Fin t → Fin m),
      (P.bareRun w).isSome →
      ∀ (Tag : Type) [Fintype Tag] [DecidableEq Tag] (X : Hid3.HidIdx3 V d) (Gn : UnivGen d)
        (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V) (Pi : Word d t → Finset ℕ),
        (∀ a, 1 ≤ Hid2.ℓA X.toV2 a) →
        KIDHyps K P X Gn Vl Pi w ρ Qd R →
        ∀ u : Fin 3 → ℂ,
          (mkIn3Pi K P X Gn Vl Pi).phi K t (extFull P Dp rb bexp n T t w) (w, ρ) u 1 1 =
            ((extFull P Dp rb bexp n T t w : ℝ) : ℂ) *
              AH.evalC3 (u 0) (u 1) (u 2) (AH.Cpoly P Qd R t w ρ)

/-- **Plumbing (`kid_rdhyps2_of_expand`)**: `KIDHyps` gives the consumer field `AHRDv2Model.RDHyps2.kid` at `Φv = phiCoef … extFull`, `t ≥ 1` (`AHRDv2Model.lean:151`). -/
def KIDRDHyps2OfExpandStmt : Prop :=
  ∀ (d : ℕ) (hd : 2 ≤ d) (m : ℕ) (Qd : AH.Quadrature d m) (R : ℕ) (K : PhiConst2) (hK : K.Ok),
    SC.Cover.ProjVanishStmt →
    ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (Dp : V → ℝ)
      (rb bexp n t degU degZ : ℕ) (T : ℝ), 1 ≤ t →
      ∀ (Tag : Type) [Fintype Tag] [DecidableEq Tag] (X : Hid3.HidIdx3 V d) (Gn : UnivGen d)
        (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V) (Pi : Word d t → Finset ℕ),
        (∀ a, 1 ≤ Hid2.ℓA X.toV2 a) →
        (∀ (w : Word d t) (ρ : Fin t → Fin m), P.live w →
          Phi3DegBound K (mkIn3Pi K P X Gn Vl Pi) t degU degZ (w, ρ) 1 ∧
          CpolyDegBound P Qd R degU w ρ ∧ KIDHyps K P X Gn Vl Pi w ρ Qd R) →
        ∀ (α : ℕ × ℕ × ℕ) (w : Word d t), P.live w →
          ∑ ρ, (AH.postW Qd w ρ : ℂ) *
              ∑ k ∈ range (degZ + 1),
                (mkIn3Pi K P X Gn Vl Pi).phiCoef K t (extFull P Dp rb bexp n T t w) (w, ρ) α k 1 =
            ((AH.coefFn P Qd R Dp rb bexp n T α t w : ℝ) : ℂ)

/-- **Route statement (`kid_route`, optional)**: the M-20 layered route gives the identity clause of K-ID-EXPAND (`combination.md:3–9`). -/
def KIDRouteStmt : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] {d m t : ℕ} (K : PhiConst2), K.Ok → K10ContStmt →
    B22ExpandStmt → ∀ (P : DirectedProblem V d) (Qd : AH.Quadrature d m) (R : ℕ), 1 ≤ t →
    ∀ (w : Word d t), (P.bareRun w).isSome → ∀ (ρ : Fin t → Fin m) {Tag : Type} [Fintype Tag]
      [DecidableEq Tag] (X : Hid3.HidIdx3 V d) (Gn : UnivGen d) (Pi : Word d t → Finset ℕ)
      (pn : KIDPin K X Tag) (L : LayerData K P w X), L.RouteOK Qd R ρ Gn Pi pn →
      ∀ u : Fin 3 → ℂ, AH.evalC3 (u 0) (u 1) (u 2) (AH.Cpoly P Qd R t w ρ) =
        ∫ η, (pn.unmatched P u η + pn.coveredSum u η) ∂(X.muPhi3 K P)

end Targets

end CritFPTAS.SC.KID
