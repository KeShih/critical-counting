import CritFPTAS.SCB25Final
import CritFPTAS.SCPhi4Valid
import CritFPTAS.d6phi4Defs

/-!
# SC-B25 on D6 v4: definitions and statement shapes (`SCB25V4Defs`, sorry-free)

Obligation `scb25v4` (D6 v4 migration, `GAPS.md` 2026-12-25 ~14:00, option (d); `reports/COMP-T14.md`
§3 SC-B25 row, §6 item 4).  Design log: `reports/SCB25V4-design.md`.  Versioned definitions
**alongside** the root v3 layer (`SCB25Defs`, `SCB25KDefs`, `SCB25Final`), which is never edited.

## What changes from v3 (everything else is reused verbatim from the root)
* **PREDX v4** (§1): `SpatialLoc4` (`SpatialLoc` on `univ4`), `ItemValidOpt4` (`ItemValidOpt` with
  D6 v4's `ItemValid4`, i.e. `ValidR4`), `DelOpt4`, `PredXOpt4`.  The formal optional list is **kept**:
  `optFormI` (v3), which equals D6 v4's `optFormI4` (`optFormI4_eq_optFormI`, d6phi4Defs).
* **The concrete Φ v4** (§2) at `Π = permBare`: the `O_*`-direct form `phiD4` (the v4 transcription of
  K-ID's `phiD3`, `KIDDefs.lean:214`, on D6 v4's `mkIn4Pi`, `pieceSet4`, `nameSet4`, `PValidR4`; record
  weights are K-ID's `wFun03`, which v4 leaves unchanged), `zDirB25V4`, `termB25V4`, `phiB25D4`,
  `carrierD4` (`Phi = phiB25D4` by `rfl`), and the actual Φ v4 `phiB25V4`.
* **The K-BD pin v4** (§3): `PredXMain4`, `CopyB30.PredXLink4`, `KBDPt.Ok4`, `KBDPin4`, `KBDPin4.Ok`,
  `KBDValsAt4` (field-by-field the v3 pin, re-pointed to Φ v4's placements and PREDX v4).

## Named hypotheses (LOCAL_WORKFLOW §2.6, §4c)
* `KBDValsAt4` (**K-BD-VALS v4**, INTERFACE-PENDING; owner D6-VALS-INST, as v3 `KBDValsAt`).
* `KIDPhiDirectStmt4` (**K-ID v4 `kid_phi4_z12_direct`**, INTERFACE-PENDING: K-ID v4 is not frozen),
  stated in the source's form: v3 `KIDPhiDirectStmt` re-pointed to `mkIn4Pi`/`univ4`/`phiD4`, with the
  path-clipped coding `Z12CodeAtBare4` (`SCPHI4-design.md` §3.2: K-ID's `Z12CodeAtBare` needs the clip
  `i ≤ t` once wall pads overhang `t`).
* Unchanged frozen upstream statements, used as in v3: `B26IfaceStmt`, `SCTies.H60Stmt`,
  `W9WitnessIface`.

Reused (exact names, root): `SpatialLoc`, `IsImplicitOpt`, `ItemValidOpt`, `DelOpt`, `PredXOpt`,
`optFormI`, `suppItem`, `Xobs`, `DelOf`, `PermForbR`, `ForbidsR`, `permBare`, `piBare`, `cPiB25`,
`scoreB26`, `CopyB30`, `CopyB30.Hyps`, `TiesPt`, `B28Pt`, `KBDPt`, `KBDSrc`, `KBDTol`, `PhiB25Data`,
`SC.KID.{wFun03, zDirect3, extFull, bareVtx, Z12CodeAtBare}`, `muPhi2_isProb`, `a20Law_prob`; D6 v4
(`SCPhi4Valid`, `d6phi4Defs`): `univ4`, `univ2_subset_univ4`, `ValidR4`, `ItemValid4`, `PValidR4`,
`mkIn4Pi`, `PhiIn4.{pieceSet4, nameSet4, phiPoly, phi}`, `optFormI4_eq_optFormI`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCB25

open Finset Real MeasureTheory
open CritFPTAS.SC.Phi
open CritFPTAS.SCCube
open CritFPTAS.SCProb (pathSum)

/-! ## 1. PRED-X on D6 v4 objects -/

section PredX4Defs

variable {d : ℕ}

/-- **Spatial locality on the v4 universe** (`SpatialLoc`, `SCB25Defs.lean:204`, on `univ4`): marks lie
in the padded span, records with disjoint padded spans carry disjoint row ids and word codes, and a
received row has a target. -/
def SpatialLoc4 (K : PhiConst2) (Gn : UnivGen d) (t : ℕ) : Prop :=
  (∀ I ∈ univ4 K Gn t, I.base.marks ⊆ I.base.pad K.toV1) ∧
  (∀ I ∈ univ4 K Gn t, ∀ J ∈ univ4 K Gn t,
    Disjoint (I.base.pad K.toV1) (J.base.pad K.toV1) →
      Disjoint I.rids.toFinset J.rids.toFinset ∧ Disjoint I.words J.words) ∧
  (∀ I ∈ univ4 K Gn t, ∀ q ∈ I.base.rows.zip I.rx, ∀ r' : ℕ, q.2.rcv = some r' →
    q.1.tgt.isSome)

open Classical in
/-- **Unified optional-item validity, v4** (`ItemValidOpt`, `SCB25Defs.lean:223`, with D6 v4's
`ItemValid4`): `ItemValid4` (i.e. `ValidR4 (O_* ∪ C)`) on non-implicit items; the `PValidR4`
implicit-name validity (identical to `PValidR3`'s) on static unhit directional forecasts. -/
def ItemValidOpt4 (K : PhiConst2) (filt : IRec2 d → IRec2 d → Prop) (Pi : Finset ℕ)
    (Ostar C : Finset (IRec2 d)) : Prop :=
  if IsImplicitOpt C then
    Disjoint C Ostar ∧
    ∀ I ∈ C, ¬ PermForbR K.toV1 (obsOf K.g Pi) I.base ∧
      ∀ R ∈ Ostar, ¬ ForbidsR K.toV1 R.base I.base
  else
    ItemValid4 K filt Pi Ostar C

open Classical in
/-- **Deletion set v4** on the kept formal list `optFormI` (`DelOpt`, `SCB25Defs.lean:234`). -/
noncomputable def DelOpt4 (K : PhiConst2) (Gn : UnivGen d) (t : ℕ)
    (filt : IRec2 d → IRec2 d → Prop) (Pi : Finset ℕ) (Ostar : Finset (IRec2 d)) :
    Finset (Finset (IRec2 d)) :=
  DelOf (optFormI K Gn t filt) (ItemValidOpt4 K filt Pi Ostar)

/-- **PRED-X on D6 v4 objects** (`combination.md:94`; `PredXOpt`, `SCB25Defs.lean:241`, with
`ItemValidOpt4`): every invalid item of the kept formal list `optFormI` meets `Xobs K Pi Ostar`. -/
def PredXOpt4 (K : PhiConst2) (Gn : UnivGen d) (t : ℕ) (filt : IRec2 d → IRec2 d → Prop)
    (Pi : Finset ℕ) (Ostar : Finset (IRec2 d)) : Prop :=
  ∀ C ∈ optFormI K Gn t filt, ¬ ItemValidOpt4 K filt Pi Ostar C →
    (suppItem K C ∩ Xobs K Pi Ostar).Nonempty

variable {K : PhiConst2} {Gn : UnivGen d} {t : ℕ} {filt : IRec2 d → IRec2 d → Prop}
  {Pi : Finset ℕ} {Ostar C : Finset (IRec2 d)}

/-- `DelOpt4` is exactly the invalid items of `optFormI` (**proved**). -/
theorem mem_DelOpt4 :
    C ∈ DelOpt4 K Gn t filt Pi Ostar ↔ C ∈ optFormI K Gn t filt ∧ ¬ ItemValidOpt4 K filt Pi Ostar C := by
  classical
  unfold DelOpt4 DelOf
  exact mem_filter

/-- v4 spatial locality implies v3 spatial locality (**proved**; `univ2 ⊆ univ4` for `g ≥ 1`). -/
theorem SpatialLoc4.toSpatialLoc (hg : 1 ≤ K.g) (h : SpatialLoc4 K Gn t) : SpatialLoc K Gn t := by
  have hsub := univ2_subset_univ4 hg Gn t
  exact ⟨fun I hI => h.1 I (hsub hI), fun I hI J hJ => h.2.1 I (hsub hI) J (hsub hJ),
    fun I hI => h.2.2 I (hsub hI)⟩

/-- v3 item validity implies v4 item validity (**proved**). -/
theorem itemValidOpt4_of_itemValidOpt (h : ItemValidOpt K filt Pi Ostar C) :
    ItemValidOpt4 K filt Pi Ostar C := by
  classical
  unfold ItemValidOpt4
  unfold ItemValidOpt at h
  split_ifs at h ⊢ with hc
  · exact h
  · exact ⟨h.1, h.2.1.toValidR4, h.2.2⟩

/-- **Regression**: the v3 PRED-X conclusion implies the v4 one (**proved**; an item invalid in v4 is
invalid in v3). -/
theorem predXOpt4_of_predXOpt (h : PredXOpt K Gn t filt Pi Ostar) :
    PredXOpt4 K Gn t filt Pi Ostar :=
  fun C hC hinv => h C hC fun hv => hinv (itemValidOpt4_of_itemValidOpt hv)

/-- On non-implicit items `ItemValidOpt4` is D6 v4's `ItemValid4` (**proved**). -/
theorem itemValidOpt4_iff_of_not_implicit (h : ¬ IsImplicitOpt C) :
    ItemValidOpt4 K filt Pi Ostar C ↔ ItemValid4 K filt Pi Ostar C := by
  classical
  unfold ItemValidOpt4
  rw [if_neg h]

/-- **PRED-X v4 on D6 v4's own list** (**proved**): `PredXOpt4` holds verbatim over `optFormI4`
(`optFormI4_eq_optFormI`), and on non-implicit items it is D6 v4's `PredX4` clause. -/
theorem predXOpt4_optFormI4 (h : PredXOpt4 K Gn t filt Pi Ostar) :
    (∀ C ∈ optFormI4 K Gn t filt, ¬ ItemValidOpt4 K filt Pi Ostar C →
      (suppItem K C ∩ Xobs K Pi Ostar).Nonempty) ∧
    (∀ C ∈ optFormI4 K Gn t filt, ¬ IsImplicitOpt C → ¬ ItemValid4 K filt Pi Ostar C →
      (suppItem K C ∩ Xobs K Pi Ostar).Nonempty) := by
  rw [optFormI4_eq_optFormI]
  exact ⟨h, fun C hC hn hinv => h C hC fun hv => hinv ((itemValidOpt4_iff_of_not_implicit hn).mp hv)⟩

end PredX4Defs

/-! ## 2. The concrete Φ v4 at `Π = permBare` (`O_*`-direct form; K-ID `phiD3` transcribed to v4) -/

section Concrete4

variable {V : Type} [Fintype V] [DecidableEq V] {d m t : ℕ} {Tag : Type} [Fintype Tag]
  [DecidableEq Tag]

open Classical in
/-- **Φ v4 placement polynomial with placement coefficient `c`** (`SC.KID.phiPolyW3`,
`KIDDefs.lean:189`, on D6 v4's `pieceSet4`, `nameSet4`, `PValidR4`; record weights `wFun03`, unchanged by
v4). -/
def phiPolyW4 (K : PhiConst2) (P : DirectedProblem V d) (X : Hid3.HidIdx3 V d) (Gn : UnivGen d)
    (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V) (Pi : Word d t → Finset ℕ)
    (c : Finset (IRec2 d) → Finset (IRec2 d) → ℂ) (tt : ℕ)
    (p : Word d t × (Fin t → Fin m)) (η : Hid2.Hid K X.toV2)
    (a : (mkIn4Pi K P X Gn Vl Pi).toIn2.A20H K) (v : ℂ) : MvPolynomial (Fin 6) ℂ :=
  ∑ R ∈ ((mkIn4Pi K P X Gn Vl Pi).pieceSet4 K tt).powerset,
    ∑ D ∈ ((mkIn4Pi K P X Gn Vl Pi).nameSet4 K tt).powerset,
      if PValidR4 K id id ((mkIn4Pi K P X Gn Vl Pi).toIn2.filt p η) (Pi p.1) R D then
        MvPolynomial.C (c R D) *
          ((∏ I ∈ R, SC.KID.wFun03 K P X Gn Vl Pi p I η a v) *
            ∏ J ∈ D, SC.KID.wFun03 K P X Gn Vl Pi p J η a v)
      else 0

/-- **Φ v4 with placement coefficient `c`** (`SC.KID.phiW3`, `KIDDefs.lean:211`, on `mkIn4Pi`). -/
def phiW4 (K : PhiConst2) (P : DirectedProblem V d) (X : Hid3.HidIdx3 V d) (Gn : UnivGen d)
    (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V) (Pi : Word d t → Finset ℕ)
    (c : Hid2.Hid K X.toV2 → Finset (IRec2 d) → Finset (IRec2 d) → ℂ) (tt : ℕ)
    (ext : ℝ) (p : Word d t × (Fin t → Fin m)) (u : Fin 3 → ℂ) (z v : ℂ) : ℂ :=
  (ext : ℂ) * ∫ η, ∑ a : (mkIn4Pi K P X Gn Vl Pi).toIn2.A20H K,
    ((mkIn4Pi K P X Gn Vl Pi).toIn2.a20Law K a : ℂ) *
      MvPolynomial.aeval (PhiIn.evalAt u z v) (phiPolyW4 K P X Gn Vl Pi (c η) tt p η a v)
    ∂(X.muPhi3 K P)

/-- **Φ v4 in the `O_*`-direct form** (`SC.KID.phiD3`, `KIDDefs.lean:220`; `shortening.md:145`). -/
def phiD4 (K : PhiConst2) (P : DirectedProblem V d) (X : Hid3.HidIdx3 V d) (Gn : UnivGen d)
    (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V) (Pi : Word d t → Finset ℕ) (tt : ℕ)
    (ext : ℝ) (p : Word d t × (Fin t → Fin m)) (u : Fin 3 → ℂ) (z v : ℂ) : ℂ :=
  phiW4 K P X Gn Vl Pi (fun η => SC.KID.zDirect3 K P X Vl p η) tt ext p u z v

/-- **Concrete Φ v4** = `phiD4` at `Π = permBare`, `ext = extFull` (`phiB25D3`, `SCB25KDefs.lean:65`). -/
def phiB25D4 (K : PhiConst2) (P : DirectedProblem V d) (X : Hid3.HidIdx3 V d) (Gn : UnivGen d)
    (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V) (Dp : V → ℝ) (rb bexp n : ℕ) (T : ℝ) :
    Word d t → (Fin t → Fin m) → (Fin 3 → ℂ) → ℂ → ℂ → ℂ :=
  fun w ρ u z v =>
    phiD4 K P X Gn Vl (piBare P) t (SC.KID.extFull P Dp rb bexp n T t w) (w, ρ) u z v

/-- `O_*`-direct value of the concrete v4 placement sum (`zDirB25`, `SCB25KDefs.lean:72`). -/
def zDirB25V4 (K : PhiConst2) (P : DirectedProblem V d) (X : Hid3.HidIdx3 V d) (Gn : UnivGen d)
    (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V) (w : Word d t) (ρ : Fin t → Fin m)
    (η : Hid2.Hid K X.toV2) (a : (mkIn4Pi K P X Gn Vl (piBare P)).toIn2.A20H K)
    (u : Fin 3 → ℂ) (z v : ℂ) : ℂ :=
  MvPolynomial.aeval (PhiIn.evalAt u z v)
    (phiPolyW4 K P X Gn Vl (piBare P) (SC.KID.zDirect3 K P X Vl (w, ρ) η) t (w, ρ) η a v)

open Classical in
/-- One v4 placement term `(R, D)` of `zDirB25V4` (`termB25`, `SCB25KDefs.lean:81`, with `PValidR4`). -/
def termB25V4 (K : PhiConst2) (P : DirectedProblem V d) (X : Hid3.HidIdx3 V d) (Gn : UnivGen d)
    (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V) (w : Word d t) (ρ : Fin t → Fin m)
    (η : Hid2.Hid K X.toV2) (a : (mkIn4Pi K P X Gn Vl (piBare P)).toIn2.A20H K)
    (u : Fin 3 → ℂ) (z v : ℂ) (R D : Finset (IRec2 d)) : ℂ :=
  if PValidR4 K id id ((mkIn4Pi K P X Gn Vl (piBare P)).toIn2.filt (w, ρ) η)
      (piBare P w) R D then
    SC.KID.zDirect3 K P X Vl (w, ρ) η R D *
      MvPolynomial.aeval (PhiIn.evalAt u z v)
        ((∏ I ∈ R, SC.KID.wFun03 K P X Gn Vl (piBare P) (w, ρ) I η a v) *
          ∏ J ∈ D, SC.KID.wFun03 K P X Gn Vl (piBare P) (w, ρ) J η a v)
  else 0

/-- **PHI-EQ carrier v4**: the `PhiB25Data` of the concrete Φ v4 (`carrierD3`, `SCB25KDefs.lean:122`). -/
def carrierD4 (hd : 2 ≤ d) (K : PhiConst2) (hK : K.Ok) (P : DirectedProblem V d)
    (Qd : AH.Quadrature d m) (Dp : V → ℝ) (rb bexp n : ℕ) (T : ℝ) (X : Hid3.HidIdx3 V d)
    (hℓ : ∀ a, 1 ≤ Hid2.ℓA X.toV2 a) (Gn : UnivGen d)
    (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V)
    (score : Word d t → Hid2.Hid K X.toV2 →
      (mkIn4Pi K P X Gn Vl (piBare P)).toIn2.A20H K → ℝ)
    (hscore : ∀ w η a, 1 ≤ score w η a)
    (lpred : Hid2.Hid K X.toV2 → (mkIn4Pi K P X Gn Vl (piBare P)).toIn2.A20H K →
      (Fin 3 → ℂ) → ℂ → ℂ → List (Letter d) → Fin d → ℂ)
    (hZint : ∀ w ρ u z v,
      Integrable (fun η => ∑ a, ((mkIn4Pi K P X Gn Vl (piBare P)).toIn2.a20Law K a : ℂ) *
        zDirB25V4 K P X Gn Vl w ρ η a u z v) (X.muPhi3 K P) ∧
      Integrable (fun η => ∑ a, (mkIn4Pi K P X Gn Vl (piBare P)).toIn2.a20Law K a *
        ‖zDirB25V4 K P X Gn Vl w ρ η a u z v‖ ^ 2) (X.muPhi3 K P))
    (hb29 : ∀ u z v (χ'' : ℝ),
      Integrable (fun η => ∑ a, (mkIn4Pi K P X Gn Vl (piBare P)).toIn2.a20Law K a *
        AH.bareE P Qd n T t (fun w _ =>
          Real.exp (2 * pathSum (ReL rawSlot (fun _ => True) (lpred η a u z v)) (wordToList w) +
            2 * χ'' * score w η a))) (X.muPhi3 K P)) :
    PhiB25Data P Qd Dp rb bexp n t T where
  Hid0 := Hid2.Hid K X.toV2
  μ0 := X.muPhi3 K P
  probH0 := muPhi2_isProb K hK P hd X.toV2 hℓ
  A20 := (mkIn4Pi K P X Gn Vl (piBare P)).toIn2.A20H K
  a20Law := (mkIn4Pi K P X Gn Vl (piBare P)).toIn2.a20Law K
  a20_nonneg := (a20Law_prob K hK _).1
  a20_sum := (a20Law_prob K hK _).2
  Phi := phiB25D4 K P X Gn Vl Dp rb bexp n T
  Zdirect := zDirB25V4 K P X Gn Vl
  phi_eq := fun _ _ _ _ _ => rfl
  Zdirect_int := hZint
  score := score
  score_ge_one := hscore
  lpred := lpred
  b29_int := hb29

/-- **The actual Φ v4** at `Π = permBare`, `ext = extFull` (`phiB25V3`, `SCB25KDefs.lean:554`, on
D6 v4's `mkIn4Pi … .phi`). -/
def phiB25V4 (K : PhiConst2) (P : DirectedProblem V d) (X : Hid3.HidIdx3 V d)
    (Gn : UnivGen d) (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V) (Dp : V → ℝ)
    (rb bexp n : ℕ) (T : ℝ) : Word d t → (Fin t → Fin m) → (Fin 3 → ℂ) → ℂ → ℂ → ℂ :=
  fun w ρ u z v =>
    (mkIn4Pi K P X Gn Vl (piBare P)).phi K t (SC.KID.extFull P Dp rb bexp n T t w) (w, ρ) u z v

end Concrete4

/-! ## 3. The path-clipped (Z12) coding along `bareVtx` (K-ID v4 input shape) -/

section Code4

variable {V : Type} [Fintype V] [DecidableEq V] {d m t : ℕ} {Tag : Type}

/-- **Physical (Z12) coding along `bareVtx`, clipped to path positions** (`SC.KID.Z12CodeAtBare`,
`KIDDefs.lean:63`, with the issuing position `i ≤ t`, as D6 v4's `Z12CodeAt4`, `SCPhi4Valid.lean:463`:
v4 wall pads overhang `t` and `bareVtx` sends positions `> t` to the root). -/
def Z12CodeAtBare4 (K : PhiConst2) (P : DirectedProblem V d) (X : Hid2.HidIdx V d)
    (Vl : Vals2.Vals d m t (Hid2.Hid0 X) Tag) (p : Word d t × (Fin t → Fin m))
    (U : Finset (IRec2 d)) : Prop :=
  ∀ I ∈ U, Vl.rdCode p I ⊆ X.Ard ∧
    (∀ a ∈ Vl.rdCode p I, ∃ i ∈ I.base.pad K.toV1, i ≤ t ∧ X.rdIss a = SC.KID.bareVtx P p.1 i) ∧
    (∀ j ∈ Vl.emCode p I, ∃ i ∈ I.base.pad K.toV1, i ≤ t ∧ X.emIss j = SC.KID.bareVtx P p.1 i)

/-- The clipped coding implies K-ID's coding (**proved**). -/
theorem Z12CodeAtBare4.toZ12CodeAtBare {K : PhiConst2} {P : DirectedProblem V d}
    {X : Hid2.HidIdx V d} {Vl : Vals2.Vals d m t (Hid2.Hid0 X) Tag}
    {p : Word d t × (Fin t → Fin m)} {U : Finset (IRec2 d)} (h : Z12CodeAtBare4 K P X Vl p U) :
    SC.KID.Z12CodeAtBare K P X Vl p U := by
  intro I hI
  obtain ⟨h1, h2, h3⟩ := h I hI
  refine ⟨h1, fun a ha => ?_, fun j hj => ?_⟩
  · obtain ⟨i, hi, -, he⟩ := h2 a ha
    exact ⟨i, hi, he⟩
  · obtain ⟨i, hi, -, he⟩ := h3 j hj
    exact ⟨i, hi, he⟩

/-- On a universe whose pads lie in `[0, t]` (all non-walls), the two codings agree (**proved**). -/
theorem z12CodeAtBare4_iff_of_pad {K : PhiConst2} {P : DirectedProblem V d}
    {X : Hid2.HidIdx V d} {Vl : Vals2.Vals d m t (Hid2.Hid0 X) Tag}
    {p : Word d t × (Fin t → Fin m)} {U : Finset (IRec2 d)}
    (hU : ∀ I ∈ U, I.base.pad K.toV1 ⊆ range (t + 1)) :
    Z12CodeAtBare4 K P X Vl p U ↔ SC.KID.Z12CodeAtBare K P X Vl p U := by
  refine ⟨Z12CodeAtBare4.toZ12CodeAtBare, fun h I hI => ?_⟩
  obtain ⟨h1, h2, h3⟩ := h I hI
  refine ⟨h1, fun a ha => ?_, fun j hj => ?_⟩
  · obtain ⟨i, hi, he⟩ := h2 a ha
    exact ⟨i, hi, Nat.lt_succ_iff.mp (mem_range.mp (hU I hI hi)), he⟩
  · obtain ⟨i, hi, he⟩ := h3 j hj
    exact ⟨i, hi, Nat.lt_succ_iff.mp (mem_range.mp (hU I hI hi)), he⟩

end Code4

/-! ## 4. The PREDX link and the K-BD pin, v4 -/

section Pin4

/-- **PREDX clause v4** at one `Π` (`PredXMain`, `SCB25KDefs.lean:219`, on `SpatialLoc4`, `univ4`,
`ValidR4`, `PredXOpt4`). -/
def PredXMain4 {d : ℕ} (K : PhiConst2) (Gn : UnivGen d) (t : ℕ) (Pi : Finset ℕ) : Prop :=
  ∀ (filt : IRec2 d → IRec2 d → Prop) (Ostar : Finset (IRec2 d)),
    SpatialLoc4 K Gn t → Ostar ⊆ univ4 K Gn t → ValidR4 K id filt Pi Ostar →
    PredXOpt4 K Gn t filt Pi Ostar

/-- **PREDX link of a copy, v4** (`CopyB30.PredXLink`, `SCB25KDefs.lean:280`, on `SpatialLoc4`, `univ4`,
`ValidR4`, `ItemValidOpt4`; the formal list `optFormI` is kept). -/
def CopyB30.PredXLink4 {d : ℕ} (c : CopyB30 d) (K : PhiConst2) (Gn : UnivGen d) (t : ℕ)
    (Pi : Finset ℕ) : Prop :=
  SpatialLoc4 K Gn t ∧ c.ostar ⊆ univ4 K Gn t ∧ ValidR4 K id c.filt Pi c.ostar ∧
  Function.Injective c.siteOf ∧
  (∀ C ∈ c.Del, c.itemOf C ∈ optFormI K Gn t c.filt ∧
    ¬ ItemValidOpt4 K c.filt Pi c.ostar (c.itemOf C)) ∧
  (∀ C, ∀ i ∈ suppItem K (c.itemOf C), ∃ s ∈ c.M.sys.supp C, c.siteOf s = i) ∧
  (∀ i ∈ Xobs K Pi c.ostar, ∃ s ∈ c.X, c.siteOf s = i)

variable {V : Type} [Fintype V] [DecidableEq V] {d m t : ℕ} {Tag : Type} [Fintype Tag]
  [DecidableEq Tag]

/-- **The K-BD pin v4** of one instance (`KBDPin`, `SCB25KDefs.lean:429`, on `mkIn4Pi`). -/
structure KBDPin4 (K : PhiConst2) (P : DirectedProblem V d) (X : Hid3.HidIdx3 V d) (Gn : UnivGen d)
    (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V) where
  EU : Word d t → Finset V × Finset V → SCB26.PhiEnv K X.toV2 →
    (mkIn4Pi K P X Gn Vl (piBare P)).toIn2.A20H K → ℝ
  lpred : Hid2.Hid K X.toV2 → (mkIn4Pi K P X Gn Vl (piBare P)).toIn2.A20H K →
    (Fin 3 → ℂ) → ℂ → ℂ → List (Letter d) → Fin d → ℂ
  pt : Word d t → Hid2.Hid K X.toV2 → (mkIn4Pi K P X Gn Vl (piBare P)).toIn2.A20H K →
    (Fin 3 → ℂ) → ℂ → ℂ → KBDPt d m t

/-- **Point specification of the pin, v4** (`KBDPt.Ok`, `SCB25KDefs.lean:439`, with the DEC fibre over
Φ v4's placements (`pieceSet4`, `nameSet4`, `termB25V4`) and the PREDX link v4). -/
def KBDPt.Ok4 (pd : KBDPt d m t) (K : PhiConst2) (P : DirectedProblem V d) (X : Hid3.HidIdx3 V d)
    (Gn : UnivGen d) (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V) (Qd : AH.Quadrature d m)
    (Src : KBDSrc) (τ : KBDTol) (w : Word d t) (η : Hid2.Hid K X.toV2)
    (a : (mkIn4Pi K P X Gn Vl (piBare P)).toIn2.A20H K) (u : Fin 3 → ℂ) (z v : ℂ)
    (lp : List (Letter d) → Fin d → ℂ) (E : ℝ) : Prop :=
  -- W9: activity per insertion, witness codes (`combination.md:110`)
  (∀ D, 0 ≤ pd.wtD D ∧ pd.wtD D ≤ Src.B0 ^ (1 + pd.kD D) * τ.ρ ^ pd.kD D) ∧
  (∀ D, pd.rD D ≤ Src.cW * (1 + pd.kD D)) ∧
  (∀ D, pd.wcode D ∈ SC.Words.witnessLists K.g (permBare P w) (pd.rD D)) ∧
  (∀ D D', pd.kD D = pd.kD D' → pd.rD D = pd.rD D' → pd.wcode D = pd.wcode D' → D = D') ∧
  -- DEC: each decoration's v4 placements sum to its weight times the priority-grouped sum (`combination.md:103`)
  (∀ ρ D₀, ∑ R ∈ ((mkIn4Pi K P X Gn Vl (piBare P)).pieceSet4 K t).powerset,
      ∑ D ∈ ((mkIn4Pi K P X Gn Vl (piBare P)).nameSet4 K t).powerset,
        (if pd.decOf ρ R D = D₀ then termB25V4 K P X Gn Vl w ρ η a u z v R D else 0) =
      (pd.wtD D₀ : ℂ) * (pd.MD D₀).Zdec ρ) ∧
  -- P4: (M4) count, centring, modulus, copies, absorbed required weights (`combination.md:102–103`)
  (∀ D, (pd.MD D).reqSys.A.CopyEdge) ∧
  (∀ D, M4CountIface (pd.MD D).T (pd.MD D).wL) ∧
  (∀ D, ∀ L, ∀ j ∈ (pd.MD D).T L, ∑ r : Fin m, (Qd.post ((w j).2 : ℕ) r : ℂ) * (pd.MD D).f L j r = 0) ∧
  (∀ D L j r, ‖(pd.MD D).f L j r‖ ≤ 1) ∧
  (∀ D L, (pd.MD D).cL L = ∑ s, pd.Wsel D L s * (pd.copy D L s).M.Zopt τ.α (pd.copy D L s).Del) ∧
  (∀ D L s, (pd.copy D L s).Hyps K.g Src.Ddeg (cPiB25 d) Src.Cmk τ.η τ.α τ.ξ30 τ.ξL E ∧
    (pd.copy D L s).PredXLink4 K Gn t (permBare P w) ∧
    (pd.copy D L s).linSum.re ≤ pathSum (ReL rawSlot (fun _ => True) lp) (wordToList w)) ∧
  (∀ D L, Real.sqrt ((pd.MD D).wL L) * ∑ s, ‖pd.Wsel D L s‖ *
      Real.exp (τ.χ * ((pd.copy D L s).nReq : ℝ) + τ.η * ((pd.copy D L s).enlSum : ℝ)) ≤
        Xf (pd.MD D).reqSys.tieData (compCcp (pd.MD D).reqSys) (pd.MD D).reqSys.N.isP
          ((pd.MD D).listToP L) ∧
    Real.sqrt ((pd.MD D).wL L) * ∑ s, ‖pd.Wsel D L s‖ *
      Real.exp (τ.χ * ((pd.copy D L s).nReq : ℝ) + τ.η * ((pd.copy D L s).enlSum : ℝ)) ≤
        Xt (pd.MD D).reqSys.tieData (compCcp (pd.MD D).reqSys) (pd.MD D).reqSys.N.isP
          ((pd.MD D).listToP L)) ∧
  -- TIES: per-type facts at activity `q` (`ties.md:50–64`)
  (∀ D, (pd.ties D).Ok τ.q Src.Nt Src.κt Src.εt (τ.χ' / 2) E Src.Cext ((permBare P w).card : ℝ)) ∧
  -- B28: atomic loads at rate `ξ` (`combination.md:78`)
  pd.b28.Ok w lp τ.ξ E

/-- **Pin specification v4** at radii `(ρu, ν, rv)` (`KBDPin.Ok`, `SCB25KDefs.lean:477`, on `mkIn4Pi`,
`zDirB25V4`, `KBDPt.Ok4`). -/
def KBDPin4.Ok {K : PhiConst2} {P : DirectedProblem V d} {X : Hid3.HidIdx3 V d} {Gn : UnivGen d}
    {Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V} (pin : KBDPin4 K P X Gn Vl)
    (Qd : AH.Quadrature d m) (n : ℕ) (T : ℝ) (Src : KBDSrc) (τ : KBDTol) (ρu ν rv : ℝ) : Prop :=
  (∀ w p τ' a, 0 ≤ pin.EU w p τ' a) ∧
  (∀ w, (P.bareRun w).isSome → ∀ τ' a,
    ∑ p, SCB26.jointLaw2 K P X.toV2 τ' p * Real.exp (Src.cU * pin.EU w p τ' a) ≤
      Real.exp (Src.CU * (Probe2A5.zWord P Src.Zfam w + Probe2A5.biasBare P w))) ∧
  (∀ w a, Measurable (fun η : Hid2.Hid K X.toV2 =>
    pin.EU w (SCB26.spinPair K X.toV2 η) (SCB26.phiEnv K X.toV2 η) a)) ∧
  (∀ w ρ u z v,
    Integrable (fun η => ∑ a, ((mkIn4Pi K P X Gn Vl (piBare P)).toIn2.a20Law K a : ℂ) *
      zDirB25V4 K P X Gn Vl w ρ η a u z v) (X.muPhi3 K P) ∧
    Integrable (fun η => ∑ a, (mkIn4Pi K P X Gn Vl (piBare P)).toIn2.a20Law K a *
      ‖zDirB25V4 K P X Gn Vl w ρ η a u z v‖ ^ 2) (X.muPhi3 K P)) ∧
  (∀ u z v (χ'' : ℝ),
    Integrable (fun η => ∑ a, (mkIn4Pi K P X Gn Vl (piBare P)).toIn2.a20Law K a *
      AH.bareE P Qd n T t (fun w _ =>
        Real.exp (2 * pathSum (ReL rawSlot (fun _ => True) (pin.lpred η a u z v)) (wordToList w) +
          2 * χ'' * scoreB26 K P X pin.EU Src.C₀ w η a))) (X.muPhi3 K P)) ∧
  (∀ u : Fin 3 → ℂ, (∀ i, ‖u i‖ ≤ ρu) → ∀ z : ℂ, ‖z‖ ≤ Real.exp ν → ∀ v ∈ InterpLog.tube rv,
    ∀ w η a, (P.bareRun w).isSome = true → AH.maskBare P n T w ≠ 0 →
      (pin.pt w η a u z v).Ok4 K P X Gn Vl Qd Src τ w η a u z v (pin.lpred η a u z v)
        (scoreB26 K P X pin.EU Src.C₀ w η a))

/-- **K-BD-VALS v4** (INTERFACE-PENDING; owner D6-VALS instance; `KBDValsAt`, `SCB25KDefs.lean:502`, on
Φ v4): at every tolerance level the instance has a v4 pin at the radii `rad τ`. -/
def KBDValsAt4 (K : PhiConst2) (P : DirectedProblem V d) (Qd : AH.Quadrature d m) (n : ℕ) (T : ℝ)
    (X : Hid3.HidIdx3 V d) (Gn : UnivGen d) (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V)
    (Src : KBDSrc) (rad : KBDTol → ℝ × ℝ × ℝ) : Prop :=
  ∀ τ : KBDTol, τ.Pos →
    ∃ pin : KBDPin4 K P X Gn Vl, pin.Ok Qd n T Src τ (rad τ).1 (rad τ).2.1 (rad τ).2.2

end Pin4

/-! ## 5. K-ID v4's direct form (INTERFACE-PENDING, in the source's form) -/

/-- **K-ID v4 `kid_phi4_z12_direct`** (INTERFACE-PENDING: K-ID v4 is not frozen).  The v3 statement
`KIDPhiDirectStmt` (`SCB25KDefs.lean:536` = K-ID `kid_phi3_z12_direct`, `KID.lean:101`) re-pointed to
D6 v4: Φ v4 (`mkIn4Pi … .phi`) is its `O_*`-direct form `phiD4` on bare-live paths whose v4 universe
carries the path-clipped coding `Z12CodeAtBare4` (`shortening.md:145–159`; `SCPHI4-design.md` §3.2). -/
def KIDPhiDirectStmt4 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] {d m t : ℕ}
    {Tag : Type} [Fintype Tag] [DecidableEq Tag]
    (K : PhiConst2), K.Ok → ∀ (P : DirectedProblem V d) (X : Hid3.HidIdx3 V d),
    (∀ a, 1 ≤ Hid2.ℓA X.toV2 a) → ∀ (Gn : UnivGen d)
    (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V) (Pi : Word d t → Finset ℕ)
    (ext : ℝ) (p : Word d t × (Fin t → Fin m)) (u : Fin 3 → ℂ) (z v : ℂ),
    Integrable (fun η =>
      ∑ a : (mkIn4Pi K P X Gn Vl Pi).toIn2.A20H K,
        ((mkIn4Pi K P X Gn Vl Pi).toIn2.a20Law K a : ℂ) *
          MvPolynomial.aeval (PhiIn.evalAt u z v)
            ((mkIn4Pi K P X Gn Vl Pi).phiPoly K t p η a v)) (X.muPhi3 K P) →
    (P.bareRun p.1).isSome →
    Z12CodeAtBare4 K P X.toV2 (Vl.toVals2 P.G) p (univ4 K Gn t) →
    (mkIn4Pi K P X Gn Vl Pi).phi K t ext p u z v = phiD4 K P X Gn Vl Pi t ext p u z v

end CritFPTAS.SCB25
