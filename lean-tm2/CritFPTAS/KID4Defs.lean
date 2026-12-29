import CritFPTAS.KIDDefs
import CritFPTAS.d6phi4Defs

/-!
# K-ID on D6 v4: definitions and target statements (`KID4Defs`, sorry-free)

Obligation `kid4` (D6 v4 migration, `GAPS.md` 2026-12-25 ~14:00, option (d); `reports/COMP-T14.md`
§3 K-ID row, §6 item 2; `reports/SCPHI4-design.md` §8.4).  Design log: `reports/KID4-design.md`.
Versioned definitions **alongside** the root K-ID v2.1 (`KIDDefs`, `KIDNodes`, `KID`, `KIDFinal`),
which is never edited.  This module is **sorry-free**.

## What changes from v3 (every other K-ID object is reused verbatim from the root)

* Φ is D6 v4's `mkIn4Pi` (`SCPhi4Valid.lean:445`): universe `univ4`, records `pieceSet4`/`nameSet4`,
  validity `PValidR4`/`ValidR4` (FIX-1..FIX-3).  The record weight `wFun03`, the (Z12) values `z12Avg3`,
  `zDirect3`, the (A20)-free weights `wProdNoA20`, the multiplicities `demSum`/`othSum`, the pin
  `KIDPin`, `UnmOK`, **`ExpandOK` (K-ID-EXPAND)**, `SplitUnivOK`, `ValidR2NoL3`, `extFull`, `bareVtx`,
  `BarePathSimple`, `CpolyDegBound` do not read the universe or the wall core, so they are reused.
* The (Z12) coding is clipped to path positions (`Z12CodeAtBare4`; `SCPHI4-design.md` §3.2): v4 wall
  pads overhang `t` and `bareVtx` sends positions `> t` to the root.
* `ValidR4Full` (full validity before the (L3) split, with `ObsTests4`), the Φ v4 (Z12) forms
  `phiPolyW4`, `phiPolyFullW4`, `phiW4`, `phiZ4`, `phiD4`, `fullInt4`, `phiFullD4`, the pin conditions
  `TechOK4`, `CoverOK4`, `arrFiber4`, `KIDHyps4`, the degree bound `Phi4DegBound`.  Bodies are the v3
  bodies with the v4 objects substituted (`phiPolyW4`, `phiW4`, `phiD4`, `Z12CodeAtBare4` are textually
  the bodies of `SCB25V4Defs`' local copies, so the SC-B25 v4 interface `KIDPhiDirectStmt4` matches
  `kid4_phi_z12_direct` by unfolding).
* **`t = 0` (FIX-4, variant Z3):** `KID4T0Conv` bundles D6 v4's named obligations `Z3Gen`, `Z3Val`,
  the permanent set `{0}` and `1 ≤ degZ`; `valsZ3` is its non-vacuity witness bundle (with D6 v4's
  run generator `GnRun`).
* **Targets.** `KID4RDHyps2Stmt` is the consumer field `AHRDv2Model.RDHyps2.kid` at Φ v4 for **every**
  `t`: at `t = 0` from `KID4T0Conv`, at `t ≥ 1` from the v3 plumbing family re-pointed to v4.
  `KID4RDHyps2OfExpandStmt` is v3 `KIDRDHyps2OfExpandStmt` re-pointed, with the premise `1 ≤ t`
  dropped (it was never used in the proof).

## Deleted v3 lemmas (false in v4)

`pieceSet_empty_of_lt_g`, `phi3_short_path`, `kidHyps_short_forces_one` (`KID.lean:306–375`) have no v4
version: `pieceSet4_GnRun` below shows the v4 recorded universe of the run generator is the end-sentinel
wall `[0, t]` at **every** `t`, in particular for `t < K.g`; D6 v4's `run_phiCoef4` gives a nonzero
non-constant coefficient there.

Named hypotheses (LOCAL_WORKFLOW §2.6): `TechOK4`, `CoverOK4`, `UnmOK`, `ExpandOK` (= K-ID-EXPAND,
open, owner D6-VALS-INST), `KID4T0Conv` (= D6 v4's `Z3Gen`, `Z3Val`, owner ConcreteA), the frozen
upstream `SC.Cover.ProjVanishStmt`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SC.KID

open Finset MeasureTheory
open CritFPTAS.SC.Phi

/-! ## 1. The (Z12) coding along the bare path, clipped to path positions -/

section Code4

variable {V : Type} [Fintype V] [DecidableEq V] {d m t : ℕ} {Tag : Type}

/-- Physical (Z12) coding along `bareVtx` with issuers at path positions `i ≤ t` (`Z12CodeAtBare`, `KIDDefs.lean:70`; `SCPhi4Valid.lean:463`). -/
def Z12CodeAtBare4 (K : PhiConst2) (P : DirectedProblem V d) (X : Hid2.HidIdx V d)
    (Vl : Vals2.Vals d m t (Hid2.Hid0 X) Tag) (p : Word d t × (Fin t → Fin m))
    (U : Finset (IRec2 d)) : Prop :=
  ∀ I ∈ U, Vl.rdCode p I ⊆ X.Ard ∧
    (∀ a ∈ Vl.rdCode p I, ∃ i ∈ I.base.pad K.toV1, i ≤ t ∧ X.rdIss a = bareVtx P p.1 i) ∧
    (∀ j ∈ Vl.emCode p I, ∃ i ∈ I.base.pad K.toV1, i ≤ t ∧ X.emIss j = bareVtx P p.1 i)

/-- The clipped coding implies the v3 coding (**proved**). -/
theorem Z12CodeAtBare4.toBare {K : PhiConst2} {P : DirectedProblem V d} {X : Hid2.HidIdx V d}
    {Vl : Vals2.Vals d m t (Hid2.Hid0 X) Tag} {p : Word d t × (Fin t → Fin m)}
    {U : Finset (IRec2 d)} (h : Z12CodeAtBare4 K P X Vl p U) : Z12CodeAtBare K P X Vl p U := by
  intro I hI
  obtain ⟨h1, h2, h3⟩ := h I hI
  refine ⟨h1, fun a ha => ?_, fun j hj => ?_⟩
  · obtain ⟨i, hi, -, he⟩ := h2 a ha
    exact ⟨i, hi, he⟩
  · obtain ⟨i, hi, -, he⟩ := h3 j hj
    exact ⟨i, hi, he⟩

/-- On records whose pads lie in `[0, t]` (every non-wall, every v3 record) the two codings agree (**proved**). -/
theorem z12CodeAtBare4_iff_of_pad {K : PhiConst2} {P : DirectedProblem V d} {X : Hid2.HidIdx V d}
    {Vl : Vals2.Vals d m t (Hid2.Hid0 X) Tag} {p : Word d t × (Fin t → Fin m)}
    {U : Finset (IRec2 d)} (hU : ∀ I ∈ U, I.base.pad K.toV1 ⊆ range (t + 1)) :
    Z12CodeAtBare4 K P X Vl p U ↔ Z12CodeAtBare K P X Vl p U := by
  refine ⟨Z12CodeAtBare4.toBare, fun h I hI => ?_⟩
  obtain ⟨h1, h2, h3⟩ := h I hI
  refine ⟨h1, fun a ha => ?_, fun j hj => ?_⟩
  · obtain ⟨i, hi, he⟩ := h2 a ha
    exact ⟨i, hi, Nat.lt_succ_iff.mp (mem_range.mp (hU I hI hi)), he⟩
  · obtain ⟨i, hi, he⟩ := h3 j hj
    exact ⟨i, hi, Nat.lt_succ_iff.mp (mem_range.mp (hU I hI hi)), he⟩

end Code4

/-! ## 2. Full v4 validity (before the (L3) split) -/

section Valid4Full

variable {d : ℕ}

/-- Full v4 validity before separating unhit implicit records into `D` (`ValidR3Full`, `KIDDefs.lean:137`, with `ObsTests4`). -/
def ValidR4Full {ι : Type*} (K : PhiConst2) (π : ι → IRec2 d) (filt : IRec2 d → IRec2 d → Prop)
    (Pi : Finset ℕ) (F : Finset ι) : Prop :=
  ValidR2NoL3 K π filt F ∧ SelfNarrow π F ∧ ObsTests4 K Pi π F

/-- `ValidR4` is full v4 validity plus (L3) (**proved**; `validR3_iff_full_and_l3`, `KIDDefs.lean:141`). -/
theorem validR4_iff_full_and_l3 {ι : Type*} (K : PhiConst2) (π : ι → IRec2 d)
    (filt : IRec2 d → IRec2 d → Prop) (Pi : Finset ℕ) (R : Finset ι) :
    ValidR4 K π filt Pi R ↔
      ValidR4Full K π filt Pi R ∧
        ∀ i ∈ R, (π i).base.implicitShape = true → ∃ j ∈ R, (π i).base.tmark ∈ (π j).base.tgts := by
  constructor
  · rintro ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩, hsn, hobs⟩
    exact ⟨⟨⟨h1, h2, h3, h4, h6, h7, h8, h9, h10, h11, h12, h13⟩, hsn, hobs⟩, h5⟩
  · rintro ⟨⟨⟨h1, h2, h3, h4, h6, h7, h8, h9, h10, h11, h12, h13⟩, hsn, hobs⟩, h5⟩
    exact ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩, hsn, hobs⟩

/-- v3 full validity implies v4 full validity (**proved**; `ObsTests.toObsTests4`). -/
theorem ValidR3Full.toValidR4Full {ι : Type*} {K : PhiConst2} {π : ι → IRec2 d}
    {filt : IRec2 d → IRec2 d → Prop} {Pi : Finset ℕ} {F : Finset ι}
    (h : ValidR3Full K π filt Pi F) : ValidR4Full K π filt Pi F :=
  ⟨h.1, h.2.1, h.2.2.toObsTests4⟩

end Valid4Full

/-! ## 3. (Z12) forms of Φ v4 with a general Π -/

section Z12V4

variable {V : Type} [Fintype V] [DecidableEq V] {d m t : ℕ} {Tag : Type} [Fintype Tag]
  [DecidableEq Tag] (K : PhiConst2) (P : DirectedProblem V d) (X : Hid3.HidIdx3 V d)
  (Gn : UnivGen d) (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V) (Pi : Word d t → Finset ℕ)

open Classical in
/-- Φ v4 placement polynomial with placement coefficient `c` (`phiPolyW3`, `KIDDefs.lean:189`; record weights `wFun03`). -/
def phiPolyW4 (c : Finset (IRec2 d) → Finset (IRec2 d) → ℂ) (tt : ℕ)
    (p : Word d t × (Fin t → Fin m)) (η : Hid2.Hid K X.toV2)
    (a : (mkIn4Pi K P X Gn Vl Pi).toIn2.A20H K) (v : ℂ) : MvPolynomial (Fin 6) ℂ :=
  ∑ R ∈ ((mkIn4Pi K P X Gn Vl Pi).pieceSet4 K tt).powerset,
    ∑ D ∈ ((mkIn4Pi K P X Gn Vl Pi).nameSet4 K tt).powerset,
      if PValidR4 K id id ((mkIn4Pi K P X Gn Vl Pi).toIn2.filt p η) (Pi p.1) R D then
        MvPolynomial.C (c R D) *
          ((∏ I ∈ R, wFun03 K P X Gn Vl Pi p I η a v) * ∏ J ∈ D, wFun03 K P X Gn Vl Pi p J η a v)
      else 0

open Classical in
/-- Full (pre-(L3)-split) Φ v4 placement polynomial with coefficient `c` (`phiPolyFullW3`, `KIDDefs.lean:201`). -/
def phiPolyFullW4 (c : Finset (IRec2 d) → ℂ) (tt : ℕ) (p : Word d t × (Fin t → Fin m))
    (η : Hid2.Hid K X.toV2) (a : (mkIn4Pi K P X Gn Vl Pi).toIn2.A20H K) (v : ℂ) :
    MvPolynomial (Fin 6) ℂ :=
  ∑ F ∈ ((mkIn4Pi K P X Gn Vl Pi).pieceSet4 K tt).powerset,
    if ValidR4Full K id ((mkIn4Pi K P X Gn Vl Pi).toIn2.filt p η) (Pi p.1) F then
      MvPolynomial.C (c F) * ∏ I ∈ F, wFun03 K P X Gn Vl Pi p I η a v
    else 0

/-- Φ v4 with placement coefficient `c` (`phiW3`, `KIDDefs.lean:210`). -/
def phiW4 (c : Hid2.Hid K X.toV2 → Finset (IRec2 d) → Finset (IRec2 d) → ℂ) (tt : ℕ)
    (ext : ℝ) (p : Word d t × (Fin t → Fin m)) (u : Fin 3 → ℂ) (z v : ℂ) : ℂ :=
  (ext : ℂ) * ∫ η, ∑ a : (mkIn4Pi K P X Gn Vl Pi).toIn2.A20H K,
    ((mkIn4Pi K P X Gn Vl Pi).toIn2.a20Law K a : ℂ) *
      MvPolynomial.aeval (PhiIn.evalAt u z v) (phiPolyW4 K P X Gn Vl Pi (c η) tt p η a v)
    ∂(X.muPhi3 K P)

/-- Φ v4 in the (Z12)-integrated form (`phiZ3`, `KIDDefs.lean:218`). -/
def phiZ4 (tt : ℕ) (ext : ℝ) (p : Word d t × (Fin t → Fin m)) (u : Fin 3 → ℂ) (z v : ℂ) : ℂ :=
  phiW4 K P X Gn Vl Pi (fun η => z12Avg3 K P X Vl p η) tt ext p u z v

/-- Φ v4 in the `O_*`-direct form (`phiD3`, `KIDDefs.lean:222`; `shortening.md:145`). -/
def phiD4 (tt : ℕ) (ext : ℝ) (p : Word d t × (Fin t → Fin m)) (u : Fin 3 → ℂ) (z v : ℂ) : ℂ :=
  phiW4 K P X Gn Vl Pi (fun η => zDirect3 K P X Vl p η) tt ext p u z v

/-- The `O_*`-direct full Φ v4 integrand at `(u, 1, 1)` and `η` (`fullInt`, `KIDDefs.lean:226`; `combination.md:9`). -/
def fullInt4 (p : Word d t × (Fin t → Fin m)) (u : Fin 3 → ℂ) (η : Hid2.Hid K X.toV2) : ℂ :=
  ∑ a : (mkIn4Pi K P X Gn Vl Pi).toIn2.A20H K,
    ((mkIn4Pi K P X Gn Vl Pi).toIn2.a20Law K a : ℂ) *
      MvPolynomial.aeval (PhiIn.evalAt u 1 1)
        (phiPolyFullW4 K P X Gn Vl Pi (fun F => zDirect3 K P X Vl p η F ∅) t p η a 1)

/-- Full (pre-(L3)-split) `O_*`-direct Φ v4 at `(u, 1, 1)` (`phiFullD3`, `KIDDefs.lean:233`). -/
def phiFullD4 (ext : ℝ) (p : Word d t × (Fin t → Fin m)) (u : Fin 3 → ℂ) : ℂ :=
  (ext : ℂ) * ∫ η, fullInt4 K P X Gn Vl Pi p u η ∂(X.muPhi3 K P)

end Z12V4

/-! ## 4. The pinning of Φ v4 (the pin `KIDPin`, `UnmOK` and `ExpandOK` are the v3 ones) -/

section Pin4

variable {V : Type} [Fintype V] [DecidableEq V] {d m t : ℕ} {Tag : Type} [Fintype Tag]
  [DecidableEq Tag] (K : PhiConst2) (P : DirectedProblem V d) (X : Hid3.HidIdx3 V d)
  (Gn : UnivGen d) (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V) (Pi : Word d t → Finset ℕ)
  (w : Word d t) (ρ : Fin t → Fin m)

/-- The v3 multiplicity sums read only the values, not the universe: they are Φ v4's (**proved**, `rfl`). -/
theorem demSum_eq_v4 (η : Hid2.Hid K X.toV2) (F : Finset (IRec2 d)) (τ : Tag) :
    demSum K P X Gn Vl Pi w ρ η F τ = ∑ I ∈ F, (mkIn4Pi K P X Gn Vl Pi).toIn2.dem (w, ρ) η I τ :=
  rfl

/-- See `demSum_eq_v4` (**proved**, `rfl`). -/
theorem othSum_eq_v4 (η : Hid2.Hid K X.toV2) (F : Finset (IRec2 d)) (τ : Tag) :
    othSum K P X Gn Vl Pi w ρ η F τ = ∑ I ∈ F, (mkIn4Pi K P X Gn Vl Pi).toIn2.oth (w, ρ) η I τ :=
  rfl

/-- Valid full v4 configurations of class `p` (`arrFiber`, `KIDDefs.lean:393`; `cover.md:30`). -/
def arrFiber4 (pn : KIDPin K X Tag) (η : Hid2.Hid K X.toV2) (p : ℕ) :
    Finset (Finset (IRec2 d)) := by
  classical
  exact ((mkIn4Pi K P X Gn Vl Pi).pieceSet4 K t).powerset.filter fun F =>
    ValidR4Full K id ((mkIn4Pi K P X Gn Vl Pi).toIn2.filt (w, ρ) η) (Pi w) F ∧ pn.preOf η F = p

/-- **Pinning, technical part, v4** (`TechOK`, `KIDDefs.lean:399`, with the clipped coding on `univ4`; `shortening.md:145`). -/
def TechOK4 : Prop :=
  Z12CodeAtBare4 K P X.toV2 (Vl.toVals2 P.G) (w, ρ) (univ4 K Gn t) ∧
  (∀ η, SplitUnivOK K ((mkIn4Pi K P X Gn Vl Pi).toIn2.filt (w, ρ) η)
    ((mkIn4Pi K P X Gn Vl Pi).pieceSet4 K t)) ∧
  (∀ u, Integrable (fun η =>
    ∑ a : (mkIn4Pi K P X Gn Vl Pi).toIn2.A20H K,
      ((mkIn4Pi K P X Gn Vl Pi).toIn2.a20Law K a : ℂ) *
        MvPolynomial.aeval (PhiIn.evalAt u 1 1)
          ((mkIn4Pi K P X Gn Vl Pi).phiPoly K t (w, ρ) η a 1)) (X.muPhi3 K P))

/-- **Pinning, cover part, v4** (`CoverOK`, `KIDDefs.lean:410`, on the valid full v4 configurations; `cover.md:30–52`). -/
def CoverOK4 (pn : KIDPin K X Tag) : Prop :=
  (∀ η F, F ⊆ (mkIn4Pi K P X Gn Vl Pi).pieceSet4 K t →
    ValidR4Full K id ((mkIn4Pi K P X Gn Vl Pi).toIn2.filt (w, ρ) η) (Pi w) F →
    pn.preOf η F ∈ pn.preTerms ∧
    (∀ τ : Tag, demSum K P X Gn Vl Pi w ρ η F τ = pn.preDem η (pn.preOf η F) τ ∧
      othSum K P X Gn Vl Pi w ρ η F τ = pn.preOth η (pn.preOf η F) τ) ∧
    ∀ u, zDirect3 K P X Vl (w, ρ) η F ∅ * wProdNoA20 K P X Vl w ρ u η F =
      pn.preVal u η (pn.preOf η F)) ∧
  (∀ η, ∀ p ∈ pn.preTerms,
    (∀ τ : Tag, pn.preDem η p τ ≤ K.M20 ∧ pn.preOth η p τ ≤ K.M20) ∧
    (pn.Covered η p → ∀ u : Fin 3 → ℂ,
      ((arrFiber4 K P X Gn Vl Pi w ρ pn η p).card : ℂ) * pn.preVal u η p =
        (∏ τ : Tag, (if pn.preDem η p τ = 0 then (1 : ℂ)
          else (((pn.preDem η p τ + pn.preOth η p τ - 1 : ℕ) : ℂ) ^ pn.preDem η p τ))) *
          pn.preVal u η p)) ∧
  (∀ u, Integrable (pn.coveredSum u) (X.muPhi3 K P))

/-- **The plumbing hypothesis at one path, v4** (`KIDHyps`, `KIDDefs.lean:448`): `TechOK4`, a `CoverOK4` pin, K-ID-EXPAND (`ExpandOK`, unchanged) for it. -/
def KIDHyps4 (Qd : AH.Quadrature d m) (R : ℕ) : Prop :=
  ∃ pn : KIDPin K X Tag, TechOK4 K P X Gn Vl Pi w ρ ∧ CoverOK4 K P X Gn Vl Pi w ρ pn ∧
    ExpandOK K P X w ρ Qd R pn

end Pin4

/-! ## 5. Short paths: the v3 short-path lemmas are false in v4 -/

section Short4

variable {V : Type} [Fintype V] [DecidableEq V] {d m t : ℕ} {Tag : Type} [Fintype Tag]
  [DecidableEq Tag]

/-- **No v4 `pieceSet_empty_of_lt_g`** (**proved**): at every `t`, the recorded v4 universe of the run generator is the end-sentinel wall `[0, t]` (`KID.lean:306`; `d6phi4Defs.lean:510`). -/
theorem pieceSet4_GnRun (K : PhiConst2) (hg : 1 ≤ K.g) (hd : 0 < d) (δ : ℕ × ℕ × ℕ)
    (P : DirectedProblem V d) (X : Hid3.HidIdx3 V d)
    (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V) (Pi : Word d t → Finset ℕ) :
    (mkIn4Pi K P X (GnRun hd t δ) Vl Pi).pieceSet4 K t = {wallRun hd t δ} := by
  classical
  have hS : SuppOK4 K t (wallRun hd t δ) :=
    (wf4_wallRun (K := K) (hd := hd) (t := t) (δ := δ) hg).2.2.2.2.2.2.2.1
  unfold PhiIn4.pieceSet4
  change (univ4 K (GnRun hd t δ) t).filter (fun I => SuppOK4 K t I) = _
  rw [univ4_GnRun hg, Finset.filter_singleton, if_pos hS]

end Short4

/-! ## 5′. The witness value bundle for the `t = 0` convention (non-vacuity, LOCAL_WORKFLOW §2 rule 5) -/

/-- **Witness values for Z3** (pattern of `valsOne`, `d6phi4Defs.lean:565`): `valsOne` with formal coefficient `c_*⁻¹ − 1` on every record; a non-vacuity witness, not D6-VALS data. -/
noncomputable def valsZ3 (d m t : ℕ) (Hd Tag V : Type) : Vals3.Vals d m t Hd Tag V :=
  { valsOne (d := d) m t Hd Tag V with coefW := fun _ _ _ _ => (((AH.cstar d)⁻¹ - 1 : ℝ) : ℂ) }

/-! ## 6. Degree bounds, the `t = 0` convention and the target statements (P16: constants first) -/

section Targets

/-- Degree and integrability bounds linking `PhiIn4.phi` to `PhiIn4.phiCoef` (`Phi3DegBound`, `KIDDefs.lean:639`). -/
def Phi4DegBound {d : ℕ} {Pth : Type} (K : PhiConst2) (In : PhiIn4 d Pth) (t degU degZ : ℕ)
    (p : Pth) (v : ℂ) : Prop :=
  (∀ η R D, R ⊆ In.pieceSet4 K t → D ⊆ In.nameSet4 K t →
    PValidR4 K id id (In.toIn2.filt p η) (In.perm p) R D →
    (∑ I ∈ R, I.base.udeg.1) + (∑ J ∈ D, J.base.udeg.1) ≤ degU ∧
    (∑ I ∈ R, I.base.udeg.2.1) + (∑ J ∈ D, J.base.udeg.2.1) ≤ degU ∧
    (∑ I ∈ R, I.base.udeg.2.2) + (∑ J ∈ D, J.base.udeg.2.2) ≤ degU ∧
    (∑ I ∈ R, I.base.cost K.toV1) + (∑ J ∈ D, J.base.cost K.toV1) ≤ degZ) ∧
  ∀ α ∈ AH.boxU degU, ∀ k ∈ range (degZ + 1),
    Integrable (fun η => ∑ a : In.toIn2.A20H K, (In.toIn2.a20Law K a : ℂ) *
      AddMonoidAlgebra.coeff (PhiIn.setE1 (In.phiPoly K t p η a v)) (PhiIn.expUZ α k)) In.toIn2.μH

/-- **The `t = 0` convention (FIX-4, variant Z3)**: D6 v4's named obligations `Z3Gen`, `Z3Val` (owner ConcreteA), the permanent set `{0}`, and room for the sentinel's `z¹` (`SCPhi4Valid.lean:523–533`; `pivots.md:111`). -/
def KID4T0Conv {V : Type} [Fintype V] [DecidableEq V] {d m t : ℕ} {Tag : Type} [Fintype Tag]
    [DecidableEq Tag] (K : PhiConst2) (P : DirectedProblem V d) (X : Hid3.HidIdx3 V d)
    (Gn : UnivGen d) (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V) (Pi : Word d t → Finset ℕ)
    (hd0 : 0 < d) (degZ : ℕ) : Prop :=
  Z3Gen K Gn hd0 ∧ Z3Val (mkIn4Pi K P X Gn Vl Pi) hd0 ∧ (∀ w, Pi w = {0}) ∧ 1 ≤ degZ

/-- **Target (`kid4_normal_form`)**: on a bare path `Φ v4(u,1,1) = ext · E[unmatched + covered]` for every Φ v4-side pin (`KIDNormalFormStmt`, `KIDDefs.lean:657`; `combination.md:9–19`). -/
def KID4NormalFormStmt : Prop :=
  ∀ (d : ℕ) (hd : 2 ≤ d) (m : ℕ) (K : PhiConst2) (hK : K.Ok), SC.Cover.ProjVanishStmt →
    ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (t : ℕ) (w : Word d t)
      (ρ : Fin t → Fin m), (P.bareRun w).isSome →
      ∀ (Tag : Type) [Fintype Tag] [DecidableEq Tag] (X : Hid3.HidIdx3 V d) (Gn : UnivGen d)
        (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V) (Pi : Word d t → Finset ℕ),
        (∀ a, 1 ≤ Hid2.ℓA X.toV2 a) → TechOK4 K P X Gn Vl Pi w ρ →
        ∀ pn : KIDPin K X Tag, CoverOK4 K P X Gn Vl Pi w ρ pn → UnmOK K P X pn →
        ∀ (ext : ℝ) (u : Fin 3 → ℂ),
          (mkIn4Pi K P X Gn Vl Pi).phi K t ext (w, ρ) u 1 1 =
            (ext : ℂ) * ∫ η, (pn.unmatched P u η + pn.coveredSum u η) ∂(X.muPhi3 K P)

/-- **Plumbing (`kid4_poly_of_expand`)**: `KIDHyps4` (so K-ID-EXPAND) gives `(B25)(i)` `Φ v4(u,1,1) = M_T c_* U 𝒞(u)` (`KIDPolyOfExpandStmt`, `KIDDefs.lean:670`). -/
def KID4PolyOfExpandStmt : Prop :=
  ∀ (d : ℕ) (hd : 2 ≤ d) (m : ℕ) (Qd : AH.Quadrature d m) (R : ℕ) (K : PhiConst2) (hK : K.Ok),
    SC.Cover.ProjVanishStmt →
    ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (Dp : V → ℝ)
      (rb bexp n t : ℕ) (T : ℝ) (w : Word d t) (ρ : Fin t → Fin m),
      (P.bareRun w).isSome →
      ∀ (Tag : Type) [Fintype Tag] [DecidableEq Tag] (X : Hid3.HidIdx3 V d) (Gn : UnivGen d)
        (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V) (Pi : Word d t → Finset ℕ),
        (∀ a, 1 ≤ Hid2.ℓA X.toV2 a) →
        KIDHyps4 K P X Gn Vl Pi w ρ Qd R →
        ∀ u : Fin 3 → ℂ,
          (mkIn4Pi K P X Gn Vl Pi).phi K t (extFull P Dp rb bexp n T t w) (w, ρ) u 1 1 =
            ((extFull P Dp rb bexp n T t w : ℝ) : ℂ) *
              AH.evalC3 (u 0) (u 1) (u 2) (AH.Cpoly P Qd R t w ρ)

/-- **Plumbing (`kid4_rdhyps2_of_expand`)**: `KIDHyps4` gives `AHRDv2Model.RDHyps2.kid` at `Φv = phiCoef … extFull` of Φ v4, at **every** `t` (`KIDRDHyps2OfExpandStmt`, `KIDDefs.lean:686`, with its unused premise `1 ≤ t` dropped). -/
def KID4RDHyps2OfExpandStmt : Prop :=
  ∀ (d : ℕ) (hd : 2 ≤ d) (m : ℕ) (Qd : AH.Quadrature d m) (R : ℕ) (K : PhiConst2) (hK : K.Ok),
    SC.Cover.ProjVanishStmt →
    ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (Dp : V → ℝ)
      (rb bexp n t degU degZ : ℕ) (T : ℝ),
      ∀ (Tag : Type) [Fintype Tag] [DecidableEq Tag] (X : Hid3.HidIdx3 V d) (Gn : UnivGen d)
        (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V) (Pi : Word d t → Finset ℕ),
        (∀ a, 1 ≤ Hid2.ℓA X.toV2 a) →
        (∀ (w : Word d t) (ρ : Fin t → Fin m), P.live w →
          Phi4DegBound K (mkIn4Pi K P X Gn Vl Pi) t degU degZ (w, ρ) 1 ∧
          CpolyDegBound P Qd R degU w ρ ∧ KIDHyps4 K P X Gn Vl Pi w ρ Qd R) →
        ∀ (α : ℕ × ℕ × ℕ) (w : Word d t), P.live w →
          ∑ ρ, (AH.postW Qd w ρ : ℂ) *
              ∑ k ∈ range (degZ + 1),
                (mkIn4Pi K P X Gn Vl Pi).phiCoef K t (extFull P Dp rb bexp n T t w) (w, ρ) α k 1 =
            ((AH.coefFn P Qd R Dp rb bexp n T α t w : ℝ) : ℂ)

/-- **Target (`kid4_rdhyps2_t0`)**: at `t = 0`, the `t = 0` convention (Z3) alone gives `AHRDv2Model.RDHyps2.kid` at Φ v4 with `ext = extFull` (`AHRDv2Model.lean:151`; `COMP-T14.md` §2.5, §4 FIX-4). -/
def KID4RDHyps2T0Stmt : Prop :=
  ∀ (d : ℕ) (hd : 2 ≤ d) (hd0 : 0 < d) (m : ℕ) (Qd : AH.Quadrature d m) (R : ℕ) (K : PhiConst2)
    (hK : K.Ok),
    ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (Dp : V → ℝ)
      (rb bexp n degZ : ℕ) (T : ℝ),
      ∀ (Tag : Type) [Fintype Tag] [DecidableEq Tag] (X : Hid3.HidIdx3 V d) (Gn : UnivGen d)
        (Vl : Vals3.Vals d m 0 (Hid2.Hid0 X.toV2) Tag V) (Pi : Word d 0 → Finset ℕ),
        (∀ a, 1 ≤ Hid2.ℓA X.toV2 a) → KID4T0Conv K P X Gn Vl Pi hd0 degZ →
        ∀ (α : ℕ × ℕ × ℕ) (w : Word d 0), P.live w →
          ∑ ρ, (AH.postW Qd w ρ : ℂ) *
              ∑ k ∈ range (degZ + 1),
                (mkIn4Pi K P X Gn Vl Pi).phiCoef K 0 (extFull P Dp rb bexp n T 0 w) (w, ρ) α k 1 =
            ((AH.coefFn P Qd R Dp rb bexp n T α 0 w : ℝ) : ℂ)

/-- **Target (`kid4_rdhyps2`, the consumer form at every `t`)**: `AHRDv2Model.RDHyps2.kid` at Φ v4 with `ext = extFull`, from the `t = 0` convention at `t = 0` and from the v4 plumbing family at `t ≥ 1` (`AHRDv2Model.lean:151`; `combination.md:12`; `COMP-T14.md` §4). -/
def KID4RDHyps2Stmt : Prop :=
  ∀ (d : ℕ) (hd : 2 ≤ d) (hd0 : 0 < d) (m : ℕ) (Qd : AH.Quadrature d m) (R : ℕ) (K : PhiConst2)
    (hK : K.Ok), SC.Cover.ProjVanishStmt →
    ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (Dp : V → ℝ)
      (rb bexp n t degU degZ : ℕ) (T : ℝ),
      ∀ (Tag : Type) [Fintype Tag] [DecidableEq Tag] (X : Hid3.HidIdx3 V d) (Gn : UnivGen d)
        (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V) (Pi : Word d t → Finset ℕ),
        (∀ a, 1 ≤ Hid2.ℓA X.toV2 a) →
        (t = 0 → KID4T0Conv K P X Gn Vl Pi hd0 degZ) →
        (1 ≤ t → ∀ (w : Word d t) (ρ : Fin t → Fin m), P.live w →
          Phi4DegBound K (mkIn4Pi K P X Gn Vl Pi) t degU degZ (w, ρ) 1 ∧
          CpolyDegBound P Qd R degU w ρ ∧ KIDHyps4 K P X Gn Vl Pi w ρ Qd R) →
        ∀ (α : ℕ × ℕ × ℕ) (w : Word d t), P.live w →
          ∑ ρ, (AH.postW Qd w ρ : ℂ) *
              ∑ k ∈ range (degZ + 1),
                (mkIn4Pi K P X Gn Vl Pi).phiCoef K t (extFull P Dp rb bexp n T t w) (w, ρ) α k 1 =
            ((AH.coefFn P Qd R Dp rb bexp n T α t w : ℝ) : ℂ)

end Targets

end CritFPTAS.SC.KID
