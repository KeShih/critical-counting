import CritFPTAS.SCPhi2Place
import CritFPTAS.SCPhi2Hid
import CritFPTAS.AHRDModel

/-!
# D6 round 2: node D6-VALS (η-dependent values and static forecasts) and PRED-M by typing
(`SCPhi2Vals`)

Obligation `d6phi2`.  Design log: `reports/SCPHI2-design.md` §4 (D6-VALS, PRED-M).

## Changes applied

* **D2-9** (A5 §5.2, R-M2): `fore`, `Wenv` and `Bsl` are **η-dependent** static forecasts (they take
  the hidden data of Φ), and the record values are η-dependent; measurability in η is the named input
  `ValsMeas` (implicit in the source's expectations, as M2's `RDHyps.meas`).
* **D-9** (round 1, PRED §7.1: "Make it definitional: define 𝒪^form, `l_{jx}`, `B_{jx}` and `ĉ_{ax}`
  with past-only arguments, so that Lean checks it by typing"): every forecast and coefficient is a
  function of the hidden data and of a **typed prefix** of the path:
  - `Bsl` and `l` at a departure `j` read the bare slot prefix before `j` only (`slotPre w j`, which
    determines `v_0 … v_j` given `G` and the start port `e_0`);
  - `fore` and `Wenv` read the bare slot path only (`slotAll w`);
  - a class-D static coefficient reads the letter–priority prefix before its pivot only (`lpPre`),
    so `ĉ_{ax}` (M2's `cHat`, which adds the reverse-trial outcome `ℛ_j` at the pivot) is
    `𝒢_j^+`-measurable; a class-S coefficient reads the slot path and the letter–priority window of
    its interval only (`lpWin`).
  M2's locality field `locl` therefore holds **by definition** (`bsl_locl`, `fore_locl`,
  `wenv_locl`, `coefD_locl`, `coefS_locl`, proved).
* **A6.1 / FIX-5 / FIX-3** (A6/A4): the value of a record is the outer **β-mixture** (Repair A, mass
  one, `βLaw`) of a **literal product of local prices** (a word factor — formal coefficient, spin
  multipliers and the integrated (W8) run factors, one function per run — times one factor per row),
  times its **(Z12) factor** (`z12Fac`, the per-record part of `SC.Z12.phaseProd` over its emitting
  labels and reads).
* **D2-7** (FIX-6′): the envelope of an optional entry is the slot-sum envelope per **atomic** entry
  (`envEntry`), never on summed alternatives.
* **RD4 / (Z12) consumer obligations** (GAPS; PROBE2-SYNTHESIS §4.3 RD4): the read charges per record
  `Σ_{a∈R(rec)} ℓ_a ≤ C·q(rec)` (`ReadCharge2`) and the (Z12) counts `hJ`, `hcount` with the
  counting constant `Z12.C` (`HJ2`, `HCount2`) are **stated** on the D6 objects, so that RD4 can
  freeze them; nothing is claimed here.

## Statement review (2026-12-23) changes applied here (design log §13)

* **HIGH-2 (physical (Z12) codes).** `Vals` carries the **path-dependent physical encoders**
  `rdEnc`, `emEnc`; the physical codes of a record on a path are the images of its relative
  descriptors (`Vals.rdCode`, `Vals.emCode`).  The (Z12) factor reads these codes (`z12Fac`, `val`).
  Their locality ("the physical issuer is `v_i(p)` for some `i` in the padded span, and the code
  determines its issuer") and coherence (codes lie in the read universe `X.Ard`) are the **named
  input** `Z12CodeAt` (owner: the D6-UNIV generator / SC-SHORTENING §4 coding), stated at a fixed path
  with the path vertices `pathVtx`; the path is simple on live words (`PathSimple`).
* **LOW-6 (b), PRED-M scope.** "PRED-M = FORMAL by typing" covers the separately typed fields
  (`foreP`, `WenvP`, `BslP`, `lP`, `coefDP`, `coefSP`).  The values Φ integrates (`wordVal`,
  `rowVal`) read the whole path; their link to the typed coefficients is M2's `xsplit` (RD4, open).
* **LOW-6 (c).** `ValsWF`: the β-mixture is nonnegative of mass one (FIX-5), a named VALS
  well-formedness input.
* **LOW-5 (vocabulary).** `foreP` reads all of `η`; the footprint `N[v_j]` (`foreFootprint`, D-8) is
  vocabulary, and typing `foreP` on `η` restricted to `N[v_j]` is owed by SC-PROJECTION / SC-LEVELS.

Everything here is a definition or a proved congruence (sorry-free).

Reused: `AH.slotChron`, `AH.letterAt`, `AH.procTime`, `AH.SchedInterval`, `AH.RPol` (M2, root);
`SC.Z12.phaseProd` (root); `slotSumEnv` (v1 `SCPhiRead`); `Hid2.*` (`SCPhi2Hid`); `PhiIn2`,
`univ2` (`SCPhi2Place`).
-/

namespace CritFPTAS.SC.Phi

open Finset MeasureTheory

namespace Vals2

variable {d m t : ℕ}

/-! ## 1. Typed path prefixes (PRED-M) -/

/-- **The bare slot prefix before the chronological departure `j`** (PRED §3 (a):
"`l_{jx} = Λ_j(x; G, H, v_0..v_j, e_0)`"; the slots before `j` determine `v_0 … v_j`). -/
def slotPre (w : Word d t) (j : ℕ) : List (Option (Fin d)) := (List.range j).map (AH.slotChron w)

/-- The whole bare slot path (M2 `locl`: "the forecasts … depend on the bare slot path only"). -/
def slotAll (w : Word d t) : List (Option (Fin d)) := slotPre w (t + 1)

/-- The letter–priority prefix before the chronological departure `j` (class-D coefficients,
`readout.md:72`: "They use just the `G` steps leading to `j` and the incoming information there"). -/
def lpPre (w : Word d t) (ρ : Fin t → Fin m) (j : ℕ) : List (Letter d × Fin m) :=
  (List.finRange t).filterMap fun k : Fin t =>
    if k.val < j then some (AH.letterAt w k, ρ (Fin.rev k)) else none

/-- The letter–priority window on a set of times (class-S coefficients, `readout.md:57`). -/
def lpWin (w : Word d t) (ρ : Fin t → Fin m) (T : Finset ℕ) : List (Letter d × Fin m) :=
  (List.finRange t).filterMap fun k : Fin t =>
    if k.val ∈ T then some (AH.letterAt w k, ρ (Fin.rev k)) else none

theorem slotPre_congr {w w' : Word d t} {j : ℕ}
    (h : ∀ τ : ℕ, τ < j → AH.slotChron w τ = AH.slotChron w' τ) : slotPre w j = slotPre w' j := by
  unfold slotPre
  exact List.map_congr_left fun τ hτ => h τ (List.mem_range.mp hτ)

theorem slotAll_congr {w w' : Word d t} (h : ∀ τ : ℕ, AH.slotChron w τ = AH.slotChron w' τ) :
    slotAll w = slotAll w' := slotPre_congr fun τ _ => h τ

theorem lpPre_congr {w w' : Word d t} {ρ ρ' : Fin t → Fin m} {j : ℕ}
    (h : ∀ k : Fin t, (k : ℕ) < j → AH.letterAt w k = AH.letterAt w' k ∧ ρ (Fin.rev k) = ρ' (Fin.rev k)) :
    lpPre w ρ j = lpPre w' ρ' j := by
  unfold lpPre
  refine List.filterMap_congr rfl fun k _ => ?_
  by_cases hk : k.val < j
  · simp [hk, (h k hk).1, (h k hk).2]
  · simp [hk]

theorem lpWin_congr {w w' : Word d t} {ρ ρ' : Fin t → Fin m} {T : Finset ℕ}
    (h : ∀ k : Fin t, (k : ℕ) ∈ T → AH.letterAt w k = AH.letterAt w' k ∧ ρ (Fin.rev k) = ρ' (Fin.rev k)) :
    lpWin w ρ T = lpWin w' ρ' T := by
  unfold lpWin
  refine List.filterMap_congr rfl fun k _ => ?_
  by_cases hk : k.val ∈ T
  · simp [hk, (h k hk).1, (h k hk).2]
  · simp [hk]

/-! ## 2. The value bundle (D6-VALS) -/

/-- **The local values of Φ v2** (D6-VALS; data only, no `Prop` field).  Owners of the spin-level
content (design log §6): SC-WORDS (word factors: β-averaged formal coefficients, spin multipliers,
integrated (W8) runs), SC-PROJECTION / SC-STOPS / SC-LEVELS / SC-SHORTENING (row factors: (K10),
(N16), (U2), (U4), (Z4) values; forecasts), SC-COVER (tags `dem`/`oth`, the filter tests `filt`),
SHORTENING §4 (the (Z12) prescriptions `uZ`).  Every forecast and coefficient takes the hidden data
`η` and a **typed prefix** of the path (PRED-M). -/
structure Vals (d m t : ℕ) (Hd Tag : Type) where
  /-- the Repair-A labels and their mixture law (FIX-5: "an outer mixture of mass one") -/
  Beta : Type
  [fBeta : Fintype Beta]
  βLaw : Beta → ℝ
  /-- the word factor of a record at `β` (formal coefficient × spin multipliers × integrated (W8)
  run factors, FIX-3: "one function with sup norm `≤ Cθ^a`" per run) -/
  wordVal : Beta → Word d t × (Fin t → Fin m) → Hd → IRec2 d → ℂ → ℂ
  /-- the factor of row `i` of a record at `β` ((K10) output, (N16)/(U2)/(U4) term, (Z4) change
  `D_O(v)`) -/
  rowVal : Beta → Word d t × (Fin t → Fin m) → Hd → IRec2 d → ℕ → ℂ → ℂ
  /-- the (Z12) prescriptions `u_{aj}` (`shortening.md:152`: "For each selected label `j ∈ J_a`
  prescribe `|u_{aj}| ≤ 1`") -/
  uZ : Word d t × (Fin t → Fin m) → Hd → ℕ → ℕ → ℂ
  /-- the **physical (Z12) read code** of the relative read descriptor `δ` of a record on the path
  (statement review HIGH-2; A6/A4 R-A6-2: "physical issuing data, role, ordered prescription, cap and
  descriptor, with no time index"; the issuer is a vertex of the path, `Z12CodeAt`) -/
  rdEnc : Word d t × (Fin t → Fin m) → IRec2 d → ℕ → ℕ
  /-- the physical (Z12) emitting-label code of the relative label descriptor of a record on the
  path (`shortening.md:145`: "using physical vertex and bounded roles") -/
  emEnc : Word d t × (Fin t → Fin m) → IRec2 d → ℕ → ℕ
  /-- (A20) multiplicities (cover §2–§3) -/
  dem : Word d t × (Fin t → Fin m) → Hd → IRec2 d → Tag → ℕ
  oth : Word d t × (Fin t → Fin m) → Hd → IRec2 d → Tag → ℕ
  /-- the pairwise cover §4 filter tests (`Filter.FGeom2` / `filterInd2` of the path) -/
  filt : Word d t × (Fin t → Fin m) → Hd → IRec2 d → IRec2 d → Prop
  /-- **η-dependent static terminal forecast** of a readout name (D2-9), on the bare slot path -/
  foreP : Hd → List (Option (Fin d)) → NameKey d → ℂ
  /-- **η-dependent forecast envelope** `W_{s,m}` (D2-9; X-15 slot-sum envelope per η) -/
  WenvP : Hd → List (Option (Fin d)) → ℕ → ℕ → ℝ
  /-- **η-dependent static slot values** `B_{jx}` (D2-9), on the slot prefix before `j` -/
  BslP : Hd → List (Option (Fin d)) → Fin d → ℂ
  /-- the slot coefficients `l_{jx}` of the formal optional list (PRED §3), on the slot prefix -/
  lP : Hd → List (Option (Fin d)) → Fin d → ℂ
  /-- class-D static coefficient of a readout name, on the letter–priority prefix before its pivot -/
  coefDP : Hd → List (Letter d × Fin m) → NameKey d → AH.RPol
  /-- class-S static coefficient of a readout name, on the slot path and its letter–priority window -/
  coefSP : Hd → List (Option (Fin d)) → List (Letter d × Fin m) → NameKey d → AH.RPol

attribute [instance] Vals.fBeta

namespace Vals

variable {Hd Tag : Type} (Vl : Vals d m t Hd Tag)

/-- **The physical (Z12) read codes of a record on the path** (statement review HIGH-2): the images
of its relative read descriptors `IRec2.reads`. -/
def rdCode (p : Word d t × (Fin t → Fin m)) (I : IRec2 d) : Finset ℕ :=
  I.reads.image (Vl.rdEnc p I)

/-- **The physical (Z12) emitting-label codes of a record on the path**: the images of its relative
label descriptors `IRec2.emits`. -/
def emCode (p : Word d t × (Fin t → Fin m)) (I : IRec2 d) : Finset ℕ :=
  I.emits.image (Vl.emEnc p I)

/-- `B_{jx}` at the path (PRED-M: through `slotPre` only). -/
def Bsl (w : Word d t) (η : Hd) (j : ℕ) (x : Fin d) : ℂ := Vl.BslP η (slotPre w j) x

/-- The terminal forecast at the path (through `slotAll` only). -/
def fore (w : Word d t) (η : Hd) (I : NameKey d) : ℂ := Vl.foreP η (slotAll w) I

/-- The forecast envelope at the path (through `slotAll` only). -/
def Wenv (w : Word d t) (η : Hd) (s m' : ℕ) : ℝ := Vl.WenvP η (slotAll w) s m'

/-- `l_{jx}` at the path (through `slotPre` only). -/
def lcoef (w : Word d t) (η : Hd) (j : ℕ) (x : Fin d) : ℂ := Vl.lP η (slotPre w j) x

/-- **`B_j = d Σ_x |l_{jx}|`** (PRED §3 (b); `ProbePRED.Bj`). -/
noncomputable def Bj (w : Word d t) (η : Hd) (j : ℕ) : ℝ := (d : ℝ) * ∑ x, ‖Vl.lcoef w η j x‖

/-- **The static coefficient of a name** with scheduled interval `a` (class D through the prefix
before the pivot `procTime a`; class S through the slot path and the window `a.times`). -/
def coef {H : ℕ} (w : Word d t) (ρ : Fin t → Fin m) (η : Hd) (I : NameKey d)
    (a : AH.SchedInterval (t + 1) H) : AH.RPol :=
  if a.cls then Vl.coefDP η (lpPre w ρ (AH.procTime a)) I
  else Vl.coefSP η (slotAll w) (lpWin w ρ a.times) I

/-! ## 3. PRED-M: M2's locality clauses hold by typing (proved) -/

theorem bsl_locl {w w' : Word d t} {j : ℕ}
    (h : ∀ τ : ℕ, τ < j → AH.slotChron w τ = AH.slotChron w' τ) (η : Hd) (x : Fin d) :
    Vl.Bsl w η j x = Vl.Bsl w' η j x := by
  unfold Bsl; rw [slotPre_congr h]

theorem lcoef_locl {w w' : Word d t} {j : ℕ}
    (h : ∀ τ : ℕ, τ < j → AH.slotChron w τ = AH.slotChron w' τ) (η : Hd) (x : Fin d) :
    Vl.lcoef w η j x = Vl.lcoef w' η j x := by
  unfold lcoef; rw [slotPre_congr h]

theorem fore_locl {w w' : Word d t} (h : ∀ τ : ℕ, AH.slotChron w τ = AH.slotChron w' τ)
    (η : Hd) (I : NameKey d) : Vl.fore w η I = Vl.fore w' η I := by
  unfold fore; rw [slotAll_congr h]

theorem wenv_locl {w w' : Word d t} (h : ∀ τ : ℕ, AH.slotChron w τ = AH.slotChron w' τ)
    (η : Hd) (s m' : ℕ) : Vl.Wenv w η s m' = Vl.Wenv w' η s m' := by
  unfold Wenv; rw [slotAll_congr h]

theorem coefD_locl {H : ℕ} {w w' : Word d t} {ρ ρ' : Fin t → Fin m} (η : Hd) (I : NameKey d)
    (a : AH.SchedInterval (t + 1) H) (hc : a.cls = true)
    (h : ∀ k : Fin t, (k : ℕ) < AH.procTime a →
      AH.letterAt w k = AH.letterAt w' k ∧ ρ (Fin.rev k) = ρ' (Fin.rev k)) :
    Vl.coef w ρ η I a = Vl.coef w' ρ' η I a := by
  unfold coef; rw [if_pos hc, if_pos hc, lpPre_congr h]

theorem coefS_locl {H : ℕ} {w w' : Word d t} {ρ ρ' : Fin t → Fin m} (η : Hd) (I : NameKey d)
    (a : AH.SchedInterval (t + 1) H) (hc : a.cls = false)
    (hs : ∀ τ : ℕ, AH.slotChron w τ = AH.slotChron w' τ)
    (h : ∀ k : Fin t, (k : ℕ) ∈ a.times →
      AH.letterAt w k = AH.letterAt w' k ∧ ρ (Fin.rev k) = ρ' (Fin.rev k)) :
    Vl.coef w ρ η I a = Vl.coef w' ρ' η I a := by
  unfold coef
  simp only [hc, Bool.false_eq_true, if_false]
  rw [slotAll_congr hs, lpWin_congr h]

end Vals

/-! ## 4. The (Z12) factor of a record and the record value -/

variable {Tag : Type} {V : Type} [Fintype V] [DecidableEq V]

/-- **The vertex at path position `i`** of the bare path of `w` (`v_0` = the root, `v_{k+1}` = the
departed pivot `AH.pivAt P w k`; positions beyond `t` default to the root and are never read). -/
def pathVtx (P : DirectedProblem V d) (w : Word d t) : ℕ → V
  | 0 => P.root
  | k + 1 => if h : k < t then AH.pivAt P w ⟨k, h⟩ else P.root

/-- **The bare path is simple** on its positions `[0, t]` (A6/A4 derivation B: "On a simple path a
physical issuer determines its time, so a physical index suffices"; `DirectedProblem.step` moves only
into the remaining set, from which every visited vertex is erased, so this holds on live words). -/
def PathSimple (P : DirectedProblem V d) (w : Word d t) : Prop :=
  ∀ i j : ℕ, i ≤ t → j ≤ t → pathVtx P w i = pathVtx P w j → i = j

/-- **The physical (Z12) coding at a path, on a family of records** (named input; owner: the D6-UNIV
generator and the SC-SHORTENING §4 coding; statement review HIGH-2): for every record of `U`,
* its physical read codes lie in the read universe (`readsA` would otherwise drop them; "Let `a`
  index one possible read", `shortening.md:145`);
* every read code determines its physical issuer (`X.rdIss`), which is the path vertex at a padded
  position of the record (R-A6-2: "physical issuing data … with no time index"; a read is requested
  by a (Z4) change of a row of the record);
* every emitting-label code determines its physical vertex (`X.emIss`), the path vertex at a padded
  position of the record (`shortening.md:145`: "using physical vertex and bounded roles"). -/
def Z12CodeAt (K : PhiConst2) (P : DirectedProblem V d) (X : Hid2.HidIdx V d)
    (Vl : Vals d m t (Hid2.Hid0 X) Tag) (p : Word d t × (Fin t → Fin m)) (U : Finset (IRec2 d)) :
    Prop :=
  ∀ I ∈ U, Vl.rdCode p I ⊆ X.Ard ∧
    (∀ a ∈ Vl.rdCode p I, ∃ i ∈ I.base.pad K.toV1, X.rdIss a = pathVtx P p.1 i) ∧
    (∀ j ∈ Vl.emCode p I, ∃ i ∈ I.base.pad K.toV1, X.emIss j = pathVtx P p.1 i)

/-- **`implicit_noRead` for the physical codes** (**proved** from `implicit_noRead2`): a well-formed
implicit-shaped record requests no physical read and has at most two physical emitting labels, none
for class D. -/
theorem implicit_noRead_code {Hd : Type} {K : PhiConst2} {t' : ℕ} (Vl : Vals d m t Hd Tag)
    (p : Word d t × (Fin t → Fin m)) {I : IRec2 d} (hI : WF2 K t' I)
    (hshape : I.base.implicitShape = true) :
    Vl.rdCode p I = ∅ ∧ (Vl.emCode p I).card ≤ 2 ∧ (I.base.tkind = .D → Vl.emCode p I = ∅) := by
  classical
  obtain ⟨h1, h2, h3⟩ := implicit_noRead2 hI hshape
  refine ⟨?_, (Finset.card_image_le).trans h2, fun hD => ?_⟩
  · unfold Vals.rdCode; rw [h1, Finset.image_empty]
  · unfold Vals.emCode; rw [h3 hD, Finset.image_empty]

/-- The reads of a code set as elements of the read universe. -/
noncomputable def readsA (X : Hid2.HidIdx V d) (A : Finset ℕ) : Finset (Hid2.ArdT X) := by
  classical exact univ.filter fun a => a.1 ∈ A

/-- **The (Z12) factor of a record with physical read codes `rd` and label codes `em`**
(`shortening.md:153–157`; FIX-1: "Its (Z12) factor is `emitProd(D_I)`"; the global product splits
over disjoint label sets, `Probe2A6A4.emitProd_union`): the phase product of its emitting labels and
its reads at the trial outcomes. -/
noncomputable def z12Fac (K : PhiConst2) (X : Hid2.HidIdx V d) (u : ℕ → ℕ → ℂ) (rd em : Finset ℕ)
    (ω : Hid2.Z12Om K X) : ℂ :=
  SC.Z12.phaseProd K.BZ12 (Hid2.JA X) (Hid2.ℓA X) (fun a j => u a.1 j) em (readsA X rd) ω

/-- **The (Z12)-free value of a record** (D6-VALS; A6.1: "the implicit weight is a literal product of
local prices"; FIX-5: "the Repair-A β-average is an outer mixture of mass one"): the β-mixture of the
word factor times one factor per row, at the hidden data without the trials. -/
noncomputable def val0 (X : Hid2.HidIdx V d) (Vl : Vals d m t (Hid2.Hid0 X) Tag)
    (p : Word d t × (Fin t → Fin m)) (I : IRec2 d) (η : Hid2.Hid0 X) (v : ℂ) : ℂ :=
  ∑ β, (Vl.βLaw β : ℂ) * (Vl.wordVal β p η I v *
      ∏ i ∈ range I.base.rows.length, Vl.rowVal β p η I i v)

/-- **The value of a record** (D6-VALS; A6.1 "the implicit weight is a literal product of local
prices"; FIX-5 β-mixture outside; the (Z12) factor at the trials of `η`, read at the record's
**physical** codes on the path): every factor except the (Z12) factor reads the hidden data
**without** the trials (`Hid2.drop`). -/
noncomputable def val (K : PhiConst2) (X : Hid2.HidIdx V d) (Vl : Vals d m t (Hid2.Hid0 X) Tag)
    (p : Word d t × (Fin t → Fin m)) (I : IRec2 d) (η : Hid2.Hid K X) (v : ℂ) : ℂ :=
  val0 X Vl p I (Hid2.drop K X η) v *
    z12Fac K X (Vl.uZ p (Hid2.drop K X η)) (Vl.rdCode p I) (Vl.emCode p I) (Hid2.trials K X η)

/-- **The input bundle of Φ v2 filled by the definitional nodes** (D6-UNIV `univ2`, D6-HID
`muPhi2`, D6-VALS): the record universe of the generator at horizon `t`, the hidden data and law of
W-L §4.2, and the values. -/
noncomputable def mkIn (K : PhiConst2) (P : DirectedProblem V d) (X : Hid2.HidIdx V d)
    (Gn : UnivGen d) (Vl : Vals d m t (Hid2.Hid0 X) Tag) [Fintype Tag] [DecidableEq Tag]
    (obs : Word d t × (Fin t → Fin m) → Finset ℕ) :
    PhiIn2 d (Word d t × (Fin t → Fin m)) where
  Hid := Hid2.Hid K X
  μH := Hid2.muPhi2 K P X
  U := univ2 K Gn t
  obs := obs
  Tag := Tag
  dem := fun p η => Vl.dem p (Hid2.drop K X η)
  oth := fun p η => Vl.oth p (Hid2.drop K X η)
  filt := fun p η => Vl.filt p (Hid2.drop K X η)
  val := val K X Vl

/-! ## 5. Measurability in η (named input) and the RD4 statements made possible -/

/-- **Measurability of the values in the hidden data** (D2-9: "Measurable in η"; implicit in the
source's expectations, as M2's `RDHyps.meas`): a **named input** on the D6-VALS bundle (owners as in
`Vals`), stated on concrete objects. -/
def ValsMeas (X : Hid2.HidIdx V d) (Vl : Vals d m t (Hid2.Hid0 X) Tag) : Prop :=
  (∀ p I v, Measurable fun η => val0 X Vl p I η v) ∧ (∀ p a j, Measurable fun η => Vl.uZ p η a j) ∧
    (∀ sl I, Measurable fun η => Vl.foreP η sl I) ∧
    (∀ sl s m', Measurable fun η => Vl.WenvP η sl s m') ∧
    (∀ sl x, Measurable fun η => Vl.BslP η sl x) ∧
    (∀ sl x, Measurable fun η => Vl.lP η sl x) ∧
    (∀ lp I (y : Fin 6 → ℂ), Measurable fun η => MvPolynomial.aeval y (Vl.coefDP η lp I)) ∧
    (∀ sl lp I (y : Fin 6 → ℂ), Measurable fun η => MvPolynomial.aeval y (Vl.coefSP η sl lp I))

/-- **RD4's read charges per record** (PROBE2-SYNTHESIS §4.3 RD4, FIX-1: "RD4/records:
`Σ_{a∈R(rec)} ℓ_a ≤ C·q(rec)`, absorbed in the record scalar `e^{Cq}` (packets §2)"), with
`q(rec)` the record's cost, at the record's physical read codes on every path: a **statement** on the
D6 objects for RD4 to freeze (no claim here). -/
def ReadCharge2 (K : PhiConst2) (X : Hid2.HidIdx V d) (Vl : Vals d m t (Hid2.Hid0 X) Tag) (C : ℝ)
    (U : Finset (IRec2 d)) : Prop :=
  ∀ p, ∀ I ∈ U, (∑ a ∈ readsA X (Vl.rdCode p I), (Hid2.ℓA X a : ℝ)) ≤ C * I.base.cost K.toV1

/-- **VALS well-formedness** (statement review LOW-6 (c); FIX-5: "the Repair-A β-average is an outer
mixture of mass one"): the β-mixture weights are nonnegative and sum to one.  A named input on the
D6-VALS bundle (owner SC-WORDS), for K-ID. -/
def ValsWF {Hd : Type} (Vl : Vals d m t Hd Tag) : Prop :=
  (∀ β, 0 ≤ Vl.βLaw β) ∧ ∑ β, Vl.βLaw β = 1

/-- **The (Z12) receptive-set bound `hJ` and charges `≥ 1`** (`SC.Z12.z12_bound`'s `hℓ`, `hJ`) on
the D6 read universe, with the counting constant `C = Z12.C`. -/
def HJ2 (K : PhiConst2) (X : Hid2.HidIdx V d) : Prop :=
  ∀ a : Hid2.ArdT X, 1 ≤ Hid2.ℓA X a ∧ ((Hid2.JA X a).card : ℝ) ≤ Real.exp (K.CZ12 * Hid2.ℓA X a)

/-- **The (Z12) count `hcount`** (`SC.Z12.z12_bound`'s `hcount`: "There are at most `e^{Cl}` read
identifiers of charge `l` through one emitting label") on the path-independent read universe, with
`C = Z12.C` (A6/A4 R-A6-2: "`hcount` is then supplied with a fixed C"). -/
def HCount2 (K : PhiConst2) (X : Hid2.HidIdx V d) : Prop :=
  ∀ (j l : ℕ), (((univ : Finset (Hid2.ArdT X)).filter fun a =>
    j ∈ Hid2.JA X a ∧ Hid2.ℓA X a = l).card : ℝ) ≤ Real.exp (K.CZ12 * l)

/-! ## 6. The envelope of an optional entry (D2-7, FIX-6′) -/

/-- **The envelope of one atomic optional entry** (FIX-6′: "`w_C := d·Σ_{x∈[d]} Σ_{τ∈C at x}
env(τ)`, over all `d` slots including failing ones … Alternative: keep `slotSumEnv`, applied per
atomic entry, never to summed alternatives"): `d` times the slot-sum envelopes of the records of the
entry, each record being one atomic alternative. -/
noncomputable def envEntry (C : Finset (IRec2 d)) (lC : IRec2 d → Fin d → ℂ) : ℝ :=
  (d : ℝ) * ∑ I ∈ C, slotSumEnv (lC I)

end Vals2

end CritFPTAS.SC.Phi
