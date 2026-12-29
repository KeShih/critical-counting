import CritFPTAS.SCPhi3Valid
import CritFPTAS.SCPhi3Hid
import CritFPTAS.SCPhi3Vals

/-!
# D6 round 4: the end convention — well-formedness v4, the universe v4, the wall core v4,
validity v4 and Φ v4 (`SCPhi4Valid`)

Obligation `d6phi4`.  Design log: `reports/SCPHI4-design.md`.  Decision: `GAPS.md` 2026-12-25 ~14:00,
option (d) of `reports/COMP-T14.md` §§2–4.  Versioned definitions **alongside** v1 (`SCPhiPlace`), v2
(`SCPhi2Place`, `SCPhi2Read`) and v3 (`SCPhi3Valid`), which are never edited.  This module is
**sorry-free**.

## The defect repaired (COMP-T14 §0, §2; scratch `comp-T14/Combined.lean`, `CompT14.model4_not_rdHyps2`)

Under v3 a decorated obstacle run touching an end of the path cannot be recorded: `WF2` clause 2 asks
`ℓ₀ ≤ first` (`SCPhi2Place.lean:397`), `WF2` clause 8 and `PhiIn2.pieceSet` ask `supp ⊆ range (t+1)`
although the padded span of a wall ending at `t` reaches `t+g−1` (`SCPhi2Place.lean:402, 675`), and
`WallCore` asks both core endpoints to be permanent (`SCPhi3Valid.lean:168`) although D6a's
`attachWin` moves an obstacle endpoint to the end of an attached word (`SCPhiWords.lean:254–263`)
and `FromFinal` pins the wall's span to it (`SCPhiPlace.lean:332`).  The source treats the ends as
permanent obstacles merged at gaps `< g` (`words.md:15–17`).

## Changes applied (COMP-T14 §4, exact text)

* **FIX-1** (option (b)): `WF4` clause 2 is `ℓ₀ ≤ first ∨ wall` (walls may start at position `0`).
* **FIX-2** (option (a)): `SuppOK4`: non-walls keep `supp ⊆ [0, t]`; a wall's padded span may overhang
  the terminal by at most `g − 1` (`pad ⊆ range (t + g)`), its windows and targets stay in `[0, t]`.
  `univ4`, `PhiIn4.pieceSet4` use `WF4` / `SuppOK4`.
* **FIX-3** (`WallCore4`): the wall span is the D6a obstacle item; a permanent site lies **inside** it
  (instead of permanent endpoints and a Π-run); the maximality, stretch and filled-stretch clauses of
  `WallCore` are kept verbatim.  `ObsTests4`, `ValidR4`, `PValidR4`.
* **FIX-4** (the `t = 0` convention, variant Z3 of COMP-T14 §4): at `t = 0` the generator emits the
  single sentinel wall `sentW0` (obstacle item `[.ob 0 0 []]`, core `[0,0]`, no rows, `udeg = 0`,
  cost `1`), with D6-VALS value `c_*⁻¹ − 1` (`pivots.md:111` under `phidef`'s exterior factor).  These
  are the **named obligations** `Z3Gen` (generator) and `Z3Val` (values); nothing is assumed here.
* **DegLocW** (COMP-T14 §2.3): the generator's degree locality in `w` is the **named generator
  obligation** `DegLocW4` (owner ConcreteA; `pivots.md:20–27`, `words.md:7, 21`).

Everything else is v3 verbatim: `ValidR2`, `SelfNarrow`, `obsOf`, `wallMk`, `PermOf`/`permD`,
`OptShape`, `ItemInternal`, the record weight `wFun`, the retained weight `wRet`, the names `NameKey`.
The (Z12) coding is restated with issuers at path positions `≤ t` (`Z12CodeAt4`), because padded spans
of walls now overhang `t` while `Vals2.pathVtx` sends positions `> t` to the root.

Reused (exact names): `SC.Phi.IRec2`, `WF2`, `RowCouple`, `legsEdgeCount`, `ProvGen`, `finals`, `UnivGen`,
`univ2`, `ValidR2`, `lemmaE_valid`, `SelfNarrow`, `WallCore`, `ObsTests`, `ValidR3`, `PValidR3`,
`obsOf`, `wallMk`, `permD`, `OptShape`, `ItemInternal`, `optForm3`, `optFormI`, `DelOf`, `suppItem`,
`Xobs`, `PhiIn2` (`wFun`, `wRet`, `a20Law`, `A20H`), `IRec2.key`, `ForbidsKey`, `ForbidsR`,
`PermForbR`, `siteSet`, `PhiIn.evalAt/expUZ/setE1`, `AH.PlacementData`, `Vals2.mkIn`, `Vals2.pathVtx`,
`Vals2.Vals.rdCode/emCode`, `Hid3.HidIdx3.toV2`, `Vals3.Vals.toVals2`, `AH.cstar`.
-/

namespace CritFPTAS.SC.Phi

open Finset

variable {d : ℕ}

/-! ## 1. Supports at the terminal (FIX-2) and well-formedness v4 (FIX-1, FIX-2) -/

/-- **FIX-2** (COMP-T14 §4, option (a)): non-walls keep `supp ⊆ [0,t]`; a wall's pad may overhang the
terminal by `≤ g − 1`; its (B22) windows and arrow targets stay in `[0, t]`. -/
def SuppOK4 (K : PhiConst2) (t : ℕ) (I : IRec2 d) : Prop :=
  if I.base.tkind = OKind.wall then
    I.base.pad K.toV1 ⊆ range (t + K.g) ∧ I.base.wins ∪ I.base.tgts ⊆ range (t + 1)
  else I.base.supp K.toV1 ⊆ range (t + 1)

/-- **Well-formedness v4** (COMP-T14 §4): `WF2` with FIX-1 (clause 2: `ℓ₀ ≤ first` **or** a wall) and
FIX-2 (clause 8: `SuppOK4`); every other clause verbatim and in the same position as `WF2`
(`SCPhi2Place.lean:396–405`). -/
def WF4 (K : PhiConst2) (t : ℕ) (I : IRec2 d) : Prop :=
  I.rx.length = I.base.rows.length ∧ (ell0 ≤ I.base.first ∨ I.base.tkind = OKind.wall) ∧
    I.base.first ≤ I.base.last ∧ (∀ r ∈ I.base.rows, r.traj = legsEdgeCount r) ∧
    I.base.aux ≤ K.Caux * I.base.cost K.toV1 ∧
    (∀ p ∈ I.base.rows.zip I.rx, p.2.rd.isSome → p.1.term = .z4) ∧
    (I.base.implicitShape = true → I.emits.card ≤ 2 ∧ (I.base.tkind = .D → I.emits = ∅)) ∧
    SuppOK4 K t I ∧ (∀ q ∈ I.base.rows.zip I.rx, RowCouple I.base q.1 q.2) ∧
    (∀ x ∈ I.rx, ∀ y ∈ I.rx, x.cp = y.cp)

/-- For a non-wall, FIX-2 is the v2 support clause (**proved**). -/
theorem suppOK4_iff_of_ne_wall {K : PhiConst2} {t : ℕ} {I : IRec2 d}
    (h : I.base.tkind ≠ OKind.wall) : SuppOK4 K t I ↔ I.base.supp K.toV1 ⊆ range (t + 1) := by
  unfold SuppOK4
  rw [if_neg h]

/-- **Non-walls are unchanged**: for a record that is not a wall, `WF4 ↔ WF2` (**proved**). -/
theorem wf4_iff_wf2_of_ne_wall {K : PhiConst2} {t : ℕ} {I : IRec2 d}
    (h : I.base.tkind ≠ OKind.wall) : WF4 K t I ↔ WF2 K t I := by
  unfold WF4 WF2
  rw [suppOK4_iff_of_ne_wall h, or_iff_left h]

/-- **v4 only enlarges the well-formed records** (**proved**; needs `g ≥ 1`). -/
theorem WF2.toWF4 {K : PhiConst2} (hg : 1 ≤ K.g) {t : ℕ} {I : IRec2 d} (h : WF2 K t I) :
    WF4 K t I := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  refine ⟨h1, Or.inl h2, h3, h4, h5, h6, h7, ?_, h9, h10⟩
  unfold SuppOK4
  split_ifs
  · refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · have hs := mem_range.mp (h8 (mem_union_left _ (mem_union_left _ hx)))
      exact mem_range.mpr (by omega)
    · rcases mem_union.mp hx with hx | hx
      · exact h8 (mem_union_left _ (mem_union_right _ hx))
      · exact h8 (mem_union_right _ hx)
  · exact h8

/-- An implicit-shaped record is not a wall (**proved**). -/
theorem ne_wall_of_implicitShape {I : IRec d} (h : I.implicitShape = true) :
    I.tkind ≠ OKind.wall := by
  intro hw
  unfold IRec.implicitShape at h
  simp [hw] at h

/-- **`implicit_noRead` v4** (**proved** from `implicit_noRead2`: implicit-shaped records are not
walls, for which `WF4 = WF2`). -/
theorem implicit_noRead4 {K : PhiConst2} {t : ℕ} {I : IRec2 d} (hI : WF4 K t I)
    (hshape : I.base.implicitShape = true) :
    I.reads = ∅ ∧ I.emits.card ≤ 2 ∧ (I.base.tkind = .D → I.emits = ∅) :=
  implicit_noRead2 ((wf4_iff_wf2_of_ne_wall (ne_wall_of_implicitShape hshape)).mp hI) hshape

/-- The padded span of a v4 record lies in `[0, t + g − 1]` (**proved**; needs `g ≥ 1`). -/
theorem WF4.pad_subset {K : PhiConst2} (hg : 1 ≤ K.g) {t : ℕ} {I : IRec2 d} (h : WF4 K t I) :
    I.base.pad K.toV1 ⊆ range (t + K.g) := by
  obtain ⟨-, -, -, -, -, -, -, h8, -⟩ := h
  unfold SuppOK4 at h8
  split_ifs at h8
  · exact h8.1
  · intro x hx
    have hs := mem_range.mp (h8 (mem_union_left _ (mem_union_left _ hx)))
    exact mem_range.mpr (by omega)

/-- The last specified position of a v4 record is a path position (**proved**; needs `g ≥ 1`). -/
theorem WF4.last_le {K : PhiConst2} (hg : 1 ≤ K.g) {t : ℕ} {I : IRec2 d} (h : WF4 K t I) :
    I.base.last ≤ t := by
  have hp := h.pad_subset hg
  have hm : I.base.last + K.g - ell0 ∈ I.base.pad K.toV1 := by
    unfold IRec.pad padIv
    exact mem_Icc.mpr ⟨by have := h.2.2.1; unfold ell0; omega, le_rfl⟩
  have := mem_range.mp (hp hm)
  unfold ell0 at this
  omega

/-! ## 2. The record universe v4 -/

open Classical in
/-- **The record universe at horizon `t`, version 4**: `univ2` with `WF4` (FIX-1, FIX-2). -/
noncomputable def univ4 (K : PhiConst2) (Gn : UnivGen d) (t : ℕ) : Finset (IRec2 d) :=
  (Gn.orig.biUnion fun src => ((finals K.g src).filterMap id).toFinset.biUnion Gn.decor).filter
    fun I => ProvGen K Gn I ∧ WF4 K t I

theorem mem_univ4 {K : PhiConst2} {Gn : UnivGen d} {t : ℕ} {I : IRec2 d} (h : I ∈ univ4 K Gn t) :
    ProvGen K Gn I ∧ WF4 K t I := by
  classical
  unfold univ4 at h
  exact (Finset.mem_filter.mp h).2

/-- `univ2 ⊆ univ4` (**proved**; needs `g ≥ 1`). -/
theorem univ2_subset_univ4 {K : PhiConst2} (hg : 1 ≤ K.g) (Gn : UnivGen d) (t : ℕ) :
    univ2 K Gn t ⊆ univ4 K Gn t := by
  classical
  intro I hI
  unfold univ2 at hI
  unfold univ4
  rw [Finset.mem_filter] at hI ⊢
  exact ⟨hI.1, hI.2.1, hI.2.2.toWF4 hg⟩

/-- **Non-walls are unchanged**: a non-wall record is in `univ4` iff it is in `univ2` (**proved**). -/
theorem mem_univ4_iff_of_ne_wall {K : PhiConst2} {Gn : UnivGen d} {t : ℕ} {I : IRec2 d}
    (h : I.base.tkind ≠ OKind.wall) : I ∈ univ4 K Gn t ↔ I ∈ univ2 K Gn t := by
  classical
  unfold univ4 univ2
  rw [Finset.mem_filter, Finset.mem_filter, wf4_iff_wf2_of_ne_wall h]

/-! ## 3. The wall core v4 (FIX-3), the obstacle tests and validity v4 -/

/-- **FIX-3** (COMP-T14 §4, verbatim): the wall span `[s, e]` is the D6a obstacle item (pinned by
`FromFinal`, `SCPhiPlace.lean:332`, after `attachWin`, `SCPhiWords.lean:254–263`):
1. `s ≤ e`, and a permanent site lies inside the core (instead of permanent endpoints and a Π-run);
2. maximal: no permanent site lies outside it within merging distance on either side;
3. the part before the core is obs-free (every stretch member's padded span misses `obs`);
4. no permanent site lies in the filled stretch before the core.
Clauses 2–4 are clauses 5–8 of `WallCore` verbatim (`SCPhi3Valid.lean:167–175`). -/
def WallCore4 (K : PhiConst2) (Pi : Finset ℕ) (I : IRec2 d) : Prop :=
  I.base.term.s ≤ I.base.term.e ∧ (∃ o ∈ Pi, I.base.term.s ≤ o ∧ o ≤ I.base.term.e) ∧
    (∀ o ∈ Pi, ¬ (o < I.base.term.s ∧ I.base.term.s ≤ o + K.g)) ∧
    (∀ o ∈ Pi, ¬ (I.base.term.e < o ∧ o ≤ I.base.term.e + K.g)) ∧
    (∀ r ∈ I.base.str, Disjoint (padIv K.g r.s r.e) (obsOf K.g Pi)) ∧
    (∀ o ∈ Pi, ¬ (I.base.first ≤ o ∧ o < I.base.term.s))

/-- The v3 wall core implies the v4 wall core (**proved**). -/
theorem WallCore.toWallCore4 {K : PhiConst2} {Pi : Finset ℕ} {I : IRec2 d}
    (h : WallCore K Pi I) : WallCore4 K Pi I := by
  obtain ⟨hs, -, hse, -, hl, hr, hstr, hfill⟩ := h
  exact ⟨hse, ⟨_, hs, le_rfl, hse⟩, hl, hr, hstr, hfill⟩

/-- **The obstacle tests v4**: `ObsTests` with `WallCore4` (non-wall tests (V0), (V3′) verbatim). -/
def ObsTests4 {ι : Type*} (K : PhiConst2) (Pi : Finset ℕ) (π : ι → IRec2 d) (R : Finset ι) :
    Prop :=
  ∀ i ∈ R, ((π i).base.tkind ≠ OKind.wall →
      Disjoint ((π i).base.pad K.toV1) (obsOf K.g Pi) ∧ Disjoint (π i).base.forb (wallMk Pi)) ∧
    ((π i).base.tkind = OKind.wall → WallCore4 K Pi (π i))

/-- **Validity of a recorded configuration, version 4**: `ValidR2`, the narrow self-target clause
(D3-1) and the obstacle tests v4. -/
def ValidR4 {ι : Type*} (K : PhiConst2) (π : ι → IRec2 d) (filt : IRec2 d → IRec2 d → Prop)
    (Pi : Finset ℕ) (R : Finset ι) : Prop :=
  ValidR2 K π filt R ∧ SelfNarrow π R ∧ ObsTests4 K Pi π R

/-- **Validity of a placement `(R, D)`, version 4** (`PValidR3` with `ValidR4`). -/
def PValidR4 {ι κ : Type*} (K : PhiConst2) (π : ι → IRec2 d) (ρ : κ → IRec2 d)
    (filt : IRec2 d → IRec2 d → Prop) (Pi : Finset ℕ) (R : Finset ι) (D : Finset κ) : Prop :=
  ValidR4 K π filt Pi R ∧
    ((D : Set κ).Pairwise fun a b => Disjoint ((ρ a).base.pad K.toV1) ((ρ b).base.pad K.toV1)) ∧
    ∀ a ∈ D, ¬ (PermForbR K.toV1 (obsOf K.g Pi) (ρ a).base ∨
      ∃ i ∈ R, ForbidsR K.toV1 (π i).base (ρ a).base)

section ValidLemmas

variable {ι κ : Type*} {K : PhiConst2} {π : ι → IRec2 d} {ρ : κ → IRec2 d}
  {filt : IRec2 d → IRec2 d → Prop} {Pi : Finset ℕ} {R : Finset ι} {D : Finset κ}

/-- v4 validity implies v2 validity (**proved**). -/
theorem ValidR4.toV2 (h : ValidR4 K π filt Pi R) : ValidR2 K π filt R := h.1

/-- **D3-1, lemma form, v4** (**proved**). -/
theorem ValidR4.selfTarget (h : ValidR4 K π filt Pi R) {i : ι} (hi : i ∈ R)
    {q : RowD × RowX d} (hq : q ∈ (π i).base.rows.zip (π i).rx)
    (ht : q.1.tgt = some (π i).base.tmark) :
    q.2.out = OutK.dstr (π i).base.tmark ∧ (π i).base.str ≠ [] :=
  h.2.1 i hi q hq ht

/-- **Lemma E for the rows of a v4-valid placement** (**proved** from `lemmaE_valid`). -/
theorem lemmaE_valid4 (hv : ValidR4 K π filt Pi R) {a b : ℕ ⊕ ℕ}
    (hw : (arrowView (rowsOf π R)).word a = (arrowView (rowsOf π R)).word b)
    (he : (arrowView (rowsOf π R)).edge a b) :
    b = (arrowView (rowsOf π R)).carrier ((arrowView (rowsOf π R)).word b) :=
  lemmaE_valid hv.toV2 hw he

/-- The v3 obstacle tests imply the v4 ones (**proved**). -/
theorem ObsTests.toObsTests4 (h : ObsTests K Pi π R) : ObsTests4 K Pi π R :=
  fun i hi => ⟨(h i hi).1, fun hw => ((h i hi).2 hw).toWallCore4⟩

/-- v3 validity implies v4 validity (**proved**). -/
theorem ValidR3.toValidR4 (h : ValidR3 K π filt Pi R) : ValidR4 K π filt Pi R :=
  ⟨h.1, h.2.1, h.2.2.toObsTests4⟩

/-- v3 placement validity implies v4 placement validity (**proved**). -/
theorem PValidR3.toPValidR4 (h : PValidR3 K π ρ filt Pi R D) : PValidR4 K π ρ filt Pi R D :=
  ⟨h.1.toValidR4, h.2.1, h.2.2⟩

/-- v4 validity with v3 wall cores is v3 validity (**proved**). -/
theorem ValidR4.toValidR3_of_wallCore (h : ValidR4 K π filt Pi R)
    (hw : ∀ i ∈ R, (π i).base.tkind = OKind.wall → WallCore K Pi (π i)) :
    ValidR3 K π filt Pi R :=
  ⟨h.1, h.2.1, fun i hi => ⟨(h.2.2 i hi).1, hw i hi⟩⟩

/-- With no permanent site, v4 and v3 validity agree (**proved**: no wall core of either version
exists). -/
theorem validR4_iff_validR3_of_empty :
    ValidR4 K π filt ∅ R ↔ ValidR3 K π filt ∅ R := by
  refine ⟨fun h => h.toValidR3_of_wallCore fun i hi hw => ?_, fun h => h.toValidR4⟩
  obtain ⟨o, ho, -⟩ := ((h.2.2 i hi).2 hw).2.1
  exact absurd ho (Finset.notMem_empty o)

end ValidLemmas

/-! ## 4. The formal optional lists and Del, version 4 -/

open Classical in
/-- **The formal optional list, version 4**: `optForm3` over `univ4`.  Optional items consist of
directional records (`OptShape`), which are not walls, so this is `optForm3` (`d6phi4Defs`,
`optForm4_eq_optForm3`). -/
noncomputable def optForm4 (K : PhiConst2) (Gn : UnivGen d) (t : ℕ) : Finset (Finset (IRec2 d)) :=
  (univ4 K Gn t).powerset.filter fun C =>
    OptShape C ∧ ∀ I ∈ C, I.base.pad K.toV1 ⊆ Ioo 0 t ∧ I.base.wins ⊆ range (t + 1)

open Classical in
/-- **𝒪^form, version 4**: `optForm4` filtered by the item-internal clauses (`ItemInternal`, v3). -/
noncomputable def optFormI4 (K : PhiConst2) (Gn : UnivGen d) (t : ℕ)
    (filt : IRec2 d → IRec2 d → Prop) : Finset (Finset (IRec2 d)) :=
  (optForm4 K Gn t).filter (ItemInternal K filt)

/-- **Validity of an optional item in the actual term, version 4** (`ItemValid` with `ValidR4`). -/
def ItemValid4 (K : PhiConst2) (filt : IRec2 d → IRec2 d → Prop) (Pi : Finset ℕ)
    (Ostar C : Finset (IRec2 d)) : Prop :=
  Disjoint C Ostar ∧ ValidR4 K id filt Pi (Ostar ∪ C) ∧
    ∀ R ∈ Ostar, ∀ I ∈ C, I.base.tmark ∉ R.base.tgts

/-- **Del, version 4**: exactly the invalid items of `optFormI4`. -/
noncomputable def Del4 (K : PhiConst2) (Gn : UnivGen d) (t : ℕ) (filt : IRec2 d → IRec2 d → Prop)
    (Pi : Finset ℕ) (Ostar : Finset (IRec2 d)) : Finset (Finset (IRec2 d)) :=
  DelOf (optFormI4 K Gn t filt) (ItemValid4 K filt Pi Ostar)

/-- **Del v4 is exactly the invalid items** (**proved**). -/
theorem mem_Del4 {K : PhiConst2} {Gn : UnivGen d} {t : ℕ} {filt : IRec2 d → IRec2 d → Prop}
    {Pi : Finset ℕ} {Ostar C : Finset (IRec2 d)} :
    C ∈ Del4 K Gn t filt Pi Ostar ↔ C ∈ optFormI4 K Gn t filt ∧ ¬ ItemValid4 K filt Pi Ostar C := by
  classical
  unfold Del4 DelOf
  exact mem_filter

/-- **The PRED-X statement on the D6 v4 objects** (a statement for SC-B25 to freeze; no claim here). -/
def PredX4 (K : PhiConst2) (Gn : UnivGen d) (t : ℕ) (filt : IRec2 d → IRec2 d → Prop)
    (Pi : Finset ℕ) (Ostar : Finset (IRec2 d)) : Prop :=
  ∀ C ∈ optFormI4 K Gn t filt, ¬ ItemValid4 K filt Pi Ostar C →
    (suppItem K C ∩ Xobs K Pi Ostar).Nonempty

/-! ## 5. Φ version 4 -/

/-- **The input bundle of Φ v4** (data only; the fields of `PhiIn3`): the v2 bundle and the permanent
set of the path.  Φ v4 reads the obstacles only as `obsOf g (perm p)`. -/
structure PhiIn4 (d : ℕ) (Pth : Type) where
  toIn2 : PhiIn2 d Pth
  perm : Pth → Finset ℕ

namespace PhiIn4

variable {Pth : Type} (K : PhiConst2) (In : PhiIn4 d Pth)

/-- The obstacle set of the path (`obs = X_Π`). -/
def obs4 (p : Pth) : Finset ℕ := obsOf K.g (In.perm p)

/-- **The recorded universe at horizon `t`, version 4** (FIX-2: `SuppOK4` in place of
`supp ⊆ range (t+1)`, `SCPhi2Place.lean:674–675`). -/
noncomputable def pieceSet4 (t : ℕ) : Finset (IRec2 d) := by
  classical exact In.toIn2.U.filter fun I => SuppOK4 K t I

/-- The names at horizon `t`, v4: implicit-shaped records of `pieceSet4` (never walls). -/
noncomputable def nameSet4 (t : ℕ) : Finset (IRec2 d) := by
  classical exact (In.pieceSet4 K t).filter fun I => I.base.implicitShape = true

/-- The retained recorded pieces at horizon `t`, v4 (`PhiIn2.pieceSetR` on `pieceSet4`). -/
noncomputable def pieceSetR4 (t : ℕ) : Finset (IRec2 d × ℕ) := by
  classical exact ((In.pieceSet4 K t).filter fun I => I.base.cost K.toV1 ≤ K.Hc) ×ˢ range (K.Hc + 1)

/-- The retained implicit records at horizon `t`, v4. -/
noncomputable def nameRecR4 (t : ℕ) : Finset (IRec2 d) := by
  classical exact (In.nameSet4 K t).filter fun I => I.base.cost K.toV1 ≤ K.Hc

/-- The retained names v4: the keys of the retained implicit records. -/
noncomputable def nameSetR4 (t : ℕ) : Finset (NameKey d) := by
  classical exact (In.nameRecR4 K t).image (IRec2.key K)

open Classical in
/-- The implicit weight of a name key, v4 (`PhiIn2.xImpKey` on `nameRecR4`). -/
noncomputable def xImpKey4 (t : ℕ) (p : Pth) (η : In.toIn2.Hid) (a : In.toIn2.A20H K)
    (n : NameKey d) : MvPolynomial (Fin 6) ℂ :=
  ∑ I ∈ (In.nameRecR4 K t).filter (fun I => I.key K = n), In.toIn2.wRet K p I 0 η a

open Classical in
/-- **The placement sum, version 4** (v3 `phiPoly` with `pieceSet4`, `nameSet4`, `PValidR4`). -/
noncomputable def phiPoly (t : ℕ) (p : Pth) (η : In.toIn2.Hid) (a : In.toIn2.A20H K) (v : ℂ) :
    MvPolynomial (Fin 6) ℂ :=
  ∑ R ∈ (In.pieceSet4 K t).powerset, ∑ D ∈ (In.nameSet4 K t).powerset,
    if PValidR4 K id id (In.toIn2.filt p η) (In.perm p) R D then
      (∏ I ∈ R, In.toIn2.wFun K p I η a v) * ∏ J ∈ D, In.toIn2.wFun K p J η a v
    else 0

/-- **Φ, version 4** (v3 `phi` with the v4 placement sum). -/
noncomputable def phi (t : ℕ) (ext : ℝ) (p : Pth) (u : Fin 3 → ℂ) (z v : ℂ) : ℂ :=
  (ext : ℂ) * ∫ η, ∑ a : In.toIn2.A20H K, (In.toIn2.a20Law K a : ℂ) *
    MvPolynomial.aeval (PhiIn.evalAt u z v) (In.phiPoly K t p η a v) ∂In.toIn2.μH

/-- **`[u^α z^k] Φ` v4 as a function of `v`** (M2's `Φv`). -/
noncomputable def phiCoef (t : ℕ) (ext : ℝ) (p : Pth) (α : ℕ × ℕ × ℕ) (k : ℕ) (v : ℂ) : ℂ :=
  (ext : ℂ) * ∫ η, ∑ a : In.toIn2.A20H K, (In.toIn2.a20Law K a : ℂ) *
    AddMonoidAlgebra.coeff (PhiIn.setE1 (In.phiPoly K t p η a v)) (PhiIn.expUZ α k) ∂In.toIn2.μH

/-- **The PD data v4** (v3 `pdMk` with the v4 sets and `ValidR4`).  Sites are the path positions
`Fin (t + 1)`; overhanging wall pads are clipped by `siteSet t` (positions beyond `t` do not exist on
the path). -/
noncomputable def pdMk (t : ℕ) (p : Pth) (η : In.toIn2.Hid) (a : In.toIn2.A20H K) (WK : ℕ)
    (Wp : Fin WK → ℝ) (Wv : Fin WK → ℂ)
    (Q : (Fin (t + 1) → ℂ) → ({n // n ∈ In.nameSetR4 K t} → ℂ) → MvPolynomial (Fin 6) ℂ)
    (Sched : Type) [Fintype Sched] (schedLaw : Sched → ℝ)
    (S : Sched → ({n // n ∈ In.nameSetR4 K t} → ℂ) → MvPolynomial (Fin 6) ℂ) :
    AH.PlacementData (MvPolynomial (Fin 6) ℂ) where
  Piece := {x // x ∈ In.pieceSetR4 K t}
  Name := {n // n ∈ In.nameSetR4 K t}
  Site := Fin (t + 1)
  supp := fun x => siteSet t (x.1.1.base.supp K.toV1)
  pad := fun n => siteSet t n.1.padPos
  csupp := fun n => siteSet t n.1.padPos
  valid := fun R => ValidR4 K (fun x : {x // x ∈ In.pieceSetR4 K t} => x.1.1)
    (In.toIn2.filt p η) (In.perm p) R
  wrec := fun R => ∏ x ∈ R, In.toIn2.wRet K p x.1.1 x.1.2 η a
  xImp := fun n => In.xImpKey4 K t p η a n.1
  forbids := fun x n => ForbidsKey K x.1.1.base n.1
  permForb := fun n => ¬ Disjoint n.1.padPos (In.obs4 K p)
  Pl := Finset {x // x ∈ In.pieceSetR4 K t} × Finset {n // n ∈ In.nameSetR4 K t}
  split := id
  wPl := fun 𝔭 => (∏ x ∈ 𝔭.1, In.toIn2.wRet K p x.1.1 x.1.2 η a) *
    ∏ n ∈ 𝔭.2, In.xImpKey4 K t p η a n.1
  PValid := fun 𝔭 => ValidR4 K (fun x : {x // x ∈ In.pieceSetR4 K t} => x.1.1)
      (In.toIn2.filt p η) (In.perm p) 𝔭.1 ∧
    ((𝔭.2 : Set {n // n ∈ In.nameSetR4 K t}).Pairwise
      fun n n' => Disjoint n.1.padPos n'.1.padPos) ∧
    ∀ n ∈ 𝔭.2, ¬ (¬ Disjoint n.1.padPos (In.obs4 K p) ∨ ∃ x ∈ 𝔭.1, ForbidsKey K x.1.1.base n.1)
  m := 2
  WK := WK
  Wp := Wp
  Wv := Wv
  Q := Q
  Sched := Sched
  schedLaw := schedLaw
  S := S

/-- The core PD data v4 (readout parts trivial). -/
noncomputable def pdCore (t : ℕ) (p : Pth) (η : In.toIn2.Hid) (a : In.toIn2.A20H K) :
    AH.PlacementData (MvPolynomial (Fin 6) ℂ) :=
  In.pdMk K t p η a 1 (fun _ => 1) (fun _ => 1) (fun _ _ => 1) Unit (fun _ => 1) (fun _ _ => 1)

open Classical in
/-- **The issued clusters v4** (v3 `issued` with the v4 PD data). -/
noncomputable def issued (certEv : Pth → In.toIn2.Hid → ℕ → ℕ → Prop) (t : ℕ) (p : Pth)
    (η : In.toIn2.Hid) (a : In.toIn2.A20H K) :
    Finset (Finset (In.pdCore K t p η a).Piece × Finset (In.pdCore K t p η a).Name) :=
  (In.pdCore K t p η a).candidates.filter fun c =>
    (∃ x ∈ c.1, x.1.1.base.Certified certEv p η) ∨
      (c.1 = ∅ ∧ ∀ n ∈ c.2, ¬ Disjoint n.1.padPos (In.obs4 K p))

/-- Names v4 are never walls (**proved**). -/
theorem nameSet4_not_wall {t : ℕ} {I : IRec2 d} (h : I ∈ In.nameSet4 K t) :
    I.base.tkind ≠ OKind.wall := by
  classical
  unfold nameSet4 at h
  exact ne_wall_of_implicitShape (Finset.mem_filter.mp h).2

end PhiIn4

/-! ## 6. The bundles -/

/-- **The input bundle of Φ v4 filled by the definitional nodes** (v3 `mkIn3` with the v4 universe):
the v2 bundle `Vals2.mkIn` with obstacle argument `obsOf g Π`, its universe **set to** `univ4`, and
`Π = permD P w`. -/
noncomputable def mkIn4 {V : Type} [Fintype V] [DecidableEq V] {m t : ℕ} {Tag : Type} [Fintype Tag]
    [DecidableEq Tag] (K : PhiConst2) (P : DirectedProblem V d) (X : Hid2.HidIdx V d)
    (Gn : UnivGen d) (Vl : Vals2.Vals d m t (Hid2.Hid0 X) Tag) :
    PhiIn4 d (Word d t × (Fin t → Fin m)) where
  toIn2 := { Vals2.mkIn K P X Gn Vl (fun p => obsOf K.g (permD P p.1)) with U := univ4 K Gn t }
  perm := fun p => permD P p.1

/-- **The Φ v4 bundle with a permanent-set parameter, the keyed index and v3 values** (the v4 form of
`SC.KID.mkIn3Pi`, `KIDDefs.lean:78`, and of `RD4L.In4`, `RD4LDefs.lean:83`; for re-pointing). -/
noncomputable def mkIn4Pi {V : Type} [Fintype V] [DecidableEq V] {m t : ℕ} {Tag : Type}
    [Fintype Tag] [DecidableEq Tag] (K : PhiConst2) (P : DirectedProblem V d)
    (X : Hid3.HidIdx3 V d) (Gn : UnivGen d) (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V)
    (Pi : Word d t → Finset ℕ) : PhiIn4 d (Word d t × (Fin t → Fin m)) where
  toIn2 := { Vals2.mkIn K P X.toV2 Gn (Vl.toVals2 P.G) (fun p => obsOf K.g (Pi p.1)) with
    U := univ4 K Gn t }
  perm := fun p => Pi p.1

/-! ## 7. The (Z12) coding v4 -/

section Code

variable {V : Type} [Fintype V] [DecidableEq V] {m t : ℕ} {Tag : Type}

/-- **The physical (Z12) coding at a path, v4** (named input; owner D6-UNIV generator and SC-SHORTENING
§4; `Vals2.Z12CodeAt`, `SCPhi2Vals.lean:267`, with the issuing position a **path position** `i ≤ t`:
reads and labels are issued by rows, which sit at path positions; v4 wall pads overhang `t`, and
`Vals2.pathVtx` sends positions `> t` to the root). -/
def Z12CodeAt4 (K : PhiConst2) (P : DirectedProblem V d) (X : Hid2.HidIdx V d)
    (Vl : Vals2.Vals d m t (Hid2.Hid0 X) Tag) (p : Word d t × (Fin t → Fin m))
    (U : Finset (IRec2 d)) : Prop :=
  ∀ I ∈ U, Vl.rdCode p I ⊆ X.Ard ∧
    (∀ a ∈ Vl.rdCode p I, ∃ i ∈ I.base.pad K.toV1, i ≤ t ∧ X.rdIss a = Vals2.pathVtx P p.1 i) ∧
    (∀ j ∈ Vl.emCode p I, ∃ i ∈ I.base.pad K.toV1, i ≤ t ∧ X.emIss j = Vals2.pathVtx P p.1 i)

omit [Fintype V] in
/-- The v4 coding implies the v2 coding (**proved**). -/
theorem Z12CodeAt4.toZ12CodeAt {K : PhiConst2} {P : DirectedProblem V d} {X : Hid2.HidIdx V d}
    {Vl : Vals2.Vals d m t (Hid2.Hid0 X) Tag} {p : Word d t × (Fin t → Fin m)}
    {U : Finset (IRec2 d)} (h : Z12CodeAt4 K P X Vl p U) : Vals2.Z12CodeAt K P X Vl p U := by
  intro I hI
  obtain ⟨h1, h2, h3⟩ := h I hI
  refine ⟨h1, fun a ha => ?_, fun j hj => ?_⟩
  · obtain ⟨i, hi, -, he⟩ := h2 a ha
    exact ⟨i, hi, he⟩
  · obtain ⟨i, hi, -, he⟩ := h3 j hj
    exact ⟨i, hi, he⟩

end Code

/-! ## 8. End-sentinel walls, FIX-4 (Z3) and the named generator obligations -/

/-- The D6a record of the obstacle run `[0, t]` with input degree `k` (fields `s e N osp deg l jn sc
stg rn hist wint`, `SCPhiWords.lean:149`). -/
def recRun (t k : ℕ) : Rec d := ⟨0, t, 0, 0, k, 0, 0, 0, 0, 0, [], []⟩

/-- The configuration consisting of the single obstacle `[0, t]` (no attachment, no free word). -/
def srcRun (t : ℕ) : List (Item d) := [Item.ob 0 t []]

/-- **The end-sentinel run wall** `[0, t]` (`words.md:15–17`: the ends are permanent obstacles merged
with the permanent sites at gaps `< g`; on a fully obstructed path the whole path is one run):
no stretch, core `[0, t]`, mark `0`, no rows, `u`-degree `δ` (`FromFinal`: `|δ|` is the input degree of
the run). -/
def wallRun (hd : 0 < d) (t : ℕ) (δ : ℕ × ℕ × ℕ) : IRec2 d where
  base :=
    { str := []
      strPiv := []
      term := recRun t (δ.1 + δ.2.1 + δ.2.2)
      tkind := OKind.wall
      tmark := 0
      tslot := ⟨0, hd⟩
      rows := []
      dec := 0
      udeg := δ
      aux := 0
      sgn := false }
  rx := []

/-- The source configuration of the `t = 0` sentinel (FIX-4, COMP-T14 §4 Z3: `src = [.ob 0 0 []]`). -/
def srcW0 : List (Item d) := srcRun 0

/-- **The `t = 0` sentinel wall `W₀`** (FIX-4, Z3): the run `[0, 0]` with `udeg = 0`, no rows,
`dec = aux = 0`; its cost is `1` (`d6phi4Defs.cost_sentW0`). -/
def sentW0 (hd : 0 < d) : IRec2 d := wallRun hd 0 (0, 0, 0)

/-- **FIX-4 (Z3), generator half** (named obligation; owner D6-UNIV / ConcreteA): at `t = 0` the v4
universe of the generator is exactly the sentinel wall (`pivots.md:111`: the empty path uses the
scalar one, encoded under `phidef`'s exterior factor `M_T c_* U`). -/
def Z3Gen (K : PhiConst2) (Gn : UnivGen d) (hd : 0 < d) : Prop := univ4 K Gn 0 = {sentW0 hd}

/-- **FIX-4 (Z3), values half** (named obligation; owner D6-VALS / ConcreteA): the value of the
sentinel wall is `c_*⁻¹ − 1 = −d⁻²` at every path, hidden datum and `v`, it carries no (A20)
multiplicity, and the cover §4 filter passes it (it has no row, so its self-test is the empty
product). -/
def Z3Val {Pth : Type} (In : PhiIn4 d Pth) (hd : 0 < d) : Prop :=
  ∀ (p : Pth) (η : In.toIn2.Hid),
    (∀ v, In.toIn2.val p (sentW0 hd) η v = (((AH.cstar d)⁻¹ - 1 : ℝ) : ℂ)) ∧
      (∀ τ, In.toIn2.dem p η (sentW0 hd) τ = 0 ∧ In.toIn2.oth p η (sentW0 hd) τ = 0) ∧
      In.toIn2.filt p η (sentW0 hd) (sentW0 hd)

/-- **DegLocW, the generator's degree locality in `w`** (named generator obligation; owner ConcreteA;
COMP-T14 §2.3; `pivots.md:20–27`: each unselected slot factor is affine in `w`; `words.md:7`: spin
arguments lie in the closed stars of the span's pivots; `words.md:21`: a word retains its input
multidegree): at most `d − 1` units of `w`-degree per specified position of every record of the v4
universe. -/
def DegLocW4 (K : PhiConst2) (Gn : UnivGen d) (t : ℕ) : Prop :=
  ∀ I ∈ univ4 K Gn t, I.base.udeg.2.2 ≤ (d - 1) * (I.base.last + 1 - I.base.first)

end CritFPTAS.SC.Phi
