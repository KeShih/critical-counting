import CritFPTAS.ConcreteA4ToD
import CritFPTAS.ConcreteA4N_nsplitUniv4
import CritFPTAS.ConcreteB4
import CritFPTAS.ConcreteC4Defs

/-!
# ConcreteA stage CA-1: the one family of the capstone and its content targets (`ConcreteCA1Defs`, sorry-free)

Design report `reports/CA1-design.md` (§0 status, §2 the isolation, §3 targets). Standard axioms only.

## What this module fixes
* **One family for every owner Prop.** `famCA1 hd S CD := ConcreteD4.famOf4 (famAOf4 hd S.C S.D S.raw) CD`. By
  `famCA1_eq` (ConcreteA4's `fam_agree4`, `rfl`) it is ConcreteA4's normal-form family `famOf4` at ConcreteD's
  objects, so ConcreteA4, ConcreteB4, ConcreteC4 and ConcreteD4R are all read at the same objects.
* **The content targets at `tS = 1`** (named, NOT proved): `TgtBundle` (split into its five rows `TgtBSplit`,
  `TgtBFac`, `TgtBCent`, `TgtBZ12`, `TgtBCert`, `tgtBundle_iff`), `TgtRows` (ConcreteA4/D4R's A-input),
  `TgtRepAll` (`ContentA4`), `TgtExpand` (K-ID-EXPAND: `CoverAt4 ∧ B25iAt4`), `TgtKBD` (the inputs of
  `ConcreteC4.concreteC4`). There is **no short-half target** (review round, report §8): the frozen
  `ShortShared4 F 1` and the withdrawn `ShortShared4CB` (ca1-v0) are both refuted jointly with `ConcreteA4 ∧
  ConcreteD4R` (v41 `ShortShared4N_refute.not_shortShared4_one`; review scratch `RefuteCB.lean`), and the
  readout export is taken on the nonempty paths only (v41 `ShortShared4.hReadPos_of_longHalf4`; composed in
  `ConcreteCA1Live.ca1_live`).
* **Consumer fit (proved):** `splitAt4_famCA1`; `ca1_ABD` gives `ConcreteA4 ∧ ConcreteB4 ∧ ConcreteD4R` at one `CD`
  from ConcreteD's target `ReadoutTgt4R` and the A/B targets (through `concreteAD4R_composed`, `concreteB4`).

## What this module does NOT fix (the isolated piece, report §2)
The slot `S : Slot d m` — the raw D6 constants `S.C`, the other owners' constants `S.D` and the raw per-instance
objects `S.raw` (generator, values, hidden index, `Ci`, `certEv`) — is a **parameter**. Stage CA-1 has to supply
one fixed definition `slotTrue : Slot d m`; it does not exist yet (D6-VALS, the decoration layer and the explicit
D6 constants are undefined in the project; report §2). Over a free slot every target is false (report §5), so no
target here is a node and nothing here is claimed true.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.ConcreteCA1

open Finset MeasureTheory CritFPTAS.SC.Phi CritFPTAS.AH CritFPTAS.ReadoutAsm CritFPTAS.ReadoutAsm4
open CritFPTAS.ConcreteA (RawConst RestConst RawFam)
open CritFPTAS.ConcreteA4 (famAOf4 famOf4 restOfD4 restConstOfD4 BundleR4 ContentA4)
open CritFPTAS.ConcreteB4 (SplitAt4 CoverAt4 B25iAt4)
open CritFPTAS.ConcreteC4 (EUFamF EUOkFam KBDSrcFam radC)
open CritFPTAS.ConcreteB (SrcConst)
open CritFPTAS.SCB25 (KBDTol)

/-- **The CA-1 slot** (the isolated piece, report §2): the raw A-constants, the other owners' constants and the raw
A-objects at every instance. Stage CA-1 must replace this parameter by one fixed definition. -/
structure Slot (d m : ℕ) where
  C : RawConst
  D : RestConst
  raw : RawFam C d m

variable {d m : ℕ} {Qd : Quadrature d m}

/-- The A-family of a slot (`ConcreteA4ToD.lean:65`). -/
abbrev famA (hd : 2 ≤ d) (S : Slot d m) : ConcreteD.FamA d Qd := famAOf4 hd S.C S.D S.raw

/-- **The one family of the capstone**, at ConcreteD's constants `CD`. -/
abbrev famCA1 (hd : 2 ≤ d) (S : Slot d m) (CD : ConcreteD.CstD) : Fam4 d Qd :=
  ConcreteD4.famOf4 (famA (Qd := Qd) hd S) CD

/-- `famCA1` is ConcreteA4's normal-form family at ConcreteD's objects (`fam_agree4`, `rfl`). -/
theorem famCA1_eq (hd : 2 ≤ d) (S : Slot d m) (CD : ConcreteD.CstD) :
    famCA1 (Qd := Qd) hd S CD =
      famOf4 (Qd := Qd) hd S.C (restConstOfD4 S.D CD) S.raw (restOfD4 (Qd := Qd) hd S.C S.D S.raw CD) := rfl

/-- `SplitAt4` holds at `famCA1` (ConcreteA4's node `nsplitUniv4_proof`; ConcreteB4's scratch adapter, made a
project lemma). -/
theorem splitAt4_famCA1 (hd : 2 ≤ d) (S : Slot d m) (CD : ConcreteD.CstD) (tS : ℕ) :
    SplitAt4 (famCA1 (Qd := Qd) hd S CD) tS := by
  rw [famCA1_eq]
  intro p x hx ht w ρ hw η
  have ht0 : x.t ≠ 0 := by omega
  have h := ConcreteA4.nsplitUniv4_proof S.C.K2N S.C S.C.K2N.M20 (cutL p.CH x.n x.s) x.P (S.raw p x).X
    (S.raw p x).Gn (ConcreteA4.vlZ3 (S.raw p x).Vl) (SCB25.piBare x.P) w ρ η
  rw [← ConcreteA4.nfGn4_pos (ConcreteA4.hd0Of hd) S.C.K2N ht0] at h
  exact h

/-! ## The content targets at `tS = 1` (named, not proved; owners in the report §3) -/

/-- [A8]–[A10], [A15], [A17] in raw form (`ConcreteA4Defs.lean:308`). Owner CA-1. -/
def TgtBundle (hd : 2 ≤ d) (S : Slot d m) : Prop := BundleR4 Qd hd S.C S.D S.raw 1

/-! ### The five rows of `TgtBundle` (named intermediate statements, review round P7) -/

/-- The common instance prefix of the five rows: `K` and `X, Gn, Vl` of the raw normal form at `(p, x)`. -/
abbrev bK (S : Slot d m) (p : Par) (x : Instc d) := withHc S.C.K2N (cutL p.CH x.n x.s)

/-- Row [A8] `ImpSplitOK`. -/
def TgtBSplit (hd : 2 ≤ d) (S : Slot d m) : Prop :=
  ∀ (p : Par) (x : Instc d), ConcreteA.InstOKR S.D 1 p x →
    RD4V4.ImpSplitOK (bK S p x) x.P (ConcreteA.nfX (S.raw p x).X)
      (ConcreteA4.RawObj4.Gn4 (ConcreteA4.hd0Of hd) S.C (S.raw p x)) (ConcreteA4.RawObj4.Vln4 S.C (S.raw p x))
      (S.raw p x).Ci

/-- Row [A9] `ImpFacLocal`. -/
def TgtBFac (hd : 2 ≤ d) (S : Slot d m) : Prop :=
  ∀ (p : Par) (x : Instc d), ConcreteA.InstOKR S.D 1 p x →
    RD4V4.ImpFacLocal (bK S p x) x.P (ConcreteA.nfX (S.raw p x).X)
      (ConcreteA4.RawObj4.Gn4 (ConcreteA4.hd0Of hd) S.C (S.raw p x)) (ConcreteA4.RawObj4.Vln4 S.C (S.raw p x))

/-- Row [A10] `CiPCent4`. -/
def TgtBCent (hd : 2 ≤ d) (S : Slot d m) : Prop :=
  ∀ (p : Par) (x : Instc d), ConcreteA.InstOKR S.D 1 p x →
    CiPCent4 (bK S p x) x.P (ConcreteA.nfX (S.raw p x).X)
      (ConcreteA4.RawObj4.Gn4 (ConcreteA4.hd0Of hd) S.C (S.raw p x)) (ConcreteA4.RawObj4.Vln4 S.C (S.raw p x))
      (cutL p.CH x.n x.s) Qd (S.raw p x).Ci

/-- Row [A15] `Z12CodeAtBare4` on the bare-live words. -/
def TgtBZ12 (hd : 2 ≤ d) (S : Slot d m) : Prop :=
  ∀ (p : Par) (x : Instc d), ConcreteA.InstOKR S.D 1 p x →
    ∀ (w : Word d x.t) (ρ' : Fin x.t → Fin m), (x.P.bareRun w).isSome = true →
      SCB25.Z12CodeAtBare4 S.C.K2N x.P (ConcreteA.nfX (S.raw p x).X).toV2
        ((ConcreteA4.RawObj4.Vln4 S.C (S.raw p x)).toVals2 x.P.G) (w, ρ')
        (univ4 S.C.K2N (ConcreteA4.RawObj4.Gn4 (ConcreteA4.hd0Of hd) S.C (S.raw p x)) x.t)

/-- Row [A17] `CertVanishV4`. -/
def TgtBCert (hd : 2 ≤ d) (S : Slot d m) : Prop :=
  ∀ (p : Par) (x : Instc d), ConcreteA.InstOKR S.D 1 p x →
    CertVanishV4 (bK S p x) x.P (ConcreteA.nfX (S.raw p x).X)
      (ConcreteA4.RawObj4.Gn4 (ConcreteA4.hd0Of hd) S.C (S.raw p x)) (ConcreteA4.RawObj4.Vln4 S.C (S.raw p x))
      (S.raw p x).certEv

/-- **`TgtBundle` is exactly its five rows** (proved; so the split adds no content and loses none). -/
theorem tgtBundle_iff (hd : 2 ≤ d) (S : Slot d m) :
    TgtBundle (Qd := Qd) hd S ↔ TgtBSplit hd S ∧ TgtBFac hd S ∧ TgtBCent (Qd := Qd) hd S ∧ TgtBZ12 hd S ∧
      TgtBCert hd S := by
  constructor
  · intro h
    exact ⟨fun p x hx => (h p x hx).1, fun p x hx => (h p x hx).2.1, fun p x hx => (h p x hx).2.2.1,
      fun p x hx => (h p x hx).2.2.2.1, fun p x hx => (h p x hx).2.2.2.2⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩ p x hx
    exact ⟨h1 p x hx, h2 p x hx, h3 p x hx, h4 p x hx, h5 p x hx⟩

/-- The D6 forecast rows (`ConcreteD4Defs.lean:380`): `RepOK4` and `EnvDom4` owner CA-1; the two (N15)/(N18)
bounds owner SC-LEVELS. -/
def TgtRows (hd : 2 ≤ d) (S : Slot d m) : Prop := ConcreteD4.RowsIface4 (famA (Qd := Qd) hd S) 1

/-- [A11] `RepAll` (`ConcreteA4Defs.lean:339`), asked only at ConcreteD's `CD`. Owner CA-1. -/
def TgtRepAll (hd : 2 ≤ d) (S : Slot d m) : Prop :=
  ∀ CD, ConcreteD4.ConcreteD4R (famCA1 (Qd := Qd) hd S CD) 1 → ContentA4 (famCA1 (Qd := Qd) hd S CD) 1

/-- K-ID-EXPAND (`ConcreteB4Defs.lean:71, 82`): the cover pin and (B25)(i). Owner ConcreteB stage 2 (D-B4-1). -/
def TgtExpand (hd : 2 ≤ d) (S : Slot d m) : Prop :=
  ∀ CD, ConcreteD4.ConcreteD4R (famCA1 (Qd := Qd) hd S CD) 1 →
    CoverAt4 (famCA1 (Qd := Qd) hd S CD) 1 ∧ B25iAt4 (famCA1 (Qd := Qd) hd S CD) 1

/-- The inputs of `ConcreteC4.concreteC4` (`ConcreteC4.lean:66`) at the family. Owner ConcreteC stage 2. -/
def TgtKBD (hd : 2 ≤ d) (S : Slot d m) : Prop :=
  ∀ CD, ConcreteD4.ConcreteD4R (famCA1 (Qd := Qd) hd S CD) 1 →
    ∃ (k : KBDTol → SrcConst) (r : KBDTol → ℝ → ℝ × ℝ × ℝ) (EU : EUFamF (famCA1 (Qd := Qd) hd S CD)),
      (∀ τ : KBDTol, τ.Pos → (k τ).Ok) ∧
      (∀ τ : KBDTol, τ.Pos → ∀ ρa : ℝ, 0 < ρa →
        0 < (r τ ρa).1 ∧ 0 < (r τ ρa).2.1 ∧ 0 < (r τ ρa).2.2) ∧
      (famCA1 (Qd := Qd) hd S CD).Src.Ok d ∧ (famCA1 (Qd := Qd) hd S CD).rad = radC k r ∧
      EUOkFam (famCA1 (Qd := Qd) hd S CD) 1 EU ∧ KBDSrcFam (famCA1 (Qd := Qd) hd S CD) 1 k r EU

/-- **Consumer fit, A/B/D** (proved): ConcreteD's target and the A/B content targets give `ConcreteA4`,
`ConcreteB4` and `ConcreteD4R` at `tS = 1` at one `CD`. -/
theorem ca1_ABD (hDT : ConcreteD4.ReadoutTgt4R d Qd) (hd : 2 ≤ d) (S : Slot d m) (hb : TgtBundle (Qd := Qd) hd S)
    (hr : TgtRows (Qd := Qd) hd S) (hc : TgtRepAll (Qd := Qd) hd S) (hE : TgtExpand (Qd := Qd) hd S) :
    ∃ CD, ConcreteA4 (famCA1 (Qd := Qd) hd S CD) 1 ∧ ConcreteB4 (famCA1 (Qd := Qd) hd S CD) 1 ∧
      ConcreteD4.ConcreteD4R (famCA1 (Qd := Qd) hd S CD) 1 := by
  obtain ⟨CD, hA, hD⟩ := ConcreteA4.concreteAD4R_composed hDT hd S.C S.D S.raw 1 le_rfl hb hr hc
  obtain ⟨hC, hX⟩ := hE CD hD
  exact ⟨CD, hA, ConcreteB4.concreteB4 hd _ 1 hA (splitAt4_famCA1 hd S CD 1) hC hX, hD⟩

end CritFPTAS.ConcreteCA1
