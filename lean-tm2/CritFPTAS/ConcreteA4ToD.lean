import CritFPTAS.ConcreteA4
import CritFPTAS.ConcreteD4Defs

/-!
# ConcreteA PHI-INST v4: the bridge to ConcreteD v4 (`ConcreteA4ToD`; sorry-free)

Design log `reports/CONCRETEA4-design.md` (review round).  v4 port of v3 `ConcreteAToD.lean`.  ConcreteD v4
builds its family `ConcreteD4.famOf4 FA CD` (`ConcreteD4Defs.lean:416`) from the A-part `FA : ConcreteD.FamA`,
asks of it `ConcreteD4.AFacts4 FA tS` (`ConcreteD4Defs.lean:503`) and the coupling `ConcreteD4.RowsIface4 FA tS`
(`ConcreteD4Defs.lean:360`), and delivers `ConcreteD4.ReadoutTgt4R` (`ConcreteD4Defs.lean:510`, `1 ≤ tS`, ∃ `CD`).
This module gives ConcreteA's A-part `famAOf4` (degree caps `degUc4`, `degZc4`), proves `AFacts4` for it from the
raw bundle rows `BundleR4`, checks that the two family constructors agree by `rfl`, and composes A with D at
variant Z1.

Stated against `ConcreteD4Defs.lean` sha256 `47f5e348…3e9153` (frozen set `concreted4`); re-check on any change.
v3's `restConstOfD` is copied (as `restConstOfD4`), not imported: its module `ConcreteAToD` imports the v3
skeleton `ConcreteANodes` (sorry stubs).

## Targets
* `aFacts4_nf` — `ConcreteD4.AFacts4 (famAOf4 hd C D raw) tS` from `BundleR4` and the nodes;
  `bundleR4_of_aFacts4` — the converse (no-stronger: `BundleR4` is exactly the open part of `AFacts4`).
* `fam_agree4` — `famOf4 hd C (restConstOfD4 D CD) raw (restOfD4 hd C D raw CD) =
  ConcreteD4.famOf4 (famAOf4 hd C D raw) CD` (`rfl`).
* `tubeA4_of_concreteD4R` — `TubeA4` from ConcreteD's repaired Prop `ConcreteD4R`.
* `concreteA4_composed` — `ReadoutAsm4.ConcreteA4` at the composed family, from `BundleR4`, `ContentA4`, `TubeA4`.
* `concreteAD4R_composed` — the A–D composition at `1 ≤ tS`: from ConcreteD's target `ReadoutTgt4R`, `BundleR4`,
  `RowsIface4` and `ContentA4` at the chosen `CD`, some `CD` with `ConcreteA4 ∧ ConcreteD4R` at the composed
  family.

## Named hypotheses (INTERFACE-PENDING, owner CA-1)
`BundleR4` (`ConcreteA4Defs`), `ContentA4` (`ConcreteA4Defs`; on the model, so read at the `CD` chosen by
ConcreteD), `ConcreteD4.RowsIface4 (famAOf4 …) tS` (`ConcreteD4Defs.lean:360`, sha `47f5e348…`).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.ConcreteA4

open Finset MeasureTheory CritFPTAS.SC.Phi CritFPTAS.AH CritFPTAS.ReadoutAsm CritFPTAS.ReadoutAsm4
open CritFPTAS.ConcreteA (RawConst nfX nfX_ell RawFam RestConst InstOKR nconst_proof nvalsBdd_proof
  nvalsMeas4_proof ncpolyDeg_proof)

variable {d m : ℕ} {Qd : Quadrature d m}

/-- **ConcreteA's part of a ConcreteD instance, v4** (`ConcreteD.InstA`): the v4 normal form of the raw instance
and the degree caps `degUc4`, `degZc4`. -/
def instAOf4 (hd : 2 ≤ d) (C : RawConst) (raw : RawFam C d m) (p : Par) (x : Instc d) :
    ConcreteD.InstA m C.K2N x.P x.t where
  Hc := cutL p.CH x.n x.s
  Tag := (raw p x).Tag
  X := nfX (raw p x).X
  Gn := RawObj4.Gn4 (hd0Of hd) C (raw p x)
  Vl := RawObj4.Vln4 C (raw p x)
  Ci := (raw p x).Ci
  certEv := (raw p x).certEv
  prob := RawObj4.probN4 C hd x.P (raw p x)
  degU := degUc4 (withHc C.K2N (cutL p.CH x.n x.s)) (RawObj4.Gn4 (hd0Of hd) C (raw p x)) x.t p.R
  degZ := degZc4 (withHc C.K2N (cutL p.CH x.n x.s)) (RawObj4.Gn4 (hd0Of hd) C (raw p x)) x.t

/-- **ConcreteA's part of ConcreteD's family, v4** (`ConcreteD.FamA`): the normalized A-constants, the window
constants `Src, rad, R₀, rb₀, bexp₀` of `D`, and `instAOf4`. -/
def famAOf4 (hd : 2 ≤ d) (C : RawConst) (D : RestConst) (raw : RawFam C d m) : ConcreteD.FamA d Qd where
  K2 := C.K2N
  rHol := C.rHolN
  Wmax := C.WmaxN
  Bmax := C.BmaxN
  CW := C.CWN
  ηW := C.ηWN
  Cpr := C.CprN
  CU := C.CUN
  ε₁ := C.ε₁N
  εA := C.εAN
  Ctag := C.CtagN
  εZ := C.εZN
  Cside := C.CsideN
  p12 := C.p12
  Src := D.Src
  rad := D.rad
  R₀ := D.R₀
  rb₀ := D.rb₀
  bexp₀ := D.bexp₀
  instA := instAOf4 hd C raw

/-- `ConcreteD.InstOKA` at ConcreteA's part is `InstOKR` (definitional). -/
theorem instOKA_iff4 (hd : 2 ≤ d) (C : RawConst) (D : RestConst) (raw : RawFam C d m) (tS : ℕ) (p : Par)
    (x : Instc d) : ConcreteD.InstOKA (famAOf4 (Qd := Qd) hd C D raw) tS p x ↔ InstOKR D tS p x := Iff.rfl

/-- **ConcreteA's `rest`, v4**, read off ConcreteD's instance. -/
def restOfD4 (hd : 2 ≤ d) (C : RawConst) (D : RestConst) (raw : RawFam C d m) (CD : ConcreteD.CstD) :
    RestFam4 C hd raw := fun p x =>
  let I := ConcreteD4.instOf4 (famAOf4 (Qd := Qd) hd C D raw) CD p x
  { rq := I.rq, R7 := I.R7, Sp13 := I.Sp13, St13 := I.St13, ι13 := I.ι13, fSp13 := I.fSp13, μ13 := I.μ13,
    sp13 := I.sp13, env13 := I.env13, D13 := I.D13, Sp14 := I.Sp14, St14 := I.St14, fSp14 := I.fSp14,
    σ14 := I.σ14, τ14 := I.τ14, μ14 := I.μ14, EG := I.EG, ES := I.ES }

/-- **The other owners' constants** of the composed family (v3 `ConcreteAToD.restConstOfD`, copied): `Src, rad,
R₀, rb₀, bexp₀` of `D`, the rest of `CD`. -/
def restConstOfD4 (D : RestConst) (CD : ConcreteD.CstD) : RestConst where
  Src := D.Src
  rad := D.rad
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
  R₀ := D.R₀
  rb₀ := D.rb₀
  bexp₀ := D.bexp₀

/-- **TARGET `fam_agree4`**: the A- and D-constructors of the v4 family agree (`rfl`; the degree caps of `R7` are
ConcreteA's on both sides). -/
theorem fam_agree4 (hd : 2 ≤ d) (C : RawConst) (D : RestConst) (raw : RawFam C d m) (CD : ConcreteD.CstD) :
    famOf4 (Qd := Qd) hd C (restConstOfD4 D CD) raw (restOfD4 (Qd := Qd) hd C D raw CD) =
      ConcreteD4.famOf4 (famAOf4 (Qd := Qd) hd C D raw) CD := rfl

/-- **TARGET `tubeA4_of_concreteD4R`**: `TubeA4` from ConcreteD's repaired Prop `ConcreteD4R` (on the composed
family this is `tube rvFix ⊆ R7.dom = ball 0 rHol`). -/
theorem tubeA4_of_concreteD4R {F : Fam4 d Qd} {tS : ℕ} (h : ConcreteD4.ConcreteD4R F tS) : TubeA4 F tS := by
  intro p x hok
  obtain ⟨-, -, -, -, -, hI⟩ := h
  obtain ⟨-, hdomT, hdomB, -⟩ := hI p x hok
  exact hdomT.trans hdomB

/-- **TARGET `aFacts4_nf`** (`ConcreteD4.AFacts4`, the A-input of `ConcreteD4.ReadoutTgt4R`): `K₂.Ok`, `1 < rHol`,
and at every `InstOKA` instance the sixteen clauses of `ConcreteD4.AFactsAt4`, from the nodes and `BundleR4`. -/
theorem aFacts4_nf (hd : 2 ≤ d) (C : RawConst) (D : RestConst) (raw : RawFam C d m) (tS : ℕ)
    (hbun : BundleR4 Qd hd C D raw tS) : ConcreteD4.AFacts4 (famAOf4 (Qd := Qd) hd C D raw) tS := by
  obtain ⟨-, -, hr, -⟩ := nconst_proof C
  refine ⟨C.K2N_ok, hr, fun p x hok => ?_⟩
  obtain ⟨hSplit, hFac, hPC, hZ12, hCert⟩ := hbun p x hok
  obtain ⟨M, hVH⟩ := nvalsHol4_proof C C.K2N.M20 (withHc C.K2N (cutL p.CH x.n x.s)) x.P (raw p x).X
    (RawObj4.Gn4 (hd0Of hd) C (raw p x)) (vlZ3 (raw p x).Vl)
  exact ⟨nfX_ell _, le_rfl, nunivLocal4_proof C.K2N (hd0Of hd) (raw p x).Gn _ x.t,
    nimpStatic4_proof C C.K2N.M20 _ x.P (raw p x).X _ (vlZ3 (raw p x).Vl), ⟨M, hVH⟩,
    nvalsBdd_proof C C.K2N.M20 x.P (raw p x).X (vlZ3 (raw p x).Vl),
    nvalsMeas4_proof C C.K2N.M20 x.P (raw p x).X (vlZ3 (raw p x).Vl), hSplit, hFac, hPC,
    nrecHom4_proof x.P x.t _ _ _ _,
    fun w ρ _ => ncpolyDeg_proof x.P Qd p.R _ w ρ (le_max_right _ _), hZ12,
    fun w ρ' u z v => nintAll4_proof C C.K2N.M20 C.K2N C.K2N_ok hd x.P (raw p x).X _ (vlZ3 (raw p x).Vl)
      (SCB25.piBare x.P) w ρ' u z v,
    hCert, ninitOK4_proof C.K2N (hd0Of hd) x.t (raw p x).Gn⟩

/-- **No-stronger check** (LOCAL_WORKFLOW §2): `BundleR4` follows from ConcreteD's A-input `AFacts4` at
`famAOf4`; with `aFacts4_nf` it is exactly the open part of `AFacts4`. -/
theorem bundleR4_of_aFacts4 (hd : 2 ≤ d) (C : RawConst) (D : RestConst) (raw : RawFam C d m) (tS : ℕ)
    (h : ConcreteD4.AFacts4 (famAOf4 (Qd := Qd) hd C D raw) tS) : BundleR4 Qd hd C D raw tS := by
  intro p x hok
  obtain ⟨-, -, hA⟩ := h
  obtain ⟨-, -, -, -, -, -, -, h8, h9, h10, -, -, h13, -, h15, -⟩ := hA p x hok
  exact ⟨h8, h9, h10, h13, h15⟩

/-- **TARGET `concreteA4_composed`**: `ReadoutAsm4.ConcreteA4` at the composed family `ConcreteD4.famOf4
(famAOf4 …) CD`, from the raw bundle rows, the model row and the tube. -/
theorem concreteA4_composed (hd : 2 ≤ d) (C : RawConst) (D : RestConst) (raw : RawFam C d m)
    (CD : ConcreteD.CstD) (tS : ℕ)
    (htube : TubeA4 (ConcreteD4.famOf4 (famAOf4 (Qd := Qd) hd C D raw) CD) tS)
    (hbun : BundleR4 Qd hd C D raw tS)
    (hcont : ContentA4 (ConcreteD4.famOf4 (famAOf4 (Qd := Qd) hd C D raw) CD) tS) :
    ReadoutAsm4.ConcreteA4 (ConcreteD4.famOf4 (famAOf4 (Qd := Qd) hd C D raw) CD) tS := by
  rw [← fam_agree4 hd C D raw CD] at htube hcont ⊢
  exact concreteA4_nf hd C (restConstOfD4 D CD) raw (restOfD4 hd C D raw CD) tS htube
    (bundleA4_of_bundleR4 (D := restConstOfD4 D CD) _ hbun) hcont

/-- **TARGET `concreteAD4R_composed`** (variant Z1, `1 ≤ tS`): ConcreteD's target `ReadoutTgt4R` with ConcreteA's
`aFacts4_nf` chooses constants `CD`; at the composed family both owner Props hold, `ReadoutAsm4.ConcreteA4` and
ConcreteD's `ConcreteD4R`.  `ContentA4` is asked only at a `CD` that ConcreteD's target can return. -/
theorem concreteAD4R_composed (hDT : ConcreteD4.ReadoutTgt4R d Qd) (hd : 2 ≤ d) (C : RawConst)
    (D : RestConst) (raw : RawFam C d m) (tS : ℕ) (htS : 1 ≤ tS) (hbun : BundleR4 Qd hd C D raw tS)
    (hrows : ConcreteD4.RowsIface4 (famAOf4 (Qd := Qd) hd C D raw) tS)
    (hcont : ∀ CD : ConcreteD.CstD, ConcreteD4.ConcreteD4R (ConcreteD4.famOf4 (famAOf4 (Qd := Qd) hd C D raw) CD) tS →
      ContentA4 (ConcreteD4.famOf4 (famAOf4 (Qd := Qd) hd C D raw) CD) tS) :
    ∃ CD : ConcreteD.CstD,
      ReadoutAsm4.ConcreteA4 (ConcreteD4.famOf4 (famAOf4 (Qd := Qd) hd C D raw) CD) tS ∧
        ConcreteD4.ConcreteD4R (ConcreteD4.famOf4 (famAOf4 (Qd := Qd) hd C D raw) CD) tS := by
  obtain ⟨CD, hD⟩ := hDT (famAOf4 hd C D raw) tS htS (aFacts4_nf hd C D raw tS hbun) hrows
  exact ⟨CD, concreteA4_composed hd C D raw CD tS (tubeA4_of_concreteD4R hD) hbun (hcont CD hD), hD⟩

end CritFPTAS.ConcreteA4
