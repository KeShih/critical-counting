import CritFPTAS.ConcreteADefs
import CritFPTAS.ConcreteALib
import CritFPTAS.ReadoutAsm4Defs

/-!
# ConcreteA PHI-INST v4 (stage CA-0.5): the v4 normal form and the family `Fam4` (`ConcreteA4Defs`,
sorry-free)

Line ConcreteA, v4 re-point (key `concretea4`); design log `reports/CONCRETEA4-design.md`.  The live consumer
is READOUT-ASM v4's owner Prop `ReadoutAsm4.ConcreteA4 F 0` (`ReadoutAsm4Defs.lean:307`), binder `hA` of
`Comp2.live_of_concrete4` (`Comp2VSideRead.lean`).  This module is the v3 construction of
`ConcreteADefs` (decision D-CA1, GAPS 2026-12-25 ~15:15 item 1) re-pointed to D6 v4: **the family is an
explicit function of the raw data** `famOf4 hd C D raw rest`; the raw A-data `C`, `raw` (constants, hidden index,
generator, values, `Ci`, certificates) and the other owners' objects `D`, `rest` are its arguments; no `∃` over
procedures.  Sorry-free: definitions, `Prop`-valued statements and short lemmas only.  Node statements are §6;
their `sorry` stubs are in `ConcreteA4Nodes.lean`; the target is in `ConcreteA4.lean`.

## Reused from v3 unchanged (exact names, `ConcreteADefs`)
`RawConst` (and its normalizers `K2N`, `rHolN`, `WmaxN`, …), `nfX`, `nfX_ell`, `LocRec`, `Compat`, `initGn`,
the value gates `pin`, `ValGate`, `gateV`, `CGate`, `gateC`, `wenvN`, `nfVals2`, `nfVl`, `cpolyDegA`, `RawObj`,
`RawFam`, `RestConst`, `InstOKR`, and the v3 node statements `NConst`, `NValsBdd`, `NValsMeas4`, `NCpolyDeg`
(their v3 proofs apply verbatim, see `ConcreteA4.lean`).

## What changes against v3
* **Generator** (`nfGn4`): at `t = 0` the generator **is** D6 v4's run generator `GnRun hd0 0 (0,0,0)` (FIX-4,
  variant Z3: the universe is the sentinel wall `W₀`, `z3Gen_GnRun`); at `t ≥ 1` it is the v3 filter with the
  compatibility test against `univ4` (not `univ2`), plus the record-level degree locality of `DegLocW4`
  (`LocRec4`).
* **Values** (`vlZ3`, `RawObj.Vln4`): at `t = 0` the raw values are replaced by K-ID v4's sentinel bundle `valsZ3`
  (value `c_*⁻¹ − 1`), then normalized by v3's `nfVl`; at `t ≥ 1` the v3 normal form of the raw values.
* **Degree caps**: `degUA4` sums over `univ4`; `degZc4 := max 1 degUA4` (the `1 ≤ degZ` of FIX-4).
* **Other owners' objects** `RestObj4` are typed at RD4 v4's `PcT`, `NmT`, `N4`.

## Named hypotheses left (LOCAL_WORKFLOW §2.6; owners in the design log)
* `BundleR4 Qd hd C D raw tS` — INTERFACE-PENDING, owner CA-1: the five bundle rows of `ConcreteA4`
  (`ImpSplitOK`, `ImpFacLocal`, `CiPCent4`, `Z12CodeAtBare4`, `CertVanishV4`) on the raw normal form, under
  `InstOKR D tS` (no ConcreteD constant; review round P3).  `BundleA4 F tS` (the same rows verbatim under
  `InstOK4`) follows at every `famOf4` (`bundleA4_of_bundleR4`).
* `ContentA4 F tS` — INTERFACE-PENDING, owner CA-1: the model row `RepAll`, verbatim.
* `TubeA4 F tS` — coupling with ConcreteD (`ConcreteA4ToD.tubeA4_of_concreteD4R`).

## Variant
The delivered composition is variant Z1 of READOUT-ASM v4.1 (`1 ≤ tS`, ConcreteD's `ConcreteD4R`; review round
P1).  The `t = 0` overrides of `nfGn4` and `vlZ3` (decision D-CA4-1) are **Z3-only**: under Z1 no admissible
instance has `t = 0`, so nothing in the composition reads them.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.ConcreteA4

open Finset MeasureTheory CritFPTAS.SC.Phi CritFPTAS.AH CritFPTAS.ReadoutAsm CritFPTAS.ReadoutAsm4
open CritFPTAS.ConcreteA (RawConst nfX nfX_ell LocRec Compat initGn pin PinFix ValGate gateV CGate gateC nfVals2
  nfVl cpolyDegA RawObj RawFam RestConst)

/-- `2 ≤ d` gives `0 < d` (the sentinel's slot `Fin d`). -/
theorem hd0Of {d : ℕ} (hd : 2 ≤ d) : 0 < d := by omega

/-! ## 1. The generator, v4 (D6-UNIV; FIX-4 at `t = 0`) -/

section Gen

variable {d : ℕ}

/-- **Record-level locality v4** (`LocRec`, rows A04/A05, plus the generator obligation `DegLocW4`,
`SCPhi4Valid.lean:540`; `pivots.md:20–27`, `words.md:7, 21`). -/
def LocRec4 (K : PhiConst2) (I : IRec2 d) : Prop :=
  LocRec K I ∧ I.base.udeg.2.2 ≤ (d - 1) * (I.base.last + 1 - I.base.first)

open Classical in
/-- **The filtered generator at horizon `t`** (v3 `nfGn` with `univ4` and `LocRec4`): originals with `InitOK`;
decorated records with `LocRec4` and compatible with every record of `univ4 K (initGn K Gn) t`. -/
def nfGnW (K : PhiConst2) (t : ℕ) (Gn : UnivGen d) : UnivGen d where
  orig := (initGn K Gn).orig
  decor := fun f => (Gn.decor f).filter fun I => LocRec4 K I ∧ ∀ J ∈ univ4 K (initGn K Gn) t, Compat K I J

/-- **The normal form of the generator, v4**: at `t = 0` the run generator of the sentinel wall (FIX-4, Z3;
`d6phi4Defs.lean:485`; the `t = 0` branch is Z3-only, unread under Z1), else `nfGnW`. -/
def nfGn4 (hd0 : 0 < d) (K : PhiConst2) (t : ℕ) (Gn : UnivGen d) : UnivGen d :=
  if t = 0 then GnRun hd0 0 (0, 0, 0) else nfGnW K t Gn

theorem nfGn4_zero (hd0 : 0 < d) (K : PhiConst2) (Gn : UnivGen d) :
    nfGn4 hd0 K 0 Gn = GnRun hd0 0 (0, 0, 0) := if_pos rfl

theorem nfGn4_pos (hd0 : 0 < d) (K : PhiConst2) {t : ℕ} (ht : t ≠ 0) (Gn : UnivGen d) :
    nfGn4 hd0 K t Gn = nfGnW K t Gn := if_neg ht

theorem nfGn4_of_eq_zero (hd0 : 0 < d) (K : PhiConst2) {t : ℕ} (ht : t = 0) (Gn : UnivGen d) :
    nfGn4 hd0 K t Gn = GnRun hd0 0 (0, 0, 0) := if_pos ht

/-- **The universe invariants v4** (identity conditions of `nfGnW` on the universe, `univ4_nfGnW_eq`): valid
originals; every universe record `LocRec4` and compatible with the universe. -/
def UnivNF4 (K : PhiConst2) (t : ℕ) (Gn : UnivGen d) : Prop :=
  (∀ src ∈ Gn.orig, InitOK K.g K.c1WL src) ∧
    ∀ I ∈ univ4 K Gn t, LocRec4 K I ∧ ∀ J ∈ univ4 K Gn t, Compat K I J

end Gen

/-! ## 2. The values, v4 (D6-VALS; FIX-4 at `t = 0`) -/

section Vals

variable {V : Type} [Fintype V] [DecidableEq V] {d m t : ℕ} {Tag : Type}

/-- **The raw values with the `t = 0` convention**: at `t = 0` K-ID v4's sentinel bundle `valsZ3` (formal
coefficient `c_*⁻¹ − 1`, `KID4Defs.lean:274`; Z3-only, unread under Z1), else the raw values. -/
def vlZ3 {Hd : Type} (Vl : Vals3.Vals d m t Hd Tag V) : Vals3.Vals d m t Hd Tag V :=
  if t = 0 then SC.KID.valsZ3 d m t Hd Tag V else Vl

theorem vlZ3_of_eq_zero {Hd : Type} (ht : t = 0) (Vl : Vals3.Vals d m t Hd Tag V) :
    vlZ3 Vl = SC.KID.valsZ3 d m t Hd Tag V := if_pos ht

theorem vlZ3_pos {Hd : Type} (ht : t ≠ 0) (Vl : Vals3.Vals d m t Hd Tag V) : vlZ3 Vl = Vl := if_neg ht

end Vals

/-! ## 3. The degree caps, v4 (rows A13, A14, A22) -/

/-- **The `(u, z)`-degree bound of Φ v4** (`readout.md:116`): twice the total cost of the v4 universe. -/
def degUA4 {d : ℕ} (K : PhiConst2) (Gn : UnivGen d) (t : ℕ) : ℕ :=
  2 * ∑ I ∈ univ4 K Gn t, I.base.cost K.toV1

/-- **The `u`-degree cap of `R7`, v4**: `max degUA4 cpolyDegA`. -/
def degUc4 {d : ℕ} (K : PhiConst2) (Gn : UnivGen d) (t R : ℕ) : ℕ := max (degUA4 K Gn t) (cpolyDegA d t R)

/-- **The `z`-degree cap of `R7`, v4**: `max 1 degUA4` (FIX-4: room for the sentinel's `z¹`). -/
def degZc4 {d : ℕ} (K : PhiConst2) (Gn : UnivGen d) (t : ℕ) : ℕ := max 1 (degUA4 K Gn t)

/-! ## 4. The normalized raw instance, the other owners' objects, the family -/

namespace RawObj4

variable {V : Type} [Fintype V] [DecidableEq V] {d m t H : ℕ}

/-- The normalized generator of a raw instance. -/
abbrev Gn4 (hd0 : 0 < d) (C : RawConst) (o : RawObj C.K2N (V := V) (d := d) m t H) : UnivGen d :=
  nfGn4 hd0 C.K2N t o.Gn

/-- The normalized values of a raw instance, v4 (`t = 0` convention, then v3's `nfVl`, multiplicities clipped at
`K2N.M20`). -/
abbrev Vln4 (C : RawConst) (o : RawObj C.K2N (V := V) (d := d) m t H) :
    Vals3.Vals d m t (Hid2.Hid0 (nfX o.X).toV2) o.Tag V :=
  nfVl C C.K2N.M20 o.X (vlZ3 o.Vl)

/-- **The probability instance of RD4 v4's hidden law at the normal form** (root `muPhi2_isProb`,
`a20Law_prob`, `withA20_isProb`). -/
theorem probN4 (C : RawConst) (hd : 2 ≤ d) (P : DirectedProblem V d)
    (o : RawObj C.K2N (V := V) (d := d) m t H) :
    IsProbabilityMeasure (RD4V4.muH4 (withHc C.K2N H) P (nfX o.X) (Gn4 (hd0Of hd) C o) (Vln4 C o)) := by
  have hK := (withHc_ok C.K2N H).mpr C.K2N_ok
  have : IsProbabilityMeasure ((nfX o.X).muPhi3 (withHc C.K2N H) P) :=
    muPhi2_isProb (withHc C.K2N H) hK P hd (nfX o.X).toV2 (nfX_ell o.X)
  obtain ⟨h0, h1⟩ := a20Law_prob (withHc C.K2N H) hK
    (RD4V4.In4 (withHc C.K2N H) P (nfX o.X) (Gn4 (hd0Of hd) C o) (Vln4 C o)).toIn2
  exact withA20_isProb _ _ h0 h1

end RawObj4

/-- **The other-owner objects at one instance, v4** (owner ConcreteD; the fields `rq`, `R7`, RD13, RD14 of
`ReadoutAsm4.Inst4`), typed at the normalized A-objects.  The degree caps of `R7` are overridden by `degUc4`,
`degZc4` in `toInst4`. -/
structure RestObj4 (C : RawConst) {V : Type} [Fintype V] [DecidableEq V] {d m : ℕ} (hd0 : 0 < d)
    (P : DirectedProblem V d) (t H Qlen r₁ : ℕ) (κ c : ℚ) (B : ℕ) (o : RawObj C.K2N (V := V) (d := d) m t H) where
  rq : Word d t → (Fin t → Fin m) → RD4L.HdT (withHc C.K2N H) (nfX o.X) (Tag := o.Tag) →
    RD4L.ReqDatum (Finset (RD4V4.PcT (withHc C.K2N H) P (nfX o.X) (RawObj4.Gn4 hd0 C o) (RawObj4.Vln4 C o)) ×
      Finset (RD4V4.NmT (withHc C.K2N H) P (nfX o.X) (RawObj4.Gn4 hd0 C o) (RawObj4.Vln4 C o))) t Qlen d
  R7 : RD4L.D7Rest m P t H Qlen r₁ κ c B (Hid2.Hid0 (nfX o.X).toV2)
    (RD4L.HdT (withHc C.K2N H) (nfX o.X) (Tag := o.Tag))
    (RD4V4.NmT (withHc C.K2N H) P (nfX o.X) (RawObj4.Gn4 hd0 C o) (RawObj4.Vln4 C o))
    (wK (RD4V4.N4 (withHc C.K2N H) P (nfX o.X) (RawObj4.Gn4 hd0 C o) (RawObj4.Vln4 C o)))
  Sp13 : Type
  St13 : Type
  ι13 : Type
  [fSp13 : Fintype Sp13]
  μ13 : Sp13 → ℝ
  sp13 : RD4L.HdT (withHc C.K2N H) (nfX o.X) (Tag := o.Tag) → Sp13
  env13 : RD4L.HdT (withHc C.K2N H) (nfX o.X) (Tag := o.Tag) → St13
  D13 : RD13L.FcData d t Sp13 St13 ι13
  Sp14 : Type
  St14 : Type
  [fSp14 : Fintype Sp14]
  σ14 : RD4L.HdT (withHc C.K2N H) (nfX o.X) (Tag := o.Tag) → Sp14
  τ14 : RD4L.HdT (withHc C.K2N H) (nfX o.X) (Tag := o.Tag) → St14
  μ14 : St14 → Sp14 → ℝ
  EG : Word d t → Finset (ℕ × ℕ)
  ES : Word d t → Sp14 → St14 → Finset (ℕ × ℕ)

attribute [instance] RestObj4.fSp13 RestObj4.fSp14

/-- **The other-owner objects of a family, v4**, over a raw A-family (v3 `RawFam`, reused). -/
abbrev RestFam4 (C : RawConst) {d m : ℕ} (hd : 2 ≤ d) (raw : RawFam C d m) : Type 1 :=
  (p : Par) → (x : Instc d) →
    RestObj4 C (hd0Of hd) x.P x.t (cutL p.CH x.n x.s) (cutL p.CQ x.n x.s) p.r₁ p.κ p.c p.B (raw p x)

/-- **The instance of the family, v4**, at the normal form of a raw instance and the other owners' objects,
with the degree caps `degUc4`, `degZc4` (pivot budget `R`). -/
def toInst4 (C : RawConst) {V : Type} [Fintype V] [DecidableEq V] {d m : ℕ} (hd : 2 ≤ d)
    (P : DirectedProblem V d) (R : ℕ) {t H Qlen r₁ : ℕ} {κ c : ℚ} {B : ℕ}
    (o : RawObj C.K2N (V := V) (d := d) m t H) (r : RestObj4 C (hd0Of hd) P t H Qlen r₁ κ c B o) :
    Inst4 m C.K2N P t H Qlen r₁ κ c B where
  Hc := H
  Tag := o.Tag
  X := nfX o.X
  Gn := RawObj4.Gn4 (hd0Of hd) C o
  Vl := RawObj4.Vln4 C o
  Ci := o.Ci
  certEv := o.certEv
  rq := r.rq
  R7 := { r.R7 with
    degU := degUc4 (withHc C.K2N H) (RawObj4.Gn4 (hd0Of hd) C o) t R
    degZ := degZc4 (withHc C.K2N H) (RawObj4.Gn4 (hd0Of hd) C o) t }
  prob := RawObj4.probN4 C hd P o
  Sp13 := r.Sp13
  St13 := r.St13
  ι13 := r.ι13
  μ13 := r.μ13
  sp13 := r.sp13
  env13 := r.env13
  D13 := r.D13
  Sp14 := r.Sp14
  St14 := r.St14
  σ14 := r.σ14
  τ14 := r.τ14
  μ14 := r.μ14
  EG := r.EG
  ES := r.ES

/-- **The concrete family v4** (`ReadoutAsm4.Fam4`): the normalized A-constants (`K2 := C.K2N`), the other owners'
constants `D`, and at every instance the v4 normal form of the raw A-objects with the other owners' objects. -/
def famOf4 {d m : ℕ} {Qd : Quadrature d m} (hd : 2 ≤ d) (C : RawConst) (D : RestConst) (raw : RawFam C d m)
    (rest : RestFam4 C hd raw) : Fam4 d Qd where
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
  Z13 := D.Z13
  κ13 := D.κ13
  CW13 := D.CW13
  CBs13 := D.CBs13
  Bdum13 := D.Bdum13
  c17 := D.c17
  C17 := D.C17
  Z14 := D.Z14
  Cs14 := D.Cs14
  Ch14 := D.Ch14
  Dn14 := D.Dn14
  Cg14 := D.Cg14
  C18 := D.C18
  Creq := D.Creq
  Cball := D.Cball
  rvFix := D.rvFix
  ru := D.ru
  rz := D.rz
  rvv := D.rvv
  re := D.re
  CQs := D.CQs
  R₀ := D.R₀
  rb₀ := D.rb₀
  bexp₀ := D.bexp₀
  inst := fun p x => toInst4 C hd x.P p.R (raw p x) (rest p x)

/-! ## 5. The couplings and the content rows -/

section Couplings

variable {d m : ℕ} {Qd : Quadrature d m}

/-- **Coupling with ConcreteD: the tube** (row A13): `tube rvFix ⊆ ball 0 rHol` (implied by ConcreteD's
`ConcreteD4R`, `ConcreteA4ToD.tubeA4_of_concreteD4R`). -/
def TubeA4 (F : Fam4 d Qd) (tS : ℕ) : Prop :=
  ∀ (p : Par) (x : Instc d), InstOK4 F tS p x → InterpLog.tube F.rvFix ⊆ Metric.ball 0 F.rHol

/-- **The bundle content rows of `ConcreteA4`** (INTERFACE-PENDING, owner CA-1): the conjuncts [A8] `ImpSplitOK`,
[A9] `ImpFacLocal`, [A10] `CiPCent4`, [A15] `Z12CodeAtBare4`, [A17] `CertVanishV4` of `ReadoutAsm4.ConcreteA4`,
**verbatim** and under the same instance clauses `InstOK4` (so `ConcreteA4 F tS → BundleA4 F tS`,
`contentRows_of_concreteA4`).  At `F = famOf4 …` they are statements on the v4 normal form of the raw data. -/
def BundleA4 (F : Fam4 d Qd) (tS : ℕ) : Prop :=
  ∀ (p : Par) (x : Instc d), InstOK4 F tS p x →
    RD4V4.ImpSplitOK (F.inst p x).K x.P (F.inst p x).X (F.inst p x).Gn (F.inst p x).Vl (F.inst p x).Ci ∧
    RD4V4.ImpFacLocal (F.inst p x).K x.P (F.inst p x).X (F.inst p x).Gn (F.inst p x).Vl ∧
    CiPCent4 (F.inst p x).K x.P (F.inst p x).X (F.inst p x).Gn (F.inst p x).Vl (cutL p.CH x.n x.s) Qd
      (F.inst p x).Ci ∧
    (∀ (w : Word d x.t) (ρ' : Fin x.t → Fin m), (x.P.bareRun w).isSome = true →
      SCB25.Z12CodeAtBare4 F.K2 x.P (F.inst p x).X.toV2 ((F.inst p x).Vl.toVals2 x.P.G) (w, ρ')
        (univ4 F.K2 (F.inst p x).Gn x.t)) ∧
    CertVanishV4 (F.inst p x).K x.P (F.inst p x).X (F.inst p x).Gn (F.inst p x).Vl (F.inst p x).certEv

/-- **The bundle content rows, raw form** (INTERFACE-PENDING, owner CA-1; review round P3): the five rows of
`BundleA4` on the v4 normal form of the raw data, under v3's raw instance clauses `InstOKR D tS`
(`ConcreteADefs.lean:558`), which read no ConcreteD constant (no `ParAdm4`).  This is the v3 `BundleA` shape
(`ConcreteADefs.lean:580`) re-pointed to v4; it is the open part of ConcreteD v4's A-input `AFacts4`
(`ConcreteA4ToD.aFacts4_nf`, `bundleR4_of_aFacts4`). -/
def BundleR4 (Qd : Quadrature d m) (hd : 2 ≤ d) (C : RawConst) (D : RestConst) (raw : RawFam C d m) (tS : ℕ) :
    Prop :=
  ∀ (p : Par) (x : Instc d), ConcreteA.InstOKR D tS p x →
    RD4V4.ImpSplitOK (withHc C.K2N (cutL p.CH x.n x.s)) x.P (nfX (raw p x).X)
      (RawObj4.Gn4 (hd0Of hd) C (raw p x)) (RawObj4.Vln4 C (raw p x)) (raw p x).Ci ∧
    RD4V4.ImpFacLocal (withHc C.K2N (cutL p.CH x.n x.s)) x.P (nfX (raw p x).X)
      (RawObj4.Gn4 (hd0Of hd) C (raw p x)) (RawObj4.Vln4 C (raw p x)) ∧
    CiPCent4 (withHc C.K2N (cutL p.CH x.n x.s)) x.P (nfX (raw p x).X) (RawObj4.Gn4 (hd0Of hd) C (raw p x))
      (RawObj4.Vln4 C (raw p x)) (cutL p.CH x.n x.s) Qd (raw p x).Ci ∧
    (∀ (w : Word d x.t) (ρ' : Fin x.t → Fin m), (x.P.bareRun w).isSome = true →
      SCB25.Z12CodeAtBare4 C.K2N x.P (nfX (raw p x).X).toV2 ((RawObj4.Vln4 C (raw p x)).toVals2 x.P.G) (w, ρ')
        (univ4 C.K2N (RawObj4.Gn4 (hd0Of hd) C (raw p x)) x.t)) ∧
    CertVanishV4 (withHc C.K2N (cutL p.CH x.n x.s)) x.P (nfX (raw p x).X) (RawObj4.Gn4 (hd0Of hd) C (raw p x))
      (RawObj4.Vln4 C (raw p x)) (raw p x).certEv

/-- `InstOK4` of a concrete family gives v3's raw instance clauses (drop `ParAdm4`). -/
theorem instOKR_of_instOK4 {hd : 2 ≤ d} {C : RawConst} {D : RestConst} {raw : RawFam C d m}
    {rest : RestFam4 C hd raw} {tS : ℕ} {p : Par} {x : Instc d}
    (h : InstOK4 (famOf4 (Qd := Qd) hd C D raw rest) tS p x) : ConcreteA.InstOKR D tS p x := by
  obtain ⟨a, b, c, e, -, g1, g2, g3, g4, g5, g6, g7⟩ := h
  exact ⟨a, b, c, e, g1, g2, g3, g4, g5, g6, g7⟩

/-- **`BundleA4` from the raw rows** at every concrete family (review round P3; on the composed family through
`fam_agree4`). -/
theorem bundleA4_of_bundleR4 {hd : 2 ≤ d} {C : RawConst} {D : RestConst} {raw : RawFam C d m}
    (rest : RestFam4 C hd raw) {tS : ℕ} (h : BundleR4 Qd hd C D raw tS) :
    BundleA4 (famOf4 (Qd := Qd) hd C D raw rest) tS :=
  fun p x hok => h p x (instOKR_of_instOK4 hok)

/-- **The model content row of `ConcreteA4`** (INTERFACE-PENDING, owner CA-1; verbatim conjunct [A11]):
`RepAll` (`readout.md:33–39`), stated on the model, so on ConcreteD's `rq`, `R7`. -/
def ContentA4 (F : Fam4 d Qd) (tS : ℕ) : Prop :=
  ∀ (p : Par) (x : Instc d), InstOK4 F tS p x →
    RD12L.RepAll (F.model p x).base (F.CW p.ε) (F.ηW p.ε) (F.Cpr p.ε) (F.CU p.ε) (F.ε₁ p.ε)
      (F.εA p.ε) (F.Ctag p.ε) (F.εZ p.ε) (F.Cside p.ε) (F.p12 p.ε)

/-- **The node-closed per-instance clauses v4** (renamed from `AFactsAt4` in the review round, P4; this is
**not** ConcreteD v4's A-input — that is `ConcreteD4.AFacts4`, delivered as `ConcreteA4ToD.aFacts4_nf`): the
conjuncts of `ReadoutAsm4.ConcreteA4` at one instance that read neither a content row nor `rvFix` — [A1]–[A7],
[A12], [A14], [A16], [A18]–[A22] — verbatim.  At `famOf4` they hold at **every** instance (`aFactsNF4_nf`). -/
def AFactsNF4 (F : Fam4 d Qd) (p : Par) (x : Instc d) : Prop :=
  (∀ a, 1 ≤ Hid2.ℓA (F.inst p x).X.toV2 a) ∧
  cutL p.CH x.n x.s ≤ (F.inst p x).Hc ∧
  RD4V4.UnivLocal (F.inst p x).K (F.inst p x).Gn x.t ∧
  RD4V4.ImpStatic (F.inst p x).K x.P (F.inst p x).X (F.inst p x).Gn (F.inst p x).Vl ∧
  (∃ M : ℝ, RD4V4.ValsHol (F.inst p x).K x.P (F.inst p x).X (F.inst p x).Gn (F.inst p x).Vl F.rHol M) ∧
  RD4L.ValsBdd x.P (F.inst p x).X (F.inst p x).Vl ∧
  RD4L.ValsMeas4 x.P (F.inst p x).X (F.inst p x).Vl ∧
  RecHom4 x.P x.t (F.inst p x).K (F.inst p x).X (F.inst p x).Gn (F.inst p x).Vl ∧
  (∀ (w : Word d x.t) (ρ : Fin x.t → Fin m), x.P.live w →
    SC.KID.CpolyDegBound x.P Qd p.R (F.inst p x).R7.degU w ρ) ∧
  (∀ (w : Word d x.t) (ρ' : Fin x.t → Fin m) (u : Fin 3 → ℂ) (z v : ℂ), Integrable (fun η =>
    ∑ a : (mkIn4Pi F.K2 x.P (F.inst p x).X (F.inst p x).Gn (F.inst p x).Vl
        (SCB25.piBare x.P)).toIn2.A20H F.K2,
      ((mkIn4Pi F.K2 x.P (F.inst p x).X (F.inst p x).Gn (F.inst p x).Vl
        (SCB25.piBare x.P)).toIn2.a20Law F.K2 a : ℂ) *
        MvPolynomial.aeval (PhiIn.evalAt u z v)
          ((mkIn4Pi F.K2 x.P (F.inst p x).X (F.inst p x).Gn (F.inst p x).Vl
            (SCB25.piBare x.P)).phiPoly F.K2 x.t (w, ρ') η a v))
    ((F.inst p x).X.muPhi3 F.K2 x.P)) ∧
  (∀ src ∈ (F.inst p x).Gn.orig, InitOK F.K2.g F.K2.c1WL src) ∧
  FieldFore (F.model p x) ∧ FieldEnvBd (F.model p x) F.Wmax ∧ FieldBslBd (F.model p x) F.Bmax ∧
  (x.t = 0 → ∀ hd0 : 0 < d, Z3Gen (F.inst p x).K (F.inst p x).Gn hd0 ∧
    Z3Val (mkIn4Pi (F.inst p x).K x.P (F.inst p x).X (F.inst p x).Gn (F.inst p x).Vl
      (SCB25.piBare x.P)) hd0 ∧
    1 ≤ (F.inst p x).R7.degZ)

end Couplings

/-! ## 6. Node statements, v4 (proofs `sorry` in `ConcreteA4Nodes.lean`; reused v3 nodes: `NConst`, `NValsBdd`,
`NValsMeas4`, `NCpolyDeg`) -/

/-- **N4-INIT** (row [A18]; `SCPhiWords.lean:576`): the normalized originals are valid initial configurations, for
every `K` (at `t = 0` the single original `[.ob 0 0 []]`). -/
def NInitOK4 : Prop :=
  ∀ (K : PhiConst2) {d : ℕ} (hd0 : 0 < d) (t : ℕ) (Gn : UnivGen d),
    ∀ src ∈ (nfGn4 hd0 K t Gn).orig, InitOK K.g K.c1WL src

/-- **N4-UNIVLOCAL** (row [A3]; `RD4V4Defs.lean:219`; `cover.md:8`, INV-0), for every `K`. -/
def NUnivLocal4 : Prop :=
  ∀ (K : PhiConst2) {d : ℕ} (hd0 : 0 < d) (Gn : UnivGen d) (H t : ℕ),
    RD4V4.UnivLocal (withHc K H) (nfGn4 hd0 K t Gn) t

/-- **N4-SPATIAL** (SC-B25 v4's `SpatialLoc4`, `SCB25V4Defs.lean:61`, read by `CopyB30.PredXLink4` inside
`KBDValsAt4`; `cover.md:8`, INV-0), for every `K` (service row for ConcreteC). -/
def NSpatialLoc4 : Prop :=
  ∀ (K : PhiConst2) {d : ℕ} (hd0 : 0 < d) (Gn : UnivGen d) (t : ℕ), SCB25.SpatialLoc4 K (nfGn4 hd0 K t Gn) t

/-- **N4-DEGLOC** (D6 v4 generator obligation `DegLocW4`, `SCPhi4Valid.lean:540`), for every `K`. -/
def NDegLocW4 : Prop :=
  ∀ (K : PhiConst2) {d : ℕ} (hd0 : 0 < d) (Gn : UnivGen d) (t : ℕ), DegLocW4 K (nfGn4 hd0 K t Gn) t

/-- **N4-STATIC** (row [A4]; `RD4V4Defs.lean:225`; `readout.md:7`), any generator and raw values. -/
def NImpStatic4 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] {d m t : ℕ} {Tag : Type} [Fintype Tag] [DecidableEq Tag]
    (C : RawConst) (M20 : ℕ) (K : PhiConst2) (P : DirectedProblem V d) (X : Hid3.HidIdx3 V d)
    (Gn : UnivGen d) (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V),
    RD4V4.ImpStatic K P (nfX X) Gn (nfVl C M20 X Vl)

/-- **N4-HOL** (row [A5]; `RD4V4Defs.lean:238`; `shortening.md:46` (Z5)), any generator and raw values. -/
def NValsHol4 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] {d m t : ℕ} {Tag : Type} [Fintype Tag] [DecidableEq Tag]
    (C : RawConst) (M20 : ℕ) (K : PhiConst2) (P : DirectedProblem V d) (X : Hid3.HidIdx3 V d)
    (Gn : UnivGen d) (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V),
    ∃ M : ℝ, RD4V4.ValsHol K P (nfX X) Gn (nfVl C M20 X Vl) C.rHolN M

/-- **N4-RECHOM** (row [A12]; `ReadoutAsm4Defs.lean:111`; `readout.md:7, 33`): for every bundle. -/
def NRecHom4 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] {d m : ℕ} (P : DirectedProblem V d) (t : ℕ) {Tag : Type}
    [Fintype Tag] [DecidableEq Tag] (K : PhiConst2) (X : Hid3.HidIdx3 V d) (Gn : UnivGen d)
    (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V), RecHom4 P t K X Gn Vl

/-- **N4-DEG** (row [A13]; `KID4Defs.lean:282`; `readout.md:116`): for every bundle with regular values, the
degree box at caps `≥ degUA4` and the integrability of the coefficients on the disc. -/
def NPhi4Deg : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] {d m t : ℕ} {Tag : Type} [Fintype Tag] [DecidableEq Tag]
    (K : PhiConst2), K.Ok → 2 ≤ d → ∀ (P : DirectedProblem V d) (X : Hid3.HidIdx3 V d),
    (∀ a, 1 ≤ Hid2.ℓA X.toV2 a) → ∀ (Gn : UnivGen d) (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V)
    (r M : ℝ), RD4V4.ValsHol K P X Gn Vl r M → RD4L.ValsBdd P X Vl → RD4L.ValsMeas4 P X Vl →
    ∀ (degU degZ : ℕ), degUA4 K Gn t ≤ degU → degUA4 K Gn t ≤ degZ →
    ∀ (q : Word d t × (Fin t → Fin m)), ∀ v ∈ Metric.ball (0 : ℂ) r,
      SC.KID.Phi4DegBound K (RD4V4.In4 K P X Gn Vl) t degU degZ q v

/-- **N4-INT** (row [A16]; `KID4Defs.lean:215` (`TechOK4` part 3); `combination.md:9`): at the normal form of the
values the integrand of Φ v4 is integrable at every point, for every generator and permanent set. -/
def NIntAll4 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] {d m t : ℕ} {Tag : Type} [Fintype Tag] [DecidableEq Tag]
    (C : RawConst) (M20 : ℕ) (K : PhiConst2), K.Ok → 2 ≤ d → ∀ (P : DirectedProblem V d)
    (X : Hid3.HidIdx3 V d) (Gn : UnivGen d) (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V)
    (Pi : Word d t → Finset ℕ) (w : Word d t) (ρ' : Fin t → Fin m) (u : Fin 3 → ℂ) (z v : ℂ),
    Integrable (fun η =>
      ∑ a : (mkIn4Pi K P (nfX X) Gn (nfVl C M20 X Vl) Pi).toIn2.A20H K,
        ((mkIn4Pi K P (nfX X) Gn (nfVl C M20 X Vl) Pi).toIn2.a20Law K a : ℂ) *
          MvPolynomial.aeval (PhiIn.evalAt u z v)
            ((mkIn4Pi K P (nfX X) Gn (nfVl C M20 X Vl) Pi).phiPoly K t (w, ρ') η a v))
      ((nfX X).muPhi3 K P)

/-- **N4-SPLIT** (`SplitUnivOK`, part 2 of K-ID v4's `TechOK4`, `KID4Defs.lean:215`; `placement.md:49`): at the
filtered generator, for every `K`. -/
def NSplitUniv4 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] {d m t : ℕ} {Tag : Type} [Fintype Tag] [DecidableEq Tag]
    (K : PhiConst2) (C : RawConst) (M20 H : ℕ) (P : DirectedProblem V d) (X : Hid3.HidIdx3 V d)
    (Gn : UnivGen d) (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V) (Pi : Word d t → Finset ℕ) (w : Word d t)
    (ρ : Fin t → Fin m) (η : Hid2.Hid (withHc K H) (nfX X).toV2),
    SC.KID.SplitUnivOK (withHc K H)
      ((mkIn4Pi (withHc K H) P (nfX X) (nfGnW K t Gn) (nfVl C M20 X Vl) Pi).toIn2.filt (w, ρ) η)
      ((mkIn4Pi (withHc K H) P (nfX X) (nfGnW K t Gn) (nfVl C M20 X Vl) Pi).pieceSet4 (withHc K H) t)

/-- **N4-Z3VAL** (row [A22], D6 v4 obligation `Z3Val`, `SCPhi4Valid.lean:529`): the normal form of the sentinel
bundle `valsZ3` gives the sentinel wall the value `c_*⁻¹ − 1`, no (A20) multiplicity and a passing self-test, for
every generator and permanent set. -/
def NZ3Val : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] {d m t : ℕ} {Tag : Type} [Fintype Tag] [DecidableEq Tag]
    (C : RawConst) (M20 : ℕ) (K : PhiConst2) (hd0 : 0 < d) (P : DirectedProblem V d) (X : Hid3.HidIdx3 V d)
    (Gn : UnivGen d) (Pi : Word d t → Finset ℕ),
    Z3Val (mkIn4Pi K P (nfX X) Gn (nfVl C M20 X (SC.KID.valsZ3 d m t (Hid2.Hid0 X.toV2) Tag V)) Pi) hd0

/-- **N4-FORE** (`RDHyps2.fore`, `AHRDv2Model.lean:233`; `readout.md:45`), at RD4 v4's model. -/
def NFieldFore4 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] {d m : ℕ} (C : RawConst) (M20 : ℕ) (P : DirectedProblem V d)
    (Qd : Quadrature d m) (t H Qlen r₁ : ℕ) (κ c : ℚ) (B : ℕ) {Tag : Type} [Fintype Tag] [DecidableEq Tag]
    (K : PhiConst2) (X : Hid3.HidIdx3 V d) (Gn : UnivGen d) (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V)
    [hprob : IsProbabilityMeasure (RD4V4.muH4 K P (nfX X) Gn (nfVl C M20 X Vl))] (ext : Word d t → ℝ)
    (certEv : Word d t × (Fin t → Fin m) → Hid2.Hid K (nfX X).toV2 → ℕ → ℕ → Prop)
    (Ci : RD4L.ImpCoef d m (Hid2.Hid0 (nfX X).toV2)) (cap : ℕ)
    (rq : Word d t → (Fin t → Fin m) → RD4L.HdT K (nfX X) (Tag := Tag) →
      RD4L.ReqDatum (Finset (RD4V4.PcT K P (nfX X) Gn (nfVl C M20 X Vl)) ×
        Finset (RD4V4.NmT K P (nfX X) Gn (nfVl C M20 X Vl))) t Qlen d)
    (R7 : RD4L.D7Rest m P t H Qlen r₁ κ c B (Hid2.Hid0 (nfX X).toV2) (RD4L.HdT K (nfX X) (Tag := Tag))
      (RD4V4.NmT K P (nfX X) Gn (nfVl C M20 X Vl)) (wK (RD4V4.N4 K P (nfX X) Gn (nfVl C M20 X Vl)))),
    FieldFore (RD4V4.model4 P Qd t H Qlen r₁ κ c B K (nfX X) Gn (nfVl C M20 X Vl) ext certEv Ci cap rq R7)

/-- **N4-ENV** (`RDHyps2.envBd`, `AHRDv2Model.lean:238`; `readout.md:45`), at RD4 v4's model. -/
def NFieldEnvBd4 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] {d m : ℕ} (C : RawConst) (M20 : ℕ) (P : DirectedProblem V d)
    (Qd : Quadrature d m) (t H Qlen r₁ : ℕ) (κ c : ℚ) (B : ℕ) {Tag : Type} [Fintype Tag] [DecidableEq Tag]
    (K : PhiConst2) (X : Hid3.HidIdx3 V d) (Gn : UnivGen d) (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V)
    [hprob : IsProbabilityMeasure (RD4V4.muH4 K P (nfX X) Gn (nfVl C M20 X Vl))] (ext : Word d t → ℝ)
    (certEv : Word d t × (Fin t → Fin m) → Hid2.Hid K (nfX X).toV2 → ℕ → ℕ → Prop)
    (Ci : RD4L.ImpCoef d m (Hid2.Hid0 (nfX X).toV2)) (cap : ℕ)
    (rq : Word d t → (Fin t → Fin m) → RD4L.HdT K (nfX X) (Tag := Tag) →
      RD4L.ReqDatum (Finset (RD4V4.PcT K P (nfX X) Gn (nfVl C M20 X Vl)) ×
        Finset (RD4V4.NmT K P (nfX X) Gn (nfVl C M20 X Vl))) t Qlen d)
    (R7 : RD4L.D7Rest m P t H Qlen r₁ κ c B (Hid2.Hid0 (nfX X).toV2) (RD4L.HdT K (nfX X) (Tag := Tag))
      (RD4V4.NmT K P (nfX X) Gn (nfVl C M20 X Vl)) (wK (RD4V4.N4 K P (nfX X) Gn (nfVl C M20 X Vl)))),
    FieldEnvBd (RD4V4.model4 P Qd t H Qlen r₁ κ c B K (nfX X) Gn (nfVl C M20 X Vl) ext certEv Ci cap rq R7)
      C.WmaxN

/-- **N4-BSL** (`RDHyps2.bslBd`, `AHRDv2Model.lean:241`; `readout.md:72`), at RD4 v4's model. -/
def NFieldBslBd4 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] {d m : ℕ} (C : RawConst) (M20 : ℕ) (P : DirectedProblem V d)
    (Qd : Quadrature d m) (t H Qlen r₁ : ℕ) (κ c : ℚ) (B : ℕ) {Tag : Type} [Fintype Tag] [DecidableEq Tag]
    (K : PhiConst2) (X : Hid3.HidIdx3 V d) (Gn : UnivGen d) (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V)
    [hprob : IsProbabilityMeasure (RD4V4.muH4 K P (nfX X) Gn (nfVl C M20 X Vl))] (ext : Word d t → ℝ)
    (certEv : Word d t × (Fin t → Fin m) → Hid2.Hid K (nfX X).toV2 → ℕ → ℕ → Prop)
    (Ci : RD4L.ImpCoef d m (Hid2.Hid0 (nfX X).toV2)) (cap : ℕ)
    (rq : Word d t → (Fin t → Fin m) → RD4L.HdT K (nfX X) (Tag := Tag) →
      RD4L.ReqDatum (Finset (RD4V4.PcT K P (nfX X) Gn (nfVl C M20 X Vl)) ×
        Finset (RD4V4.NmT K P (nfX X) Gn (nfVl C M20 X Vl))) t Qlen d)
    (R7 : RD4L.D7Rest m P t H Qlen r₁ κ c B (Hid2.Hid0 (nfX X).toV2) (RD4L.HdT K (nfX X) (Tag := Tag))
      (RD4V4.NmT K P (nfX X) Gn (nfVl C M20 X Vl)) (wK (RD4V4.N4 K P (nfX X) Gn (nfVl C M20 X Vl)))),
    FieldBslBd (RD4V4.model4 P Qd t H Qlen r₁ κ c B K (nfX X) Gn (nfVl C M20 X Vl) ext certEv Ci cap rq R7)
      C.BmaxN

/-! ## 7. Short lemmas on the normal form (sorry-free) -/

section Lemmas

variable {d : ℕ}

/-- The v4 universe does not read `Hc` (definitional). -/
theorem univ4_withHc (K : PhiConst2) (H : ℕ) (Gn : UnivGen d) (t : ℕ) :
    univ4 (withHc K H) Gn t = univ4 K Gn t := rfl

/-- **Membership in the universe of the filtered generator** (v3 `mem_nfUniv` on `univ4`): a record of
`univ4 K (nfGnW K t Gn) t` passes the record filter of `nfGnW` and lies in the universe of `initGn K Gn`. -/
theorem mem_nfUnivW {Gn : UnivGen d} {K : PhiConst2} {t : ℕ} {I : IRec2 d}
    (h : I ∈ univ4 K (nfGnW K t Gn) t) :
    (LocRec4 K I ∧ ∀ J ∈ univ4 K (initGn K Gn) t, Compat K I J) ∧ I ∈ univ4 K (initGn K Gn) t := by
  classical
  unfold univ4 at h
  rw [Finset.mem_filter, Finset.mem_biUnion] at h
  obtain ⟨⟨src, hsrc, hI⟩, hP, hW⟩ := h
  rw [Finset.mem_biUnion] at hI
  obtain ⟨f, hf, hIf⟩ := hI
  simp only [nfGnW, Finset.mem_filter] at hIf
  refine ⟨hIf.2, ?_⟩
  unfold univ4
  rw [Finset.mem_filter, Finset.mem_biUnion]
  refine ⟨⟨src, hsrc, ?_⟩, hP, hW⟩
  rw [Finset.mem_biUnion]
  exact ⟨f, hf, hIf.1⟩

/-- Every record of the v4 universe of the run generator is the run wall (no hypothesis on `g`; the first half
of root `univ4_GnRun`). -/
theorem eq_wallRun_of_mem_univ4 {hd0 : 0 < d} {K : PhiConst2} {t t' : ℕ} {δ : ℕ × ℕ × ℕ} {I : IRec2 d}
    (h : I ∈ univ4 K (GnRun hd0 t δ) t') : I = wallRun hd0 t δ := by
  classical
  unfold univ4 at h
  rcases Finset.mem_biUnion.mp (Finset.mem_filter.mp h).1 with ⟨_, _, hsrc⟩
  rcases Finset.mem_biUnion.mp hsrc with ⟨_, _, hf⟩
  exact Finset.mem_singleton.mp hf

/-- At `t = 0` the normal-form generator meets D6 v4's `Z3Gen` (FIX-4; root `z3Gen_GnRun`). -/
theorem z3Gen_nf (hd0 : 0 < d) (K : PhiConst2) (hg : 1 ≤ K.g) (Gn : UnivGen d) :
    Z3Gen K (nfGn4 hd0 K 0 Gn) hd0 := by
  rw [nfGn4_zero]
  exact z3Gen_GnRun hg

/-- `K.Ok` gives `1 ≤ g` (`PhiConst.Ok`: `6 ≤ g`). -/
theorem one_le_g_of_ok {K : PhiConst2} (hK : K.Ok) : 1 ≤ K.g := by
  have := hK.1.1
  exact le_trans (by norm_num) this

/-- **D-CA1 identity check v4**: under the universe invariants `UnivNF4` (the consumer clauses on `univ4`), the
filtered generator keeps the universe (v3 `univ2_nfGn_eq` on `univ4`; with v3's `nfVl_eq_self` and `vlZ3_pos`
this is the statement "the normal form loses no content" at `t ≥ 1`). -/
theorem univ4_nfGnW_eq {Gn : UnivGen d} {K : PhiConst2} {t : ℕ} (h : UnivNF4 K t Gn) :
    univ4 K (nfGnW K t Gn) t = univ4 K Gn t := by
  classical
  obtain ⟨hinit, huniv⟩ := h
  have hi := ConcreteA.initGn_eq_self hinit
  apply Finset.Subset.antisymm
  · intro I hI
    have := (mem_nfUnivW hI).2
    rwa [hi] at this
  · intro I hI
    have hI0 := hI
    have horig : (nfGnW K t Gn).orig = Gn.orig := by
      show (initGn K Gn).orig = Gn.orig
      rw [hi]
    unfold univ4 at hI ⊢
    rw [Finset.mem_filter, Finset.mem_biUnion] at hI ⊢
    obtain ⟨⟨src, hsrc, hIf⟩, hP, hW⟩ := hI
    rw [Finset.mem_biUnion] at hIf
    obtain ⟨f, hf, hIdec⟩ := hIf
    refine ⟨⟨src, horig ▸ hsrc, ?_⟩, ?_, hW⟩
    · rw [Finset.mem_biUnion]
      refine ⟨f, hf, ?_⟩
      simp only [nfGnW, Finset.mem_filter]
      refine ⟨hIdec, (huniv I hI0).1, ?_⟩
      rw [hi]
      exact (huniv I hI0).2
    · obtain ⟨s, hs, f', hf', hff⟩ := hP
      exact ⟨s, horig ▸ hs, f', hf', hff⟩

end Lemmas

end CritFPTAS.ConcreteA4
