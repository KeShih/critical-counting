import CritFPTAS.ReadoutAsmDefs
import CritFPTAS.SCB26V1Defs
import CritFPTAS.SCLevelsStmts

/-!
# ConcreteD (STOPS-READ-INST): definitions and statement shapes (`ConcreteDDefs`, sorry-free)

Line ConcreteD of `reports/COMP-OWNERS.md` §4.4 (rows D01–D38 except D19, D27, D30, D35); design report
`reports/CONCRETED-design.md`. Only fixed definitions and `Prop`-valued statement shapes; nothing here
asserts anything. Nodes: `ConcreteDNodes.lean`; targets: `ConcreteD.lean`.

## Part R: the readout half (consumer `ReadoutAsm.ConcreteD F tS`, `ReadoutAsmDefs.lean:803`)
* `InstA`, `FamA`: the parts of `ReadoutAsm.Inst`/`ReadoutAsm.Fam` that other owners fix (ConcreteA:
  the D6 bundle, its constants and the degree caps `degU`, `degZ` of `R7`, OWNERS A20; K-BD: `Src`, `rad`).
* `CstD`: the ConcreteD constants (the `Fam` fields of ConcreteD, plus the row-construction constants).
* explicit objects: the RD13/RD14 spin and environment maps `sp13`, `env13`, the laws `μ13`, `μ14`
  (root `SC.Phi.Hid2.spinLaw`), the backbone `bbOf` (root `SCGreen.barePath`), the cap-certified events
  `EGD` (levels.md:55; RD14 `GeoN5Stmt`), the domain `ball 0 rHol` and the law `othLaw = 1` of `R7`;
* A-ROWS (v1, statement review 2026-12-25): a D6 forecast row representation `RowRep` (SC-LEVELS rows) on
  the index `Idx13 d t co nR` of subintervals × offsets × role choices and directional slots, with static
  unit rows `stat` (empty original trees and empty directional cuts, value `1`); the adapter `ofRows` to
  `RD13L.FcData` (forecast differences `p − t_i(ρ_i)`, (N16) parts `rowA`, `rowE`, the maximum-type
  envelopes `W_{s,m} = max_{rows ⊆ [s,s+m)} |fv|` of `readout.md:45`, slot values `B_{jx}`), read at the
  discrete datum `datOf τ` and the atom; its structural spec `RepOK` (the instance hypotheses of
  `SCLevels.LVN17Stmt` on the levels rows `rowsL`, other than the per-level (N15) bound, plus the static-row
  count), and the choice `repD` from the coupling interface `RowsIface`;
* D7-Q and CERT objects `D7Obj` (success predicates, realization `yS, yD, MQ, hitQ, uQ, vQ, scaleQ`, request
  datum `rq`, static events `ES`), chosen from their consumer specification `D7Spec` (`d7D`);
* `instOf`, `famOf`: the concrete instance and family.

## Part S: the SC-STOPS half (consumer: the instance bundle of `SCB26.B26IfaceU7M3Stmt`,
`SCB26V1Defs.lean:108`, root `SCB26.N.target_b26_iface_u7m3`, `SCB26Final.lean:390`)
* `StopsSrc`: the upstream concrete objects of one bare path, status table and (A20) atom (SCSTOPS-design §3.4);
* `sysOf`: the concrete `SCStops.Sys`; ConcreteD derives the caps `R, H, F` (N2, N4), the forecasts `t`, `tr`
  (fcCut on the descendant subtrees, SC-LEVELS `rowT`), the observations `obs`, the clamped levels `ell`,
  `ellR` and the positive gaps; all other fields are the source's;
* `StopsCst` (the 43 constants of `U7M3Stmt`) and `StopsCst.Side` (the side conditions of the consumer);
* `StopsBundle`: the instance bundle of `B26IfaceU7M3Stmt`, verbatim.
* `StopsRed`: a **reduction, not a delivered target** (statement review P1): for an arbitrary source whose
  pass-through facts hold, the bundle at `SyOf`. The delivered stops target needs a concrete source `srcD`
  from the D6 stop rows and ConcreteC's layout (design report §11, round 2).

## Named hypotheses introduced here (LOCAL_WORKFLOW §2.6)
* `AFacts FA tS` — INTERFACE-PENDING (owner ConcreteA): every clause of `ReadoutAsm.ConcreteA` that reads
  neither the model nor a ConcreteD constant, verbatim at `InstOKA` instances, and `1 < rHol`.
* `RowsIface FA tS` — INTERFACE-PENDING coupling, **proposed owner ConcreteA (D6-VALS)**: every instance has a
  D6 forecast row representation satisfying `RepOK` whose envelopes dominate the model's `Wenv`, `Bsl`
  (`WDom`, `BDom`); the rows are not constructed in Lean (no (N2) mark construction exists).
* `PerLevelN15 rc rep` — INTERFACE-PENDING: the per-level (N15) bound of LV-N17 (`hlev` of
  `SCLevels.LVN17Stmt`, verbatim at the levels rows; owner SC-LEVELS LV-N15 at the D6 record,
  `levels.md:227–240`, blocked by T11).
* `ProjU6Side`, `ShortSide`, `WinSide` — INTERFACE-PENDING pass-through facts on the source fields of
  `sysOf` (owners SC-PROJECTION at ConcreteC's layout, SC-SHORTENING, D6 windows); hypotheses of the
  reduction `StopsRed` only.
* `SrcLevels` — INTERFACE-PENDING per-level (N15), (N5), (N9W), (N17) facts at the stop rows of a source
  (owners SC-LEVELS LV-N5, LV-N15, LV-N9W, LV-N17 at the D6 rows); hypotheses of `StopsRed` only.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.ConcreteD

open Finset MeasureTheory CritFPTAS.SC.Phi CritFPTAS.AH
open CritFPTAS.ReadoutAsm (withHc Par Instc Inst Fam)

/-! ## 1. Part R: the family completion -/

/-- **ConcreteA's part of one instance**: the `ReadoutAsm.Inst` fields owned by ConcreteA (D6 bundle,
`ReadoutAsmDefs.lean:562`), and the degree caps of `R7` (OWNERS A20: "`degU`, `degZ` from the D6e cost
caps"). -/
structure InstA {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} (m : ℕ) (K2 : PhiConst2)
    (P : DirectedProblem V d) (t : ℕ) where
  Hc : ℕ
  Tag : Type
  [fTag : Fintype Tag]
  [dTag : DecidableEq Tag]
  X : Hid3.HidIdx3 V d
  Gn : UnivGen d
  Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V
  Ci : RD4L.ImpCoef d m (Hid2.Hid0 X.toV2)
  certEv : Word d t × (Fin t → Fin m) → Hid2.Hid (withHc K2 Hc) X.toV2 → ℕ → ℕ → Prop
  prob : IsProbabilityMeasure (RD4L.muH4 (withHc K2 Hc) P X Gn Vl)
  degU : ℕ
  degZ : ℕ

attribute [instance] InstA.fTag InstA.dTag InstA.prob

/-- **The family fields not owned by ConcreteD** (`ReadoutAsm.Fam`, `ReadoutAsmDefs.lean:618`). -/
structure FamA (d : ℕ) {m : ℕ} (Qd : Quadrature d m) where
  K2 : PhiConst2
  rHol : ℝ
  Wmax : ℝ
  Bmax : ℝ
  CW : ℝ → ℝ
  ηW : ℝ → ℝ
  Cpr : ℝ → ℝ
  CU : ℝ → ℝ
  ε₁ : ℝ → ℝ
  εA : ℝ → ℝ
  Ctag : ℝ → ℝ
  εZ : ℝ → ℝ
  Cside : ℝ → ℝ
  p12 : ℝ → ℕ
  Src : SCB25.KBDSrc
  rad : SCB25.KBDTol → ℝ × ℝ × ℝ
  R₀ : ℕ
  rb₀ : ℕ
  bexp₀ : ℕ → ℕ
  instA : (p : Par) → (x : Instc d) → InstA m K2 x.P x.t

/-- **The row-construction constants** of the D6 forecast rows (the binders of `SCLevels.LVN17Stmt`
fixed before the instance, `SCLevelsStmts.lean:609`): balance `K`, admissibility `Cadm`, prescription
padding `CB`, offset slack `co`, pivot multiplicity `mult`, caps `C₋, C₊`, the (P1) completion constants
`K₂, C₂`, and the (N3) second-estimate family `C₃` at the path cost `Z₃`; the number `nR` of role
choices of a compared forecast (`readout.md:45` "bounded role choices"). -/
structure RowCst where
  K : ℕ
  Cadm : ℕ
  CB : ℕ
  co : ℕ
  nR : ℕ
  mult : ℝ
  Cm : ℕ
  Cp : ℕ
  K₂ : ℕ
  C₂ : ℕ
  Z₃ : SCTransport.PathFam
  C₃ : ℝ → ℝ
  /-- the per-level (N15) prefactor and rate at the D6 rows (`levels.md:240`) -/
  C15 : ℝ
  κ : ℝ

/-- **The D7-Q, CERT and RD14 constants** (`ReadoutAsmDefs.lean:648–663`): the (R10) path cost, charge
constants, geometric and static count constants, the request-length and ball constants, the tube radius,
and the polydisc radii and request exponent. -/
structure D7Cst where
  Z14 : SCTransport.PathFam
  Cs14 : ℕ
  Ch14 : ℕ
  Dn14 : ℕ
  Cg14 : ℝ
  C18 : ℝ
  Creq : ℕ
  Cball : ℕ
  rvFix : ℝ
  ru : ℕ → ℝ
  rz : ℕ → ℝ
  rvv : ℕ → ℝ
  re : ℕ → ℝ
  CQs : ℕ → ℝ → ℝ

/-- **The ConcreteD constants**: the `Fam` fields owned by ConcreteD (`ReadoutAsmDefs.lean:640–663`) and
the D7-Q constants and the row-construction constants. -/
structure CstD where
  Z13 : SCTransport.PathFam
  κ13 : ℝ
  CW13 : ℝ
  CBs13 : ℝ
  Bdum13 : ℝ
  c17 : ℝ → ℝ
  C17 : ℝ → ℝ
  k7 : D7Cst
  rc : RowCst

/-! ## 2. Part R: explicit objects of one instance -/

section Explicit

variable {V : Type} [Fintype V] [DecidableEq V] {d m : ℕ} {K2 : PhiConst2} {P : DirectedProblem V d}
  {t : ℕ}

/-- The per-instance D6 constants. -/
abbrev InstA.K (A : InstA m K2 P t) : PhiConst2 := withHc K2 A.Hc

/-- Φ's hidden data with the (A20) atoms (`RD4LDefs.lean:96`). -/
abbrev HdA (A : InstA m K2 P t) : Type := RD4L.HdT A.K A.X (Tag := A.Tag)

/-- The (A20) atom space of an instance. -/
abbrev AtomA (A : InstA m K2 P t) : Type := A.Tag → Fin (2 * A.K.M20 + 1) × Fin (2 * A.K.M20 + 1)

/-- **The RD13/RD14 environment**: status, trials, continuous data, and the (A20) atom (`RD13LFinal.lean:232`
`rd13_d6_dom`: `St = PhiEnv K X × A`). -/
abbrev St13 (A : InstA m K2 P t) : Type := SCB26.PhiEnv A.K A.X.toV2 × AtomA A

/-- **The operating sample** `σ′` (the redraw, `stops.md:3`, `projection.md:175`). -/
def sp13 (A : InstA m K2 P t) (η : HdA A) : Finset V := Hid2.spinRedraw A.K A.X.toV2 η.1

/-- **The environment map** `η ↦ (phiEnv η, atom)`. -/
def env13 (A : InstA m K2 P t) (η : HdA A) : St13 A := (SCB26.phiEnv A.K A.X.toV2 η.1, η.2)

/-- **The spin law of `σ′`** (`levels.md:3`; root `Hid2.spinLaw`). -/
def μ13 (P : DirectedProblem V d) : Finset V → ℝ := Hid2.spinLaw P

/-- **The conditional spin law of RD14** given the environment (`RD14LDefs.lean:130`). -/
def μ14 (A : InstA m K2 P t) : St13 A → Finset V → ℝ := fun _ => Hid2.spinLaw P

/-- **The backbone of a bare word**: `v_i` the `i`-th vertex of the bare path, oldest first
(`RD14LDefs.lean:243` `bbList v t = (barePath P w).reverse`). -/
def bbOf (P : DirectedProblem V d) (w : Word d t) : ℕ → V :=
  fun i => ((SCGreen.barePath P w).reverse).getD i P.root

open Classical in
/-- **The cap-certified (geometric) certificate events** of a bare word up to radius `Ch·Qlen`
(`levels.md:55`; `packets.md:94, 96`; the event shape of `RD14L.GeoN5Stmt`, `RD14LDefs.lean:240`). -/
def EGD (P : DirectedProblem V d) (Ch Qlen : ℕ) (w : Word d t) : Finset (ℕ × ℕ) :=
  ((range (t + 1)) ×ˢ (range (Ch * Qlen + 1))).filter fun e =>
    Geo3.aMinus P.GS (bbOf P w) e.1 ≤ (e.2 : ℕ∞) ∨ Geo3.aPlus P.GS (bbOf P w) t e.1 ≤ (e.2 : ℕ∞)

/-- Spins as Boolean configurations. -/
def bv (σ : Finset V) : V → Bool := fun u => decide (u ∈ σ)

/-- **The discrete status datum** of the stops and readout data (`stops.md:3` "hidden data fixed"): the status
table, the (Z12) trials and the active set `𝒜(u)` of the cube (`projection.md:96–98`; the set that drives the
redraw, `SCB26V1Defs.lean:62`). -/
abbrev StopsDat (K : PhiConst2) (X : Hid2.HidIdx V d) : Type :=
  (X.St → Bool) × Hid2.Z12Om K X × Finset V

/-- The status datum of an environment. -/
def datOf (P : DirectedProblem V d) (K : PhiConst2) (X : Hid2.HidIdx V d) (τ : SCB26.PhiEnv K X) :
    StopsDat K X :=
  (τ.1, τ.2.1, Hid2.act P K.hProm τ.2.2.1)

end Explicit

/-! ## 3. Part R: A-ROWS, the D6 forecast rows and the adapter to `FcData` -/

/-- **The row index of the readout forecasts** (v1): window rows `(s₀, h, o, ρ)` — subinterval `[s₀, s₀+h)`,
offset `o`, role choice `ρ < nR` (`readout.md:45` "possible subintervals and offsets … bounded role
choices", `levels.md:255`) — and directional slot rows `(j, x)` (`readout.md:72`). -/
abbrev Idx13 (d t co nR : ℕ) : Type :=
  (Fin (t + 1) × Fin (t + 2) × Fin (t + 2 + co) × Fin nR) ⊕ (Fin (t + 1) × Fin d)

namespace Idx13

variable {d t co nR : ℕ}

/-- Start time of a row. -/
def st : Idx13 d t co nR → ℕ
  | .inl p => p.1
  | .inr p => p.1

/-- Length of a row (`0` on directional slots, `levels.md:253`). -/
def len : Idx13 d t co nR → ℕ
  | .inl p => p.2.1
  | .inr _ => 0

/-- Offset of a row (`0` on directional slots; `levels.md:255`). -/
def off : Idx13 d t co nR → ℕ
  | .inl p => p.2.2.1
  | .inr _ => 0

/-- A window row is a nonempty subinterval of `[0, t+1)` with offset `o < h + c_o` (`levels.md:255`). -/
def valid : Idx13 d t co nR → Prop
  | .inl p => 1 ≤ (p.2.1 : ℕ) ∧ (p.1 : ℕ) + p.2.1 ≤ t + 1 ∧ (p.2.2.1 : ℕ) < p.2.1 + co
  | .inr _ => True

end Idx13

/-- **A D6 forecast row representation** of one bare word and discrete datum (A-ROWS, RD13-design §5, §9.1):
an SC-LEVELS row system on the readout index, the first retained level `ℓ_i`, the short-window flag
(`levels.md:246`), and the static flag: a compared forecast with an empty original tree (`stops.md:3`) or an
empty directional cut (`R* = 0`, `readout.md:72` "dummies and empty cuts") is a static unit row of value `1`. -/
structure RowRep (V : Type) (d t co nR : ℕ) where
  F : SCLevels.LvRows V d (Idx13 d t co nR)
  ell : Idx13 d t co nR → (V → Bool) → ℕ
  short : Idx13 d t co nR → Bool
  stat : Idx13 d t co nR → Bool

section Rows

variable {V : Type} [Fintype V] [DecidableEq V] {d t co nR : ℕ} (P : DirectedProblem V d) (Cm Cp : ℕ)

/-- A row without levels (short window or static unit row): `R = 0`, `A = E = 0`, `B = fv`. -/
def RowRep.flat (rp : RowRep V d t co nR) (i : Idx13 d t co nR) : Bool := rp.stat i || rp.short i

/-- The first retained level, clamped to `R_i` (`ℓ_i ≤ R_i`, `levels.md:242`; the clamp is the identity on
the true `ℓ`). -/
def ellC (rp : RowRep V d t co nR) (i : Idx13 d t co nR) (σb : V → Bool) : ℕ :=
  min (rp.ell i σb) (rp.F.R i)

/-- `ρ_i = min(R_i, H_i, F_i)` at the backbone of `w` (`levels.md:51`; root `Geo3.rhoN4`). -/
def rhoR (w : Word d t) (rp : RowRep V d t co nR) (i : Idx13 d t co nR) : ℕ :=
  Geo3.rhoN4 P.GS (bbOf P w) (rp.F.R i) Cm Cp t (rp.F.pos i)

/-- **The forecast difference** `p − t_i(ρ_i)` at the operating sample (`levels.md:244`); the static value `1`
on static unit rows (`stops.md:3`; RD13-design §9.1). -/
def fvR (w : Word d t) (rp : RowRep V d t co nR) (σ : Finset V) (i : Idx13 d t co nR) : ℝ :=
  if rp.stat i then 1
  else SCStops.pD d - SCLevels.rowT P.GS (bbOf P w) rp.F i (rhoR P Cm Cp w rp i) (bv σ)

/-- **`B_i`** on long rows (`p − t_i(ℓ_i)`), **`J_i = p − t_i(ρ_i)`** on short window rows, the static value on
static rows (`levels.md:242, 246`). -/
def bvR (w : Word d t) (rp : RowRep V d t co nR) (σ : Finset V) (i : Idx13 d t co nR) : ℝ :=
  if rp.flat i then fvR P Cm Cp w rp σ i
  else SCStops.pD d - SCLevels.rowT P.GS (bbOf P w) rp.F i (ellC rp i (bv σ)) (bv σ)

/-- **`A_i(r)`** of (N16) (`levels.md:223`; SC-LEVELS `rowA`), zero on rows without levels. -/
def aR (w : Word d t) (rp : RowRep V d t co nR) (σ : Finset V) (i : Idx13 d t co nR) (r : ℕ) : ℝ :=
  if rp.flat i then 0 else SCLevels.rowA P.GS (bbOf P w) Cm rp.F r (ellC rp) i (bv σ)

/-- **`E_i(r)`** of (N16) (`levels.md:224`; SC-LEVELS `rowE`), zero on rows without levels. -/
def eR (w : Word d t) (rp : RowRep V d t co nR) (σ : Finset V) (i : Idx13 d t co nR) (r : ℕ) : ℝ :=
  if rp.flat i then 0 else SCLevels.rowE P.GS (bbOf P w) t Cm Cp rp.F r i (bv σ)

open Classical in
/-- The valid rows. -/
def rowsV (d t co nR : ℕ) : Finset (Idx13 d t co nR) := univ.filter Idx13.valid

open Classical in
/-- **The levels rows**: the valid rows that are not static (the row system of `SCLevels.LVN17Stmt`). -/
def rowsL (rp : RowRep V d t co nR) : Finset (Idx13 d t co nR) :=
  (rowsV d t co nR).filter (fun i => rp.stat i = false)

open Classical in
/-- **The forecast envelope** `W_{s,m} = max |fv|` over the compared forecasts of the subintervals and offsets
inside `[s, s+m)`, zero if there are none (`readout.md:45` "the maximum absolute static side forecast used for
possible subintervals and offsets of this interval starting at `s`, with zero for missing alternatives"). -/
def wR (w : Word d t) (rp : RowRep V d t co nR) (σ : Finset V) (s m' : ℕ) : ℝ :=
  (((rowsV d t co nR).filter (fun i => s ≤ i.st ∧ i.st + i.len ≤ s + m')).sup
    (fun i => Real.toNNReal |fvR P Cm Cp w rp σ i|) : NNReal)

/-- **The static directional slot value** `B_{jx}` = the forecast difference of the directional row, the static
value `1` on an empty directional cut (`readout.md:72`: "`B_{jx}` denotes the forecast difference alone";
"the static price of dummies and empty cuts"). -/
def bsR (w : Word d t) (rp : RowRep V d t co nR) (σ : Finset V) (j : ℕ) (x : Fin d) : ℂ :=
  if h : j < t + 1 then ((fvR P Cm Cp w rp σ (.inr (⟨j, h⟩, x)) : ℝ) : ℂ) else 0

end Rows

section OfRows

variable {V : Type} [Fintype V] [DecidableEq V] {d m : ℕ} {K2 : PhiConst2} {P : DirectedProblem V d}
  {t : ℕ}

/-- **The row representation read at an environment**: at the discrete datum `datOf τ.1` (status, trials,
`𝒜(u)`) and the atom `τ.2`, as the stops data (statement review P6). -/
def repAt (A : InstA m K2 P t) {co nR : ℕ}
    (rep : Word d t → StopsDat A.K A.X.toV2 → AtomA A → RowRep V d t co nR) (w : Word d t)
    (τ : St13 A) : RowRep V d t co nR :=
  rep w (datOf P A.K A.X.toV2 τ.1) τ.2

/-- **The RD13 forecast data of an instance** from its row representations (adapter A-ROWS). -/
def ofRows (A : InstA m K2 P t) (Cm Cp : ℕ) {co nR : ℕ}
    (rep : Word d t → StopsDat A.K A.X.toV2 → AtomA A → RowRep V d t co nR) :
    RD13L.FcData d t (Finset V) (St13 A) (Idx13 d t co nR) where
  rows _ _ := rowsV d t co nR
  st _ _ i := i.st
  len _ _ i := i.len
  R w τ i := if (repAt A rep w τ).flat i then 0 else (repAt A rep w τ).F.R i
  fv w σ τ i := fvR P Cm Cp w (repAt A rep w τ) σ i
  Bv w σ τ i := bvR P Cm Cp w (repAt A rep w τ) σ i
  A w σ τ i r := aR P Cm w (repAt A rep w τ) σ i r
  E w σ τ i r := eR P Cm Cp w (repAt A rep w τ) σ i r
  W w σ τ s m' := wR P Cm Cp w (repAt A rep w τ) σ s m'
  Bs w σ τ j x := bsR P Cm Cp w (repAt A rep w τ) σ j x

/-- **The structural spec of a row representation** (the instance hypotheses of `SCLevels.LVN17Stmt`,
`SCLevelsStmts.lean:621–645`, on the levels rows `rowsL`, except the per-level (N15) bound `PerLevelN15`):
every levels row is a levels row (`RowOK`, `g = 1`) with prescription the slot root, bounded pivot
multiplicity per window, the (N3) second estimate (`levels.md:37`), (P1) completion at the actual caps
(`levels.md:253`, `cuts.md:22`); and the **static-row price**: per length and offset the number of static unit
rows is at most the (N3) price (`stops.md:3` "charged to its terminal weight in (P1)"; `readout.md:72`). -/
def RepOK (rc : RowCst) (w : Word d t) (rp : RowRep V d t rc.co rc.nR) : Prop :=
  (∀ i ∈ rowsL rp, SCLevels.RowOK P.GS d (bbOf P w) t rc.K rc.Cadm rc.CB 1 rp.F i) ∧
  (∀ i ∈ rowsL rp, rp.F.y i = []) ∧
  (∀ m₁ o₁ p, ∑ i ∈ (rowsL rp).filter (fun i => i.len = m₁ ∧ i.off = o₁),
    Probe3LEVELS.ind (rp.F.pos i = p) ≤ rc.mult) ∧
  (∀ η : ℝ, 0 < η → ∀ m₁ o₁ : ℕ,
    ∑ i ∈ (rowsL rp).filter (fun i => i.len = m₁ ∧ i.off = o₁), rp.F.W i ≤
      rc.C₃ η * Real.exp (η * m₁) * rc.Z₃ V P.GS (SCLevels.bbList (bbOf P w) t)) ∧
  (∀ η : ℝ, 0 < η → ∀ m₁ o₁ : ℕ,
    ((((rowsV d t rc.co rc.nR).filter
        (fun i => rp.stat i = true ∧ i.len = m₁ ∧ i.off = o₁)).card : ℕ) : ℝ) ≤
      rc.C₃ η * Real.exp (η * m₁) * rc.Z₃ V P.GS (SCLevels.bbList (bbOf P w) t)) ∧
  (∀ i ∈ rowsL rp, ([] : SCLevels.Wd d) ∈ (SCLevels.treeP (rp.F.T i) (rp.F.y i) (rp.F.pm i)
      (Geo3.rhoN4 P.GS (bbOf P w) (rp.F.R i) rc.Cm rc.Cp t (rp.F.pos i))).S →
    ∃ Tc : SCCutsPre.Cut V d,
      SCCutsPre.IsAdmCut P.GS d P.GS rc.K₂ rc.C₂ (rp.F.x i) none
        (SCTransport.rIdx d (SCLevels.vAct P.GS (bbOf P w) t rc.Cm rc.Cp rp.F i))
        (SCLevels.vAct P.GS (bbOf P w) t rc.Cm rc.Cp rp.F i) Tc ∧
      SCCutsPre.CutEq d (SCCutsPre.fwdPart d Tc (bbOf P w (rp.F.pos i)))
        (SCLevels.treeP (rp.F.T i) (rp.F.y i) (rp.F.pm i)
          (Geo3.rhoN4 P.GS (bbOf P w) (rp.F.R i) rc.Cm rc.Cp t (rp.F.pos i))))

/-- **The per-level (N15) bound at the D6 rows** — INTERFACE-PENDING (the hypothesis `hlev` of
`SCLevels.LVN17Stmt`, `SCLevelsStmts.lean:646`, verbatim at the long levels rows of `rp`; owner SC-LEVELS LV-N15
at the D6 record, `levels.md:227–240`, blocked by T11), with rate `κ` and prefactor `C15`. -/
def PerLevelN15 (C15 κ : ℝ) (w : Word d t) {co nR : ℕ} (rp : RowRep V d t co nR) (Cm Cp : ℕ) : Prop :=
  ∀ ν : (V → Bool) → ℝ, (∀ σ, 0 ≤ ν σ) → ∑ σ, ν σ = 1 →
    (∀ σ, SCCutsPre.muC P.GS d σ = 0 → ν σ = 0) → ∀ (m₁ o₁ r : ℕ),
    ∑ σ, ν σ * ∑ i ∈ (rowsL rp).filter (fun i => i.len = m₁ ∧ i.off = o₁ ∧ rp.short i = false),
        (SCLevels.rowA P.GS (bbOf P w) Cm rp.F r (ellC rp) i σ ^ 2 +
          |SCLevels.rowE P.GS (bbOf P w) t Cm Cp rp.F r i σ|) ≤
      C15 * Real.exp (-κ * r) *
        (SCLevels.zN5 P.GS d (SCLevels.bbList (bbOf P w) t) + SCProb.kl ν (SCCutsPre.muC P.GS d))

/-- **The model of an instance** at the D7 data `rq`, `R7` (`RD4L.model4`, `RD4LDefs.lean:318`, at
`ext := SC.KID.extFull`, `cap := cutL Ccap n s`, as `ReadoutAsm.Fam.model`, `ReadoutAsmDefs.lean:677`). -/
def modelA {Qd : Quadrature d m} (A : InstA m K2 P t) (p : Par) (Dp : V → ℝ) (n : ℕ) (s T : ℝ)
    (rq : Word d t → (Fin t → Fin m) → HdA A →
      RD4L.ReqDatum (Finset (RD4L.PcT A.K P A.X A.Gn A.Vl) × Finset (RD4L.NmT A.K P A.X A.Gn A.Vl))
        t (cutL p.CQ n s) d)
    (R7 : RD4L.D7Rest m P t (cutL p.CH n s) (cutL p.CQ n s) p.r₁ p.κ p.c p.B (Hid2.Hid0 A.X.toV2) (HdA A)
      (RD4L.NmT A.K P A.X A.Gn A.Vl) (wK (RD4L.N4 A.K P A.X A.Gn A.Vl))) :
    RDModel2 P Qd t (cutL p.CH n s) (cutL p.CQ n s) p.r₁ p.κ p.c p.B :=
  RD4L.model4 P Qd t (cutL p.CH n s) (cutL p.CQ n s) p.r₁ p.κ p.c p.B A.K A.X A.Gn A.Vl
    (SC.KID.extFull P Dp p.rb p.bexp n T t) A.certEv A.Ci (cutL p.Ccap n s) rq R7

/-- **The envelope coupling** (`stops.md:3`; RD13-design §9 item 1): the model's true envelopes and slot
values are dominated by those of the row representation (`RD13L.FcData.WDom`, `BDom`). -/
def EnvDom {Qd : Quadrature d m} (A : InstA m K2 P t) (p : Par) (Dp : V → ℝ) (n : ℕ) (s T : ℝ)
    (Cm Cp : ℕ) {co nR : ℕ} (rep : Word d t → StopsDat A.K A.X.toV2 → AtomA A → RowRep V d t co nR) :
    Prop :=
  ∀ (rq : Word d t → (Fin t → Fin m) → HdA A →
      RD4L.ReqDatum (Finset (RD4L.PcT A.K P A.X A.Gn A.Vl) × Finset (RD4L.NmT A.K P A.X A.Gn A.Vl))
        t (cutL p.CQ n s) d)
    (R7 : RD4L.D7Rest m P t (cutL p.CH n s) (cutL p.CQ n s) p.r₁ p.κ p.c p.B (Hid2.Hid0 A.X.toV2) (HdA A)
      (RD4L.NmT A.K P A.X A.Gn A.Vl) (wK (RD4L.N4 A.K P A.X A.Gn A.Vl))),
    (ofRows A Cm Cp rep).WDom P (sp13 A) (env13 A) (modelA (Qd := Qd) A p Dp n s T rq R7).Wenv ∧
    (ofRows A Cm Cp rep).BDom P (sp13 A) (env13 A) (modelA (Qd := Qd) A p Dp n s T rq R7).Bsl

/-- The default row representation (empty cuts at the root; used only when `RowsIface` fails). -/
def RowRep.default (P : DirectedProblem V d) {co nR : ℕ} : RowRep V d t co nR where
  F := ⟨fun _ => 0, fun _ => ⟨∅, ∅, fun _ => P.root⟩, fun _ => [], fun _ => 1, fun _ _ _ => false⟩
  ell := fun _ _ => 0
  short := fun _ => true
  stat := fun _ => false

end OfRows

/-! ## 4. Part R: D7-Q and CERT objects -/

section D7

variable {V : Type} [Fintype V] [DecidableEq V] {d m : ℕ} {K2 : PhiConst2} {P : DirectedProblem V d}
  {t : ℕ}

/-- The readout hidden type of an instance (`AHRDModel.lean:168`, `Oth = Unit`). -/
abbrev RHA (A : InstA m K2 P t) (H : ℕ) : Type :=
  RHidT t H (wK (RD4L.N4 A.K P A.X A.Gn A.Vl)) 2 (RD4L.NmT A.K P A.X A.Gn A.Vl) Unit

/-- **The D7-Q and CERT data of one instance** (`packets.md:7–29, 44, 94–100`; D37, D38, D31–D34, D36):
success predicates, the realization of `S`, `D`, `Q` on `readTable`, the request datum, and the static
(N18) certificate events. -/
structure D7Obj (A : InstA m K2 P t) (H Qlen r₁ : ℕ) (κ c : ℚ) (B : ℕ) where
  succP : Hid2.Hid0 A.X.toV2 → RHA A H → List (Letter d × Fin m) → Fin (4 + 4) →
    List (Fin (d + 2)) → Prop
  yS : HdA A → (V × MoveType V d → Fin m) → RHA A H → (Fin 6 → ℂ) →
    LocalScalar V d (readTable P H κ c B Qlen r₁).k ℂ
  yD : HdA A → (V × MoveType V d → Fin m) → RHA A H → (Fin 6 → ℂ) →
    LocalScalar V d (readTable P H κ c B Qlen r₁).k ℂ
  EQ : Type
  [nEQ : NormedAddCommGroup EQ]
  [iEQ : InnerProductSpace ℂ EQ]
  uQ : EQ
  vQ : EQ
  MQ : HdA A → (V × MoveType V d → Fin m) → RHA A H → (Fin 6 → ℂ) →
    LabMatsK ℂ V d (readTable P H κ c B Qlen r₁).k (readLabKernel P H κ c B Qlen r₁).Lab EQ
  hitQ : HdA A → (V × MoveType V d → Fin m) → RHA A H →
    LabHitPred V d (readTable P H κ c B Qlen r₁).k (readLabKernel P H κ c B Qlen r₁).Lab
  scaleQ : ℝ
  rq : Word d t → (Fin t → Fin m) → HdA A →
    RD4L.ReqDatum (Finset (RD4L.PcT A.K P A.X A.Gn A.Vl) × Finset (RD4L.NmT A.K P A.X A.Gn A.Vl)) t Qlen d
  ES : Word d t → Finset V → St13 A → Finset (ℕ × ℕ)

attribute [instance] D7Obj.nEQ D7Obj.iEQ

/-- **`R7` of an instance** from the D7 data: degree caps from ConcreteA (`A.degU`, `A.degZ`), domain
`ball 0 rHol` (`RDHyps2.hol`), the trivial register law on `Oth = Unit` (`RDHyps2.oth`). -/
def R7Of (A : InstA m K2 P t) (rHol : ℝ) {H Qlen r₁ : ℕ} {κ c : ℚ} {B : ℕ}
    (o : D7Obj A H Qlen r₁ κ c B) :
    RD4L.D7Rest m P t H Qlen r₁ κ c B (Hid2.Hid0 A.X.toV2) (HdA A) (RD4L.NmT A.K P A.X A.Gn A.Vl)
      (wK (RD4L.N4 A.K P A.X A.Gn A.Vl)) where
  degU := A.degU
  degZ := A.degZ
  dom := Metric.ball 0 rHol
  Oth := Unit
  othLaw := fun _ => 1
  succP := o.succP
  yS := o.yS
  yD := o.yD
  EQ := o.EQ
  uQ := o.uQ
  vQ := o.vQ
  MQ := o.MQ
  hitQ := o.hitQ
  scaleQ := o.scaleQ

/-- The default D7 data (no successes, zero realization, no requests, no static events). -/
def D7Obj.default (A : InstA m K2 P t) (H Qlen r₁ : ℕ) (κ c : ℚ) (B : ℕ) : D7Obj A H Qlen r₁ κ c B where
  succP := fun _ _ _ _ _ => False
  yS := fun _ _ _ _ => fun _ _ _ _ _ => 0
  yD := fun _ _ _ _ => fun _ _ _ _ _ => 0
  EQ := ℂ
  uQ := 0
  vQ := 0
  MQ := fun _ _ _ _ => fun _ _ _ _ _ _ => 0
  hitQ := fun _ _ _ => fun _ _ _ _ _ _ => false
  scaleQ := 0
  rq := fun _ _ _ => ⟨fun _ => none, fun _ _ _ => none⟩
  ES := fun _ _ _ => ∅

variable {Qd : Quadrature d m}

/-- **The D7-Q and CERT specification of an instance** (the clauses of `ReadoutAsm.ConcreteD` that read
the D7 data, `ReadoutAsmDefs.lean:818–823, 836`): `ReqDatumOK`, the realization fields `normQ`, `realSD`,
`realQ`, measurability, and the success/charge/static-count inputs of (R10). -/
def D7Spec (A : InstA m K2 P t) (rHol : ℝ) (CD : D7Cst) (p : Par) (Dp : V → ℝ) (n : ℕ) (s T : ℝ)
    (o : D7Obj A (cutL p.CH n s) (cutL p.CQ n s) p.r₁ p.κ p.c p.B) : Prop :=
  (∀ w ρ η, RD4L.ReqDatumOK (cutL p.Ccap n s) (RD4L.iss4 P t A.K A.X A.Gn A.Vl A.certEv w ρ η)
    (RD4L.auxCl P t A.K A.X A.Gn A.Vl) (o.rq w ρ η)) ∧
  ReadoutAsm.FieldNormQ (modelA (Qd := Qd) A p Dp n s T o.rq (R7Of A rHol o)) CD.ru CD.rz CD.rvv CD.re
    CD.CQs p.Ccap n s ∧
  ReadoutAsm.FieldRealSD (modelA (Qd := Qd) A p Dp n s T o.rq (R7Of A rHol o)) p.ξ CD.ru CD.rz CD.rvv CD.re ∧
  ReadoutAsm.FieldRealQ (modelA (Qd := Qd) A p Dp n s T o.rq (R7Of A rHol o)) CD.ru CD.rz CD.rvv CD.re ∧
  ReadoutAsm.FieldMeasRest (modelA (Qd := Qd) A p Dp n s T o.rq (R7Of A rHol o)) p.ξ ∧
  RD14L.SuccMeas ((modelA (Qd := Qd) A p Dp n s T o.rq (R7Of A rHol o)).base.toReqSys p.ξ) ∧
  RD14L.SuccCharge ((modelA (Qd := Qd) A p Dp n s T o.rq (R7Of A rHol o)).base.toReqSys p.ξ) P
    CD.Cs14 CD.Ch14 CD.Dn14 (sp13 A) (env13 A) (EGD P CD.Ch14 (cutL p.CQ n s)) o.ES ∧
  RD14L.StatN18 P (Probe2A5.zWord P CD.Z14) CD.C18 (μ14 A) o.ES ∧
  RD14L.StatMeas (sp13 A) (env13 A) o.ES

open Classical in
/-- **The D7 data of an instance**: a choice of data satisfying `D7Spec` (default if none exists; node
`d7_exists`). -/
def d7D (A : InstA m K2 P t) (rHol : ℝ) (CD : D7Cst) (p : Par) (Dp : V → ℝ) (n : ℕ) (s T : ℝ) :
    D7Obj A (cutL p.CH n s) (cutL p.CQ n s) p.r₁ p.κ p.c p.B :=
  if h : ∃ o, D7Spec (Qd := Qd) A rHol CD p Dp n s T o then h.choose else D7Obj.default A _ _ _ _ _ _

end D7

/-! ## 5. Part R: the concrete instance and family -/

section Fam

variable {d m : ℕ} {Qd : Quadrature d m}

/-- **The CD-independent instance clauses** (`ReadoutAsm.InstOK` without `ParAdm`, `ReadoutAsmDefs.lean:700`). -/
def InstOKA (FA : FamA d Qd) (tS : ℕ) (p : Par) (x : Instc d) : Prop :=
  FA.R₀ ≤ p.R ∧ FA.rb₀ ≤ p.rb ∧ FA.bexp₀ p.rb ≤ p.bexp ∧ 0 < p.ε ∧
    0 < x.s ∧ x.s < 1 / 2 ∧ x.P.S.card ≤ x.n ∧ admCard (Fintype.card x.V) x.n ∧
    x.P.DampSandwich x.Dr x.n ∧ 0 ≤ x.T ∧ tS ≤ x.t

/-- **`ParAdm` at the D7 constants** (`ReadoutAsm.ParAdm`, `ReadoutAsmDefs.lean:683`, with `Creq`, `Cball` of
`k`): the only clause of `InstOK` that reads the ConcreteD constants. -/
def ParAdmD (FA : FamA d Qd) (k : D7Cst) (p : Par) : Prop :=
  0 < p.ξ ∧ p.ξ < 1 ∧ (0 < p.κ ∧ p.κ < 1) ∧ (0 < p.c ∧ p.c * ((d : ℚ) + 1) * p.κ ≤ (d : ℚ) * (1 - p.κ)) ∧
    2 * (d + 2) ≤ p.B ∧ 0 ≤ p.CH ∧ (k.Creq : ℝ) * p.CH ≤ p.CQ ∧
    ((FA.K2.Caux : ℝ) + 1) * p.CH ≤ p.Ccap ∧ p.rb + 2 + k.Cball ≤ p.r₁

/-- **The spec of the D6 forecast rows of an instance** at the row constants `rc`: structural spec at every
bare-simple word, discrete datum and atom, the per-level (N15) bound, and the envelope coupling. -/
def RepSpec (FA : FamA d Qd) (rc : RowCst) (p : Par) (x : Instc d)
    (rep : Word d x.t → StopsDat (FA.instA p x).K (FA.instA p x).X.toV2 → AtomA (FA.instA p x) →
      RowRep x.V d x.t rc.co rc.nR) : Prop :=
  (∀ w, (x.P.bareRun w).isSome → ∀ dat a, RepOK (P := x.P) rc w (rep w dat a)) ∧
  (∀ w, (x.P.bareRun w).isSome → ∀ dat a,
    PerLevelN15 (P := x.P) rc.C15 rc.κ w (rep w dat a) rc.Cm rc.Cp) ∧
  EnvDom (Qd := Qd) (FA.instA p x) p x.Dr x.n x.s x.T rc.Cm rc.Cp rep

/-- **The coupling interface** — INTERFACE-PENDING, proposed owner ConcreteA (D6-VALS builds `WenvP`/`BslP` as
the source's envelopes and slot values of its D6 rows, `readout.md:45, 72`; `stops.md:3`): the
row-construction constants are fixed before the instance (`1 ≤ c_o`: directional rows have offset `0`); every
instance has a D6 forecast row representation with the structural spec whose envelopes dominate the model's. -/
def RowsIface (FA : FamA d Qd) (tS : ℕ) : Prop :=
  ∃ rc : RowCst, 3 ≤ rc.Cm ∧ 3 ≤ rc.Cp ∧ SCTransport.IsPathCost d rc.Z₃ ∧ 0 ≤ rc.mult ∧ 0 < rc.C15 ∧
    0 < rc.κ ∧ 1 ≤ rc.co ∧
    ∀ (p : Par) (x : Instc d), InstOKA FA tS p x →
      ∃ rep : Word d x.t → StopsDat (FA.instA p x).K (FA.instA p x).X.toV2 → AtomA (FA.instA p x) →
        RowRep x.V d x.t rc.co rc.nR, RepSpec FA rc p x rep

open Classical in
/-- **The D6 forecast rows of an instance**: a choice of representation satisfying the coupling at the
row constants `rc` (default if none). -/
def repD (FA : FamA d Qd) (rc : RowCst) (p : Par) (x : Instc d) :
    Word d x.t → StopsDat (FA.instA p x).K (FA.instA p x).X.toV2 → AtomA (FA.instA p x) →
      RowRep x.V d x.t rc.co rc.nR :=
  if h : ∃ rep : Word d x.t → StopsDat (FA.instA p x).K (FA.instA p x).X.toV2 → AtomA (FA.instA p x) →
      RowRep x.V d x.t rc.co rc.nR, RepSpec FA rc p x rep then h.choose
  else fun _ _ _ => RowRep.default x.P

/-- **The concrete instance** (`ReadoutAsm.Inst`, `ReadoutAsmDefs.lean:562`): ConcreteA's part, the D7
data `d7D`, the RD13 data (`Sp = Finset V`, `St = PhiEnv × atom`, `μ = spinLaw`, `σ′`, forecast data
`ofRows (repD …)`), and the RD14 data (same maps, events `EGD`, `ES`). -/
def instOf (FA : FamA d Qd) (CD : CstD) (p : Par) (x : Instc d) :
    Inst m FA.K2 x.P x.t (cutL p.CH x.n x.s) (cutL p.CQ x.n x.s) p.r₁ p.κ p.c p.B where
  Hc := (FA.instA p x).Hc
  Tag := (FA.instA p x).Tag
  X := (FA.instA p x).X
  Gn := (FA.instA p x).Gn
  Vl := (FA.instA p x).Vl
  Ci := (FA.instA p x).Ci
  certEv := (FA.instA p x).certEv
  rq := (d7D (Qd := Qd) (FA.instA p x) FA.rHol CD.k7 p x.Dr x.n x.s x.T).rq
  R7 := R7Of (FA.instA p x) FA.rHol (d7D (Qd := Qd) (FA.instA p x) FA.rHol CD.k7 p x.Dr x.n x.s x.T)
  prob := (FA.instA p x).prob
  Sp13 := Finset x.V
  St13 := St13 (FA.instA p x)
  ι13 := Idx13 d x.t CD.rc.co CD.rc.nR
  μ13 := μ13 x.P
  sp13 := sp13 (FA.instA p x)
  env13 := env13 (FA.instA p x)
  D13 := ofRows (FA.instA p x) CD.rc.Cm CD.rc.Cp (repD (Qd := Qd) FA CD.rc p x)
  Sp14 := Finset x.V
  St14 := St13 (FA.instA p x)
  σ14 := sp13 (FA.instA p x)
  τ14 := env13 (FA.instA p x)
  μ14 := μ14 (FA.instA p x)
  EG := EGD x.P CD.k7.Ch14 (cutL p.CQ x.n x.s)
  ES := (d7D (Qd := Qd) (FA.instA p x) FA.rHol CD.k7 p x.Dr x.n x.s x.T).ES

/-- **The concrete family** (`ReadoutAsm.Fam`, `ReadoutAsmDefs.lean:618`). -/
def famOf (FA : FamA d Qd) (CD : CstD) : Fam d Qd where
  K2 := FA.K2
  rHol := FA.rHol
  Wmax := FA.Wmax
  Bmax := FA.Bmax
  CW := FA.CW
  ηW := FA.ηW
  Cpr := FA.Cpr
  CU := FA.CU
  ε₁ := FA.ε₁
  εA := FA.εA
  Ctag := FA.Ctag
  εZ := FA.εZ
  Cside := FA.Cside
  p12 := FA.p12
  Src := FA.Src
  rad := FA.rad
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
  R₀ := FA.R₀
  rb₀ := FA.rb₀
  bexp₀ := FA.bexp₀
  inst := instOf FA CD

/-- **The ConcreteA facts at one instance** — every per-instance clause of `ReadoutAsm.ConcreteA`
(`ReadoutAsmDefs.lean:747–785`) that reads neither the model nor a ConcreteD constant, verbatim and in that order
(statement review P5). Excluded, with reason: `RepAll`, `FieldFore`, `FieldEnvBd`, `FieldBslBd` (stated on the model,
hence syntactically on `rq`, `R7`), `Phi3DegBound` (reads the ConcreteD constant `rvFix`). -/
def AFactsAt (FA : FamA d Qd) (p : Par) (x : Instc d) : Prop :=
  (∀ a, 1 ≤ Hid2.ℓA (FA.instA p x).X.toV2 a) ∧
  cutL p.CH x.n x.s ≤ (FA.instA p x).Hc ∧
  RD4L.UnivLocal (FA.instA p x).K (FA.instA p x).Gn x.t ∧
  RD4L.ImpStatic (FA.instA p x).K x.P (FA.instA p x).X (FA.instA p x).Gn (FA.instA p x).Vl ∧
  (∃ M : ℝ, RD4L.ValsHol (FA.instA p x).K x.P (FA.instA p x).X (FA.instA p x).Gn (FA.instA p x).Vl
    FA.rHol M) ∧
  RD4L.ValsBdd x.P (FA.instA p x).X (FA.instA p x).Vl ∧
  RD4L.ValsMeas4 x.P (FA.instA p x).X (FA.instA p x).Vl ∧
  RD4L.ImpSplitOK (FA.instA p x).K x.P (FA.instA p x).X (FA.instA p x).Gn (FA.instA p x).Vl
    (FA.instA p x).Ci ∧
  RD4L.ImpFacLocal (FA.instA p x).K x.P (FA.instA p x).X (FA.instA p x).Gn (FA.instA p x).Vl ∧
  ReadoutAsm.CiPCent (FA.instA p x).K x.P (FA.instA p x).X (FA.instA p x).Gn (FA.instA p x).Vl
    (cutL p.CH x.n x.s) Qd (FA.instA p x).Ci ∧
  RD12L.BridgeRD4.RecHom x.P x.t (FA.instA p x).K (FA.instA p x).X (FA.instA p x).Gn (FA.instA p x).Vl ∧
  (∀ (w : Word d x.t) (ρ : Fin x.t → Fin m), x.P.live w →
    SC.KID.CpolyDegBound x.P Qd p.R (FA.instA p x).degU w ρ) ∧
  (∀ (w : Word d x.t) (ρ' : Fin x.t → Fin m), (x.P.bareRun w).isSome = true →
    SC.KID.Z12CodeAtBare FA.K2 x.P (FA.instA p x).X.toV2 ((FA.instA p x).Vl.toVals2 x.P.G) (w, ρ')
      (univ2 FA.K2 (FA.instA p x).Gn x.t)) ∧
  (∀ (w : Word d x.t) (ρ' : Fin x.t → Fin m) (u : Fin 3 → ℂ) (z v : ℂ), Integrable (fun η =>
    ∑ a : (SC.KID.mkIn3Pi FA.K2 x.P (FA.instA p x).X (FA.instA p x).Gn (FA.instA p x).Vl
        (SCB25.piBare x.P)).toIn2.A20H FA.K2,
      ((SC.KID.mkIn3Pi FA.K2 x.P (FA.instA p x).X (FA.instA p x).Gn (FA.instA p x).Vl
        (SCB25.piBare x.P)).toIn2.a20Law FA.K2 a : ℂ) *
        MvPolynomial.aeval (PhiIn.evalAt u z v)
          ((SC.KID.mkIn3Pi FA.K2 x.P (FA.instA p x).X (FA.instA p x).Gn (FA.instA p x).Vl
            (SCB25.piBare x.P)).phiPoly FA.K2 x.t (w, ρ') η a v))
    ((FA.instA p x).X.muPhi3 FA.K2 x.P)) ∧
  ReadoutAsm.CertVanish4 (FA.instA p x).K x.P (FA.instA p x).X (FA.instA p x).Gn (FA.instA p x).Vl
    (FA.instA p x).certEv ∧
  (∀ src ∈ (FA.instA p x).Gn.orig, InitOK FA.K2.g FA.K2.c1WL src)

/-- **The ConcreteA facts ConcreteD reads** — INTERFACE-PENDING (owner ConcreteA): `K₂.Ok`, the holomorphy
radius beyond the tube `1 < rHol` (COMP-READOUTASM risk 3; met by ConcreteA's normal form `rHolN`), and
`AFactsAt` at every `InstOKA` instance (ConcreteA's `InstOKR`). -/
def AFacts (FA : FamA d Qd) (tS : ℕ) : Prop :=
  FA.K2.Ok ∧ 1 < FA.rHol ∧ ∀ (p : Par) (x : Instc d), InstOKA FA tS p x → AFactsAt FA p x

/-- **The readout target of ConcreteD** (consumer `ReadoutAsm.h_read`, binder `hD`, `ReadoutAsm.lean`): the
statement form. -/
def ReadoutTgt (d : ℕ) (Qd : Quadrature d m) : Prop :=
  ∀ (FA : FamA d Qd) (tS : ℕ), 1 ≤ tS → AFacts FA tS → RowsIface FA tS →
    ∃ CD : CstD, ReadoutAsm.ConcreteD (famOf FA CD) tS

/-- `ParAdm` of the concrete family is `ParAdmD` (definitional). -/
theorem parAdm_famOf (FA : FamA d Qd) (CD : CstD) (p : Par) :
    ReadoutAsm.ParAdm (famOf FA CD) p ↔ ParAdmD FA CD.k7 p := Iff.rfl

/-- `InstOK` of the concrete family splits into `InstOKA` and `ParAdmD`. -/
theorem instOK_famOf {FA : FamA d Qd} {CD : CstD} {tS : ℕ} {p : Par} {x : Instc d}
    (h : ReadoutAsm.InstOK (famOf FA CD) tS p x) : InstOKA FA tS p x ∧ ParAdmD FA CD.k7 p := by
  obtain ⟨a, b, c, e, f, g1, g2, g3, g4, g5, g6, g7⟩ := h
  exact ⟨⟨a, b, c, e, g1, g2, g3, g4, g5, g6, g7⟩, f⟩

/-- The chosen D6 rows satisfy their spec when some representation does. -/
theorem repD_spec {FA : FamA d Qd} {rc : RowCst} {p : Par} {x : Instc d}
    (h : ∃ rep : Word d x.t → StopsDat (FA.instA p x).K (FA.instA p x).X.toV2 → AtomA (FA.instA p x) →
      RowRep x.V d x.t rc.co rc.nR, RepSpec FA rc p x rep) : RepSpec FA rc p x (repD FA rc p x) := by
  unfold repD
  rw [dif_pos h]
  exact h.choose_spec

end Fam

section Glue7

variable {V : Type} [Fintype V] [DecidableEq V] {d m : ℕ} {K2 : PhiConst2} {P : DirectedProblem V d}
  {t : ℕ} {Qd : Quadrature d m}

/-- The chosen D7 data satisfy their spec when some data do. -/
theorem d7D_spec {A : InstA m K2 P t} {rHol : ℝ} {k : D7Cst} {p : Par} {Dp : V → ℝ} {n : ℕ} {s T : ℝ}
    (h : ∃ o, D7Spec (Qd := Qd) A rHol k p Dp n s T o) :
    D7Spec (Qd := Qd) A rHol k p Dp n s T (d7D (Qd := Qd) A rHol k p Dp n s T) := by
  unfold d7D
  rw [dif_pos h]
  exact h.choose_spec

end Glue7

/-! ## 6. Part S: the SC-STOPS system of one bare path, status table and atom -/

/-- **The upstream objects of the stops data** (SCSTOPS-design §3.4): the stop rows (an SC-LEVELS row
system of the slots, with first retained levels), the label coefficients and their forecast-input forms
(SC-PROJECTION (K3)/(K6), SC-SHORTENING (Z6)), the successor scalars (K4CASES, `SC.Proj.k4U`), the (Z10)
scalars, (Z2) `b*`, empty-pin terms, and the D6 window keys. Data only. -/
structure StopsSrc (V : Type) (d : ℕ) where
  ι : Type
  Λ : Type
  Ex : Type
  Pv : Type
  Kw : Type
  [fι : Fintype ι]
  [dι : DecidableEq ι]
  [fΛ : Fintype Λ]
  [fEx : Fintype Ex]
  [nEx : Nonempty Ex]
  [fPv : Fintype Pv]
  [dPv : DecidableEq Pv]
  [fKw : Fintype Kw]
  [dKw : DecidableEq Kw]
  /-- the stop rows: slot `i` at pivot `pos i`, its original cut, `W_i`, status table (`levels.md` §2) -/
  rows : SCLevels.LvRows V d ι
  /-- the first retained level `ℓ_{ig}` on the operating sample (`stops.md:19`), before clamping -/
  ellRaw : ι → ℕ → (V → Bool) → ℕ
  /-- the (N16) first retained level `ℓ_i`, before clamping -/
  ellRRaw : ι → (V → Bool) → ℕ
  slot : Λ → ι
  m : Λ → ℕ
  A : Λ → ℕ → Finset V × Finset V → ℝ
  Φ : Λ → Finset V × Finset V → (ι × SCLevels.Wd d → ℝ) → ℝ
  gapsRaw : ι → Finset ℕ
  U : ι → ℕ → ℕ → Finset V × Finset V → Ex → ℝ
  Ψ : ι → ℕ → Finset V × Finset V → Ex → (ι × SCLevels.Wd d → ℝ) → ℝ
  J : ι → ℕ → Finset (ι × SCLevels.Wd d)
  mW : ι → ℕ
  short : ι → Bool
  scal : ι → Finset V × Finset V → ℝ
  bstar : ι → ℝ
  extra : ι → ℝ
  piv : ι → Pv
  win : ι → Kw
  spanK : Kw → ℕ

attribute [instance] StopsSrc.fι StopsSrc.dι StopsSrc.fΛ StopsSrc.fEx StopsSrc.nEx StopsSrc.fPv
  StopsSrc.dPv StopsSrc.fKw StopsSrc.dKw

section Sys

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
  (v : ℕ → V) (N Cm Cp M Nst : ℕ)

/-- The vacant predecessor of a descendant `y` of slot `i` (the pivot for the slot root, the tree parent
otherwise; SC-LEVELS `LvRows.apre`). -/
def apreY {ι' : Type} (F : SCLevels.LvRows V d ι') (i : ι') (y : SCLevels.Wd d) : V :=
  if y = [] then v (F.pos i) else (F.T i).lab y.dropLast

open Classical in
/-- **The concrete stops data** (`SCStops.Sys`, `SCStopsDefs.lean:47`) of a source, on the spin pair
`(σ, σ′)`: caps `R_i = ⌈log_d(1/W_i)⌉`, `H_i = Geo3.capHi`, `F_i = Geo3.capFi` (N2, N4); forecasts
`t_y(r)` on the redraw (`stops.md:3, 15`; `fcCut` on the promoted subtree below `y` at cap `r`); row
forecasts `t_i(r)` (SC-LEVELS `rowT`); observations `obs i g` = descendants with `|y| ≤ g` of the slot's
original cut (`stops.md:12`); the levels clamped to `min(N_g, R_i) ≤ ℓ_{ig} ≤ R_i` and `ℓ_i ≤ R_i`
(WB-stops F3; the identity on the true levels); the positive gaps (`projection.md:66`); every other field
is the source's. -/
def sysOf (src : StopsSrc V d) :
    SCStops.Sys (Finset V × Finset V) src.ι src.Λ (src.ι × SCLevels.Wd d) src.Ex src.Pv src.Kw where
  R i := src.rows.R i
  H i := Geo3.capHi G v Cm (src.rows.pos i)
  F i := Geo3.capFi G v Cp N (src.rows.pos i)
  ell i g σ := max (min (SCStops.Ng M Nst g) (src.rows.R i)) (min (src.ellRaw i g (bv σ.2)) (src.rows.R i))
  obs i g := (((src.rows.T i).S).filter (fun y => y.length ≤ g)).image (fun y => (i, y))
  t y r σ := SCLevels.fcCut G d (apreY v src.rows y.1 y.2)
    (SCLevels.treeP (src.rows.T y.1) y.2 (src.rows.pm y.1) r) (bv σ.2)
  slot := src.slot
  m := src.m
  A := src.A
  Φ := src.Φ
  gaps i := (src.gapsRaw i).filter (fun g => 1 ≤ g)
  U := src.U
  Ψ := src.Ψ
  J := src.J
  tr i r σ := SCLevels.rowT G v src.rows i r (bv σ.2)
  ellR i σ := min (src.ellRRaw i (bv σ.2)) (src.rows.R i)
  mW := src.mW
  short := src.short
  scal := src.scal
  bstar := src.bstar
  extra := src.extra
  piv := src.piv
  win := src.win
  spanK := src.spanK

end Sys

/-- **The 43 constants of the SC-STOPS export** (the binders of `SCStops.U7M3Stmt`, `SCStopsDefs.lean:615`,
and of `SCB26.B26IfaceU7M3Stmt`, `SCB26V1Defs.lean:108`, in that order). -/
structure StopsCst where
  CB : ℕ
  M : ℕ
  Nst : ℕ
  A0 : ℕ
  M1 : ℕ
  Ce : ℝ
  eps : ℝ
  β : ℝ
  κ : ℝ
  κ₁ : ℝ
  lo : ℝ
  hi : ℝ
  Cobs : ℝ
  Cg : ℝ
  bp : ℝ
  C5 : ℝ
  C15 : ℝ
  κN : ℝ
  CK : ℝ
  α : ℝ
  ω : ℝ
  CJ : ℝ
  b : ℝ
  Crho : ℝ
  C9 : ℝ
  c1 : ℝ
  c2 : ℝ
  Kw : ℝ
  Cb : ℝ
  δW : ℝ
  δ' : ℝ
  ε' : ℝ
  κ'' : ℝ
  κ' : ℝ
  c17 : ℝ
  C17 : ℝ
  CZ2 : ℝ
  Cx : ℝ
  ηx : ℝ
  Kmult : ℕ
  c0 : ℕ

/-- **The side conditions of the consumer** (`SCB26V1Defs.lean:115–123`, verbatim at the fields). -/
def StopsCst.Side (d : ℕ) (c : StopsCst) : Prop :=
  1 ≤ c.M ∧ 0 ≤ c.β ∧ 0 < c.κ ∧ 2 * c.κ < c.κ₁ ∧ c.κ₁ < c.κN / 4 ∧ 0 ≤ c.Cg ∧ 4 * c.Cg ≤ c.M * c.κN ∧
  0 ≤ c.Cobs ∧ c.bp * c.M < c.β ∧ 0 ≤ c.C5 ∧ 0 ≤ c.C15 ∧
  2 ≤ d ∧ 1 ≤ c.A0 ∧ c.A0 ≤ c.M ∧ 1 ≤ c.M1 ∧ 0 ≤ c.eps ∧ 0 ≤ c.CK ∧ c.CK ≤ c.Ce ∧
  (1 - c.α * (1 - c.ω)) * Real.log d ≤ c.eps ∧ 0 ≤ c.b ∧
  c.b * c.A0 + 2 * c.eps < 2 * Real.log d ∧ c.b * c.M / c.M1 + 2 * c.eps < 2 * Real.log d ∧
  c.b < c.c1 ∧ 0 < c.c2 ∧ 2 * c.eps / c.A0 < min (c.c1 - c.b) c.c2 ∧ 0 ≤ c.Crho ∧ 0 ≤ c.CJ ∧ 0 ≤ c.C9 ∧
  1 ≤ c.Kw ∧ 0 ≤ c.Cb ∧ 0 ≤ c.δW ∧ 2 * c.δW < c.κ'' ∧ c.κ'' ≤ c.κ' ∧ 0 < c.δ' ∧ c.δ' ≤ c.ε' ∧
  0 < c.c17 ∧ 0 ≤ c.C17 ∧ 0 ≤ c.CZ2 ∧ 0 ≤ c.Cx ∧ 0 ≤ c.ηx ∧ c.ηx < c.δ'

section Bundle

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}

/-- **The concrete stops family** of one problem: at a bare word `w`, environment `τ` and atom `a`, the
system of the source at `(w, datOf τ, a)`, on the backbone of `w` with `N = t`, caps `C₋, C₊`. -/
def SyOf (P : DirectedProblem V d) {t : ℕ} (K : PhiConst2) (X : Hid2.HidIdx V d) {A20 : Type}
    (Cm Cp M Nst : ℕ) (src : Word d t → StopsDat K X → A20 → StopsSrc V d)
    (w : Word d t) (τ : SCB26.PhiEnv K X) (a : A20) :
    SCStops.Sys (Finset V × Finset V) (src w (datOf P K X τ) a).ι (src w (datOf P K X τ) a).Λ
      ((src w (datOf P K X τ) a).ι × SCLevels.Wd d) (src w (datOf P K X τ) a).Ex
      (src w (datOf P K X τ) a).Pv (src w (datOf P K X τ) a).Kw :=
  sysOf P.GS (bbOf P w) t Cm Cp M Nst (src w (datOf P K X τ) a)

/-- **The instance bundle of `SCB26.B26IfaceU7M3Stmt`** (`SCB26V1Defs.lean:134–145`), verbatim at the
constants `c` and a family `Sy`. -/
def StopsBundle (c : StopsCst) (P : DirectedProblem V d) {t : ℕ} (K : PhiConst2) (X : Hid2.HidIdx V d)
    (Zfam : SCTransport.PathFam) {A20 : Type}
    (ι Λ Y Ex P' K' : Word d t → SCB26.PhiEnv K X → A20 → Type)
    [∀ w τ a, Fintype (ι w τ a)] [∀ w τ a, Fintype (Λ w τ a)]
    [∀ w τ a, Fintype (Ex w τ a)] [∀ w τ a, Nonempty (Ex w τ a)]
    [∀ w τ a, Fintype (P' w τ a)] [∀ w τ a, Fintype (K' w τ a)]
    [∀ w τ a, DecidableEq (Y w τ a)] [∀ w τ a, DecidableEq (P' w τ a)]
    [∀ w τ a, DecidableEq (K' w τ a)]
    (Sy : ∀ w τ a, SCStops.Sys (Finset V × Finset V) (ι w τ a) (Λ w τ a) (Y w τ a)
      (Ex w τ a) (P' w τ a) (K' w τ a)) : Prop :=
  ∀ w, (P.bareRun w).isSome → ∀ τ a,
    (Sy w τ a).U6In d c.A0 c.Ce c.eps c.lo c.hi ∧
    (∀ k, (Sy w τ a).U3In c.CB c.M c.Nst c.Cobs c.Cg c.bp c.C5 c.C15 c.κN
      (univ.filter (fun i => (Sy w τ a).win i = k)) (SCB26.jointLaw2 K P X τ)
      (Probe2A5.zWord P Zfam w)) ∧
    (∀ k, (Sy w τ a).U5In d c.A0 c.M c.Nst c.M1 c.CK c.α c.ω c.CJ c.b c.Crho c.C9 c.c1 c.c2 c.C15 c.Cg c.κN
      (univ.filter (fun i => (Sy w τ a).win i = k)) (SCB26.jointLaw2 K P X τ)
      (Probe2A5.zWord P Zfam w)) ∧
    (Sy w τ a).M3In d c.Cb c.Kmult c.c0 ∧
    (Sy w τ a).U7In d (SCB26.jointLaw2 K P X τ) c.ε' c.κ' c.c17 c.C17 c.CZ2 c.Cx c.ηx (Probe2A5.zWord P Zfam w)
      (Probe2A5.biasBare P w)

/-- **The measurability binder of `SCB26.B26IfaceU7M3Stmt`** (`SCB26V1Defs.lean:146–148`) at a score
rate `κU`. -/
def StopsMeas (c : StopsCst) (κU : ℝ) (P : DirectedProblem V d) {t : ℕ} (K : PhiConst2) (X : Hid2.HidIdx V d)
    (Zfam : SCTransport.PathFam) {A20 : Type}
    (ι Λ Y Ex P' K' : Word d t → SCB26.PhiEnv K X → A20 → Type)
    [∀ w τ a, Fintype (ι w τ a)] [∀ w τ a, Fintype (Λ w τ a)]
    [∀ w τ a, Fintype (Ex w τ a)] [∀ w τ a, Nonempty (Ex w τ a)]
    (Sy : ∀ w τ a, SCStops.Sys (Finset V × Finset V) (ι w τ a) (Λ w τ a) (Y w τ a)
      (Ex w τ a) (P' w τ a) (K' w τ a)) : Prop :=
  ∀ w a, Measurable (fun η : SC.Phi.Hid2.Hid K X =>
    (Sy w (SCB26.phiEnv K X η) a).EU d c.CB c.M c.Nst c.β c.κ c.κ₁ κU c.δ' c.ε' c.κ''
      (Probe2A5.zWord P Zfam w) (Probe2A5.biasBare P w) (SCB26.spinPair K X η))

/-- **The pass-through facts of the SC-PROJECTION side** (U6) and (K5) — INTERFACE-PENDING (owner
SC-PROJECTION `k4U`, `k5` at ConcreteC's layout, `projection.md:68–76`; `stops.md:61–73`): they read only the
source fields `gaps, U, Ψ, J` and the forecasts. -/
def ProjU6Side (c : StopsCst) {ι Λ Y Ex P' K' : Type} [DecidableEq Y]
    (S : SCStops.Sys (Finset V × Finset V) ι Λ Y Ex P' K') : Prop :=
  S.U6In d c.A0 c.Ce c.eps c.lo c.hi ∧ S.K5Bd d c.CK c.α c.ω ∧ S.JCard c.CJ

/-- **The pass-through facts of the SC-SHORTENING side** — INTERFACE-PENDING (owners SC-SHORTENING (Z10),
(Z2); SC-LEVELS (N3)/transport `V₀` for the empty-pin terms; `stops.md:87, 96`). -/
def ShortSide (c : StopsCst) {ι Λ Y Ex P' K' : Type} [Fintype ι] [DecidableEq K']
    (S : SCStops.Sys (Finset V × Finset V) ι Λ Y Ex P' K') (Z : ℝ) : Prop :=
  S.Z10Scal d c.Cb ∧ S.Z2Iface c.CZ2 Z ∧ S.ExtraIface c.Cx c.ηx Z

/-- **The pass-through facts of the D6 window keys** — INTERFACE-PENDING (owner D6 windows, ConcreteA;
`stops.md:96`, `levels.md:27, 255`). -/
def WinSide (c : StopsCst) {ι Λ Y Ex P' K' : Type} [Fintype ι] [Fintype K'] [DecidableEq P']
    [DecidableEq K'] (S : SCStops.Sys (Finset V × Finset V) ι Λ Y Ex P' K') : Prop :=
  S.SpanLe c.c0 ∧ S.MultBd c.Kmult ∧ S.OffCount c.c0

/-- **The levels facts at the stop rows of a source** — INTERFACE-PENDING (owners SC-LEVELS LV-N5, LV-N15,
LV-N9W, LV-N17 at the D6 rows, `levels.md:55, 215–251`; bridges from `SCLevels.LVN5Stmt`, `LVN15Stmt`,
`LVN9WStmt`, `LVN17Stmt` are nodes of ConcreteD round 2), in the SC-STOPS form at the law `μ`. -/
def SrcLevels (c : StopsCst) {ι Λ Y Ex P' K' : Type} [Fintype ι] [DecidableEq Y] [DecidableEq K']
    (S : SCStops.Sys (Finset V × Finset V) ι Λ Y Ex P' K') (μ : Finset V × Finset V → ℝ) (Z Yb : ℝ) :
    Prop :=
  (∀ k, S.FCount (univ.filter (fun i => S.win i = k)) c.bp c.C5 Z) ∧
  (∀ k, S.N15Iface c.M c.Nst (univ.filter (fun i => S.win i = k)) S.obs μ c.C15 c.Cg c.κN Z) ∧
  (∀ k, S.RhoCount (univ.filter (fun i => S.win i = k)) c.b c.Crho Z) ∧
  (∀ k, S.N9pIface d c.A0 c.M c.Nst c.M1 (univ.filter (fun i => S.win i = k)) μ c.C9 c.c1 c.c2) ∧
  (∀ k, S.N15Iface c.M c.Nst (univ.filter (fun i => S.win i = k)) S.presU5 μ c.C15 c.Cg c.κN Z) ∧
  S.N17Iface d μ c.ε' c.κ' c.c17 c.C17 Z Yb

/-- **The constant thresholds of the derived observation count** (`ObsCard`, `stops.md:42` "the `e^{Cg}`
factors"): `|{y : |y| ≤ g}| ≤ (d+1)^{g+1} = (d+1) e^{g log(d+1)}`. -/
def StopsCst.Thr (d : ℕ) (c : StopsCst) : Prop := ((d : ℝ) + 1) ≤ c.Cobs ∧ Real.log ((d : ℝ) + 1) ≤ c.Cg

/-- **The SC-STOPS reduction of ConcreteD — not a delivered target** (statement review P1; consumer shape: the
bundle and measurability binders of `SCB26.B26IfaceU7M3Stmt`, `SCB26V1Defs.lean:134–148`): for every constant
tuple satisfying the consumer's side conditions and every instance and **arbitrary** source family whose
pass-through and levels facts hold, the family `SyOf` satisfies the bundle and the measurability binder. It
discharges only the structural predicates of `sysOf` (TUnit, TrUnit, ObsCard, EllOK, EllROK, GapsPos) and
measurability; the 18 pass-through conjuncts are hypotheses. The delivered target needs a concrete source
(design report §11, round 2). -/
def StopsRed (d : ℕ) : Prop :=
  ∀ (c : StopsCst), StopsCst.Side d c → StopsCst.Thr d c → ∀ (κU : ℝ) (Cm Cp : ℕ),
  ∀ {V : Type} [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (t : ℕ) (K : PhiConst2), K.Ok →
  ∀ (X : SC.Phi.Hid2.HidIdx V d), (∀ a, 1 ≤ SC.Phi.Hid2.ℓA X a) →
  ∀ (Zfam : SCTransport.PathFam) {A20 : Type} (src : Word d t → StopsDat K X → A20 → StopsSrc V d),
    (∀ w, (P.bareRun w).isSome → ∀ τ a,
      ProjU6Side (d := d) c (SyOf P K X Cm Cp c.M c.Nst src w τ a) ∧
      ShortSide (d := d) c (SyOf P K X Cm Cp c.M c.Nst src w τ a) (Probe2A5.zWord P Zfam w) ∧
      WinSide c (SyOf P K X Cm Cp c.M c.Nst src w τ a) ∧
      SrcLevels (d := d) c (SyOf P K X Cm Cp c.M c.Nst src w τ a) (SCB26.jointLaw2 K P X τ)
        (Probe2A5.zWord P Zfam w) (Probe2A5.biasBare P w)) →
    StopsBundle c P K X Zfam (fun w τ a => (src w (datOf P K X τ) a).ι) (fun w τ a => (src w (datOf P K X τ) a).Λ)
        (fun w τ a => (src w (datOf P K X τ) a).ι × SCLevels.Wd d) (fun w τ a => (src w (datOf P K X τ) a).Ex)
        (fun w τ a => (src w (datOf P K X τ) a).Pv) (fun w τ a => (src w (datOf P K X τ) a).Kw)
        (SyOf P K X Cm Cp c.M c.Nst src) ∧
      StopsMeas c κU P K X Zfam (fun w τ a => (src w (datOf P K X τ) a).ι) (fun w τ a => (src w (datOf P K X τ) a).Λ)
        (fun w τ a => (src w (datOf P K X τ) a).ι × SCLevels.Wd d) (fun w τ a => (src w (datOf P K X τ) a).Ex)
        (fun w τ a => (src w (datOf P K X τ) a).Pv) (fun w τ a => (src w (datOf P K X τ) a).Kw)
        (SyOf P K X Cm Cp c.M c.Nst src)

end Bundle

/-! ## 7. Node statement shapes (constants before inputs; LOCAL_WORKFLOW §2) -/

/-- Node `mu13_sub` (RD13 `μ` clauses; `levels.md:3`): the D6 spin law is a sub-probability law. -/
def Mu13SubStmt (d : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d),
    (∀ σ, 0 ≤ μ13 P σ) ∧ ∑ σ, μ13 P σ ≤ 1

/-- Node `redraw_inst` (D27; `readout.md:5`, `d6phi3Final.lean` `redraw_law_given_status`): `σ′ ∼ μ`
independently of the environment under the model's hidden law. -/
def RedrawInstStmt (d : ℕ) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] {m : ℕ} {K2 : PhiConst2} {P : DirectedProblem V d} {t : ℕ}
    (A : InstA m K2 P t), K2.Ok → (∀ a, 1 ≤ Hid2.ℓA A.X.toV2 a) →
    RD13L.RedrawDisint (RD4L.muH4 A.K P A.X A.Gn A.Vl) (μ13 P) (sp13 A) (env13 A)

/-- Node `dom_inst` (`RDHyps2.hol`; COMP-READOUTASM risk 3): the disc `ball 0 r` contains the tube of
radius `rv` when `rv + 1 < r`. -/
def DomInstStmt : Prop :=
  ∀ (r rv : ℝ), 0 < rv → rv + 1 < r →
    IsOpen (Metric.ball (0 : ℂ) r) ∧ InterpLog.tube rv ⊆ Metric.ball (0 : ℂ) r ∧
      Metric.ball (0 : ℂ) r ⊆ Metric.ball 0 r

/-- Node `oth_inst` (`RDHyps2.oth`, `AHRDv2Model.lean:311`): the register law `1` on `Unit`. -/
def OthInstStmt (d : ℕ) {m : ℕ} (Qd : Quadrature d m) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] {K2 : PhiConst2} {P : DirectedProblem V d} {t : ℕ}
    (A : InstA m K2 P t) (rHol : ℝ) (p : Par) (Dp : V → ℝ) (n : ℕ) (s T : ℝ)
    (o : D7Obj A (cutL p.CH n s) (cutL p.CQ n s) p.r₁ p.κ p.c p.B),
    ReadoutAsm.FieldOth (modelA (Qd := Qd) A p Dp n s T o.rq (R7Of A rHol o))

/-- Node `hlaw_inst` (D30, `R10Inputs.hlaw`; `packets.md:15`; root `hLaw_nonneg`, `hLaw_sum`): the readout
hidden law is a sub-probability for `0 ≤ ξ ≤ 1`. -/
def HlawInstStmt (d : ℕ) {m : ℕ} (Qd : Quadrature d m) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] {K2 : PhiConst2} {P : DirectedProblem V d} {t : ℕ}
    (A : InstA m K2 P t) (rHol : ℝ) (p : Par) (Dp : V → ℝ) (n : ℕ) (s T : ℝ)
    (o : D7Obj A (cutL p.CH n s) (cutL p.CQ n s) p.r₁ p.κ p.c p.B), 0 ≤ p.ξ → p.ξ ≤ 1 →
    (∀ h, 0 ≤ ((modelA (Qd := Qd) A p Dp n s T o.rq (R7Of A rHol o)).base.toReqSys p.ξ).hLaw h) ∧
      ∑ h, ((modelA (Qd := Qd) A p Dp n s T o.rq (R7Of A rHol o)).base.toReqSys p.ξ).hLaw h ≤ 1

/-- Node `spin14_inst` (D35; `levels.md:3`; root `RD14L.rd14_spinDisint_d6`): the RD14 spin law and its
disintegration at the model's hidden law. -/
def Spin14InstStmt (d : ℕ) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] {m : ℕ} {K2 : PhiConst2} {P : DirectedProblem V d} {t : ℕ}
    (A : InstA m K2 P t), K2.Ok → (∀ a, 1 ≤ Hid2.ℓA A.X.toV2 a) →
    RD14L.SpinLawProb (μ14 A) ∧
      RD14L.SpinDisint (RD4L.muH4 A.K P A.X A.Gn A.Vl) (sp13 A) (env13 A) (μ14 A)

/-- Node `bb_backbone` (`levels.md:26`; `RD14LDefs.lean:242`): the bare path of a bare-simple word is a
levels backbone, and `bbList` lists it oldest first. -/
def BbBackboneStmt (d : ℕ) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (P : DirectedProblem V d) {t : ℕ} (w : Word d t),
    (P.bareRun w).isSome → SCLevels.IsBackbone P.GS (bbOf P w) t ∧
      SCLevels.bbList (bbOf P w) t = (SCGreen.barePath P w).reverse

/-- Node `geo_inst` (D33, the (N5) kind; `levels.md:55`, `packets.md:94, 96`; root `RD14L.rd14_geo_n5`): the
cap-certified events have `GeoCount` at every path cost dominating `zN5`. -/
def GeoInstStmt (d : ℕ) : Prop :=
  SCLevels.LVN5Stmt d →
  ∃ Cg : ℝ, 0 ≤ Cg ∧ ∀ {V : Type} [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (t Ch Qlen : ℕ)
    (Z : SCTransport.PathFam),
    (∀ (V' : Type) [Fintype V'] [DecidableEq V'] (G : SimpleGraph V') [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ L : List V', SCB26.zN5Fam d V' G L ≤ Z V' G L) →
    RD14L.GeoCount P (Probe2A5.zWord P Z (t := t)) Cg (EGD P Ch Qlen)

/-- Node `n16_rows` (D22; `levels.md:242–244`; root `Probe3LEVELS.n16_telescope`): the row forecast data
telescope, `|E| ≤ 1`. -/
def N16RowsStmt (d : ℕ) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] {m : ℕ} {K2 : PhiConst2} {P : DirectedProblem V d} {t : ℕ}
    (A : InstA m K2 P t) (Cm Cp co nR : ℕ)
    (rep : Word d t → StopsDat A.K A.X.toV2 → AtomA A → RowRep V d t co nR),
    (ofRows A Cm Cp rep).N16 P

/-- Node `wcover_rows` (D23; `readout.md:45`): the maximum-type envelope is covered by the subinterval forecasts,
at a constant `C_W` fixed before the instance. -/
def WCoverRowsStmt (d : ℕ) : Prop :=
  ∃ CW : ℝ, 0 < CW ∧
  ∀ {V : Type} [Fintype V] [DecidableEq V] {m : ℕ} {K2 : PhiConst2} {P : DirectedProblem V d} {t : ℕ}
    (A : InstA m K2 P t) (Cm Cp co nR : ℕ)
    (rep : Word d t → StopsDat A.K A.X.toV2 → AtomA A → RowRep V d t co nR),
    (ofRows A Cm Cp rep).WCover P CW

/-- Node `bcover_rows` (D24; `readout.md:72`): the slot values are covered by the directional rows (static unit
rows on empty cuts included), at constants `C`, `B` fixed before the instance. -/
def BCoverRowsStmt (d : ℕ) : Prop :=
  ∃ CBs Bdum : ℝ, 0 < CBs ∧ 0 ≤ Bdum ∧
  ∀ {V : Type} [Fintype V] [DecidableEq V] {m : ℕ} {K2 : PhiConst2} {P : DirectedProblem V d} {t : ℕ}
    (A : InstA m K2 P t) (Cm Cp co nR : ℕ)
    (rep : Word d t → StopsDat A.K A.X.toV2 → AtomA A → RowRep V d t co nR)
    (Zw : Word d t → ℝ), (ofRows A Cm Cp rep).BCover P CBs Bdum Zw

/-- Node `meas_rows` (D29; RD13 measurability): the forecast data read at `(σ′, env)` are measurable (they
depend on the discrete coordinates `σ′`, `datOf`, atom only; `K₂.Ok` makes `𝒜(u)` measurable). -/
def MeasRowsStmt (d : ℕ) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] {m : ℕ} {K2 : PhiConst2} {P : DirectedProblem V d} {t : ℕ}
    (A : InstA m K2 P t), K2.Ok → ∀ (Cm Cp co nR : ℕ)
    (rep : Word d t → StopsDat A.K A.X.toV2 → AtomA A → RowRep V d t co nR),
    (∀ w s' m', Measurable (fun η => (ofRows A Cm Cp rep).W w (sp13 A η) (env13 A η) s' m')) ∧
    (∀ w j x', Measurable (fun η => (ofRows A Cm Cp rep).Bs w (sp13 A η) (env13 A η) j x'))

/-- Node `n17_rows` (D28; `levels.md:249–255`; adapters A-ROWS, A-LAW, A-Z, A-BIAS of RD13-design §5): (N17)
in the R3 form for the row forecast data, from LV-N17 per window class on the levels rows `rowsL`, the static-row
price of `RepOK` for the static rows, and Hölder across classes. -/
def N17RowsStmt (d : ℕ) : Prop :=
  SCLevels.LVN17Stmt d →
  ∀ (rc : RowCst), 3 ≤ rc.Cm → 3 ≤ rc.Cp → SCTransport.IsPathCost d rc.Z₃ → 0 ≤ rc.mult →
    0 < rc.C15 → 0 < rc.κ → 1 ≤ rc.co →
  ∃ (Z : SCTransport.PathFam) (κ' : ℝ) (c17 C17 : ℝ → ℝ), SCTransport.IsPathCost d Z ∧
    (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ L : List V, SCB26.zN5Fam d V G L ≤ Z V G L) ∧
    0 < κ' ∧ (∀ b, 0 < b → 0 < c17 b) ∧ (∀ b, 0 < b → 0 ≤ C17 b) ∧
    ∀ {V : Type} [Fintype V] [DecidableEq V] {m : ℕ} {K2 : PhiConst2} {P : DirectedProblem V d} {t : ℕ}
      (A : InstA m K2 P t)
      (rep : Word d t → StopsDat A.K A.X.toV2 → AtomA A → RowRep V d t rc.co rc.nR),
      (∀ w, (P.bareRun w).isSome → ∀ dat a, RepOK (P := P) rc w (rep w dat a)) →
      (∀ w, (P.bareRun w).isSome → ∀ dat a,
        PerLevelN15 (P := P) rc.C15 rc.κ w (rep w dat a) rc.Cm rc.Cp) →
      Probe2A5.N17R3 P t (fun _ => μ13 P) (Probe2A5.zWord P Z) ((ofRows A rc.Cm rc.Cp rep).score κ')
        c17 C17

/-- Node `d7_exists` (D31, D32, D34, D36–D38; `packets.md:7–29, 44, 94–100`, `readout.md:43, 131`): constants
first, then at every admissible instance D7-Q and CERT data with the realization, request and charge
specification. COMPOSITE (to be split after ConcreteA freezes the bundle). -/
def D7ExistsStmt (d : ℕ) {m : ℕ} (Qd : Quadrature d m) : Prop :=
  ∀ (FA : FamA d Qd) (tS : ℕ), 1 ≤ tS → AFacts FA tS →
  ∀ (Z14 : SCTransport.PathFam), SCTransport.IsPathCost d Z14 → ∀ (Cg14 rvF : ℝ),
  ∃ (Cs Ch Dn : ℕ) (C18 : ℝ) (Creq Cball : ℕ) (ru rz rvv re : ℕ → ℝ) (CQs : ℕ → ℝ → ℝ),
    0 ≤ C18 ∧ (∀ B, 0 < ru B ∧ 0 < rz B ∧ rz B ≤ 1 ∧ 0 < rvv B ∧ 0 < re B) ∧ (∀ B C, 0 ≤ CQs B C) ∧
    ∀ (p : Par) (x : Instc d), InstOKA FA tS p x →
      ParAdmD FA ⟨Z14, Cs, Ch, Dn, Cg14, C18, Creq, Cball, rvF, ru, rz, rvv, re, CQs⟩ p →
      ∃ o, D7Spec (Qd := Qd) (FA.instA p x) FA.rHol
        ⟨Z14, Cs, Ch, Dn, Cg14, C18, Creq, Cball, rvF, ru, rz, rvv, re, CQs⟩ p x.Dr x.n x.s x.T o

/-- Node `tunit_sys` (`stops.md:15`): the descendant forecasts are probabilities. -/
def TUnitSysStmt (d : ℕ) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : ℕ → V)
    (N Cm Cp M Nst : ℕ) (src : StopsSrc V d), (sysOf G v N Cm Cp M Nst src).TUnit

/-- Node `trunit_sys` (`levels.md:242`): the row forecasts are probabilities. -/
def TrUnitSysStmt (d : ℕ) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : ℕ → V)
    (N Cm Cp M Nst : ℕ) (src : StopsSrc V d), (sysOf G v N Cm Cp M Nst src).TrUnit

/-- Node `obscard_sys` (`stops.md:42`, "the `e^{Cg}` factors"): `|{y : |y| ≤ g}| ≤ (d+1)^{g+1}`. -/
def ObsCardSysStmt (d : ℕ) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : ℕ → V)
    (N Cm Cp M Nst : ℕ) (src : StopsSrc V d) (Cobs Cg : ℝ), (d : ℝ) + 1 ≤ Cobs →
    Real.log ((d : ℝ) + 1) ≤ Cg → (sysOf G v N Cm Cp M Nst src).ObsCard Cobs Cg

/-- Node `ellok_sys` (WB-stops F3, `stops.md:19`): the clamped levels lie in `[min(N_g, R_i), R_i]`. -/
def EllOKSysStmt (d : ℕ) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : ℕ → V)
    (N Cm Cp M Nst : ℕ) (src : StopsSrc V d), (sysOf G v N Cm Cp M Nst src).EllOK M Nst

/-- Node `ellrok_sys` (`levels.md:242`): `ℓ_i ≤ R_i`. -/
def EllROKSysStmt (d : ℕ) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : ℕ → V)
    (N Cm Cp M Nst : ℕ) (src : StopsSrc V d), (sysOf G v N Cm Cp M Nst src).EllROK

/-- Node `gapspos_sys` (`projection.md:66`): the stop distances are positive. -/
def GapsPosSysStmt (d : ℕ) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : ℕ → V)
    (N Cm Cp M Nst : ℕ) (src : StopsSrc V d), (sysOf G v N Cm Cp M Nst src).GapsPos

/-- Node `meas_sys` (D20; `stops.md:3` "Fixing all the hidden data in advance makes such a direct
directional pin measurable"): the score `ℰ_U` of the concrete family is measurable in Φ's hidden data
(`K.Ok` makes `hProm` smooth, so the active set `𝒜(u)` of `datOf` is measurable). -/
def MeasSysStmt (d : ℕ) : Prop :=
  ∀ (c : StopsCst) (κU : ℝ) (Cm Cp : ℕ) {V : Type} [Fintype V] [DecidableEq V] (P : DirectedProblem V d)
    (t : ℕ) (K : PhiConst2), K.Ok → ∀ (X : SC.Phi.Hid2.HidIdx V d) (Zfam : SCTransport.PathFam)
    {A20 : Type} (src : Word d t → StopsDat K X → A20 → StopsSrc V d),
    StopsMeas c κU P K X Zfam (fun w τ a => (src w (datOf P K X τ) a).ι) (fun w τ a => (src w (datOf P K X τ) a).Λ)
      (fun w τ a => (src w (datOf P K X τ) a).ι × SCLevels.Wd d) (fun w τ a => (src w (datOf P K X τ) a).Ex)
      (fun w τ a => (src w (datOf P K X τ) a).Pv) (fun w τ a => (src w (datOf P K X τ) a).Kw)
      (SyOf P K X Cm Cp c.M c.Nst src)

end CritFPTAS.ConcreteD
