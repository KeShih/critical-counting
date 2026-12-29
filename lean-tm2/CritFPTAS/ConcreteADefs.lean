import CritFPTAS.ReadoutAsmDefs
import CritFPTAS.d6phi2N_ok_satisfiable
import CritFPTAS.d6phi2Final

/-!
# ConcreteA PHI-INST, stage CA-0: the normal form of the D6 bundle (`ConcreteADefs`, sorry-free)

Line ConcreteA (prefix `ConcreteA`); design log `reports/CONCRETEA-design.md`; owner table
`reports/COMP-OWNERS.md` §2.1 rows A01–A25, brief §4.1. Sorry-free: definitions, `Prop`-valued statements and
short lemmas only. Node statements `N*` are §9; their `sorry` proofs are in `ConcreteANodes.lean`, the targets
in `ConcreteA.lean`, the bridge to ConcreteD in `ConcreteAToD.lean`.

## What stage CA-0 does
The live consumer is the owner Prop `ReadoutAsm.ConcreteA F tS` (`ReadoutAsmDefs.lean:747`), binder `hA` of
`ReadoutAsm.h_read` (`ReadoutAsm.lean:165`). The true raw D6 data (the D6 constants, the D6-UNIV generator, the
D6-VALS values, the (Z12) coding, the static coefficients `Ci`, the certificates) are defined nowhere in the
project, and their shape waits for the D6 v4 re-pointing (`reports/COMP-T14.md` §§3–4). This module therefore fixes
**the construction of the concrete bundle as a function of the raw data**: `famOf hd C D raw rest` puts the
**normal form** of the raw data into the family: the D6 constants `C.K2N` (the raw `C.K2` when `C.K2.Ok`), the
generator `nfGn`, the hidden index `nfX`, the values `nfVl`, the `RawConst` normalizers, `Hc := H`, and the degree
caps `degUc`, `degZc` of `R7`. The normal form enforces, by filters, clips and gates, every row of `ConcreteA` that
is a well-formedness invariant of the bundle. These rows are then theorems for **every** raw datum, in particular
for the true one (stage CA-1). The normal form changes nothing on raw data that satisfy the invariants:
`K2N_eq` (`Ok`), `univ2_nfGn_eq` (`UnivNF`: the consumer clauses on the universe), `nfGn_eq_self` (`GenNF`),
`nfVl_eq_self` (`Vals3NF`: the exact gate conditions), all in `ConcreteALib.lean`. Whether the true data satisfy
them is refereed by CA-1, K-ID-EXPAND (`ConcreteB`), K-BD and the RD lines at the normalized bundle (precedent:
J2-6 of `reports/SCPHI2-design.md`, the `univ2` filter).

* constants (`RawConst`): `K2N` (fallback `N2.K0`), `max 1`, `max 0`, `min (3ε/4)`, a radius `> 1`;
* generator (`nfGn K t`): originals with `InitOK` (`initGn`); decorated records with the record-level locality
  clauses `LocRec` (marks within `[f − ℓ₀, l]` and within the padded span, terminal mark and row words in the padded
  span, receiving rows only on arrows, implicit records with distinct incidence ids and no receiving rows), and
  pairwise compatibility `Compat` with every record of the universe `univ2 K (initGn K Gn) t` at the instance
  horizon (pad-disjoint records have disjoint incidence ids and words);
* hidden index (`nfX`): charges `max 1 ℓ`;
* values (`nfVl`): implicit records pinned at `v = 0` (`readout.md:7`); every `η`-dependent value field gated by
  `ValGate` (holomorphic and uniformly bounded on the disc of radius `rHol`, measurable and bounded in `η` at every
  `v`; `shortening.md:46` (Z5)); `η`-free word coefficients gated by `CGate`; the spins of the run factors are the
  original Gibbs spins `η.1` (`words.md:93`); `u_{aj}` gated by measurability and `‖u‖ ≤ 1` (`shortening.md:152`);
  the (A20) multiplicities clipped at `K2N.M20`; filter tests gated by measurability, implicit self-tests passed;
  envelopes clipped into `[0, Wmax]`, slot values gated by `‖B‖ ≤ Bmax`, forecasts gated by the `fore` bound of
  `RDHyps2` (`readout.md:45`); every other forecast and coefficient field gated by measurability;
* degree caps (`degUc`, `degZc`; COMP-OWNERS A20 assigns them to ConcreteA): `max degUA cpolyDegA`, `degUA`.

## Named hypotheses left by CA-0 (LOCAL_WORKFLOW §2.6; owners in the design log §5)
* `BundleA Qd C D raw tS` — **INTERFACE-PENDING, owner ConcreteA stage CA-1**: the five content rows of
  `ConcreteA` that read only the bundle and are not invariants: `ImpSplitOK` (A10), `ImpFacLocal` (A11), `CiPCent`
  (P1 centring), `Z12CodeAtBare` (A18), `CertVanish4` (A24), verbatim at the raw normal form, under the instance
  clauses without `ParAdm` (`InstOKR`; `ConcreteD.AFacts` reads them there).
* `ContentA F tS` — **INTERFACE-PENDING, owner CA-1**: the model content row `RepAll` (A22), verbatim.
* `TubeA F tS` — coupling with ConcreteD: `tube rvFix ⊆ ball 0 rHol` (implied by `ReadoutAsm.ConcreteD F tS`,
  `tubeA_of_concreteD` in `ConcreteA.lean`).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.ConcreteA

open Finset MeasureTheory CritFPTAS.SC.Phi CritFPTAS.AH CritFPTAS.ReadoutAsm

/-! ## 1. The fallback D6 constants (row A01) -/

/-- **The fallback D6 constants** (row A01; `SCPhi2Const.lean:125`): the frozen witness `N2.K0`
(`d6phi2N_ok_satisfiable.lean:33`), used only when the raw constants fail `Ok` (`RawConst.K2N`). -/
abbrev K0c : PhiConst2 := SC.Phi.N2.K0

/-- `K0c.Ok` (frozen node `ok_satisfiable`, `d6phi2Final.lean:146`). -/
theorem K0c_ok : K0c.Ok := SC.Phi.N2.K0_ok

/-! ## 2. The A-owned family constants and their normal form -/

/-- **The A-owned family constants** (fields `K2`, `rHol … p12` of `ReadoutAsm.Fam`), raw. The D6 constants `K2`
are CA-1's choice (they may depend on `d`: `famOf` is built at a fixed `d`). -/
structure RawConst where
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

namespace RawConst

variable (C : RawConst)

open Classical in
/-- **The D6 constants of the family** (row A01): the raw `K2` when it satisfies `Ok` (`SCPhi2Const.lean:125`),
else the fallback `N2.K0`. -/
def K2N : PhiConst2 := if C.K2.Ok then C.K2 else K0c

/-- `K2N` satisfies `Ok`. -/
theorem K2N_ok : C.K2N.Ok := by
  unfold K2N
  split_ifs with h
  · exact h
  · exact K0c_ok

/-- `K2N` is the raw `K2` when that satisfies `Ok`. -/
theorem K2N_eq (h : C.K2.Ok) : C.K2N = C.K2 := if_pos h

/-- The per-instance constants `withHc K2N h` satisfy `Ok` (`ReadoutAsmDefs.lean:56`). -/
theorem withHc_K2N_ok (h : ℕ) : (withHc C.K2N h).Ok := (withHc_ok C.K2N h).mpr C.K2N_ok

open Classical in
/-- The holomorphy radius, `> 1` (`RD4LDefs.lean:361`; `1 ∈ tube rvFix ⊆ R7.dom ⊆ ball 0 rHol` at every
admissible instance of `ConcreteD`; `ConcreteD.AFacts` asks `1 < rHol`). -/
def rHolN : ℝ := if 1 < C.rHol then C.rHol else 2

/-- The envelope bound, nonnegative (`AHRDv2Model.lean:238`). -/
def WmaxN : ℝ := max 0 C.Wmax

/-- The slot-value bound, nonnegative (`AHRDv2Model.lean:241`). -/
def BmaxN : ℝ := max 0 C.Bmax

/-- `C_W ≥ 1` (`RD12LFinal.lean:142`). -/
def CWN (ε : ℝ) : ℝ := max 1 (C.CW ε)

/-- `C_pr ≥ 1`. -/
def CprN (ε : ℝ) : ℝ := max 1 (C.Cpr ε)

/-- `C_U ≥ 0`. -/
def CUN (ε : ℝ) : ℝ := max 0 (C.CU ε)

/-- `ε_A ≥ 0`. -/
def εAN (ε : ℝ) : ℝ := max 0 (C.εA ε)

/-- `ε_Z ≥ 0`. -/
def εZN (ε : ℝ) : ℝ := max 0 (C.εZ ε)

/-- `C_side ≥ 0`. -/
def CsideN (ε : ℝ) : ℝ := max 0 (C.Cside ε)

/-- `η_W ≤ 3ε/4`. -/
def ηWN (ε : ℝ) : ℝ := min (C.ηW ε) (3 * ε / 4)

/-- `ε₁ ≤ 3ε/4`. -/
def ε₁N (ε : ℝ) : ℝ := min (C.ε₁ ε) (3 * ε / 4)

open Classical in
/-- `ε_A C_tag ≤ ε/2`. -/
def CtagN (ε : ℝ) : ℝ := if C.εAN ε * C.Ctag ε ≤ ε / 2 then C.Ctag ε else 0

end RawConst

/-! ## 3. The normal form of the hidden index (D6-HID; `shortening.md:145`) -/

section HidX

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}

/-- **Charges `≥ 1`** (`shortening.md:145`, `ReadCodeOK` clause 1): the read charges `max 1 ℓ`. -/
def nfX (X : Hid3.HidIdx3 V d) : Hid3.HidIdx3 V d := { X with ℓZ := fun a => max 1 (X.ℓZ a) }

/-- The normalized charges are `≥ 1` (row A16 part, the `hℓ` binder of RD4/K-ID/SC-B25). -/
theorem nfX_ell (X : Hid3.HidIdx3 V d) : ∀ a, 1 ≤ Hid2.ℓA (nfX X).toV2 a := fun _ => le_max_left _ _

end HidX

/-! ## 4. The normal form of the generator (D6-UNIV; `cover.md:8`, INV-0) -/

section Gen

variable {d : ℕ}

/-- **Record-level locality** (rows A04, A05; `cover.md:8` ConvP.2, R04 (D3), `SplitUnivOK` clauses 1 and 3):
marks in `[f − ℓ₀, l]` and in the padded span; a receiving row only on an arrow; terminal mark and row words in
the padded span; an implicit record has distinct incidence ids and no receiving rows. -/
def LocRec (K : PhiConst2) (I : IRec2 d) : Prop :=
  (∀ x ∈ I.base.marks, I.base.first - ell0 ≤ x ∧ x ≤ I.base.last) ∧
    I.base.marks ⊆ I.base.pad K.toV1 ∧
    (∀ q ∈ I.base.rows.zip I.rx, ∀ r' : ℕ, q.2.rcv = some r' → q.1.tgt.isSome) ∧
    I.base.tmark ∈ I.base.pad K.toV1 ∧ (∀ r ∈ I.base.rows, I.base.rowWord r ∈ I.base.pad K.toV1) ∧
    (I.base.implicitShape = true → I.rids.Nodup ∧ ∀ x ∈ I.rx, x.rcv = none)

/-- **Pairwise locality of the incidence ids and words** (rows A04, A05; INV-0, A2 P-5): pad-disjoint records
have disjoint incidence ids and disjoint words. -/
def Compat (K : PhiConst2) (I J : IRec2 d) : Prop :=
  Disjoint (I.base.pad K.toV1) (J.base.pad K.toV1) →
    Disjoint I.rids.toFinset J.rids.toFinset ∧ Disjoint I.words J.words

open Classical in
/-- **The generator with valid originals** (row A03; `SCPhiWords.lean:576`): originals with `InitOK`. -/
def initGn (K : PhiConst2) (Gn : UnivGen d) : UnivGen d where
  orig := Gn.orig.filter fun src => InitOK K.g K.c1WL src
  decor := Gn.decor

open Classical in
/-- **The normal form of the generator at horizon `t`** (D6-UNIV; `SCPhi2Place.lean:449`): the originals of
`initGn`; decorated records with `LocRec` and compatible with every record of the universe `univ2 K (initGn K Gn) t`
(the consumers `UnivLocal`, `SpatialLoc`, `SplitUnivOK` read the universe at the instance horizon `x.t`). -/
def nfGn (K : PhiConst2) (t : ℕ) (Gn : UnivGen d) : UnivGen d where
  orig := (initGn K Gn).orig
  decor := fun f => (Gn.decor f).filter fun I => LocRec K I ∧ ∀ J ∈ univ2 K (initGn K Gn) t, Compat K I J

/-- **The generator invariants** (the exact conditions under which `nfGn K t` is the identity, `nfGn_eq_self`):
valid originals; every decorated record local and compatible with the universe. -/
def GenNF (K : PhiConst2) (t : ℕ) (Gn : UnivGen d) : Prop :=
  (∀ src ∈ Gn.orig, InitOK K.g K.c1WL src) ∧
    ∀ f, ∀ I ∈ Gn.decor f, LocRec K I ∧ ∀ J ∈ univ2 K Gn t, Compat K I J

/-- **The universe invariants** (the consumer clauses on the universe; under them `nfGn K t` keeps the originals
and the universe, `univ2_nfGn_eq`): valid originals; every universe record local and compatible with the universe. -/
def UnivNF (K : PhiConst2) (t : ℕ) (Gn : UnivGen d) : Prop :=
  (∀ src ∈ Gn.orig, InitOK K.g K.c1WL src) ∧
    ∀ I ∈ univ2 K Gn t, LocRec K I ∧ ∀ J ∈ univ2 K Gn t, Compat K I J

end Gen

/-! ## 5. The normal form of the values (D6-VALS) -/

section ValsN

variable {d m t : ℕ} {Tag : Type}

/-- **Implicit records are static in `v`** (row A09; `readout.md:7`: "An implicit interval only uses static
forecasts, unaltered by that deformation"): a factor of an implicit-shaped record is read at `v = 0`. -/
def pin (I : IRec2 d) (f : ℂ → ℂ) : ℂ → ℂ := if I.base.implicitShape = true then fun _ => f 0 else f

/-- A factor that `pin` leaves unchanged: constant in `v` on implicit-shaped records. -/
def PinFix (I : IRec2 d) (f : ℂ → ℂ) : Prop := I.base.implicitShape = true → ∀ v, f v = f 0

/-- **The value gate** of an `η`-dependent factor (rows A12, A14; `shortening.md:46` (Z5), `SCPhi2Vals.lean:338`):
holomorphic on the disc of radius `r` at every `η`, uniformly bounded there, measurable in `η` and bounded in `η` at
every `v`. -/
def ValGate {Hd : Type} [MeasurableSpace Hd] (r : ℝ) (f : Hd → ℂ → ℂ) : Prop :=
  (∀ η, DifferentiableOn ℂ (f η) (Metric.ball 0 r)) ∧
    (∃ M : ℝ, ∀ η, ∀ v ∈ Metric.ball (0 : ℂ) r, ‖f η v‖ ≤ M) ∧
    (∀ v, Measurable fun η => f η v) ∧ ∀ v, ∃ Cb : ℝ, ∀ η, ‖f η v‖ ≤ Cb

open Classical in
/-- An `η`-dependent factor kept when it passes `ValGate`, else `0`. -/
def gateV {Hd : Type} [MeasurableSpace Hd] (r : ℝ) (f : Hd → ℂ → ℂ) : Hd → ℂ → ℂ :=
  if ValGate r f then f else fun _ _ => 0

/-- **The gate of an `η`-free factor** (row A12): holomorphic and bounded on the disc of radius `r`. -/
def CGate (r : ℝ) (g : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ g (Metric.ball 0 r) ∧ ∃ M : ℝ, ∀ v ∈ Metric.ball (0 : ℂ) r, ‖g v‖ ≤ M

open Classical in
/-- An `η`-free factor kept when it passes `CGate`, else `0`. -/
def gateC (r : ℝ) (g : ℂ → ℂ) : ℂ → ℂ := if CGate r g then g else fun _ => 0

variable {Hd : Type} [MeasurableSpace Hd]

open Classical in
/-- **The forecast envelope**, measurable and clipped into `[0, Wmax]` (`readout.md:45`, `AHRDv2Model.lean:238`). -/
def wenvN (Wm : ℝ) (B : Vals2.Vals d m t Hd Tag) (η : Hd) (sl : List (Option (Fin d))) (s m' : ℕ) : ℝ :=
  if Measurable (fun η' => B.WenvP η' sl s m') then max 0 (min Wm (B.WenvP η sl s m')) else 0

/-- **The `fore` bound of `RDHyps2`** at a key (`AHRDv2Model.lean:233`; `readout.md:45`): class P by the envelope,
class O by its square. -/
def ForeBd (W : ℝ) (k : NameKey d) (x : ℂ) : Prop :=
  (k.kind = NK.P → ‖x‖ ≤ W) ∧ (k.kind = NK.O → ‖x‖ ≤ W ^ 2)

open Classical in
/-- **The normal form of the v2 value fields** (D6-VALS; `SCPhi2Vals.lean:126`): see the module docstring. The word
factor `wordVal` is not used by Φ v3 (`Vals3.Vals.toVals2` redefines it) and is kept. -/
def nfVals2 (C : RawConst) (M20 : ℕ) (B : Vals2.Vals d m t Hd Tag) : Vals2.Vals d m t Hd Tag where
  Beta := B.Beta
  fBeta := B.fBeta
  βLaw := B.βLaw
  wordVal := B.wordVal
  rowVal := fun β p η I i => gateV C.rHolN (fun η' => pin I (B.rowVal β p η' I i)) η
  uZ := fun p η a j =>
    if Measurable (fun η' => B.uZ p η' a j) ∧ ∀ η', ‖B.uZ p η' a j‖ ≤ 1 then B.uZ p η a j else 0
  rdEnc := B.rdEnc
  emEnc := B.emEnc
  dem := fun p η I τ => if Measurable (fun η' => B.dem p η' I τ) then min (B.dem p η I τ) M20 else 0
  oth := fun p η I τ => if Measurable (fun η' => B.oth p η' I τ) then min (B.oth p η I τ) M20 else 0
  filt := fun p η I J => (I = J ∧ I.base.implicitShape = true) ∨
    (MeasurableSet {η' | B.filt p η' I J} ∧ B.filt p η I J)
  foreP := fun η sl k =>
    if Measurable (fun η' => B.foreP η' sl k) ∧
        ∀ η', ForeBd (wenvN C.WmaxN B η' sl k.st k.len) k (B.foreP η' sl k) then B.foreP η sl k
    else 0
  WenvP := wenvN C.WmaxN B
  BslP := fun η sl x =>
    if Measurable (fun η' => B.BslP η' sl x) ∧ ∀ η', ‖B.BslP η' sl x‖ ≤ C.BmaxN then B.BslP η sl x
    else 0
  lP := fun η sl x => if Measurable (fun η' => B.lP η' sl x) then B.lP η sl x else 0
  coefDP := fun η lp k =>
    if ∀ y : Fin 6 → ℂ, Measurable (fun η' => MvPolynomial.aeval y (B.coefDP η' lp k)) then
      B.coefDP η lp k
    else 0
  coefSP := fun η sl lp k =>
    if ∀ y : Fin 6 → ℂ, Measurable (fun η' => MvPolynomial.aeval y (B.coefSP η' sl lp k)) then
      B.coefSP η sl lp k
    else 0

/-- **The v2 value invariants** (the exact gate conditions under which `nfVals2 C M20` is the identity,
`nfVals2_eq_self`). These are constraints on CA-1's raw factorization (design log §7 R3): each factor is gated
separately, at every `η` of the type (not almost surely). -/
def Vals2NF (C : RawConst) (M20 : ℕ) (B : Vals2.Vals d m t Hd Tag) : Prop :=
  (∀ β p I i, ValGate C.rHolN (fun η' => pin I (B.rowVal β p η' I i)) ∧ ∀ η, PinFix I (B.rowVal β p η I i)) ∧
  (∀ p a j, Measurable (fun η' => B.uZ p η' a j) ∧ ∀ η', ‖B.uZ p η' a j‖ ≤ 1) ∧
  (∀ p I τ, Measurable (fun η' => B.dem p η' I τ) ∧ ∀ η, B.dem p η I τ ≤ M20) ∧
  (∀ p I τ, Measurable (fun η' => B.oth p η' I τ) ∧ ∀ η, B.oth p η I τ ≤ M20) ∧
  (∀ p I J, MeasurableSet {η' | B.filt p η' I J} ∧
    (I = J → I.base.implicitShape = true → ∀ η, B.filt p η I J)) ∧
  (∀ sl s m', Measurable (fun η' => B.WenvP η' sl s m') ∧
    ∀ η, 0 ≤ B.WenvP η sl s m' ∧ B.WenvP η sl s m' ≤ C.WmaxN) ∧
  (∀ sl k, Measurable (fun η' => B.foreP η' sl k) ∧
    ∀ η', ForeBd (B.WenvP η' sl k.st k.len) k (B.foreP η' sl k)) ∧
  (∀ sl x, Measurable (fun η' => B.BslP η' sl x) ∧ ∀ η', ‖B.BslP η' sl x‖ ≤ C.BmaxN) ∧
  (∀ sl x, Measurable (fun η' => B.lP η' sl x)) ∧
  (∀ lp k, ∀ y : Fin 6 → ℂ, Measurable (fun η' => MvPolynomial.aeval y (B.coefDP η' lp k))) ∧
  (∀ sl lp k, ∀ y : Fin 6 → ℂ, Measurable (fun η' => MvPolynomial.aeval y (B.coefSP η' sl lp k)))

end ValsN

section ValsN3

variable {V : Type} [Fintype V] [DecidableEq V] {d m t : ℕ} {Tag : Type}

/-- **The normal form of the v3 value bundle** (D6-VALS v3; `SCPhi3Vals.lean:120`): the normalized v2 fields; the
formal word coefficients `CGate`-gated and the spin multipliers `ValGate`-gated, both pinned at `v = 0` on implicit
records; the runs unchanged; the spins read by the runs the original Gibbs spins `η.1` (`words.md:93`). -/
def nfVl (C : RawConst) (M20 : ℕ) (X : Hid3.HidIdx3 V d)
    (W : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V) : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V where
  base := nfVals2 C M20 W.base
  coefW := fun β p I => gateC C.rHolN (pin I (W.coefW β p I))
  multW := fun β p η I => gateV C.rHolN (fun η' => pin I (W.multW β p η' I)) η
  runs := W.runs
  spin := fun η => η.1

/-- **The v3 value invariants** (the exact gate conditions under which `nfVl C M20 X` is the identity,
`nfVl_eq_self`). -/
def Vals3NF (C : RawConst) (M20 : ℕ) (X : Hid3.HidIdx3 V d)
    (W : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V) : Prop :=
  Vals2NF C M20 W.base ∧
    (∀ β p I, CGate C.rHolN (pin I (W.coefW β p I)) ∧ PinFix I (W.coefW β p I)) ∧
    (∀ β p I, ValGate C.rHolN (fun η' => pin I (W.multW β p η' I)) ∧ ∀ η, PinFix I (W.multW β p η I)) ∧
    W.spin = fun η => η.1

end ValsN3

/-! ## 6. The degree caps (rows A20, A21; owner ConcreteA, COMP-OWNERS A20) -/

/-- **The `(u, z)`-degree bound of Φ** at a bundle (row A20; `readout.md:116`): twice the total cost of the
universe (a placement is two disjoint families of universe records). -/
def degUA {d : ℕ} (K : PhiConst2) (Gn : UnivGen d) (t : ℕ) : ℕ :=
  2 * ∑ I ∈ univ2 K Gn t, I.base.cost K.toV1

/-- **The degree bound of `𝒞`** (row A21; `AHPivotData.lean:207`): `t·d` slot factors, `t + R` raw bits. -/
def cpolyDegA (d t R : ℕ) : ℕ := t * d + t + R

/-- **The `u`-degree cap of `R7`** (rows A20, A21; COMP-OWNERS A20: "`degU`, `degZ` from the D6e cost caps", owner
ConcreteA): `max degUA cpolyDegA`. -/
def degUc {d : ℕ} (K : PhiConst2) (Gn : UnivGen d) (t R : ℕ) : ℕ := max (degUA K Gn t) (cpolyDegA d t R)

/-- **The `z`-degree cap of `R7`** (row A20): `degUA`. -/
def degZc {d : ℕ} (K : PhiConst2) (Gn : UnivGen d) (t : ℕ) : ℕ := degUA K Gn t

/-! ## 7. The raw data at one instance, the family constructor -/

/-- **The raw A-owned objects at one instance** (the A-fields of `ReadoutAsm.Inst`; rows A02, A06, A07, A08, A24),
at the D6 constants `K`: tags, hidden index, generator, value bundle, static coefficients, certificates. The
certificates are typed at the normalized hidden data, and the retained cutoff is `Hc := H` (`readout.md:5`, one
common cutoff). -/
structure RawObj (K : PhiConst2) {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} (m t H : ℕ) where
  Tag : Type
  [fTag : Fintype Tag]
  [dTag : DecidableEq Tag]
  X : Hid3.HidIdx3 V d
  Gn : UnivGen d
  Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V
  Ci : RD4L.ImpCoef d m (Hid2.Hid0 X.toV2)
  certEv : Word d t × (Fin t → Fin m) → Hid2.Hid (withHc K H) (nfX X).toV2 → ℕ → ℕ → Prop

attribute [instance] RawObj.fTag RawObj.dTag

/-- **The raw A-objects of a family**: one raw instance at every parameter and call. -/
abbrev RawFam (C : RawConst) (d m : ℕ) : Type 1 :=
  (p : Par) → (x : Instc d) → RawObj C.K2N (V := x.V) (d := d) m x.t (cutL p.CH x.n x.s)

namespace RawObj

variable {V : Type} [Fintype V] [DecidableEq V] {d m t H : ℕ}

/-- The normalized value bundle of a raw instance (multiplicities clipped at `K2N.M20`). -/
abbrev Vln (C : RawConst) (o : RawObj C.K2N (V := V) (d := d) m t H) :
    Vals3.Vals d m t (Hid2.Hid0 (nfX o.X).toV2) o.Tag V :=
  nfVl C C.K2N.M20 o.X o.Vl

/-- **The probability instance of Φ's hidden law at the normal form** (row A06; root `phiHidM2_isProb`,
`d6phi2Final.lean:168`, at `K.Ok` and charges `≥ 1`). -/
theorem probN (C : RawConst) (hd : 2 ≤ d) (P : DirectedProblem V d) (o : RawObj C.K2N (V := V) (d := d) m t H) :
    IsProbabilityMeasure (RD4L.muH4 (withHc C.K2N H) P (nfX o.X) (nfGn C.K2N t o.Gn) (o.Vln C)) :=
  phiHidM2_isProb (withHc C.K2N H) (C.withHc_K2N_ok H) P hd (nfX o.X).toV2 (nfX_ell o.X) (nfGn C.K2N t o.Gn)
    ((o.Vln C).toVals2 P.G) _

end RawObj

/-- **The other-owner objects at one instance**, typed at the normalized A-objects (the remaining fields of
`ReadoutAsm.Inst`: D7-Q data `rq`, `R7`; RD13 and RD14 data; owner ConcreteD). The degree caps of `R7` are
overridden by `degUc`, `degZc` in `RawObj.toInst`. -/
structure RestObj (C : RawConst) {V : Type} [Fintype V] [DecidableEq V] {d m : ℕ} (P : DirectedProblem V d)
    (t H Qlen r₁ : ℕ) (κ c : ℚ) (B : ℕ) (o : RawObj C.K2N (V := V) (d := d) m t H) where
  rq : Word d t → (Fin t → Fin m) → RD4L.HdT (withHc C.K2N H) (nfX o.X) (Tag := o.Tag) →
    RD4L.ReqDatum (Finset (RD4L.PcT (withHc C.K2N H) P (nfX o.X) (nfGn C.K2N t o.Gn) (o.Vln C)) ×
      Finset (RD4L.NmT (withHc C.K2N H) P (nfX o.X) (nfGn C.K2N t o.Gn) (o.Vln C))) t Qlen d
  R7 : RD4L.D7Rest m P t H Qlen r₁ κ c B (Hid2.Hid0 (nfX o.X).toV2)
    (RD4L.HdT (withHc C.K2N H) (nfX o.X) (Tag := o.Tag))
    (RD4L.NmT (withHc C.K2N H) P (nfX o.X) (nfGn C.K2N t o.Gn) (o.Vln C))
    (wK (RD4L.N4 (withHc C.K2N H) P (nfX o.X) (nfGn C.K2N t o.Gn) (o.Vln C)))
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

attribute [instance] RestObj.fSp13 RestObj.fSp14

/-- **The other-owner objects of a family**, over a raw A-family. -/
abbrev RestFam (C : RawConst) {d m : ℕ} (raw : RawFam C d m) : Type 1 :=
  (p : Par) → (x : Instc d) →
    RestObj C x.P x.t (cutL p.CH x.n x.s) (cutL p.CQ x.n x.s) p.r₁ p.κ p.c p.B (raw p x)

/-- **The instance of the family** at the normal form of a raw instance and the other owners' objects, with the
degree caps `degUc`, `degZc` of ConcreteA (pivot budget `R`). -/
def RawObj.toInst (C : RawConst) {V : Type} [Fintype V] [DecidableEq V] {d m : ℕ} (hd : 2 ≤ d)
    (P : DirectedProblem V d) (R : ℕ) {t H Qlen r₁ : ℕ} {κ c : ℚ} {B : ℕ}
    (o : RawObj C.K2N (V := V) (d := d) m t H) (r : RestObj C P t H Qlen r₁ κ c B o) :
    Inst m C.K2N P t H Qlen r₁ κ c B where
  Hc := H
  Tag := o.Tag
  X := nfX o.X
  Gn := nfGn C.K2N t o.Gn
  Vl := o.Vln C
  Ci := o.Ci
  certEv := o.certEv
  rq := r.rq
  R7 := { r.R7 with
    degU := degUc (withHc C.K2N H) (nfGn C.K2N t o.Gn) t R
    degZ := degZc (withHc C.K2N H) (nfGn C.K2N t o.Gn) t }
  prob := o.probN C hd P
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

/-- **The constants of the other owners** (fields `Src … bexp₀` of `ReadoutAsm.Fam`; owners ConcreteC, ConcreteD). -/
structure RestConst where
  Src : SCB25.KBDSrc
  rad : SCB25.KBDTol → ℝ × ℝ × ℝ
  Z13 : SCTransport.PathFam
  κ13 : ℝ
  CW13 : ℝ
  CBs13 : ℝ
  Bdum13 : ℝ
  c17 : ℝ → ℝ
  C17 : ℝ → ℝ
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
  R₀ : ℕ
  rb₀ : ℕ
  bexp₀ : ℕ → ℕ

/-- **The concrete family** (`ReadoutAsm.Fam`): the normalized A-constants (`K2 := C.K2N`), the other owners'
constants, and at every instance the normal form of the raw A-objects with the other owners' objects. -/
def famOf {d m : ℕ} {Qd : Quadrature d m} (hd : 2 ≤ d) (C : RawConst) (D : RestConst) (raw : RawFam C d m)
    (rest : RestFam C raw) : Fam d Qd where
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
  inst := fun p x => (raw p x).toInst C hd x.P p.R (rest p x)

/-! ## 8. The couplings and the content rows -/

section Couplings

variable {d m : ℕ} {Qd : Quadrature d m}

/-- **The instance clauses without `ParAdm`** (`ReadoutAsm.InstOK`, `ReadoutAsmDefs.lean:700`, minus the clause
`ParAdm`, the only one reading ConcreteD's constants; equal to `ConcreteD.InstOKA` at the A-part of the family,
`ConcreteAToD.instOKA_iff`). -/
def InstOKR (D : RestConst) (tS : ℕ) (p : Par) (x : Instc d) : Prop :=
  D.R₀ ≤ p.R ∧ D.rb₀ ≤ p.rb ∧ D.bexp₀ p.rb ≤ p.bexp ∧ 0 < p.ε ∧
    0 < x.s ∧ x.s < 1 / 2 ∧ x.P.S.card ≤ x.n ∧ admCard (Fintype.card x.V) x.n ∧
    x.P.DampSandwich x.Dr x.n ∧ 0 ≤ x.T ∧ tS ≤ x.t

/-- **The degree-cap clauses** (rows A20, A21): the `R7` caps dominate `degUA` and `cpolyDegA`. Holds at every
`famOf` (`degCapsA_nf`); kept as a named statement for the consumers. -/
def DegCapsA (F : Fam d Qd) (tS : ℕ) : Prop :=
  ∀ (p : Par) (x : Instc d), InstOK F tS p x →
    degUA (F.inst p x).K (F.inst p x).Gn x.t ≤ (F.inst p x).R7.degU ∧
      degUA (F.inst p x).K (F.inst p x).Gn x.t ≤ (F.inst p x).R7.degZ ∧
      cpolyDegA d x.t p.R ≤ (F.inst p x).R7.degU

/-- **Coupling with ConcreteD: the tube** (row A20): `tube rvFix ⊆ ball 0 rHol`. -/
def TubeA (F : Fam d Qd) (tS : ℕ) : Prop :=
  ∀ (p : Par) (x : Instc d), InstOK F tS p x → InterpLog.tube F.rvFix ⊆ Metric.ball 0 F.rHol

/-- **The bundle content rows of `ConcreteA`** (INTERFACE-PENDING, owner stage CA-1; verbatim conjuncts of
`ReadoutAsm.ConcreteA` that read only the bundle): `ImpSplitOK` (A10, `readout.md:33, 100`), `ImpFacLocal` (A11,
`readout.md:57`), `CiPCent` (`readout.md:62`), `Z12CodeAtBare` (A18, `shortening.md:145`), `CertVanish4` (A24,
W-D §3.3), at the normal form of the raw data, at every instance with the clauses `InstOKR` (they do not read
`ParAdm`; `ConcreteD.AFacts` asks them there, `ConcreteDDefs.lean` `AFactsAt`). -/
def BundleA (Qd : Quadrature d m) (C : RawConst) (D : RestConst) (raw : RawFam C d m) (tS : ℕ) : Prop :=
  ∀ (p : Par) (x : Instc d), InstOKR D tS p x →
    RD4L.ImpSplitOK (withHc C.K2N (cutL p.CH x.n x.s)) x.P (nfX (raw p x).X) (nfGn C.K2N x.t (raw p x).Gn)
      ((raw p x).Vln C) (raw p x).Ci ∧
    RD4L.ImpFacLocal (withHc C.K2N (cutL p.CH x.n x.s)) x.P (nfX (raw p x).X) (nfGn C.K2N x.t (raw p x).Gn)
      ((raw p x).Vln C) ∧
    CiPCent (withHc C.K2N (cutL p.CH x.n x.s)) x.P (nfX (raw p x).X) (nfGn C.K2N x.t (raw p x).Gn)
      ((raw p x).Vln C) (cutL p.CH x.n x.s) Qd (raw p x).Ci ∧
    (∀ (w : Word d x.t) (ρ' : Fin x.t → Fin m), (x.P.bareRun w).isSome = true →
      SC.KID.Z12CodeAtBare C.K2N x.P (nfX (raw p x).X).toV2 (((raw p x).Vln C).toVals2 x.P.G) (w, ρ')
        (univ2 C.K2N (nfGn C.K2N x.t (raw p x).Gn) x.t)) ∧
    CertVanish4 (withHc C.K2N (cutL p.CH x.n x.s)) x.P (nfX (raw p x).X) (nfGn C.K2N x.t (raw p x).Gn)
      ((raw p x).Vln C) (raw p x).certEv

/-- **The model content row of `ConcreteA`** (INTERFACE-PENDING, owner stage CA-1; verbatim conjunct of
`ReadoutAsm.ConcreteA`, stated on the model, so on ConcreteD's `rq`, `R7`): `RepAll` (A22, `readout.md:33–39`). -/
def ContentA (F : Fam d Qd) (tS : ℕ) : Prop :=
  ∀ (p : Par) (x : Instc d), InstOK F tS p x →
    RD12L.RepAll (F.model p x).base (F.CW p.ε) (F.ηW p.ε) (F.Cpr p.ε) (F.CU p.ε) (F.ε₁ p.ε)
      (F.εA p.ε) (F.Ctag p.ε) (F.εZ p.ε) (F.Cside p.ε) (F.p12 p.ε)

end Couplings

/-! ## 9. Node statements (proofs `sorry` in `ConcreteANodes.lean`; source in the design log §4) -/

/-- **N-CONST** (rows A01, `RD12ConstOK`): the normalized constants are admissible, and `rHolN > 1`. -/
def NConst : Prop :=
  ∀ C : RawConst, 0 ≤ C.WmaxN ∧ 0 ≤ C.BmaxN ∧ 1 < C.rHolN ∧ ∀ ε : ℝ, 0 < ε →
    1 ≤ C.CWN ε ∧ 1 ≤ C.CprN ε ∧ 0 ≤ C.CUN ε ∧ 0 ≤ C.εAN ε ∧ 0 ≤ C.εZN ε ∧ 0 ≤ C.CsideN ε ∧
      C.ηWN ε + ε / 4 ≤ ε ∧ C.ε₁N ε + ε / 4 ≤ ε ∧ C.εAN ε * C.CtagN ε ≤ ε / 2

/-- **N-INIT** (row A03; `SCPhiWords.lean:576`): the normalized originals are valid initial configurations, for
every `K`. -/
def NInitOK : Prop :=
  ∀ (K : PhiConst2) {d : ℕ} (t : ℕ) (Gn : UnivGen d), ∀ src ∈ (nfGn K t Gn).orig, InitOK K.g K.c1WL src

/-- **N-UNIVLOCAL** (row A04; `RD4LDefs.lean:342`; `cover.md:8`, INV-0), for every `K`. -/
def NUnivLocal : Prop :=
  ∀ (K : PhiConst2) {d : ℕ} (Gn : UnivGen d) (H t : ℕ), RD4L.UnivLocal (withHc K H) (nfGn K t Gn) t

/-- **N-SPATIAL** (row A05; `SCB25Defs.lean:204`; `cover.md:8`, INV-0), for every `K`. -/
def NSpatialLoc : Prop :=
  ∀ (K : PhiConst2) {d : ℕ} (Gn : UnivGen d) (t : ℕ), SCB25.SpatialLoc K (nfGn K t Gn) t

/-- **N-SPLIT** (row A19, `SplitUnivOK`; `KIDDefs.lean:153`; `placement.md:49`), for every `K`. -/
def NSplitUniv : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] {d m t : ℕ} {Tag : Type} [Fintype Tag] [DecidableEq Tag]
    (K : PhiConst2) (C : RawConst) (M20 H : ℕ) (P : DirectedProblem V d) (X : Hid3.HidIdx3 V d)
    (Gn : UnivGen d) (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V) (Pi : Word d t → Finset ℕ) (w : Word d t)
    (ρ : Fin t → Fin m) (η : Hid2.Hid (withHc K H) (nfX X).toV2),
    SC.KID.SplitUnivOK (withHc K H)
      ((SC.KID.mkIn3Pi (withHc K H) P (nfX X) (nfGn K t Gn) (nfVl C M20 X Vl) Pi).toIn2.filt (w, ρ) η)
      ((SC.KID.mkIn3Pi (withHc K H) P (nfX X) (nfGn K t Gn) (nfVl C M20 X Vl) Pi).toIn2.pieceSet
        (withHc K H) t)

/-- **N-RECHOM** (row A23; `RD12LBridgeRD4.lean:35`; `readout.md:7, 33`): for every bundle. -/
def NRecHom : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] {d m : ℕ} (P : DirectedProblem V d) (t : ℕ) {Tag : Type}
    [Fintype Tag] [DecidableEq Tag] (K : PhiConst2) (X : Hid3.HidIdx3 V d) (Gn : UnivGen d)
    (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V), RD12L.BridgeRD4.RecHom P t K X Gn Vl

/-- **N-STATIC** (row A09; `RD4LDefs.lean:348`; `readout.md:7`). -/
def NImpStatic : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] {d m t : ℕ} {Tag : Type} [Fintype Tag] [DecidableEq Tag]
    (C : RawConst) (M20 : ℕ) (K : PhiConst2) (P : DirectedProblem V d) (X : Hid3.HidIdx3 V d)
    (Gn : UnivGen d) (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V),
    RD4L.ImpStatic K P (nfX X) Gn (nfVl C M20 X Vl)

/-- **N-HOL** (row A12; `RD4LDefs.lean:361`; `shortening.md:46` (Z5)). -/
def NValsHol : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] {d m t : ℕ} {Tag : Type} [Fintype Tag] [DecidableEq Tag]
    (C : RawConst) (M20 : ℕ) (K : PhiConst2) (P : DirectedProblem V d) (X : Hid3.HidIdx3 V d)
    (Gn : UnivGen d) (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V),
    ∃ M : ℝ, RD4L.ValsHol K P (nfX X) Gn (nfVl C M20 X Vl) C.rHolN M

/-- **N-BDD** (row A13; `RD4LDefs.lean:368`; `shortening.md:152`, `cover.md:43`). -/
def NValsBdd : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] {d m t : ℕ} {Tag : Type} (C : RawConst) (M20 : ℕ)
    (P : DirectedProblem V d) (X : Hid3.HidIdx3 V d) (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V),
    RD4L.ValsBdd P (nfX X) (nfVl C M20 X Vl)

/-- **N-MEAS** (row A14; `RD4LDefs.lean:373`, `SCPhi2Vals.lean:338`). -/
def NValsMeas4 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] {d m t : ℕ} {Tag : Type} (C : RawConst) (M20 : ℕ)
    (P : DirectedProblem V d) (X : Hid3.HidIdx3 V d) (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V),
    RD4L.ValsMeas4 P (nfX X) (nfVl C M20 X Vl)

/-- **N-DEG3** (row A20; `KIDDefs.lean:639`; `readout.md:116`): for every bundle with regular values, the degree
box at caps `≥ degUA` and the integrability of the coefficients on the disc. -/
def NPhi3Deg : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] {d m t : ℕ} {Tag : Type} [Fintype Tag] [DecidableEq Tag]
    (K : PhiConst2), K.Ok → 2 ≤ d → ∀ (P : DirectedProblem V d) (X : Hid3.HidIdx3 V d),
    (∀ a, 1 ≤ Hid2.ℓA X.toV2 a) → ∀ (Gn : UnivGen d) (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V)
    (r M : ℝ), RD4L.ValsHol K P X Gn Vl r M → RD4L.ValsBdd P X Vl → RD4L.ValsMeas4 P X Vl →
    ∀ (degU degZ : ℕ), degUA K Gn t ≤ degU → degUA K Gn t ≤ degZ →
    ∀ (q : Word d t × (Fin t → Fin m)), ∀ v ∈ Metric.ball (0 : ℂ) r,
      SC.KID.Phi3DegBound K (RD4L.In4 K P X Gn Vl) t degU degZ q v

/-- **N-CPOLY** (row A21; `KIDDefs.lean:652`; `AHPivotData.lean:207`): the support of `𝒞` lies in the box of side
`cpolyDegA`. -/
def NCpolyDeg : Prop :=
  ∀ {V : Type} [DecidableEq V] {d m t : ℕ} (P : DirectedProblem V d) (Qd : Quadrature d m) (R degU : ℕ)
    (w : Word d t) (ρ : Fin t → Fin m), cpolyDegA d t R ≤ degU → SC.KID.CpolyDegBound P Qd R degU w ρ

/-- **N-INT** (rows A19 integrability, A20 ball-integrability; `KIDDefs.lean:399`, `combination.md:9`): at the
normal form the integrand of Φ is integrable at every point. -/
def NIntAll : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] {d m t : ℕ} {Tag : Type} [Fintype Tag] [DecidableEq Tag]
    (C : RawConst) (M20 : ℕ) (K : PhiConst2), K.Ok → 2 ≤ d → ∀ (P : DirectedProblem V d)
    (X : Hid3.HidIdx3 V d) (Gn : UnivGen d) (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V)
    (Pi : Word d t → Finset ℕ) (w : Word d t) (ρ' : Fin t → Fin m) (u : Fin 3 → ℂ) (z v : ℂ),
    Integrable (fun η =>
      ∑ a : (SC.KID.mkIn3Pi K P (nfX X) Gn (nfVl C M20 X Vl) Pi).toIn2.A20H K,
        ((SC.KID.mkIn3Pi K P (nfX X) Gn (nfVl C M20 X Vl) Pi).toIn2.a20Law K a : ℂ) *
          MvPolynomial.aeval (PhiIn.evalAt u z v)
            ((SC.KID.mkIn3Pi K P (nfX X) Gn (nfVl C M20 X Vl) Pi).phiPoly K t (w, ρ') η a v))
      ((nfX X).muPhi3 K P)

/-- **N-FORE** (`RDHyps2.fore`, `AHRDv2Model.lean:233`; `readout.md:45`). -/
def NFieldFore : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] {d m : ℕ} (C : RawConst) (M20 : ℕ) (P : DirectedProblem V d)
    (Qd : Quadrature d m) (t H Qlen r₁ : ℕ) (κ c : ℚ) (B : ℕ) {Tag : Type} [Fintype Tag] [DecidableEq Tag]
    (K : PhiConst2) (X : Hid3.HidIdx3 V d) (Gn : UnivGen d) (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V)
    [hprob : IsProbabilityMeasure (RD4L.muH4 K P (nfX X) Gn (nfVl C M20 X Vl))] (ext : Word d t → ℝ)
    (certEv : Word d t × (Fin t → Fin m) → Hid2.Hid K (nfX X).toV2 → ℕ → ℕ → Prop)
    (Ci : RD4L.ImpCoef d m (Hid2.Hid0 (nfX X).toV2)) (cap : ℕ)
    (rq : Word d t → (Fin t → Fin m) → RD4L.HdT K (nfX X) (Tag := Tag) →
      RD4L.ReqDatum (Finset (RD4L.PcT K P (nfX X) Gn (nfVl C M20 X Vl)) ×
        Finset (RD4L.NmT K P (nfX X) Gn (nfVl C M20 X Vl))) t Qlen d)
    (R7 : RD4L.D7Rest m P t H Qlen r₁ κ c B (Hid2.Hid0 (nfX X).toV2) (RD4L.HdT K (nfX X) (Tag := Tag))
      (RD4L.NmT K P (nfX X) Gn (nfVl C M20 X Vl)) (wK (RD4L.N4 K P (nfX X) Gn (nfVl C M20 X Vl)))),
    FieldFore (RD4L.model4 P Qd t H Qlen r₁ κ c B K (nfX X) Gn (nfVl C M20 X Vl) ext certEv Ci cap rq R7)

/-- **N-ENV** (`RDHyps2.envBd`, `AHRDv2Model.lean:238`; `readout.md:45`). -/
def NFieldEnvBd : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] {d m : ℕ} (C : RawConst) (M20 : ℕ) (P : DirectedProblem V d)
    (Qd : Quadrature d m) (t H Qlen r₁ : ℕ) (κ c : ℚ) (B : ℕ) {Tag : Type} [Fintype Tag] [DecidableEq Tag]
    (K : PhiConst2) (X : Hid3.HidIdx3 V d) (Gn : UnivGen d) (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V)
    [hprob : IsProbabilityMeasure (RD4L.muH4 K P (nfX X) Gn (nfVl C M20 X Vl))] (ext : Word d t → ℝ)
    (certEv : Word d t × (Fin t → Fin m) → Hid2.Hid K (nfX X).toV2 → ℕ → ℕ → Prop)
    (Ci : RD4L.ImpCoef d m (Hid2.Hid0 (nfX X).toV2)) (cap : ℕ)
    (rq : Word d t → (Fin t → Fin m) → RD4L.HdT K (nfX X) (Tag := Tag) →
      RD4L.ReqDatum (Finset (RD4L.PcT K P (nfX X) Gn (nfVl C M20 X Vl)) ×
        Finset (RD4L.NmT K P (nfX X) Gn (nfVl C M20 X Vl))) t Qlen d)
    (R7 : RD4L.D7Rest m P t H Qlen r₁ κ c B (Hid2.Hid0 (nfX X).toV2) (RD4L.HdT K (nfX X) (Tag := Tag))
      (RD4L.NmT K P (nfX X) Gn (nfVl C M20 X Vl)) (wK (RD4L.N4 K P (nfX X) Gn (nfVl C M20 X Vl)))),
    FieldEnvBd (RD4L.model4 P Qd t H Qlen r₁ κ c B K (nfX X) Gn (nfVl C M20 X Vl) ext certEv Ci cap rq R7)
      C.WmaxN

/-- **N-BSL** (`RDHyps2.bslBd`, `AHRDv2Model.lean:241`; `readout.md:72`). -/
def NFieldBslBd : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] {d m : ℕ} (C : RawConst) (M20 : ℕ) (P : DirectedProblem V d)
    (Qd : Quadrature d m) (t H Qlen r₁ : ℕ) (κ c : ℚ) (B : ℕ) {Tag : Type} [Fintype Tag] [DecidableEq Tag]
    (K : PhiConst2) (X : Hid3.HidIdx3 V d) (Gn : UnivGen d) (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V)
    [hprob : IsProbabilityMeasure (RD4L.muH4 K P (nfX X) Gn (nfVl C M20 X Vl))] (ext : Word d t → ℝ)
    (certEv : Word d t × (Fin t → Fin m) → Hid2.Hid K (nfX X).toV2 → ℕ → ℕ → Prop)
    (Ci : RD4L.ImpCoef d m (Hid2.Hid0 (nfX X).toV2)) (cap : ℕ)
    (rq : Word d t → (Fin t → Fin m) → RD4L.HdT K (nfX X) (Tag := Tag) →
      RD4L.ReqDatum (Finset (RD4L.PcT K P (nfX X) Gn (nfVl C M20 X Vl)) ×
        Finset (RD4L.NmT K P (nfX X) Gn (nfVl C M20 X Vl))) t Qlen d)
    (R7 : RD4L.D7Rest m P t H Qlen r₁ κ c B (Hid2.Hid0 (nfX X).toV2) (RD4L.HdT K (nfX X) (Tag := Tag))
      (RD4L.NmT K P (nfX X) Gn (nfVl C M20 X Vl)) (wK (RD4L.N4 K P (nfX X) Gn (nfVl C M20 X Vl)))),
    FieldBslBd (RD4L.model4 P Qd t H Qlen r₁ κ c B K (nfX X) Gn (nfVl C M20 X Vl) ext certEv Ci cap rq R7)
      C.BmaxN

end CritFPTAS.ConcreteA
