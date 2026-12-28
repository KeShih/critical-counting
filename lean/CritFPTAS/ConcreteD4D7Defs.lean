import CritFPTAS.ConcreteD4Defs
import CritFPTAS.SCWordsSucc

/-!
# ConcreteD v4, node `d7_exists4`: the fixed objects and the node shapes (`ConcreteD4D7Defs`, sorry-free)

Design report `reports/D7-design.md` (key `d7`). Splits `ConcreteD4.N.d7_exists4 : D7Exists4Stmt d Qd`
(`ConcreteD4Nodes.lean:58`, statement `ConcreteD4Defs.lean:580`) against two **fixed** objects:

* **the success predicate** `succD7 A rq := SC.Words.Succ.succEnc (dropA A) (issA A) rq` (`SCWordsSucc`): a request
  piece succeeds iff it is a piece of the canonical string of a set of clusters issued at that departure and table,
  for some completion of the prefix and the hidden data `η₀` (`packets.md:7, 15, 37–42`; the rq/succP coupling of
  RD4-design §8 R5);
* **the static certificate events** `ESrows A rep` (`packets.md:96, 100`; `levels.md:259–263`): at a word `w`, spin
  `σ` and environment `τ`, one event `(⟨i, r⟩, r + len i)` per long levels row `i` of the D6 rows
  `rep w (datOf τ.1) τ.2` whose static gate `ℓ_i(σ) ≤ r < R_i` is open. The radius `r + len i` carries the window
  weight `e^{−B m}` of `levels.md:263` ("include an additional `e^{−Bm}` for a window of length `m`"), so that the
  per-(length, offset) bound `PerLevelN18` aggregates to `StatN18`.

What stays chosen inside a node: the request datum `rq` (the canonical description), the realization data
(`yS`, `yD`, `EQ`, `uQ`, `vQ`, `MQ`, `hitQ`, `scaleQ`). The request datum is passed between nodes through the named
interface `RqMeas ∧ EncLocal ∧ EncNonDeg ∧ RqCert` (§2).

## Contents
* §1 `dropA`, `issA`, `succD7`, `evRows`, `ESrows`.
* §2 the request-datum interface: `encSet`, `RqCert` (the (R12) charge of the canonical description, on encodings
  of the actual path), `RqMeas`.
* §3 `MeasSD`, `MeasQ` (the two halves of `FieldMeasRest`) and their combination (**proved**).
* §4 `ObjAt`, `AgreeQ`, the four node shapes (`d7_stat`, `d7_statmeas`, `d7_charge`, `d7_succmeas`) and the
  placeholder `D7RqSDStmt` (parts `D7SDAt`, `D7RqAt`). Review round (report §8): `d7_sd` and `d7_rq` are no longer
  nodes; the request part gained `EncNonDeg`; the `S`/`D` part takes the request part's radii.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.ConcreteD4.D7

open Finset MeasureTheory CritFPTAS.SC.Phi CritFPTAS.AH
open CritFPTAS.ReadoutAsm (Par Instc FieldOth FieldNormQ FieldRealSD FieldRealQ FieldMeasRest)
open CritFPTAS.ConcreteD (InstA FamA RowCst D7Cst HdA AtomA St13 sp13 env13 μ14 EGD StopsDat datOf RowRep
  InstOKA ParAdmD rowsL ellC bv)
open CritFPTAS.SC.Words.Succ (EncAt succEnc EncLocal EncNonDeg)

/-! ## 1. The fixed objects -/

section Fixed

variable {V : Type} [Fintype V] [DecidableEq V] {d m : ℕ} {K2 : PhiConst2} {P : DirectedProblem V d} {t : ℕ}

/-- Φ's hidden data read by the success predicates (`RD4V4Defs.lean`, `base4.succ`: `Hid2.drop … η.1`). -/
def dropA (A : InstA m K2 P t) (η : HdA A) : Hid2.Hid0 A.X.toV2 := Hid2.drop A.K A.X.toV2 η.1

/-- The issued clusters of an instance (`RD4V4.iss4`). -/
def issA (A : InstA m K2 P t) (w : Word d t) (ρ : Fin t → Fin m) (η : HdA A) :
    Finset (Finset (PcA A) × Finset (NmA A)) :=
  RD4V4.iss4 P t A.K A.X A.Gn A.Vl A.certEv w ρ η

/-- **The fixed success predicate of an instance** (`SCWordsSucc.succEnc` at the instance's issued clusters). -/
def succD7 (A : InstA m K2 P t) {H Qlen : ℕ}
    (rq : Word d t → (Fin t → Fin m) → HdA A → RD4L.ReqDatum (Finset (PcA A) × Finset (NmA A)) t Qlen d) :
    Hid2.Hid0 A.X.toV2 → RHA4 A H → List (Letter d × Fin m) → Fin (4 + 4) → List (Fin (d + 2)) → Prop :=
  succEnc (dropA A) (issA A) rq

/-- **The static gate events of a row representation** at a configuration: one event `(⟨i, r⟩, r + len i)` per long
levels row `i` and level `r` with `ℓ_i(σ) ≤ r < R_i` (`levels.md:261`, (N18); radius with the window length,
`levels.md:263`). The first coordinate is injective in `(i, r)` (`Nat.pair`, `Encodable.encode`). -/
def evRows {co nR : ℕ} (rp : RowRep V d t co nR) (σb : V → Bool) : Finset (ℕ × ℕ) :=
  ((rowsL rp).filter (fun i => rp.short i = false)).biUnion fun i =>
    ((range (rp.F.R i)).filter (fun r => ellC rp i σb ≤ r)).image fun r =>
      (Nat.pair (Encodable.encode i) r, r + i.len)

/-- **The fixed static certificate events of an instance** at its D6 rows `rep` (the `ES` of RD14,
`RD14LDefs.lean:123`). -/
def ESrows (A : InstA m K2 P t) {co nR : ℕ}
    (rep : Word d t → StopsDat A.K A.X.toV2 → AtomA A → RowRep V d t co nR) :
    Word d t → Finset V → St13 A → Finset (ℕ × ℕ) :=
  fun w σ τ => evRows (rep w (datOf P A.K A.X.toV2 τ.1) τ.2) (bv σ)

end Fixed

/-! ## 2. The request-datum interface -/

section Req

variable {V : Type} [Fintype V] [DecidableEq V] {d m : ℕ} {K2 : PhiConst2} {P : DirectedProblem V d} {t : ℕ}

open Classical in
/-- The encoded issued separator-free requests of length `q` of the actual path (the encoding analogue of
`RD14L.ReqSys.succSet`, `RD14LDefs.lean:76`). -/
def encSet (A : InstA m K2 P t) {Qlen : ℕ}
    (rq : Word d t → (Fin t → Fin m) → HdA A → RD4L.ReqDatum (Finset (PcA A) × Finset (NmA A)) t Qlen d)
    (w : Word d t) (ρ : Fin t → Fin m) (η : HdA A) (q : ℕ) : Finset (RD14L.ReqIdx t Qlen d) :=
  univ.filter fun y => (y.2.2.1 : ℕ) = q ∧ Fin.last (d + 1) ∉ List.ofFn y.2.2.2 ∧
    EncAt (issA A) rq w ρ η y.1 y.2.1 (List.ofFn y.2.2.2)

/-- **The (R12) charge of the canonical description** — interface, produced with `rq` by the placeholder part
`d7_rq` (`packets.md:37–44, 94–100`; consumer `d7_charge`): on every bare word, every encoded issued separator-free request
of length `q ≥ 1` of the actual path is charged to a certificate event of radius `≤ Ch q` in `EG ∪ ES`, at most
`(1+q)^Dn Cs^q` per event. -/
def RqCert (A : InstA m K2 P t) {Qlen : ℕ}
    (rq : Word d t → (Fin t → Fin m) → HdA A → RD4L.ReqDatum (Finset (PcA A) × Finset (NmA A)) t Qlen d)
    (Cs Ch Dn : ℕ) (EG : Word d t → Finset (ℕ × ℕ)) (ES : Word d t → Finset V → St13 A → Finset (ℕ × ℕ)) :
    Prop :=
  ∀ w : Word d t, (P.bareRun w).isSome → ∀ (ρ : Fin t → Fin m) (η : HdA A) (q : ℕ), 1 ≤ q →
    ∃ chg : RD14L.ReqIdx t Qlen d → ℕ × ℕ,
      (∀ y ∈ encSet A rq w ρ η q,
        (chg y ∈ EG w ∨ chg y ∈ ES w (sp13 A η) (env13 A η)) ∧ (chg y).2 ≤ Ch * q) ∧
      ∀ e, ((encSet A rq w ρ η q).filter fun y => chg y = e).card ≤ (1 + q) ^ Dn * Cs ^ q

/-- **Measurability of the encoded issued events** — interface, produced with `rq` by the placeholder part
`d7_rq` (consumer `d7_succmeas`). -/
def RqMeas (A : InstA m K2 P t) {Qlen : ℕ}
    (rq : Word d t → (Fin t → Fin m) → HdA A → RD4L.ReqDatum (Finset (PcA A) × Finset (NmA A)) t Qlen d) :
    Prop :=
  ∀ (w : Word d t) (ρ : Fin t → Fin m) (j : Fin t) (i : Fin (4 + 4)) (s : List (Fin (d + 2))),
    MeasurableSet {η : HdA A | EncAt (issA A) rq w ρ η j i s}

end Req

/-! ## 3. The two halves of `FieldMeasRest` -/

section Meas

variable {V : Type} [Fintype V] [DecidableEq V] {d m : ℕ} {P : DirectedProblem V d} {Qd : Quadrature d m}
  {t H Qlen r₁ : ℕ} {κ c : ℚ} {B : ℕ}

open Classical in
/-- Clauses 1 and 4 of `FieldMeasRest` (`ReadoutAsmDefs.lean:428`): `S`, `D` and their realization data. -/
def MeasSD (𝓜 : RDModel2 P Qd t H Qlen r₁ κ c B) (ξ : ℝ) : Prop :=
  (∀ (w : Word d t) (ρ : Fin t → Fin m) (h : 𝓜.base.Hd) (hits : Fin (t + 1) → Fin (H + 1))
      (y : Fin 6 → ℂ),
      Measurable (fun η => MvPolynomial.aeval y (𝓜.base.Sb ξ w ρ η h hits)) ∧
      Measurable (fun η => MvPolynomial.aeval y (𝓜.Db2 ξ w ρ η h hits))) ∧
    (∀ (Hh : V × MoveType V d → Fin m) (h : 𝓜.base.Hd) (y : Fin 6 → ℂ) t' p c' ℓ o,
      Measurable (fun η => 𝓜.base.yS η Hh h y t' p c' ℓ o) ∧
      Measurable (fun η => 𝓜.base.yD η Hh h y t' p c' ℓ o))

open Classical in
/-- Clauses 2, 3, 5 and 6 of `FieldMeasRest` (`ReadoutAsmDefs.lean:428`): `Q`, hits, request realization data. -/
def MeasQ (𝓜 : RDModel2 P Qd t H Qlen r₁ κ c B) : Prop :=
  (∀ (w : Word d t) (ρ : Fin t → Fin m) (h : 𝓜.base.Hd) (x : Fin t → Fin (4 + 4) → ReqLab Qlen d)
      (y : Fin 6 → ℂ), Measurable (fun η => MvPolynomial.aeval y (𝓜.base.Qb w ρ η h x))) ∧
    (∀ w ρ (h : 𝓜.base.Hd) j x, MeasurableSet {η | 𝓜.base.hitb w ρ η h j x}) ∧
    (∀ (Hh : V × MoveType V d → Fin m) (h : 𝓜.base.Hd) (y : Fin 6 → ℂ) (w : Word d t) D x,
      Measurable (fun η => inner ℂ 𝓜.base.vQ (labJointProd P (𝓜.base.MQ η Hh h y) t w D x 𝓜.base.uQ))) ∧
    (∀ (Hh : V × MoveType V d → Fin m) (h : 𝓜.base.Hd) (w : Word d t) D x (M : ℕ),
      MeasurableSet {η | labHitCount P (𝓜.base.hitQ η Hh h) t w D x ≤ M})

/-- **`FieldMeasRest` from its two halves** (**proved**). -/
theorem fieldMeasRest_of {𝓜 : RDModel2 P Qd t H Qlen r₁ κ c B} {ξ : ℝ} (h1 : MeasSD 𝓜 ξ) (h2 : MeasQ 𝓜) :
    FieldMeasRest 𝓜 ξ :=
  ⟨h1.1, h2.1, h2.2.1, h1.2, h2.2.2.1, h2.2.2.2⟩

end Meas

/-! ## 4. The node shapes -/

section Nodes

variable {d m : ℕ} {Qd : Quadrature d m}

/-- The D7 objects of an instance of a family. -/
abbrev ObjAt (FA : FamA d Qd) (p : Par) (x : Instc d) : Type 1 :=
  D7Obj4 (FA.instA p x) (cutL p.CH x.n x.s) (cutL p.CQ x.n x.s) p.r₁ p.κ p.c p.B

/-- The model of an instance at the D7 objects `o` (`D7Spec4`, `ConcreteD4Defs.lean:283`). -/
abbrev mdl (FA : FamA d Qd) (p : Par) (x : Instc d) (o : ObjAt FA p x) :
    RDModel2 x.P Qd x.t (cutL p.CH x.n x.s) (cutL p.CQ x.n x.s) p.r₁ p.κ p.c p.B :=
  modelA4 (Qd := Qd) (FA.instA p x) p x.Dr x.n x.s x.T o.rq (R7Of4 (FA.instA p x) FA.rHol o)

/-- `o` has the request objects of `o₀` (it may differ in `yS`, `yD`, `ES`). -/
def AgreeQ {FA : FamA d Qd} {p : Par} {x : Instc d} (o o₀ : ObjAt FA p x) : Prop :=
  o = { o₀ with yS := o.yS, yD := o.yD, ES := o.ES }

/-- The rows premise of `D7Exists4Stmt` (`ConcreteD4Defs.lean:582`). -/
def RowsAt (FA : FamA d Qd) (tS : ℕ) (rc : RowCst) : Prop :=
  ∀ (p : Par) (x : Instc d), InstOKA FA tS p x →
    ∃ rep : Word d x.t → StopsDat (FA.instA p x).K (FA.instA p x).X.toV2 → AtomA (FA.instA p x) →
      RowRep x.V d x.t rc.co rc.nR, RepSpec4 FA rc p x rep

/-- The path-cost domination premise of `D7Exists4Stmt` (`ConcreteD4Defs.lean:586`). -/
def ZDom (d : ℕ) (Z14 : SCTransport.PathFam) : Prop :=
  ∀ (V' : Type) [Fintype V'] [DecidableEq V'] (G : SimpleGraph V') [DecidableRel G.Adj],
    (∀ v, G.degree v ≤ d + 1) → ∀ L : List V', SCB26.zN5Fam d V' G L ≤ Z14 V' G L

/-- **Node `d7_stat`** (`StatN18` at the fixed events; `levels.md:259–263`, `packets.md:100`): from the SC-LEVELS
bound `PerLevelN18` carried by `RepSpec4`, aggregated over lengths and offsets with the window radius. -/
def D7StatStmt (d : ℕ) {m : ℕ} (Qd : Quadrature d m) : Prop :=
  ∀ (FA : FamA d Qd) (tS : ℕ) (rc : RowCst) (Z14 : SCTransport.PathFam), SCTransport.IsPathCost d Z14 →
    ZDom d Z14 →
  ∃ C18 : ℝ, 0 ≤ C18 ∧ ∀ (p : Par) (x : Instc d), InstOKA FA tS p x →
    ∀ rep : Word d x.t → StopsDat (FA.instA p x).K (FA.instA p x).X.toV2 → AtomA (FA.instA p x) →
      RowRep x.V d x.t rc.co rc.nR, RepSpec4 FA rc p x rep →
    RD14L.StatN18 x.P (Probe2A5.zWord x.P Z14) C18 (μ14 (FA.instA p x)) (ESrows (FA.instA p x) rep)

/-- **Node `d7_statmeas`** (`StatMeas` at the fixed events; `levels.md:261`). -/
def D7StatMeasStmt (d : ℕ) {m : ℕ} (Qd : Quadrature d m) : Prop :=
  ∀ (FA : FamA d Qd) (tS : ℕ) (rc : RowCst), FA.K2.Ok → ∀ (p : Par) (x : Instc d), InstOKA FA tS p x →
    ∀ rep : Word d x.t → StopsDat (FA.instA p x).K (FA.instA p x).X.toV2 → AtomA (FA.instA p x) →
      RowRep x.V d x.t rc.co rc.nR,
    RD14L.StatMeas (sp13 (FA.instA p x)) (env13 (FA.instA p x)) (ESrows (FA.instA p x) rep)

/-- **Placeholder part `d7_sd`** (`RDHyps2.realSD` and its measurability; `readout.md:43, 68, 100–102, 131`) at a
family and **given** radii (review round, finding 6: the radii are inputs, taken from the request part): at every
instance, local scalars realizing `S` and `D` on `readTable`. Independent of `succP`, `rq`, `ES`. **Not a node**:
expected false over a free family (report §5.3); to be restated at the CA-1 slot (proposal D7-1). -/
def D7SDAt (FA : FamA d Qd) (tS : ℕ) (ru rz rvv re : ℕ → ℝ) : Prop :=
  ∀ (p : Par) (x : Instc d), InstOKA FA tS p x → 0 < p.ξ → p.ξ < 1 →
    ∃ o₁ : ObjAt FA p x, ∀ o : ObjAt FA p x, o.yS = o₁.yS → o.yD = o₁.yD →
      FieldRealSD (mdl FA p x o) p.ξ ru rz rvv re ∧ MeasSD (mdl FA p x o) p.ξ

/-- The v0 shape of `d7_sd` (all radii; kept for comparison, `d7RqSD_of`). -/
def D7SDStmt (d : ℕ) {m : ℕ} (Qd : Quadrature d m) : Prop :=
  ∀ (FA : FamA d Qd) (tS : ℕ), 1 ≤ tS → AFacts4 FA tS → ∀ ru rz rvv re : ℕ → ℝ, D7SDAt FA tS ru rz rvv re

/-- **Placeholder part `d7_rq`** at a family, rows constants, constants and radii (D7-Q: the canonical description
and the request realization; `packets.md:7–44`, `readout.md:131`): at every admissible instance a request datum with
`ReqDatumOK0`, the (R12) interface (`RqMeas`, `EncLocal`, `EncNonDeg`, `RqCert` at the fixed events), and request
realization data at the fixed success predicate with `FieldNormQ`, `FieldRealQ` and `MeasQ`. **Not a node** (review
round, findings 1 and 4): expected false as stated — R-J (`ConcreteD4D7N_rj.lean`) bounds `Q_b` by `scaleQ` on
every path whose departures each have a cluster-free trial, at every `Qlen`; to be sub-split (report §3.2) only
after the RD4 hit repair (proposal U4) and against the CA-1 slot (proposal D7-1). -/
def D7RqAt (FA : FamA d Qd) (tS : ℕ) (rc : RowCst) (Cs Ch Dn Creq Cball : ℕ) (ru rz rvv re : ℕ → ℝ)
    (CQs : ℕ → ℝ → ℝ) : Prop :=
  ∀ (p : Par) (x : Instc d), InstOKA FA tS p x →
    ∀ k : D7Cst, k.Creq = Creq → k.Cball = Cball → ParAdmD FA k p →
    ∀ rep : Word d x.t → StopsDat (FA.instA p x).K (FA.instA p x).X.toV2 → AtomA (FA.instA p x) →
      RowRep x.V d x.t rc.co rc.nR, RepSpec4 FA rc p x rep →
    ∃ o₀ : ObjAt FA p x,
      (∀ w ρ η, ReqDatumOK0 (cutL p.Ccap x.n x.s) (issA (FA.instA p x) w ρ η)
        (RD4V4.auxCl x.P x.t (FA.instA p x).K (FA.instA p x).X (FA.instA p x).Gn (FA.instA p x).Vl)
        (o₀.rq w ρ η)) ∧
      o₀.succP = succD7 (FA.instA p x) o₀.rq ∧
      RqMeas (FA.instA p x) o₀.rq ∧
      EncLocal (dropA (FA.instA p x)) (issA (FA.instA p x)) o₀.rq ∧
      EncNonDeg (issA (FA.instA p x)) o₀.rq ∧
      RqCert (FA.instA p x) o₀.rq Cs Ch Dn (EGD x.P Ch (cutL p.CQ x.n x.s)) (ESrows (FA.instA p x) rep) ∧
      ∀ o : ObjAt FA p x, AgreeQ o o₀ →
        FieldNormQ (mdl FA p x o) ru rz rvv re CQs p.Ccap x.n x.s ∧
        FieldRealQ (mdl FA p x o) ru rz rvv re ∧ MeasQ (mdl FA p x o)

/-- The radii conditions of `D7Exists4Stmt`. -/
def RadOK (ru rz rvv re : ℕ → ℝ) (CQs : ℕ → ℝ → ℝ) : Prop :=
  (∀ B, 0 < ru B ∧ 0 < rz B ∧ rz B ≤ 1 ∧ 0 < rvv B ∧ 0 < re B) ∧ (∀ B C, 0 ≤ CQs B C)

/-- The request part alone, constants first (the v0 node `d7_rq`, with `EncNonDeg` added; not a node). -/
def D7RqStmt (d : ℕ) {m : ℕ} (Qd : Quadrature d m) : Prop :=
  ∀ (FA : FamA d Qd) (tS : ℕ), 1 ≤ tS → AFacts4 FA tS → ∀ (rc : RowCst), RowsAt FA tS rc →
  ∃ (Cs Ch Dn : ℕ) (Creq Cball : ℕ) (ru rz rvv re : ℕ → ℝ) (CQs : ℕ → ℝ → ℝ),
    RadOK ru rz rvv re CQs ∧ D7RqAt FA tS rc Cs Ch Dn Creq Cball ru rz rvv re CQs

/-- **The open placeholder of the split** (review round): constants first; the request part and the `S`/`D` part at
the **same** radii. This is the only hypothesis of `d7_exists4_of_rqsd` besides the node `d7_stat`. Expected false
as frozen (report §5, review round): it is, up to the radii, the `FieldRealSD ∧ MeasSD` and request projections of
`D7Spec4` at the same generality `∀ FA` with `AFacts4`. -/
def D7RqSDStmt (d : ℕ) {m : ℕ} (Qd : Quadrature d m) : Prop :=
  ∀ (FA : FamA d Qd) (tS : ℕ), 1 ≤ tS → AFacts4 FA tS → ∀ (rc : RowCst), RowsAt FA tS rc →
  ∃ (Cs Ch Dn : ℕ) (Creq Cball : ℕ) (ru rz rvv re : ℕ → ℝ) (CQs : ℕ → ℝ → ℝ),
    RadOK ru rz rvv re CQs ∧ D7SDAt FA tS ru rz rvv re ∧ D7RqAt FA tS rc Cs Ch Dn Creq Cball ru rz rvv re CQs

/-- The v0 split shape implies the placeholder (**proved**). -/
theorem d7RqSD_of {d m : ℕ} {Qd : Quadrature d m} (hrq : D7RqStmt d Qd) (hsd : D7SDStmt d Qd) :
    D7RqSDStmt d Qd := by
  intro FA tS htS hA rc hrows
  obtain ⟨Cs, Ch, Dn, Creq, Cball, ru, rz, rvv, re, CQs, hrad, hrq'⟩ := hrq FA tS htS hA rc hrows
  exact ⟨Cs, Ch, Dn, Creq, Cball, ru, rz, rvv, re, CQs, hrad, hsd FA tS htS hA ru rz rvv re, hrq'⟩

/-- **Node `d7_charge`** (`SuccCharge` at the fixed success predicate; `packets.md:44`): under `EncLocal`, the
successes of the actual path are its encoded issued requests, so `RqCert` is `SuccCharge`. -/
def D7ChargeStmt (d : ℕ) {m : ℕ} (Qd : Quadrature d m) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] {K2 : PhiConst2} {P : DirectedProblem V d} {t : ℕ}
    (A : InstA m K2 P t) (rHol : ℝ) (p : Par) (Dp : V → ℝ) (n : ℕ) (s T : ℝ)
    (o : D7Obj4 A (cutL p.CH n s) (cutL p.CQ n s) p.r₁ p.κ p.c p.B) (Cs Ch Dn : ℕ)
    (EG : Word d t → Finset (ℕ × ℕ)),
    o.succP = succD7 A o.rq → EncLocal (dropA A) (issA A) o.rq → RqCert A o.rq Cs Ch Dn EG o.ES →
    RD14L.SuccCharge ((modelA4 (Qd := Qd) A p Dp n s T o.rq (R7Of4 A rHol o)).base.toReqSys p.ξ) P
      Cs Ch Dn (sp13 A) (env13 A) EG o.ES

/-- **Node `d7_succmeas`** (`SuccMeas` at the fixed success predicate): from `RqMeas`, refilling the (Z12) trials and
the (A20) atom forgotten by `Hid2.drop`. -/
def D7SuccMeasStmt (d : ℕ) {m : ℕ} (Qd : Quadrature d m) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] {K2 : PhiConst2} {P : DirectedProblem V d} {t : ℕ}
    (A : InstA m K2 P t) (rHol : ℝ) (p : Par) (Dp : V → ℝ) (n : ℕ) (s T : ℝ)
    (o : D7Obj4 A (cutL p.CH n s) (cutL p.CQ n s) p.r₁ p.κ p.c p.B),
    o.succP = succD7 A o.rq → RqMeas A o.rq →
    RD14L.SuccMeas ((modelA4 (Qd := Qd) A p Dp n s T o.rq (R7Of4 A rHol o)).base.toReqSys p.ξ)

end Nodes

end CritFPTAS.ConcreteD4.D7
