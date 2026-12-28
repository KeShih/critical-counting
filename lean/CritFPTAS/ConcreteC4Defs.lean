import CritFPTAS.ConcreteBDefs
import CritFPTAS.ReadoutAsm4Defs

/-!
# ConcreteC v4 (K-BD-VALS v4): definitions and statement shapes (`ConcreteC4Defs`, sorry-free)

Line `concretec`, v4 re-point (key `concretec4`); design log `reports/CONCRETEC4-design.md`.  The owner Prop is
`ReadoutAsm4.ConcreteC4 F tS` (`ReadoutAsm4Defs.lean:361`): `F.Src.Ok d`, positive radii `F.rad`, and SC-B25 v4's pin
`SCB25.KBDValsAt4` (`SCB25V4Defs.lean:410`) at every admissible instance of the family.  Sorry-free: definitions and
`Prop`-valued statements only.  No existing module is edited.

## What this layer does
It re-points the stage-1 reduction of K-BD-VALS (`ConcreteBDefs.lean`, CONCRETEB-design §4.1, all nodes proved) from
Φ v3 (`KBDPin`, `KBDPt.Ok`) to Φ v4 (`KBDPin4`, `KBDPt.Ok4`).  Only two clause families change, verbatim as in
`KBDPt.Ok4`: the DEC fibre runs over `pieceSet4`/`nameSet4`/`termB25V4`, and each copy carries `PredXLink4`.
Everything else is the v3 object, imported unchanged: the envelopes `CycEnv`/`ScalEnv`/`EnlEnv`/`LoadEnv`, `SrcConst`,
`M4Env`, `copyHypsSrc`, `b28OkSrc`, `ActGood`, and the `ℰ_U` clause `EUOk` (its family type is definitionally the
v4 one: Φ v4 changes only the universe, not the (A20) tag type; checked by `example` in the design log §4).
The radii are a fixed definition `radC k r` ("activity last", `combination.md:101, 118`), not an existential.

## Named hypotheses (LOCAL_WORKFLOW §2.6)
* `KBDSrcAt4 … k r EU` — **stage 2 of K-BD-VALS v4** (the instance construction of the decorations, priority
  lists, copies, ties and loads of Φ v4 at the true family; CONCRETEB-design §4.2 re-pointed).  OPEN, this line's own
  obligation, blocked on the true raw D6 data (`Fam4`, ConcreteA stage CA-1).  Its clauses are those of
  `KBDPin4.Ok` verbatim except the four derived families that stage 1 proves (copy loads, (B28) load, (M4) count,
  (W9) activity).
* `ConcreteB.EUOk … (EU τ)` — the `ℰ_U` part of `KBDPin4.Ok`; owner ConcreteD (SC-STOPS `U7M3Concl` through the
  proved v3 adapter `ConcreteB.euOk_of_sys_proof`).
* The family couplings `F.Src.Ok d` and `F.rad = radC k r` (the K-BD constants are ConcreteC's; the family is built
  by ConcreteA).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.ConcreteC4

open Finset Real MeasureTheory
open CritFPTAS.SC.Phi
open CritFPTAS.SCB25
open CritFPTAS.SCCube
open CritFPTAS.SCProb (pathSum)
open CritFPTAS.ConcreteB (SrcConst CycEnv ScalEnv EnlEnv LoadEnv M4Env copyHypsSrc b28OkSrc ActGood EUOk)

/-! ## 1. Source-level pin data on Φ v4 -/

section PinSrc4

variable {V : Type} [Fintype V] [DecidableEq V] {d m t : ℕ} {Tag : Type} [Fintype Tag] [DecidableEq Tag]

/-- **`KBDPt.Ok4` at source level** (`SCB25V4Defs.lean:356`; v3 `ConcreteB.ptOkSrc`, `ConcreteBDefs.lean:180`): the
(W9) activity at `ρa`, `(M4)` by `M4Env`, the copies by `copyHypsSrc` with `PredXLink4`, the (B28) loads by
`b28OkSrc`; the DEC fibre over Φ v4's placements and every other clause verbatim. -/
def ptOkSrc4 (pd : KBDPt d m t) (K : PhiConst2) (P : DirectedProblem V d) (X : Hid3.HidIdx3 V d)
    (Gn : UnivGen d) (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V) (Qd : AH.Quadrature d m)
    (Src : KBDSrc) (τ : KBDTol) (w : Word d t) (η : Hid2.Hid K X.toV2)
    (a : (mkIn4Pi K P X Gn Vl (piBare P)).toIn2.A20H K) (u : Fin 3 → ℂ) (z v : ℂ)
    (lp : List (Letter d) → Fin d → ℂ) (E : ℝ) (k : SrcConst) (ρa : ℝ) : Prop :=
  -- W9 at activity `ρa` (`combination.md:110`)
  (∀ D, 0 ≤ pd.wtD D ∧ pd.wtD D ≤ Src.B0 ^ (1 + pd.kD D) * ρa ^ pd.kD D) ∧
  (∀ D, pd.rD D ≤ Src.cW * (1 + pd.kD D)) ∧
  (∀ D, pd.wcode D ∈ SC.Words.witnessLists K.g (permBare P w) (pd.rD D)) ∧
  (∀ D D', pd.kD D = pd.kD D' → pd.rD D = pd.rD D' → pd.wcode D = pd.wcode D' → D = D') ∧
  -- DEC over Φ v4's placements, verbatim from `KBDPt.Ok4` (`combination.md:103`)
  (∀ ρ D₀, ∑ R ∈ ((mkIn4Pi K P X Gn Vl (piBare P)).pieceSet4 K t).powerset,
      ∑ D ∈ ((mkIn4Pi K P X Gn Vl (piBare P)).nameSet4 K t).powerset,
        (if pd.decOf ρ R D = D₀ then termB25V4 K P X Gn Vl w ρ η a u z v R D else 0) =
      (pd.wtD D₀ : ℂ) * (pd.MD D₀).Zdec ρ) ∧
  -- P4 (`combination.md:102–103`); (M4) by the marked-list system
  (∀ D, (pd.MD D).reqSys.A.CopyEdge) ∧
  (∀ D, M4Env (pd.MD D) k) ∧
  (∀ D, ∀ L, ∀ j ∈ (pd.MD D).T L, ∑ r : Fin m, (Qd.post ((w j).2 : ℕ) r : ℂ) * (pd.MD D).f L j r = 0) ∧
  (∀ D L j r, ‖(pd.MD D).f L j r‖ ≤ 1) ∧
  (∀ D L, (pd.MD D).cL L = ∑ s, pd.Wsel D L s * (pd.copy D L s).M.Zopt τ.α (pd.copy D L s).Del) ∧
  (∀ D L s, copyHypsSrc (pd.copy D L s) K.g Src.Ddeg (cPiB25 d) Src.Cmk τ.η τ.α τ.ξL E k ρa ∧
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
  -- TIES, verbatim (`ties.md:50–64`)
  (∀ D, (pd.ties D).Ok τ.q Src.Nt Src.κt Src.εt (τ.χ' / 2) E Src.Cext ((permBare P w).card : ℝ)) ∧
  -- B28 at source level (`combination.md:78`)
  b28OkSrc pd.b28 w lp k ρa E

/-- The type of the `ℰ_U` family of a v4 pin (`KBDPin4.EU`, `SCB25V4Defs.lean:342`); definitionally
`ConcreteB.EUFam` (Φ v4 changes only the universe). -/
abbrev EUFam4 (K : PhiConst2) (P : DirectedProblem V d) (X : Hid3.HidIdx3 V d) (Gn : UnivGen d)
    (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V) : Type :=
  Word d t → Finset V × Finset V → SCB26.PhiEnv K X.toV2 →
    (mkIn4Pi K P X Gn Vl (piBare P)).toIn2.A20H K → ℝ

/-- **`KBDPin4.Ok` at source level** (`SCB25V4Defs.lean:392`; v3 `ConcreteB.pinOkSrc`): integrability verbatim and
the point clauses at source level at activity `ρa` (the `ℰ_U` clauses are `ConcreteB.EUOk`). -/
def pinOkSrc4 {K : PhiConst2} {P : DirectedProblem V d} {X : Hid3.HidIdx3 V d} {Gn : UnivGen d}
    {Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V} (pin : KBDPin4 K P X Gn Vl)
    (Qd : AH.Quadrature d m) (n : ℕ) (T : ℝ) (Src : KBDSrc) (τ : KBDTol) (k : SrcConst) (ρa : ℝ)
    (ρu ν rv : ℝ) : Prop :=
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
      ptOkSrc4 (pin.pt w η a u z v) K P X Gn Vl Qd Src τ w η a u z v (pin.lpred η a u z v)
        (scoreB26 K P X pin.EU Src.C₀ w η a) k ρa)

/-- **Stage-2 obligation v4 (OPEN, this line's own)**: with the instance's `ℰ_U` family `EU τ`, at every
tolerance package `τ` and every activity `ρa ∈ (0, (k τ).ρmax]`, a v4 pin with source-level data at the constants
`k τ` on the ball of radii `r τ ρa` (`combination.md:58, 97, 101, 118`; v3 `ConcreteB.KBDSrcAt`). -/
def KBDSrcAt4 (K : PhiConst2) (P : DirectedProblem V d) (Qd : AH.Quadrature d m) (n : ℕ) (T : ℝ)
    (X : Hid3.HidIdx3 V d) (Gn : UnivGen d) (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V)
    (Src : KBDSrc) (k : KBDTol → SrcConst) (r : KBDTol → ℝ → ℝ × ℝ × ℝ)
    (EU : KBDTol → EUFam4 K P X Gn Vl) : Prop :=
  ∀ τ : KBDTol, τ.Pos → ∀ ρa : ℝ, 0 < ρa → ρa ≤ (k τ).ρmax →
    ∃ pin : KBDPin4 K P X Gn Vl, pin.EU = EU τ ∧
      pinOkSrc4 pin Qd n T Src τ (k τ) ρa (r τ ρa).1 (r τ ρa).2.1 (r τ ρa).2.2

end PinSrc4

/-! ## 2. The radii, "activity last" (a fixed definition of the constants) -/

open Classical in
/-- **The activity at tolerance `τ`**: an admissible activity (`ConcreteB.ActGood`) when one exists (always, at
positive `τ` and `(k τ).Ok`: node `act_exists`), else `1`.  Depends on the constants `k` only. -/
def ρaOf (k : KBDTol → SrcConst) (τ : KBDTol) : ℝ :=
  if h : ∃ ρa : ℝ, ActGood (k τ) τ ρa then Classical.choose h else 1

/-- **The radii map of K-BD-VALS v4** (`combination.md:97, 101, 118`): `r τ` at the activity `ρaOf k τ`.  ConcreteC's
value of the family field `Fam4.rad`; a function of the constants `k, r` and the tolerance only. -/
def radC (k : KBDTol → SrcConst) (r : KBDTol → ℝ → ℝ × ℝ × ℝ) (τ : KBDTol) : ℝ × ℝ × ℝ :=
  r τ (ρaOf k τ)

/-! ## 3. Statement shapes -/

/-- **Stage-1 target shape, v4** (v3 `ConcreteB.KBDValsTargetStmt` with the explicit radii `radC k r`): positive
radii, and every instance with `EUOk` and `KBDSrcAt4` carries SC-B25 v4's pin `KBDValsAt4` at `radC k r`. -/
def KBDValsTargetStmt4 (k : KBDTol → SrcConst) (r : KBDTol → ℝ → ℝ × ℝ × ℝ) : Prop :=
  (∀ τ : KBDTol, τ.Pos → 0 < (radC k r τ).1 ∧ 0 < (radC k r τ).2.1 ∧ 0 < (radC k r τ).2.2) ∧
    ∀ {d : ℕ} (K : PhiConst2) (Src : KBDSrc), Src.Ok d →
    ∀ {V : Type} [Fintype V] [DecidableEq V] {m t : ℕ} (P : DirectedProblem V d)
      (Qd : AH.Quadrature d m) (n : ℕ) (T : ℝ) {Tag : Type} [Fintype Tag] [DecidableEq Tag]
      (X : Hid3.HidIdx3 V d) (Gn : UnivGen d) (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V)
      (EU : KBDTol → EUFam4 K P X Gn Vl),
      (∀ τ : KBDTol, τ.Pos → EUOk K P X Gn Vl Src (EU τ)) →
      KBDSrcAt4 K P Qd n T X Gn Vl Src k r EU →
      KBDValsAt4 K P Qd n T X Gn Vl Src (radC k r)

/-! ## 4. The family form (the owner Prop `ReadoutAsm4.ConcreteC4`) -/

section Fam

open CritFPTAS.AH CritFPTAS.ReadoutAsm CritFPTAS.ReadoutAsm4

variable {d m : ℕ} {Qd : Quadrature d m}

/-- The `ℰ_U` families of the instances of a family (one per tolerance package). -/
abbrev EUFamF (F : Fam4 d Qd) : Type 1 :=
  (p : Par) → (x : Instc d) → KBDTol →
    EUFam4 F.K2 x.P (F.inst p x).X (F.inst p x).Gn (F.inst p x).Vl

/-- **The `ℰ_U` clauses at every admissible instance** (owner ConcreteD, through `ConcreteB.euOk_of_sys_proof`). -/
def EUOkFam (F : Fam4 d Qd) (tS : ℕ) (EU : EUFamF F) : Prop :=
  ∀ (p : Par) (x : Instc d), InstOK4 F tS p x → ∀ τ : KBDTol, τ.Pos →
    EUOk F.K2 x.P (F.inst p x).X (F.inst p x).Gn (F.inst p x).Vl F.Src (EU p x τ)

/-- **Stage 2 at every admissible instance** (OPEN, this line's own; blocked on the true raw D6 data). -/
def KBDSrcFam (F : Fam4 d Qd) (tS : ℕ) (k : KBDTol → SrcConst) (r : KBDTol → ℝ → ℝ × ℝ × ℝ) (EU : EUFamF F) : Prop :=
  ∀ (p : Par) (x : Instc d), InstOK4 F tS p x →
    KBDSrcAt4 F.K2 x.P Qd x.n x.T (F.inst p x).X (F.inst p x).Gn (F.inst p x).Vl F.Src k r (EU p x)

end Fam

end CritFPTAS.ConcreteC4
