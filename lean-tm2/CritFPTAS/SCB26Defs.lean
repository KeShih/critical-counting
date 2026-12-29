import CritFPTAS.Probe2A5Bare
import CritFPTAS.SCStopsDefs
import CritFPTAS.AHM2v2Defs
import CritFPTAS.SCTransportBDefs
import CritFPTAS.SCLargeDefs
import CritFPTAS.SCCutsPreDefs
import CritFPTAS.ScaleLocal
import CritFPTAS.d6phi3Defs
import CritFPTAS.SCProbBridgeDefs

/-!
# SC-B26 (obligation `scb26`): definitions, frozen interfaces, and statement shapes (sorry-free)

Design report: `formalization/reports/SCB26-design.md`.
Sources: `proof/combination.md:23-28, 76-89`, `proof/readout.md:45-50, 72`, `proof/packets.md` (R10),
`proof/interpolation.md:5, 91`, `proof/scale.md:266`, `PARAMS-SC.md` (rows 6a, 51a, 55, 60, 62),
`reports/simplify/probe2/A5-VERDICT.md`, `PROBE2-SYNTHESIS.md` §4.3, `PROBE3-SYNTHESIS.md` §2.9.

Everything here is a definition or a `Prop`-valued statement shape (zero `sorry`).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCB26

open Finset Real MeasureTheory
open CritFPTAS.Probe2A5 (admRate cstar b26K Q1Word IsPathCostAt zWord biasBare N17R3 R19Dom R19Rep
  c19Of B26Rep jointLaw CondMoment ProbAC)

/-! ## 1. Upstream frozen interface (LOCAL_WORKFLOW §4c) -/

/-- Frozen `SCStops.U7M3StmtV1` copied verbatim from `frozen/scstops/SCStopsV1.lean:94-119` (sha256 `e1ee272ad53b7e86e2db45274ca774c9d36c6e7dd1e38990c3c086985c341b2f`). -/
def U7M3Iface (d : ℕ) : Prop :=
  ∀ (CB M Nst A0 M1 : ℕ) (Ce eps β κ κ₁ lo hi Cobs Cg bp C5 C15 κN : ℝ)
    (CK α ω CJ b Crho C9 c1 c2 : ℝ) (Kw Cb δW δ' ε' κ'' κ' c17 C17 CZ2 Cx ηx : ℝ)
    (Kmult c0 : ℕ),
    1 ≤ M → 0 ≤ β → 0 < κ → 2 * κ < κ₁ → κ₁ < κN / 4 → 0 ≤ Cg → 4 * Cg ≤ M * κN →
    0 ≤ Cobs → bp * M < β → 0 ≤ C5 → 0 ≤ C15 →
    2 ≤ d → 1 ≤ A0 → A0 ≤ M → 1 ≤ M1 → 0 ≤ eps → 0 ≤ CK → CK ≤ Ce →
    (1 - α * (1 - ω)) * Real.log d ≤ eps → 0 ≤ b →
    b * A0 + 2 * eps < 2 * Real.log d → b * M / M1 + 2 * eps < 2 * Real.log d →
    b < c1 → 0 < c2 → 2 * eps / A0 < min (c1 - b) c2 → 0 ≤ Crho → 0 ≤ CJ → 0 ≤ C9 →
    1 ≤ Kw → 0 ≤ Cb → 0 ≤ δW → 2 * δW < κ'' → κ'' ≤ κ' → 0 < δ' → δ' ≤ ε' →
    0 < c17 → 0 ≤ C17 → 0 ≤ CZ2 → 0 ≤ Cx → 0 ≤ ηx → ηx < δ' →
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κU : ℝ, 0 < κU → κU ≤ κ₀ →
      ∃ cU CU CM3 CU7 : ℝ, 0 < cU ∧ 0 < CU ∧ 0 ≤ CM3 ∧ 0 ≤ CU7 ∧
        ∀ {Ω ι Λ Y Ex P K : Type} [Fintype Ω] [Fintype ι] [Fintype Λ] [Fintype Ex] [Nonempty Ex]
          [Fintype P] [Fintype K] [DecidableEq Y] [DecidableEq P] [DecidableEq K]
          (μ : Ω → ℝ) (X : SCStops.Sys Ω ι Λ Y Ex P K) (Z Yb : ℝ),
          SCStops.IsProb μ → 0 ≤ Z → 0 ≤ Yb →
          X.U6In d A0 Ce eps lo hi →
          (∀ k, X.U3In CB M Nst Cobs Cg bp C5 C15 κN (univ.filter (fun i => X.win i = k)) μ Z) →
          (∀ k, X.U5In d A0 M Nst M1 CK α ω CJ b Crho C9 c1 c2 C15 Cg κN
            (univ.filter (fun i => X.win i = k)) μ Z) →
          X.M3In d Cb Kmult c0 → X.U7In d μ ε' κ' c17 C17 CZ2 Cx ηx Z Yb →
          X.U7M3Concl d CB M Nst β κ κ₁ κU δ' ε' κ'' Kw Cb δW μ Z Yb cU CU CM3 CU7

/-! ## 2. Fixed-radius obstacle count `R^obs` and frozen cost list `Z` -/

/-- Bare close-failure count at fixed radius `r` (`scale.md:266`, `interpolation.md:5`). -/
def rObsR {V : Type*} [DecidableEq V] {d : ℕ} (r : ℕ) (P : DirectedProblem V d) : Fn d :=
  cumSum P.bareLiveP (P.bareCloseInd r)

/-- Two-move obstacle count `R^obs` (`interpolation.md:5, 91`, `PARAMS-SC.md` row 51a). -/
def rObs {V : Type*} [DecidableEq V] {d : ℕ} (P : DirectedProblem V d) : Fn d :=
  rObsR 2 P

/-- Exponential-moment rate `1 / (2 r d^r)` for `rObsR` (`scale.md:266`). -/
def aObsR (d r : ℕ) : ℝ := 1 / (2 * (r : ℝ) * (d : ℝ) ^ r)

/-- Canonical `R^obs` rate `a_obs = 1 / (4 d^2)` (`PARAMS-SC.md` row 51a, A5 R1a). -/
def aObs (d : ℕ) : ℝ := aObsR d 2

/-- Backbone cost `pcN1a + ∑_{v ∈ P} V0c` matching `SCLevels.zN5` (`levels.md:55-57`). -/
def zN5Fam (d : ℕ) : SCTransport.PathFam :=
  fun V _ _ G _ P => SCPathCount.pcN1a d V G P + ∑ x ∈ P.toFinset, SCCutsPre.V0c G d x

/-- Frozen (B26) path-cost family combining `zTB2`, `pcN1a`, and finitely many `pcN1b` (`transport.md:3`, `A5-VERDICT.md` §5). -/
def zB26 (d : ℕ) (K c₀ : ℝ) (Cj : ℕ) (etas : List ℝ) : SCTransport.PathFam :=
  fun V _ _ G _ P =>
    SCTransportB.zTB2 G d K c₀ Cj (SCCutsPre.cutCharge G d) P +
      SCPathCount.pcN1a d V G P +
      (etas.map (fun η => SCPathCount.pcN1b d η V G P)).sum

/-- Frozen (B26) word cost including `1 + R^obs` (`combination.md:23-28`, `A5-VERDICT.md` §5). -/
def zB26Word {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)
    (K c₀ : ℝ) (Cj : ℕ) (etas : List ℝ) (t : ℕ) (w : Word d t) : ℝ :=
  zWord P (zB26 d K c₀ Cj etas) w + (1 + rObs P t w)

/-! ## 3. Rates, M2 constants, integrated shapes, D6 environment, and kernel bridge -/

/-- Route-D rate for `ℰ_U + C₀ (1 + R^obs)` (`combination.md:23-28`, `PARAMS-SC.md` row 60). -/
def cTotRouteD (d : ℕ) (cU CU cQ C₀ : ℝ) : ℝ :=
  min (cstar cU CU cQ) (aObs d / C₀) / 2

/-- Route-E rate for `ℰ_U + C₀ (1 + R^obs) + ℰ_RO` (`combination.md:23-28`, `PROBE2-SYNTHESIS.md` §4.3). -/
def cTotRouteE (d : ℕ) (cU CU cQ cRO C₀ : ℝ) : ℝ :=
  min (min (cstar cU CU cQ) cRO) (aObs d / C₀) / 3

/-- Entropy-duality rate `admRate (1 / (2 (C₁ + 1))) (1 / 2) A B cQ` (`levels.md:255`). -/
def entRate (C₁ A B cQ : ℝ) : ℝ :=
  admRate (1 / (2 * (C₁ + 1))) (1 / 2) A B cQ

/-- Integrated (B26) shape on any measure space (`combination.md:23-26`, `AHRDv2Model.lean:51-73`). -/
def B26ScoreInt {V : Type} [Fintype V] [DecidableEq V] {d m : ℕ}
    (P : DirectedProblem V d) (Qd : AH.Quadrature d m) (n : ℕ) (T : ℝ) (t : ℕ)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : Word d t → Ω → ℝ) (c C : ℝ) : Prop :=
  Integrable (fun η => AH.bareE P Qd n T t (fun w _ => Real.exp (c * X w η))) μ ∧
  ∫ η, AH.bareE P Qd n T t (fun w _ => Real.exp (c * X w η)) ∂μ ≤
    C * (2 * (n : ℝ) + 2) ^ C * Real.exp (C * T)

/-- Pathwise domination of `∑_j R⁰_j` by (N17) at `b₁` plus `B Z` (`readout.md:72`). -/
def BslDom {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} (P : DirectedProblem V d) (t : ℕ)
    {Sp St : Type*} (Zw : Word d t → ℝ) (F : ℝ → Word d t → Sp → St → ℝ)
    (Bsl : Word d t → Sp → St → ℕ → Fin d → ℂ) (b₁ A B : ℝ) : Prop :=
  ∀ w : Word d t, (P.bareRun w).isSome → ∀ (σ : Sp) (τ : St),
    AH.bslSumW t (Bsl w σ τ) ≤ A * F b₁ w σ τ + B * Zw w

/-- Non-spin environment `(status, trials, (u, ρ, θ))` of D6-HID v2 (`SCPhi2Hid.lean:169`). -/
abbrev PhiEnv {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
    (K : SC.Phi.PhiConst2) (X : SC.Phi.Hid2.HidIdx V d) : Type :=
  (X.St → Bool) × SC.Phi.Hid2.Z12Om K X × SC.Phi.Hid2.Cont V X.St

/-- Projection of `Hid2.Hid` onto `(status, trials, cont)` (`SCPhi2Hid.lean:205-220`). -/
def phiEnv {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
    (K : SC.Phi.PhiConst2) (X : SC.Phi.Hid2.HidIdx V d) (η : SC.Phi.Hid2.Hid K X) :
    PhiEnv K X :=
  (SC.Phi.Hid2.status K X η, SC.Phi.Hid2.trials K X η, SC.Phi.Hid3.cont K X η)

/-- Masked bare-word functional for the kernel bridge (`combination.md:23-27`, `SCProbBridgeDefs.lean:27`). -/
def bareMaskFn {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)
    (n : ℕ) (T : ℝ) (f : Fn d) : Fn d :=
  fun t w => if (P.bareRun w).isSome then AH.maskBare P n T w * f t w else 0

/-- Masked bare indicator lifted to oldest-first lists (`ProbePRED.lean:457`, `SCProbBridgeDefs.lean:27`). -/
def bareMaskInd {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)
    (n : ℕ) (T : ℝ) : List (Letter d) → ℝ :=
  SCProb.liftFn (fun _ w => if (P.bareRun w).isSome then AH.maskBare P n T w else 0)

/-- The lifted bare mask takes values in `[0, 1]` (`pivots.md:106`, `ProbePRED.lean:457`). -/
theorem bareMaskInd_bounds {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)
    (n : ℕ) (T : ℝ) (v : List (Letter d)) :
    0 ≤ bareMaskInd P n T v ∧ bareMaskInd P n T v ≤ 1 := by
  unfold bareMaskInd SCProb.liftFn AH.maskBare
  dsimp only
  split_ifs <;> norm_num

/-! ## 4. Node statement shapes (P16: constants before inputs) -/

/-- Node 1 (`rObs_q1Word`): fixed-radius `R^obs` exponential moment and `Q1Word` bounds (`scale.md:266`, `interpolation.md:5, 91`). -/
def RObsQ1Stmt (d : ℕ) : Prop :=
  ∀ r : ℕ, 1 ≤ r →
    0 < aObsR d r ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (t : ℕ),
      (∀ w : Word d t, 0 ≤ rObsR r P t w) ∧
      nomE (fun tt w => Real.exp (aObsR d r * rObsR r P tt w)) t ≤ 2 ∧
      Q1Word P t (rObsR r P t) (aObsR d r) 2 ∧
      Q1Word P t (fun w => 1 + rObsR r P t w) (aObsR d r) (2 * Real.exp (aObsR d r))

/-- Node 2 (`frozenZ_isPathCost`): frozen cost list `zB26` is `IsPathCost`, dominates all component costs, plus finite-list closure (`transport.md:3`, `A5-VERDICT.md` §5). -/
def FrozenZStmt (d : ℕ) : Prop :=
  (∀ (Zs : List SCTransport.PathFam), Zs ≠ [] → (∀ Z ∈ Zs, SCTransport.IsPathCost d Z) →
    SCTransport.IsPathCost d (fun V _ _ G _ P => (Zs.map (fun Z => Z V G P)).sum)) ∧
  ∃ K₀ : ℝ, 1 ≤ K₀ ∧ ∀ (K c₀ : ℝ) (Cj : ℕ) (etas : List ℝ),
    K₀ ≤ K → 0 < c₀ → (∀ η ∈ etas, 0 < η) →
      SCTransport.IsPathCost d (zB26 d K c₀ Cj etas) ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (∀ v, G.degree v ≤ d + 1) → ∀ P : List V,
          1 ≤ zB26 d K c₀ Cj etas V G P ∧
          1 + SCTransport.thetaDy G d K (SCTransport.setA G P) ≤ zB26 d K c₀ Cj etas V G P ∧
          1 + ∑ v ∈ SCTransport.setA G P, SCCutsPre.V0c G d v ≤ zB26 d K c₀ Cj etas V G P ∧
          SCPathCount.pcN1a d V G P ≤ zB26 d K c₀ Cj etas V G P ∧
          zN5Fam d V G P ≤ zB26 d K c₀ Cj etas V G P ∧
          SCLarge.zL G d K (SCCutsPre.cutCharge G d) P ≤ zB26 d K c₀ Cj etas V G P ∧
          SCTransportB.zTB1 G d K (SCCutsPre.cutCharge G d) P ≤ zB26 d K c₀ Cj etas V G P ∧
          SCTransportB.zTB2 G d K c₀ Cj (SCCutsPre.cutCharge G d) P ≤ zB26 d K c₀ Cj etas V G P ∧
          (∀ η ∈ etas, SCPathCount.pcN1b d η V G P ≤ zB26 d K c₀ Cj etas V G P)

/-- Node 3 (`q1Word_finsum`): finite-sum closure of `Q1Word` and `zWord + R` combination (`transport.md:3`, `static.md:9`). -/
def Q1WordFinSumStmt (d : ℕ) : Prop :=
  (∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (t : ℕ)
      (ι : Type) (s : Finset ι), s.Nonempty →
      ∀ (Zw : ι → Word d t → ℝ) (c N : ι → ℝ) (c₀ : ℝ),
        (∀ k ∈ s, ∀ w, (P.bareRun w).isSome → 0 ≤ Zw k w) →
        0 ≤ c₀ → (∀ k ∈ s, (s.card : ℝ) * c₀ ≤ c k) →
        (∀ k ∈ s, Q1Word P t (Zw k) (c k) (N k)) →
        Q1Word P t (fun w => ∑ k ∈ s, Zw k w) c₀ ((∑ k ∈ s, N k) / s.card)) ∧
  (∀ (Z : SCTransport.PathFam) (cQ : ℝ) (CQ : ℕ) (a NR : ℝ),
      0 < cQ → 0 < a → IsPathCostAt d Z cQ CQ →
      ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (n t : ℕ),
        AH.admCard (Fintype.card V) n →
        ∀ (R : Word d t → ℝ), (∀ w, 0 ≤ R w) → Q1Word P t R a NR →
          Q1Word P t (fun w => zWord P Z w + R w) (min cQ a / 2)
            ((2 * (2 * (n : ℝ) + 2) ^ CQ + NR) / 2))

/-- Node 4 (`adm_finsum_bare`): finite-sum closure (A5.5, G8 N3) on `bareE` and `B26ScoreInt` (`static.md:9`, `combination.md:23-28`). -/
def AdmFinSumBareStmt (d : ℕ) : Prop :=
  (∀ (V : Type) [Fintype V] [DecidableEq V] (m : ℕ) (P : DirectedProblem V d)
      (Qd : AH.Quadrature d m) (n : ℕ) (T : ℝ) (t : ℕ) (Sp ι : Type) [Fintype Sp]
      (s : Finset ι), s.Nonempty →
      ∀ (μ : Sp → ℝ) (X : ι → Word d t → Sp → ℝ) (c N : ι → ℝ) (c₀ : ℝ),
        (∀ σ, 0 ≤ μ σ) →
        (∀ k ∈ s, ∀ w σ, (P.bareRun w).isSome → 0 ≤ X k w σ) →
        0 ≤ c₀ → (∀ k ∈ s, (s.card : ℝ) * c₀ ≤ c k) →
        (∀ k ∈ s, AH.bareE P Qd n T t (fun w _ => ∑ σ, μ σ * Real.exp (c k * X k w σ)) ≤ N k) →
        AH.bareE P Qd n T t (fun w _ => ∑ σ, μ σ * Real.exp (c₀ * ∑ k ∈ s, X k w σ)) ≤
          (∑ k ∈ s, N k) / s.card) ∧
  (∀ (V : Type) [Fintype V] [DecidableEq V] (m : ℕ) (P : DirectedProblem V d)
      (Qd : AH.Quadrature d m) (n : ℕ) (T : ℝ) (t : ℕ)
      (Ω ι : Type) [MeasurableSpace Ω] (μ : Measure Ω) (s : Finset ι) (hs : s.Nonempty)
      (X : ι → Word d t → Ω → ℝ) (c C : ι → ℝ) (c₀ : ℝ),
        (∀ k ∈ s, ∀ w η, 0 ≤ X k w η) →
        (∀ k ∈ s, ∀ w, Measurable (fun η => X k w η)) →
        0 ≤ c₀ → (∀ k ∈ s, (s.card : ℝ) * c₀ ≤ c k) → (∀ k ∈ s, 0 ≤ C k) →
        (∀ k ∈ s, B26ScoreInt P Qd n T t μ (X k) (c k) (C k)) →
        B26ScoreInt P Qd n T t μ (fun w η => ∑ k ∈ s, X k w η) c₀ (s.sup' hs C))

/-- Node 5 (`b26_tot_bare`): Route-D and Route-E `ℰ_tot` on `bareE` in M2 shape (`combination.md:23-28`, `PARAMS-SC.md` row 60). -/
def B26TotBareStmt (d : ℕ) : Prop :=
  (∀ (cU CU cQ KQ C₀ : ℝ) (CQ : ℕ),
      0 < cU → 0 < CU → 0 < cQ → 0 ≤ KQ → 0 < C₀ →
      0 < cTotRouteD d cU CU cQ C₀ ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (m : ℕ) (P : DirectedProblem V d)
        (Qd : AH.Quadrature d m) (n : ℕ) (T : ℝ) (t : ℕ) (Sp St : Type) [Fintype Sp]
        (μ : St → Sp → ℝ) (Zw : Word d t → ℝ) (ℰU : Word d t → Sp → St → ℝ),
        (∀ τ σ, 0 ≤ μ τ σ) → (∀ τ, ∑ σ, μ τ σ ≤ 1) →
        (∀ w, 0 ≤ Zw w) → (∀ w, (P.bareRun w).isSome → ∀ σ τ, 0 ≤ ℰU w σ τ) →
        (∀ w, (P.bareRun w).isSome → ∀ τ,
          ∑ σ, μ τ σ * Real.exp (cU * ℰU w σ τ) ≤ Real.exp (CU * (Zw w + biasBare P w))) →
        Q1Word P t Zw cQ (KQ * (2 * (n : ℝ) + 2) ^ CQ) →
        ∀ τ : St,
          let K := b26K (max KQ (2 * Real.exp (aObs d))) CQ cQ
          AH.bareE P Qd n T t (fun w _ => ∑ σ, μ τ σ *
            Real.exp (cTotRouteD d cU CU cQ C₀ * (ℰU w σ τ + C₀ * (1 + rObs P t w)))) ≤
            K * (2 * (n : ℝ) + 2) ^ K * Real.exp (K * T)) ∧
  (∀ (cU CU cQ KQ cRO KRO cQRO C₀ : ℝ) (CQ CRO : ℕ),
      0 < cU → 0 < CU → 0 < cQ → 0 ≤ KQ → 0 < cRO → 0 ≤ KRO → 0 < cQRO → 0 < C₀ →
      0 < cTotRouteE d cU CU cQ cRO C₀ ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (m : ℕ) (P : DirectedProblem V d)
        (Qd : AH.Quadrature d m) (n : ℕ) (T : ℝ) (t : ℕ) (Sp St : Type) [Fintype Sp]
        (μ : St → Sp → ℝ) (Zw : Word d t → ℝ) (ℰU ℰRO : Word d t → Sp → St → ℝ),
        (∀ τ σ, 0 ≤ μ τ σ) → (∀ τ, ∑ σ, μ τ σ ≤ 1) →
        (∀ w, 0 ≤ Zw w) →
        (∀ w, (P.bareRun w).isSome → ∀ σ τ, 0 ≤ ℰU w σ τ) →
        (∀ w, (P.bareRun w).isSome → ∀ σ τ, 0 ≤ ℰRO w σ τ) →
        (∀ w, (P.bareRun w).isSome → ∀ τ,
          ∑ σ, μ τ σ * Real.exp (cU * ℰU w σ τ) ≤ Real.exp (CU * (Zw w + biasBare P w))) →
        (∀ τ, AH.bareE P Qd n T t (fun w _ => ∑ σ, μ τ σ * Real.exp (cRO * ℰRO w σ τ)) ≤
          KRO * (2 * (n : ℝ) + 2) ^ CRO * Real.exp (cQRO * T)) →
        Q1Word P t Zw cQ (KQ * (2 * (n : ℝ) + 2) ^ CQ) →
        ∀ τ : St,
          let K := b26K (max (max KQ KRO) (2 * Real.exp (aObs d))) (max CQ CRO) (max cQ cQRO)
          AH.bareE P Qd n T t (fun w _ => ∑ σ, μ τ σ *
            Real.exp (cTotRouteE d cU CU cQ cRO C₀ *
              (ℰU w σ τ + C₀ * (1 + rObs P t w) + ℰRO w σ τ))) ≤
            K * (2 * (n : ℝ) + 2) ^ K * Real.exp (K * T))

/-- Node 6 (`b26_u7m3_bare`): (B26) for `EU` and `EU + C₀ (1 + R^obs)` directly from `U7M3Iface` (`stops.md:93`, `SCStopsV1.lean:94-119`). -/
def B26U7M3BareStmt (d : ℕ) : Prop :=
  U7M3Iface d →
  ∀ (Zfam : SCTransport.PathFam), SCTransport.IsPathCost d Zfam →
  ∀ (C₀ : ℝ), 0 < C₀ →
  ∀ (CB M Nst A0 M1 : ℕ) (Ce eps β κ κ₁ lo hi Cobs Cg bp C5 C15 κN : ℝ)
    (CK α ω CJ b Crho C9 c1 c2 : ℝ) (Kw Cb δW δ' ε' κ'' κ' c17 C17 CZ2 Cx ηx : ℝ)
    (Kmult c0 : ℕ),
    1 ≤ M → 0 ≤ β → 0 < κ → 2 * κ < κ₁ → κ₁ < κN / 4 → 0 ≤ Cg → 4 * Cg ≤ M * κN →
    0 ≤ Cobs → bp * M < β → 0 ≤ C5 → 0 ≤ C15 →
    2 ≤ d → 1 ≤ A0 → A0 ≤ M → 1 ≤ M1 → 0 ≤ eps → 0 ≤ CK → CK ≤ Ce →
    (1 - α * (1 - ω)) * Real.log d ≤ eps → 0 ≤ b →
    b * A0 + 2 * eps < 2 * Real.log d → b * M / M1 + 2 * eps < 2 * Real.log d →
    b < c1 → 0 < c2 → 2 * eps / A0 < min (c1 - b) c2 → 0 ≤ Crho → 0 ≤ CJ → 0 ≤ C9 →
    1 ≤ Kw → 0 ≤ Cb → 0 ≤ δW → 2 * δW < κ'' → κ'' ≤ κ' → 0 < δ' → δ' ≤ ε' →
    0 < c17 → 0 ≤ C17 → 0 ≤ CZ2 → 0 ≤ Cx → 0 ≤ ηx → ηx < δ' →
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κU : ℝ, 0 < κU → κU ≤ κ₀ →
      ∃ cU' cTot KU KTot : ℝ, 0 < cU' ∧ 0 < cTot ∧ 0 ≤ KU ∧ 0 ≤ KTot ∧
        ∀ {V : Type} [Fintype V] [DecidableEq V] {m : ℕ} (P : DirectedProblem V d)
          (Qd : AH.Quadrature d m) (n : ℕ) (T : ℝ) (t : ℕ),
          AH.admCard (Fintype.card V) n →
          ∀ {Sp St : Type} [Fintype Sp] (μ : St → Sp → ℝ), (∀ τ, SCStops.IsProb (μ τ)) →
          ∀ (ι Λ Y Ex P' K' : Word d t → St → Type)
            [∀ w τ, Fintype (ι w τ)] [∀ w τ, Fintype (Λ w τ)]
            [∀ w τ, Fintype (Ex w τ)] [∀ w τ, Nonempty (Ex w τ)]
            [∀ w τ, Fintype (P' w τ)] [∀ w τ, Fintype (K' w τ)]
            [∀ w τ, DecidableEq (Y w τ)] [∀ w τ, DecidableEq (P' w τ)]
            [∀ w τ, DecidableEq (K' w τ)]
            (X : ∀ w τ, SCStops.Sys Sp (ι w τ) (Λ w τ) (Y w τ) (Ex w τ) (P' w τ) (K' w τ)),
            (∀ w, (P.bareRun w).isSome → ∀ τ,
              (X w τ).U6In d A0 Ce eps lo hi ∧
              (∀ k, (X w τ).U3In CB M Nst Cobs Cg bp C5 C15 κN
                (univ.filter (fun i => (X w τ).win i = k)) (μ τ) (zWord P Zfam w)) ∧
              (∀ k, (X w τ).U5In d A0 M Nst M1 CK α ω CJ b Crho C9 c1 c2 C15 Cg κN
                (univ.filter (fun i => (X w τ).win i = k)) (μ τ) (zWord P Zfam w)) ∧
              (X w τ).M3In d Cb Kmult c0 ∧
              (X w τ).U7In d (μ τ) ε' κ' c17 C17 CZ2 Cx ηx (zWord P Zfam w) (biasBare P w)) →
            ∀ τ : St,
              AH.bareE P Qd n T t (fun w _ => ∑ σ, μ τ σ * Real.exp (cU' *
                (X w τ).EU d CB M Nst β κ κ₁ κU δ' ε' κ'' (zWord P Zfam w) (biasBare P w) σ)) ≤
                KU * (2 * (n : ℝ) + 2) ^ KU * Real.exp (KU * T) ∧
              AH.bareE P Qd n T t (fun w _ => ∑ σ, μ τ σ * Real.exp (cTot *
                ((X w τ).EU d CB M Nst β κ κ₁ κU δ' ε' κ'' (zWord P Zfam w) (biasBare P w) σ +
                  C₀ * (1 + rObs P t w)))) ≤
                KTot * (2 * (n : ℝ) + 2) ^ KTot * Real.exp (KTot * T)

/-- Node 7 (`muPhi2_disint`): disintegration bounds under D6 `muPhi2`, `muPhi3`, and `withA20` (`levels.md:3`, `d6phi3Final.lean:45-58`). -/
def MuPhi2DisintStmt (d : ℕ) : Prop :=
  (∀ (V : Type) [Fintype V] [DecidableEq V] (K : SC.Phi.PhiConst2), K.Ok →
      ∀ (P : DirectedProblem V d) (X : SC.Phi.Hid2.HidIdx V d),
        (∀ a, 1 ≤ SC.Phi.Hid2.ℓA X a) →
        ∀ (g : Finset V → PhiEnv K X → ℝ) (B : ℝ), 0 ≤ B →
          (∀ σ' τ, 0 ≤ g σ' τ) →
          Measurable (fun η : SC.Phi.Hid2.Hid K X =>
            g (SC.Phi.Hid2.spinRedraw K X η) (phiEnv K X η)) →
          (∀ τ, ∑ σ', SC.Phi.Hid2.spinLaw P σ' * g σ' τ ≤ B) →
          Integrable (fun η => g (SC.Phi.Hid2.spinRedraw K X η) (phiEnv K X η))
            (SC.Phi.Hid2.muPhi2 K P X) ∧
          ∫ η, g (SC.Phi.Hid2.spinRedraw K X η) (phiEnv K X η)
            ∂(SC.Phi.Hid2.muPhi2 K P X) ≤ B) ∧
  (∀ (V : Type) [Fintype V] [DecidableEq V] (K : SC.Phi.PhiConst2), K.Ok →
      ∀ (P : DirectedProblem V d) (X : SC.Phi.Hid2.HidIdx V d),
        (∀ a, 1 ≤ SC.Phi.Hid2.ℓA X a) →
        ∀ (g : Finset V → PhiEnv K X → ℝ) (B : ℝ), 0 ≤ B →
          (∀ σ τ, 0 ≤ g σ τ) →
          Measurable (fun η : SC.Phi.Hid2.Hid K X =>
            g (SC.Phi.Hid2.spin K X η) (phiEnv K X η)) →
          (∀ τ, ∑ σ, SC.Phi.Hid2.spinLaw P σ * g σ τ ≤ B) →
          Integrable (fun η => g (SC.Phi.Hid2.spin K X η) (phiEnv K X η))
            (SC.Phi.Hid2.muPhi2 K P X) ∧
          ∫ η, g (SC.Phi.Hid2.spin K X η) (phiEnv K X η)
            ∂(SC.Phi.Hid2.muPhi2 K P X) ≤ B) ∧
  (∀ (H A : Type) [MeasurableSpace H] [MeasurableSpace A] [Fintype A] [MeasurableSingletonClass A]
      (μ : Measure H) (wA : A → ℝ) (G : H × A → ℝ) (B : ℝ),
      0 ≤ B → (∀ a, 0 ≤ wA a) → ∑ a, wA a ≤ 1 →
      (∀ η a, 0 ≤ G (η, a)) →
      (∀ a, Integrable (fun η => G (η, a)) μ ∧ ∫ η, G (η, a) ∂μ ≤ B) →
      Integrable G (SC.Phi.Hid2.withA20 μ wA) ∧
      ∫ p, G p ∂(SC.Phi.Hid2.withA20 μ wA) ≤ B)

/-- Node 8 (`rd13_muPhi2`): Route-D `AH.R19Int` and `AH.B26Int` on `jointLaw`, `muPhi2`, `muPhi3`, and `withA20` (`readout.md:45-50, 72`, `PROBE3-SYNTHESIS.md` §2.9). -/
def RD13MuPhi2Stmt (d : ℕ) : Prop :=
  (∀ (Zfam : SCTransport.PathFam), SCTransport.IsPathCost d Zfam →
    ∀ (c17 C17 Aro Bro : ℝ → ℝ),
      (∀ b₀, 0 < b₀ → 0 < c17 b₀) → (∀ b₀, 0 < b₀ → 0 ≤ C17 b₀) →
      (∀ b₀, 0 < b₀ → 0 < Aro b₀) → (∀ b₀, 0 < b₀ → 0 ≤ Bro b₀) →
      ∃ c19 C19 : ℝ → ℝ, (∀ b₀, 0 < b₀ → 0 < c19 b₀ ∧ 0 ≤ C19 b₀) ∧
        ∀ (V : Type) [Fintype V] [DecidableEq V] (m : ℕ) (P : DirectedProblem V d)
          (Qd : AH.Quadrature d m) (n : ℕ) (T : ℝ) (t : ℕ),
          AH.admCard (Fintype.card V) n →
          (∀ (Sp St : Type) [Fintype Sp] [MeasurableSpace Sp] [MeasurableSpace St]
              (μ : Sp → ℝ) (ν : Measure St) [IsProbabilityMeasure ν]
              (F : ℝ → Word d t → Sp → St → ℝ) (Wenv : Word d t → Sp → St → ℕ → ℕ → ℝ),
              (∀ σ, 0 ≤ μ σ) → ∑ σ, μ σ ≤ 1 →
              N17R3 P t (fun _ => μ) (zWord P Zfam) F c17 C17 →
              R19Dom P t (zWord P Zfam) F Wenv Aro Bro →
              (∀ w s' m', Measurable (fun η : Sp × St => Wenv w η.1 η.2 s' m')) →
              AH.R19Int P Qd n T t (jointLaw μ ν) (fun w η => Wenv w η.1 η.2) c19 C19) ∧
          (∀ (K : SC.Phi.PhiConst2), K.Ok →
              ∀ (X : SC.Phi.Hid2.HidIdx V d), (∀ a, 1 ≤ SC.Phi.Hid2.ℓA X a) →
              ∀ (F : ℝ → Word d t → Finset V → PhiEnv K X → ℝ)
                (Wenv : Word d t → Finset V → PhiEnv K X → ℕ → ℕ → ℝ),
                N17R3 P t (fun _ => SC.Phi.Hid2.spinLaw P) (zWord P Zfam) F c17 C17 →
                R19Dom P t (zWord P Zfam) F Wenv Aro Bro →
                (∀ w s' m', Measurable (fun η : SC.Phi.Hid2.Hid K X =>
                  Wenv w (SC.Phi.Hid2.spinRedraw K X η) (phiEnv K X η) s' m')) →
                AH.R19Int P Qd n T t (SC.Phi.Hid2.muPhi2 K P X)
                  (fun w η => Wenv w (SC.Phi.Hid2.spinRedraw K X η) (phiEnv K X η)) c19 C19)) ∧
  (∀ (Zfam : SCTransport.PathFam), SCTransport.IsPathCost d Zfam →
    ∀ (c17 C17 : ℝ → ℝ) (b₁ A B : ℝ),
      0 < b₁ → 0 < c17 b₁ → 0 ≤ C17 b₁ → 0 < A → 0 ≤ B →
      ∃ c26 C26 : ℝ, 0 < c26 ∧ 0 ≤ C26 ∧
        ∀ (V : Type) [Fintype V] [DecidableEq V] (m : ℕ) (P : DirectedProblem V d)
          (Qd : AH.Quadrature d m) (n : ℕ) (T : ℝ) (t : ℕ),
          AH.admCard (Fintype.card V) n →
          (∀ (Sp St : Type) [Fintype Sp] [MeasurableSpace Sp] [MeasurableSpace St]
              (μ : Sp → ℝ) (ν : Measure St) [IsProbabilityMeasure ν]
              (F : ℝ → Word d t → Sp → St → ℝ) (Bsl : Word d t → Sp → St → ℕ → Fin d → ℂ),
              (∀ σ, 0 ≤ μ σ) → ∑ σ, μ σ ≤ 1 →
              N17R3 P t (fun _ => μ) (zWord P Zfam) F c17 C17 →
              BslDom P t (zWord P Zfam) F Bsl b₁ A B →
              (∀ w j x, Measurable (fun η : Sp × St => Bsl w η.1 η.2 j x)) →
              AH.B26Int P Qd n T t (jointLaw μ ν) (fun w η => Bsl w η.1 η.2) c26 C26) ∧
          (∀ (K : SC.Phi.PhiConst2), K.Ok →
              ∀ (X : SC.Phi.Hid2.HidIdx V d), (∀ a, 1 ≤ SC.Phi.Hid2.ℓA X a) →
              ∀ (F : ℝ → Word d t → Finset V → PhiEnv K X → ℝ)
                (Bsl : Word d t → Finset V → PhiEnv K X → ℕ → Fin d → ℂ),
                N17R3 P t (fun _ => SC.Phi.Hid2.spinLaw P) (zWord P Zfam) F c17 C17 →
                BslDom P t (zWord P Zfam) F Bsl b₁ A B →
                (∀ w j x, Measurable (fun η : SC.Phi.Hid2.Hid K X =>
                  Bsl w (SC.Phi.Hid2.spinRedraw K X η) (phiEnv K X η) j x)) →
                AH.B26Int P Qd n T t (SC.Phi.Hid2.muPhi2 K P X)
                  (fun w η => Bsl w (SC.Phi.Hid2.spinRedraw K X η) (phiEnv K X η)) c26 C26))

/-- Node 9 (`rd14_entropy_det`): (R10) discharge from entropy duality and deterministic counts (`packets.md` (R10), `levels.md:255`). -/
def RD14EntropyDetStmt (d : ℕ) : Prop :=
  (∀ (Zfam : SCTransport.PathFam), SCTransport.IsPathCost d Zfam →
    ∀ (C₁ A B : ℝ), 0 ≤ C₁ → 0 < A → 0 ≤ B →
      ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
        ∀ (V : Type) [Fintype V] [DecidableEq V] (m : ℕ) (P : DirectedProblem V d)
          (Qd : AH.Quadrature d m) (n : ℕ) (T : ℝ) (t : ℕ),
          AH.admCard (Fintype.card V) n →
          (∀ (Sp St : Type) [Fintype Sp] (μ : St → Sp → ℝ)
              (F X : Word d t → Sp → St → ℝ),
              (∀ τ σ, 0 ≤ μ τ σ) → (∀ τ, ∑ σ, μ τ σ = 1) →
              (∀ w, (P.bareRun w).isSome → ∀ τ ν, ProbAC ν (μ τ) →
                ∑ σ, ν σ * F w σ τ ≤ C₁ * (SCProb.kl ν (μ τ) + (zWord P Zfam w + biasBare P w))) →
              (∀ w, (P.bareRun w).isSome → ∀ σ τ, X w σ τ ≤ A * F w σ τ + B * zWord P Zfam w) →
              ∀ τ : St,
                AH.bareE P Qd n T t (fun w _ => ∑ σ, μ τ σ * Real.exp (c * X w σ τ)) ≤
                  C * (2 * (n : ℝ) + 2) ^ C * Real.exp (C * T)) ∧
          (∀ (K : SC.Phi.PhiConst2), K.Ok →
              ∀ (Xidx : SC.Phi.Hid2.HidIdx V d), (∀ a, 1 ≤ SC.Phi.Hid2.ℓA Xidx a) →
              ∀ (F X : Word d t → Finset V → PhiEnv K Xidx → ℝ),
                (∀ w, (P.bareRun w).isSome → ∀ τ ν, ProbAC ν (SC.Phi.Hid2.spinLaw P) →
                  ∑ σ, ν σ * F w σ τ ≤
                    C₁ * (SCProb.kl ν (SC.Phi.Hid2.spinLaw P) + (zWord P Zfam w + biasBare P w))) →
                (∀ w, (P.bareRun w).isSome → ∀ σ τ, X w σ τ ≤ A * F w σ τ + B * zWord P Zfam w) →
                (∀ w, Measurable (fun η : SC.Phi.Hid2.Hid K Xidx =>
                  X w (SC.Phi.Hid2.spinRedraw K Xidx η) (phiEnv K Xidx η))) →
                B26ScoreInt P Qd n T t (SC.Phi.Hid2.muPhi2 K P Xidx)
                  (fun w η => X w (SC.Phi.Hid2.spinRedraw K Xidx η) (phiEnv K Xidx η)) c C)) ∧
  (∀ (Zfam : SCTransport.PathFam), SCTransport.IsPathCost d Zfam →
    ∀ (A : ℝ), 0 < A →
      ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
        ∀ (V : Type) [Fintype V] [DecidableEq V] (m : ℕ) (P : DirectedProblem V d)
          (Qd : AH.Quadrature d m) (n : ℕ) (T : ℝ) (t : ℕ),
          AH.admCard (Fintype.card V) n →
          ∀ (X : Word d t → ℝ),
            (∀ w, (P.bareRun w).isSome → X w ≤ A * zWord P Zfam w) →
            AH.bareE P Qd n T t (fun w _ => Real.exp (c * X w)) ≤
              C * (2 * (n : ℝ) + 2) ^ C * Real.exp (C * T) ∧
            ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ],
              B26ScoreInt P Qd n T t μ (fun w _ => X w) c C)

/-- Node 10 (`bareE_kernel_bridge`): `bareE` equals `ex (unifK d)` and feeds `ProbePRED.pred_B29` (`combination.md:23-28, 76-89`, `A5-lean.md` §6). -/
def BareEKernelBridgeStmt (d : ℕ) : Prop :=
  CriticalCounting.HardCore.Walk.Entropy.IsKernel (SCProb.unifK d) ∧
  (∀ v ℓ, SCProb.unifK d v ℓ = 1 / (Fintype.card (Letter d) : ℝ)) ∧
  (∀ (V : Type) [Fintype V] [DecidableEq V] (m : ℕ) (P : DirectedProblem V d)
      (Qd : AH.Quadrature d m) (n : ℕ) (T : ℝ) (t : ℕ) (f : Fn d),
      AH.bareE P Qd n T t (fun w _ => f t w) =
        CriticalCounting.HardCore.Walk.Entropy.ex (SCProb.unifK d) t []
          (SCProb.liftFn (bareMaskFn P n T f))) ∧
  (∀ (V : Type) [Fintype V] [DecidableEq V] (m : ℕ) (P : DirectedProblem V d)
      (Qd : AH.Quadrature d m) (n : ℕ) (T : ℝ) (t : ℕ) (E : Fn d) (c K : ℝ),
      AH.bareE P Qd n T t (fun w _ => Real.exp (c * E t w)) ≤ K →
      CriticalCounting.HardCore.Walk.Entropy.ex (SCProb.unifK d) t []
        (fun v => bareMaskInd P n T v * Real.exp (c * SCProb.liftFn E v)) ≤ K) ∧
  (∀ (C₂₈ ξ χ'' c_star : ℝ),
      8 * C₂₈ * ξ + 4 * χ'' ≤ c_star →
      2 * (2 : ℝ) ^ 2 * (C₂₈ * ξ) + 2 * (2 * χ'') ≤ c_star)

end CritFPTAS.SCB26
