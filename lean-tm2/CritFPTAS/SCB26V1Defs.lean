import CritFPTAS.SCB26Defs

/-!
# SC-B26 v1 (obligation `scb26`): consumer-shaped (B26) exports, definitions (no open proofs)

Design report: `formalization/reports/SCB26-design.md` §8 (Claude architect pass, 2026-12-25).
Additive to the frozen agy skeleton `SCB26Defs`/`SCB26Nodes`/`SCB26` (unchanged, sha256 in the
report). This layer adds what the consumers need and the v0 skeleton does not state:

* `B26IntIface`: the exact (B26) hypothesis shape of SC-B25 (`SCB25Defs.lean:725-736`), restated
  verbatim (interface-first, LOCAL_WORKFLOW §4c); SC-B25 also needs `1 ≤ C26` and `0 < c*` fixed
  before every instance (`SCB25.lean:249-251`).
* `jointLaw2`: the conditional law of the pair (original spin, redraw) given the non-spin hidden
  data under D6 `muPhi2` (`projection.md:175`, `stops.md:3`: forecasts on inactive pins use the
  redraw, explicit spin arguments the original sample), so scores may read both spins.
* node shapes: joint disintegration under `muPhi2`, the probability facts of `jointLaw2`, the
  per-atom to `B26IntIface` step, constant monotonicity, and `EU ≥ 0`;
* `B26IfaceU7M3Stmt`: the composite SC-STOPS (U7) ⇒ SC-B25 (B26) export on the D6 law.

Everything here is a definition or a `Prop`-valued statement shape (no open proofs).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCB26

open Finset Real MeasureTheory
open CritFPTAS.Probe2A5 (zWord biasBare)

/-! ## 1. Consumer interface (SC-B25) and the joint spin law -/

/-- SC-B25 `B26IntIface` verbatim (`SCB25Defs.lean:727`; `combination.md:23-26`). -/
def B26IntIface {V : Type} [Fintype V] [DecidableEq V] {d m t : ℕ}
    (P : DirectedProblem V d) (Qd : AH.Quadrature d m) (n : ℕ) (T : ℝ)
    {Hid0 A20 : Type} [MeasurableSpace Hid0] [Fintype A20]
    (μ0 : Measure Hid0) (a20Law : A20 → ℝ)
    (score : Word d t → Hid0 → A20 → ℝ) (cStar C26 : ℝ) : Prop :=
  Integrable (fun η₀ => ∑ a, a20Law a *
    AH.bareE P Qd n T t (fun w _ => Real.exp (cStar * score w η₀ a))) μ0 ∧
  ∫ η₀, (∑ a, a20Law a *
    AH.bareE P Qd n T t (fun w _ => Real.exp (cStar * score w η₀ a))) ∂μ0 ≤
    C26 * (2 * (n : ℝ) + 2) ^ C26 * Real.exp (C26 * T)

/-- The spin pair `(σ, σ′)` of the D6 v2 hidden data (`SCPhi2Hid.lean:203-208`). -/
def spinPair {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
    (K : SC.Phi.PhiConst2) (X : SC.Phi.Hid2.HidIdx V d) (η : SC.Phi.Hid2.Hid K X) :
    Finset V × Finset V :=
  (SC.Phi.Hid2.spin K X η, SC.Phi.Hid2.spinRedraw K X η)

/-- Law of `(σ, σ′)` given the environment: `μ(σ) K_{𝒜(u)}(σ, σ′)` (`projection.md:175`, `SCPhi2Hid.lean:189`). -/
def jointLaw2 {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
    (K : SC.Phi.PhiConst2) (P : DirectedProblem V d) (X : SC.Phi.Hid2.HidIdx V d)
    (τ : PhiEnv K X) (p : Finset V × Finset V) : ℝ :=
  SC.Phi.Hid2.spinLaw P p.1 *
    SC.Phi.Hid2.redrawK P (SC.Phi.Hid2.act P K.hProm τ.2.2.1) p.1 p.2

/-! ## 2. Node statement shapes (P16: constants before inputs) -/

/-- Node V1-1 (`jointLaw2_facts`): `jointLaw2` is a probability with both marginals `μ` (`projection.md:175`, `d6phi3Defs.lean:122`). -/
def JointLawFactsStmt (d : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (K : SC.Phi.PhiConst2) (P : DirectedProblem V d)
    (X : SC.Phi.Hid2.HidIdx V d) (τ : PhiEnv K X),
    SCStops.IsProb (jointLaw2 K P X τ) ∧
    (∀ σ' : Finset V, ∑ σ, jointLaw2 K P X τ (σ, σ') = SC.Phi.Hid2.spinLaw P σ') ∧
    (∀ σ : Finset V, ∑ σ', jointLaw2 K P X τ (σ, σ') = SC.Phi.Hid2.spinLaw P σ)

/-- Node V1-2 (`muPhi2_disint_joint`): a bound on `Σ_p jointLaw2 τ p · g p τ` for every `τ` bounds the `muPhi2` integral (`levels.md:3`, `SCPhi2Hid.lean:189`). -/
def JointDisintStmt (d : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (K : SC.Phi.PhiConst2), K.Ok →
    ∀ (P : DirectedProblem V d) (X : SC.Phi.Hid2.HidIdx V d),
      (∀ a, 1 ≤ SC.Phi.Hid2.ℓA X a) →
      ∀ (g : Finset V × Finset V → PhiEnv K X → ℝ) (B : ℝ), 0 ≤ B →
        (∀ p τ, 0 ≤ g p τ) →
        Measurable (fun η : SC.Phi.Hid2.Hid K X => g (spinPair K X η) (phiEnv K X η)) →
        (∀ τ, ∑ p, jointLaw2 K P X τ p * g p τ ≤ B) →
        Integrable (fun η => g (spinPair K X η) (phiEnv K X η)) (SC.Phi.Hid2.muPhi2 K P X) ∧
        ∫ η, g (spinPair K X η) (phiEnv K X η) ∂(SC.Phi.Hid2.muPhi2 K P X) ≤ B

/-- Node V1-3 (`b26IntIface_of_atoms`): per-atom integrated (B26) gives the SC-B25 shape (`combination.md:23-26`, `SCB25Defs.lean:727`). -/
def AtomIfaceStmt (d : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (m : ℕ) (P : DirectedProblem V d)
    (Qd : AH.Quadrature d m) (n : ℕ) (T : ℝ) (t : ℕ)
    (Hid0 A20 : Type) [MeasurableSpace Hid0] [Fintype A20] (μ0 : Measure Hid0)
    (a20Law : A20 → ℝ) (score : Word d t → Hid0 → A20 → ℝ) (c C : ℝ),
    (∀ a, 0 ≤ a20Law a) → ∑ a, a20Law a ≤ 1 → 0 ≤ C →
    (∀ a, B26ScoreInt P Qd n T t μ0 (fun w η => score w η a) c C) →
    B26IntIface P Qd n T μ0 a20Law score c C

/-- Node V1-4 (`b26ScoreInt_mono`): the M2 constant of `B26ScoreInt` may be raised (`combination.md:25`). -/
def ScoreIntMonoStmt (d : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (m : ℕ) (P : DirectedProblem V d)
    (Qd : AH.Quadrature d m) (n : ℕ) (T : ℝ) (t : ℕ)
    (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (X : Word d t → Ω → ℝ) (c C C' : ℝ),
    0 ≤ C → C ≤ C' → B26ScoreInt P Qd n T t μ X c C → B26ScoreInt P Qd n T t μ X c C'

/-- Node V1-5 (`EU_nonneg`): the SC-STOPS score `ℰ_U` is nonnegative (`stops.md:93`, `SCStopsDefs.lean:262`). -/
def EUNonnegStmt : Prop :=
  ∀ {Ω ι Λ Y Ex P K : Type} [Fintype Ω] [Fintype ι] [Fintype Λ] [Fintype Ex] [Nonempty Ex]
    (X : SCStops.Sys Ω ι Λ Y Ex P K) (d CB M Nst : ℕ) (β κ κ₁ κU δ' ε' κ'' Z Yb : ℝ),
    0 ≤ Z → 0 ≤ Yb → ∀ σ, 0 ≤ X.EU d CB M Nst β κ κ₁ κU δ' ε' κ'' Z Yb σ

/-! ## 3. Composite target shape: SC-STOPS (U7) on the D6 law ⇒ SC-B25 (B26) -/

/-- (B26) in the SC-B25 shape for `ℰ_U + C₀(1 + R^obs)` on D6 `muPhi2` with the (A20) atoms, from frozen `U7M3StmtV1` (`combination.md:23-26`, `stops.md:93`). -/
def B26IfaceU7M3Stmt (d : ℕ) : Prop :=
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
      ∃ cStar C26 : ℝ, 0 < cStar ∧ 1 ≤ C26 ∧
        ∀ {V : Type} [Fintype V] [DecidableEq V] {m : ℕ} (P : DirectedProblem V d)
          (Qd : AH.Quadrature d m) (n : ℕ) (T : ℝ) (t : ℕ),
          AH.admCard (Fintype.card V) n →
          ∀ (K : SC.Phi.PhiConst2), K.Ok →
          ∀ (X : SC.Phi.Hid2.HidIdx V d), (∀ a, 1 ≤ SC.Phi.Hid2.ℓA X a) →
          ∀ {A20 : Type} [Fintype A20] (a20Law : A20 → ℝ),
            (∀ a, 0 ≤ a20Law a) → ∑ a, a20Law a ≤ 1 →
          ∀ (ι Λ Y Ex P' K' : Word d t → PhiEnv K X → A20 → Type)
            [∀ w τ a, Fintype (ι w τ a)] [∀ w τ a, Fintype (Λ w τ a)]
            [∀ w τ a, Fintype (Ex w τ a)] [∀ w τ a, Nonempty (Ex w τ a)]
            [∀ w τ a, Fintype (P' w τ a)] [∀ w τ a, Fintype (K' w τ a)]
            [∀ w τ a, DecidableEq (Y w τ a)] [∀ w τ a, DecidableEq (P' w τ a)]
            [∀ w τ a, DecidableEq (K' w τ a)]
            (Sy : ∀ w τ a, SCStops.Sys (Finset V × Finset V) (ι w τ a) (Λ w τ a) (Y w τ a)
              (Ex w τ a) (P' w τ a) (K' w τ a)),
            (∀ w, (P.bareRun w).isSome → ∀ τ a,
              (Sy w τ a).U6In d A0 Ce eps lo hi ∧
              (∀ k, (Sy w τ a).U3In CB M Nst Cobs Cg bp C5 C15 κN
                (univ.filter (fun i => (Sy w τ a).win i = k)) (jointLaw2 K P X τ)
                (zWord P Zfam w)) ∧
              (∀ k, (Sy w τ a).U5In d A0 M Nst M1 CK α ω CJ b Crho C9 c1 c2 C15 Cg κN
                (univ.filter (fun i => (Sy w τ a).win i = k)) (jointLaw2 K P X τ)
                (zWord P Zfam w)) ∧
              (Sy w τ a).M3In d Cb Kmult c0 ∧
              (Sy w τ a).U7In d (jointLaw2 K P X τ) ε' κ' c17 C17 CZ2 Cx ηx (zWord P Zfam w)
                (biasBare P w)) →
            (∀ w a, Measurable (fun η : SC.Phi.Hid2.Hid K X =>
              (Sy w (phiEnv K X η) a).EU d CB M Nst β κ κ₁ κU δ' ε' κ'' (zWord P Zfam w)
                (biasBare P w) (spinPair K X η))) →
            B26IntIface P Qd n T (SC.Phi.Hid2.muPhi2 K P X) a20Law
              (fun w η a => (Sy w (phiEnv K X η) a).EU d CB M Nst β κ κ₁ κU δ' ε' κ''
                (zWord P Zfam w) (biasBare P w) (spinPair K X η) + C₀ * (1 + rObs P t w))
              cStar C26

end CritFPTAS.SCB26
