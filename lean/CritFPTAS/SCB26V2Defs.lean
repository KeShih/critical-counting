import CritFPTAS.SCB26V1Defs

/-!
# SC-B26 v2 (obligation `scb26`): statement-review additions, definitions (no open proofs)

Design report: `formalization/reports/SCB26-design.md` §9 (statement review of v1, 2026-12-25).
Additive: the frozen v0 (`SCB26Defs`/`SCB26Nodes`/`SCB26`) and v1 (`SCB26V1Defs`/`SCB26V1Nodes`/
`SCB26V1`) files are unchanged. This layer adds:

* `B26IfaceU7M3MargStmt` (review P1): the SC-STOPS (U7) ⇒ SC-B25 (B26) composite with the SC-STOPS
  system on `Ω = Finset V` at the single-spin law `spinLaw P` (the law at which SC-LEVELS states
  (N15)/(N9′)/(N17)), the score read at the redraw `σ′` (`stops.md:3`: forecasts on inactive pins
  are evaluated on the redraw; `projection.md:175`: the redraw has law `μ` given the masks). The v1
  pair-law composite `B26IfaceU7M3Stmt` stays as an optional variant.
* `R3FinSumStmt` (review P2): finite sums of (R3)-admissible scores are (R3)-admissible
  (`combination.md:23` "allow boundedly many copies"; DAG row SC-B26 "accepts finite sums").
* `trivSys`, `TrivBundleStmt`, `TrivConclStmt` (review P3): the SC-STOPS input bundle of the
  composites is satisfiable at every probability law (non-vacuity, LOCAL_WORKFLOW §2.5).

Everything here is a definition or a `Prop`-valued statement shape (no open proofs).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCB26

open Finset Real MeasureTheory
open CritFPTAS.Probe2A5 (zWord biasBare)

/-! ## 1. The composite at the single-spin law (review P1) -/

/-- (B26) in the SC-B25 shape for `ℰ_U(σ′) + C₀(1 + R^obs)`, SC-STOPS on `Finset V` at `spinLaw P`, from frozen `U7M3StmtV1` (`stops.md:3`, `projection.md:175`, `combination.md:23-26`). -/
def B26IfaceU7M3MargStmt (d : ℕ) : Prop :=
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
            (Sy : ∀ w τ a, SCStops.Sys (Finset V) (ι w τ a) (Λ w τ a) (Y w τ a)
              (Ex w τ a) (P' w τ a) (K' w τ a)),
            (∀ w, (P.bareRun w).isSome → ∀ τ a,
              (Sy w τ a).U6In d A0 Ce eps lo hi ∧
              (∀ k, (Sy w τ a).U3In CB M Nst Cobs Cg bp C5 C15 κN
                (univ.filter (fun i => (Sy w τ a).win i = k)) (SC.Phi.Hid2.spinLaw P)
                (zWord P Zfam w)) ∧
              (∀ k, (Sy w τ a).U5In d A0 M Nst M1 CK α ω CJ b Crho C9 c1 c2 C15 Cg κN
                (univ.filter (fun i => (Sy w τ a).win i = k)) (SC.Phi.Hid2.spinLaw P)
                (zWord P Zfam w)) ∧
              (Sy w τ a).M3In d Cb Kmult c0 ∧
              (Sy w τ a).U7In d (SC.Phi.Hid2.spinLaw P) ε' κ' c17 C17 CZ2 Cx ηx
                (zWord P Zfam w) (biasBare P w)) →
            (∀ w a, Measurable (fun η : SC.Phi.Hid2.Hid K X =>
              (Sy w (phiEnv K X η) a).EU d CB M Nst β κ κ₁ κU δ' ε' κ'' (zWord P Zfam w)
                (biasBare P w) (SC.Phi.Hid2.spinRedraw K X η))) →
            B26IntIface P Qd n T (SC.Phi.Hid2.muPhi2 K P X) a20Law
              (fun w η a => (Sy w (phiEnv K X η) a).EU d CB M Nst β κ κ₁ κU δ' ε' κ''
                (zWord P Zfam w) (biasBare P w) (SC.Phi.Hid2.spinRedraw K X η) +
                C₀ * (1 + rObs P t w))
              cStar C26

/-! ## 2. Finite sums of admissible scores (review P2) -/

/-- Node V2-1 (`r3_finsum`): if each `f_k ≥ 0` has `E_q e^{c_k f_k} ≤ e^{C_k W}`, then `E_q e^{(c₀/|s|)Σ_k f_k} ≤ e^{C₀ W}` for `c₀ ≤ c_k`, `C_k ≤ C₀`, `W ≥ 0` (`combination.md:23`). -/
def R3FinSumStmt : Prop :=
  ∀ (Ω κ : Type) [Fintype Ω] (q : Ω → ℝ) (s : Finset κ) (f : κ → Ω → ℝ) (c C : κ → ℝ)
    (c₀ C₀ W : ℝ),
    (∀ p, 0 ≤ q p) → s.Nonempty → 0 ≤ W →
    (∀ k ∈ s, c₀ ≤ c k) → (∀ k ∈ s, C k ≤ C₀) → (∀ k ∈ s, ∀ p, 0 ≤ f k p) →
    (∀ k ∈ s, ∑ p, q p * Real.exp (c k * f k p) ≤ Real.exp (C k * W)) →
    ∑ p, q p * Real.exp (c₀ / s.card * ∑ k ∈ s, f k p) ≤ Real.exp (C₀ * W)

/-! ## 3. Non-vacuity of the SC-STOPS input bundle (review P3) -/

/-- The trivial SC-STOPS system: no slots, no labels, one family of span 1, zero forecasts (P16 witness; `stops.md:3`, `SCStopsDefs.lean:39`). -/
def trivSys (Ω : Type) : SCStops.Sys Ω Empty Empty Unit Unit Empty Unit where
  R := fun i => i.elim
  H := fun i => i.elim
  F := fun i => i.elim
  ell := fun i => i.elim
  obs := fun i => i.elim
  t := fun _ _ _ => 0
  slot := fun Γ => Γ.elim
  m := fun Γ => Γ.elim
  A := fun Γ => Γ.elim
  Φ := fun Γ => Γ.elim
  gaps := fun i => i.elim
  U := fun i => i.elim
  Ψ := fun i => i.elim
  J := fun i => i.elim
  tr := fun i => i.elim
  ellR := fun i => i.elim
  mW := fun i => i.elim
  short := fun i => i.elim
  scal := fun i => i.elim
  bstar := fun i => i.elim
  extra := fun i => i.elim
  piv := fun i => i.elim
  win := fun i => i.elim
  spanK := fun _ => 1

/-- Node V2-2 (`triv_bundle`): at every probability law the trivial system meets the composites' SC-STOPS input bundle and has `ℰ_U = Z + 𝒴` (`stops.md:93`, `SCStopsDefs.lean:493-525`). -/
def TrivBundleStmt (d : ℕ) : Prop :=
  ∀ (Ω : Type) [Fintype Ω] (μ : Ω → ℝ), SCStops.IsProb μ →
  ∀ (CB M Nst A0 M1 : ℕ) (Ce eps β κ κ₁ lo hi Cobs Cg bp C5 C15 κN : ℝ)
    (CK α ω CJ b Crho C9 c1 c2 : ℝ) (Cb κU δ' ε' κ'' κ' c17 C17 CZ2 Cx ηx : ℝ)
    (Kmult c0 : ℕ) (Z Yb : ℝ),
    0 ≤ C5 → 0 ≤ C15 → 0 ≤ Crho → 0 ≤ C9 → 0 ≤ C17 → 0 ≤ CZ2 → 0 ≤ Cx → 0 ≤ Z → 0 ≤ Yb →
    ((trivSys Ω).U6In d A0 Ce eps lo hi ∧
      (∀ k, (trivSys Ω).U3In CB M Nst Cobs Cg bp C5 C15 κN
        (univ.filter (fun i => (trivSys Ω).win i = k)) μ Z) ∧
      (∀ k, (trivSys Ω).U5In d A0 M Nst M1 CK α ω CJ b Crho C9 c1 c2 C15 Cg κN
        (univ.filter (fun i => (trivSys Ω).win i = k)) μ Z) ∧
      (trivSys Ω).M3In d Cb Kmult c0 ∧
      (trivSys Ω).U7In d μ ε' κ' c17 C17 CZ2 Cx ηx Z Yb) ∧
    ∀ σ, (trivSys Ω).EU d CB M Nst β κ κ₁ κU δ' ε' κ'' Z Yb σ = Z + Yb

/-- The (B26) conclusion of the composites for the trivial system, score `Z + 𝒴 + C₀(1 + R^obs)` (P16 target shape; `combination.md:23-26`). -/
def TrivConclStmt (d : ℕ) : Prop :=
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
            B26IntIface P Qd n T (SC.Phi.Hid2.muPhi2 K P X) a20Law
              (fun w η a => zWord P Zfam w + biasBare P w + C₀ * (1 + rObs P t w)) cStar C26

end CritFPTAS.SCB26
