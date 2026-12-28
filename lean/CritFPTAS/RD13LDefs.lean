import CritFPTAS.SCB26Defs

/-!
# RD13 (obligation `rd13`): definitions and statement shapes (sorry-free)

Design report: `formalization/reports/RD13-design.md`.  Sources: `proof/readout.md:45-50, 72`
((R19), `Σ_j R⁰_j`), `proof/levels.md:242-255` ((N16), (N17)), `proof/combination.md:23-26` ((B26));
DAG row RD13 (route D; LV-N17; D3-8 `redraw_law_given_status`).

Everything here is a definition or a `Prop`-valued statement shape (zero `sorry`).

## Named hypotheses of the targets (LOCAL_WORKFLOW §2.6, §4c)

| name | content | status |
|---|---|---|
| `RedrawDisint μΦ μ sp env` | `σ′ = sp η ∼ μ` independently of `env η` (integration form) | discharged for the D6 law by the frozen `SCB26.MuPhi2DisintStmt` (node `disint_d6`) |
| `FcData.N16` | (N16) telescoping of every forecast difference, `|E| ≤ 1` | INTERFACE-PENDING (SC-LEVELS / D6-VALS) |
| `FcData.WCover` | `W_{s,m}² ≤ C_W Σ` squared forecasts of the subintervals of `[s, s+m)` | INTERFACE-PENDING (D6-VALS `WenvP`) |
| `FcData.BCover` | `Σ_j R⁰_j ≤ C Σ` squared directional forecasts `+ B·Z` (dummies, empty cuts) | INTERFACE-PENDING (D6-VALS `BslP`) |
| `Probe2A5.N17R3 … (FcData.score κ′) c17 C17` | (N17) in the R3 form per status datum | INTERFACE-PENDING (SC-LEVELS LV-N17) |
| `FcData.WDom`, `FcData.BDom` | the true forecasts on the hidden space are dominated by the data read at `(σ′, τ)` | INTERFACE-PENDING (model builder; explicit pins on the original sample, `stops.md:3`) |

Statement review 2026-12-25 (v1; v0 in `frozen/rd13-v0/`): additive only. New nodes `dom_int`,
`disint_d6_atom`, `n17_mono`; new targets `rd13_core_dom`, `rd13_fields_dom`, `rd13_d6_dom`; `NonVacStmt`
gains the four law and measurability conjuncts of `rd13_core`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.RD13L

open Finset Real MeasureTheory
open CritFPTAS.Probe2A5 (zWord N17R3 R19Dom R19Rep B26Rep jointLaw toyμ)

/-! ## 1. Constants -/

/-- The (N16) Cauchy–Schwarz constant `4/(1 − e^{−κ′})` (`levels.md:251`). -/
def c16 (κ' : ℝ) : ℝ := 4 / (1 - Real.exp (-κ'))

/-- The window constant `(1 − e^{−b₀/2})^{−2}` of `Σ_{m≥h} m e^{−b₀m} ≤ C e^{−b₀h/2}` (`readout.md:50`). -/
def cWin (b₀ : ℝ) : ℝ := 1 / (1 - Real.exp (-(b₀ / 2))) ^ 2

/-! ## 2. One forecast row -/

/-- The (N17) bracket `B² + Σ_{r<R} e^{κ′r}(A(r)² + |E(r)|)` of one row (`levels.md:249-250`). -/
def rowBr (κ' Bv : ℝ) (R : ℕ) (A E : ℕ → ℝ) : ℝ :=
  Bv ^ 2 + ∑ r ∈ range R, Real.exp (κ' * r) * (A r ^ 2 + |E r|)

/-- The (N16) right side `B + Σ_{r<R}(A(r) + E(r))` of one row (`levels.md:244`). -/
def rowTel (Bv : ℝ) (R : ℕ) (A E : ℕ → ℝ) : ℝ := Bv + ∑ r ∈ range R, (A r + E r)

/-! ## 3. The forecast data of the readout at one instance -/

/-- Forecast rows, envelopes `W_{s,m}` and slot values `B_{jx}` as functions of the bare word, the operating sample `σ′` and the environment `τ` (`readout.md:45, 72`; `levels.md:242-253`). -/
structure FcData (d t : ℕ) (Sp St ι : Type) where
  /-- the (N17) rows of the word: all lengths, offsets and directional slots; `σ`-free (`levels.md:255`) -/
  rows : Word d t → St → Finset ι
  /-- start time of the row's subinterval (`readout.md:50`) -/
  st : Word d t → St → ι → ℕ
  /-- the row's length `m_i`, `0` on directional slots (`levels.md:253`) -/
  len : Word d t → St → ι → ℕ
  /-- the number of levels `R_i` of the row (`levels.md:244`) -/
  R : Word d t → St → ι → ℕ
  /-- the forecast difference `p − t_i(ρ_i)` of the row (`levels.md:244`) -/
  fv : Word d t → Sp → St → ι → ℝ
  /-- `B_i` on long rows, `J_i` on short window rows (`levels.md:242, 246`) -/
  Bv : Word d t → Sp → St → ι → ℝ
  /-- the level corrections `A_i(r)` (`levels.md:224`) -/
  A : Word d t → Sp → St → ι → ℕ → ℝ
  /-- the level corrections `E_i(r)` (`levels.md:224`) -/
  E : Word d t → Sp → St → ι → ℕ → ℝ
  /-- the forecast envelopes `W_{s,m}` (`readout.md:45`) -/
  W : Word d t → Sp → St → ℕ → ℕ → ℝ
  /-- the static terminal slot values `B_{jx}` (`readout.md:72`) -/
  Bs : Word d t → Sp → St → ℕ → Fin d → ℂ

namespace FcData

variable {d t : ℕ} {Sp St ι : Type} (D : FcData d t Sp St ι)

/-- The (N17) score `Σ_i e^{−b₀ m_i}·rowBr_i` of the rows of the word (`levels.md:248-251`). -/
def score (κ' : ℝ) : ℝ → Word d t → Sp → St → ℝ := fun b₀ w σ τ =>
  ∑ i ∈ D.rows w τ, Real.exp (-(b₀ * D.len w τ i)) *
    rowBr κ' (D.Bv w σ τ i) (D.R w τ i) (D.A w σ τ i) (D.E w σ τ i)

variable {V : Type} [Fintype V] [DecidableEq V]

/-- (N16) at every bare-simple word: each forecast difference telescopes, and `|E_i(r)| ≤ 1` (`levels.md:244`). -/
def N16 (P : DirectedProblem V d) : Prop :=
  ∀ w : Word d t, (P.bareRun w).isSome → ∀ (σ : Sp) (τ : St), ∀ i ∈ D.rows w τ,
    D.fv w σ τ i = rowTel (D.Bv w σ τ i) (D.R w τ i) (D.A w σ τ i) (D.E w σ τ i) ∧
    ∀ r, r < D.R w τ i → |D.E w σ τ i r| ≤ 1

/-- The envelope `W_{s,m}` is covered by the forecasts of the subintervals of `[s, s+m)` (`readout.md:45`). -/
def WCover (P : DirectedProblem V d) (CW : ℝ) : Prop :=
  ∀ w : Word d t, (P.bareRun w).isSome → ∀ (σ : Sp) (τ : St), ∀ s ∈ range (t + 1),
    ∀ m' ∈ Icc 1 (t + 1),
      D.W w σ τ s m' ^ 2 ≤ CW * ∑ i ∈ (D.rows w τ).filter
        (fun i => s ≤ D.st w τ i ∧ D.st w τ i + D.len w τ i ≤ s + m'), D.fv w σ τ i ^ 2

/-- `Σ_j R⁰_j` is covered by the directional forecasts plus the static price `B·Z` of dummies and empty cuts (`readout.md:72`). -/
def BCover (P : DirectedProblem V d) (CBs Bdum : ℝ) (Zw : Word d t → ℝ) : Prop :=
  ∀ w : Word d t, (P.bareRun w).isSome → ∀ (σ : Sp) (τ : St),
    AH.bslSumW t (D.Bs w σ τ) ≤
      CBs * ∑ i ∈ (D.rows w τ).filter (fun i => D.len w τ i = 0), D.fv w σ τ i ^ 2 + Bdum * Zw w

/-- The true envelopes `Wt` on the hidden space are dominated in the window sum at every `b₀ > 0` by the data read at `(sp η, env η)` (`stops.md:3`; `projection.md:175`; `readout.md:45`). -/
def WDom (P : DirectedProblem V d) {Ω : Type} (sp : Ω → Sp) (env : Ω → St)
    (Wt : Word d t → Ω → ℕ → ℕ → ℝ) : Prop :=
  ∀ w : Word d t, (P.bareRun w).isSome → ∀ (η : Ω) (b₀ : ℝ), 0 < b₀ →
    AH.winSumW t b₀ (Wt w η) ≤ AH.winSumW t b₀ (D.W w (sp η) (env η))

/-- The true slot values `Bt` on the hidden space are dominated in `Σ_j R⁰_j` by the data read at `(sp η, env η)` (`readout.md:72`; `stops.md:3`). -/
def BDom (P : DirectedProblem V d) {Ω : Type} (sp : Ω → Sp) (env : Ω → St)
    (Bt : Word d t → Ω → ℕ → Fin d → ℂ) : Prop :=
  ∀ w : Word d t, (P.bareRun w).isSome → ∀ η : Ω,
    AH.bslSumW t (Bt w η) ≤ AH.bslSumW t (D.Bs w (sp η) (env η))

end FcData

/-! ## 4. The law of the hidden data: the operating sample is independent of the environment -/

/-- `σ′ = sp η ∼ μ` independently of `env η`, in integration form (`readout.md:5`; `d6phi3Final.lean` `redraw_law_given_status`). -/
def RedrawDisint {Ω Sp St : Type} [MeasurableSpace Ω] [Fintype Sp] (μΦ : Measure Ω) (μ : Sp → ℝ)
    (sp : Ω → Sp) (env : Ω → St) : Prop :=
  ∀ (g : Sp → St → ℝ) (B : ℝ), 0 ≤ B → (∀ σ τ, 0 ≤ g σ τ) →
    Measurable (fun η => g (sp η) (env η)) → (∀ τ, ∑ σ, μ σ * g σ τ ≤ B) →
    Integrable (fun η => g (sp η) (env η)) μΦ ∧ ∫ η, g (sp η) (env η) ∂μΦ ≤ B

/-! ## 5. Node statement shapes -/

/-- Node `n16_sq`: `(B + Σ_{r<R}(A+E))² ≤ c16 κ′ · rowBr` when `|E| ≤ 1` (`levels.md:244, 251`). -/
def N16SqStmt : Prop :=
  ∀ κ' : ℝ, 0 < κ' → ∀ (Bv : ℝ) (R : ℕ) (A E : ℕ → ℝ), (∀ r, r < R → |E r| ≤ 1) →
    rowTel Bv R A E ^ 2 ≤ c16 κ' * rowBr κ' Bv R A E

/-- Node `win_count`: a subinterval `[s₀, s₀+h)` lies in at most `m+1` windows of length `m`, and `Σ_m (m+1)e^{−b₀m} ≤ cWin·e^{−b₀h/2}` (`readout.md:50`). -/
def WinCountStmt : Prop :=
  ∀ b₀ : ℝ, 0 < b₀ → ∀ t s₀ h : ℕ,
    ∑ s ∈ range (t + 1), ∑ m' ∈ Icc 1 (t + 1),
        Real.exp (-(b₀ * m')) * (if s ≤ s₀ ∧ s₀ + h ≤ s + m' then (1 : ℝ) else 0) ≤
      cWin b₀ * Real.exp (-(b₀ / 2 * h))

/-- Node `win_sum`: the window sum of nonnegative row weights is at most `cWin` times the `e^{−b₀ m_i/2}`-weighted row sum (`readout.md:50`). -/
def WinSumStmt : Prop :=
  ∀ b₀ : ℝ, 0 < b₀ → ∀ (t : ℕ) {ι : Type} (rows : Finset ι) (st len : ι → ℕ) (x : ι → ℝ),
    (∀ i ∈ rows, 0 ≤ x i) →
    ∑ s ∈ range (t + 1), ∑ m' ∈ Icc 1 (t + 1), Real.exp (-(b₀ * m')) *
        ∑ i ∈ rows.filter (fun i => s ≤ st i ∧ st i + len i ≤ s + m'), x i ≤
      cWin b₀ * ∑ i ∈ rows, Real.exp (-(b₀ / 2 * len i)) * x i

/-- Node `r19_dom`: (N16) and the envelope cover give the pathwise (R19) domination by the (N17) score at `b₀/2` (`readout.md:48-50`). -/
def R19DomStmt (d : ℕ) : Prop :=
  ∀ (κ' CW : ℝ), 0 < κ' → 0 ≤ CW →
    ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (t : ℕ)
      (Sp St ι : Type) (D : FcData d t Sp St ι) (Zw : Word d t → ℝ),
      D.N16 P → D.WCover P CW →
      R19Dom P t Zw (D.score κ') D.W (fun b₀ => CW * cWin b₀ * c16 κ') (fun _ => 0)

/-- Node `bsl_dom`: (N16) and the slot cover give the pathwise domination of `Σ_j R⁰_j` by the (N17) score at `b₁ = 1` (`readout.md:72`). -/
def BslDomStmt (d : ℕ) : Prop :=
  ∀ (κ' CBs Bdum : ℝ), 0 < κ' → 0 ≤ CBs →
    ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (t : ℕ)
      (Sp St ι : Type) (D : FcData d t Sp St ι) (Zw : Word d t → ℝ),
      D.N16 P → D.BCover P CBs Bdum Zw →
      SCB26.BslDom P t Zw (D.score κ') D.Bs 1 (CBs * c16 κ') Bdum

/-- Node `rep_int19`: the per-status-datum (R19) and `RedrawDisint` give the integrated M2 v2 field (`combination.md:23-26`). -/
def RepInt19Stmt (d : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (m : ℕ) (P : DirectedProblem V d)
    (Qd : AH.Quadrature d m) (n : ℕ) (T : ℝ) (t : ℕ)
    (Sp St Ω : Type) [Fintype Sp] [MeasurableSpace Ω] (μΦ : Measure Ω) (μ : Sp → ℝ)
    (sp : Ω → Sp) (env : Ω → St), RedrawDisint μΦ μ sp env →
    ∀ (W : Word d t → Sp → St → ℕ → ℕ → ℝ) (c19 C19 : ℝ → ℝ), (∀ b₀, 0 < b₀ → 0 ≤ C19 b₀) →
      R19Rep P Qd n T t (fun _ => μ) W c19 C19 →
      (∀ w s' m', Measurable (fun η => W w (sp η) (env η) s' m')) →
      AH.R19Int P Qd n T t μΦ (fun w η => W w (sp η) (env η)) c19 C19

/-- Node `rep_int26`: the per-status-datum (B26) for `Σ_j R⁰_j` and `RedrawDisint` give the integrated M2 v2 field (`combination.md:23-26`). -/
def RepInt26Stmt (d : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (m : ℕ) (P : DirectedProblem V d)
    (Qd : AH.Quadrature d m) (n : ℕ) (T : ℝ) (t : ℕ)
    (Sp St Ω : Type) [Fintype Sp] [MeasurableSpace Ω] (μΦ : Measure Ω) (μ : Sp → ℝ)
    (sp : Ω → Sp) (env : Ω → St), RedrawDisint μΦ μ sp env →
    ∀ (Bs : Word d t → Sp → St → ℕ → Fin d → ℂ) (c26 C26 : ℝ), 0 ≤ C26 →
      B26Rep P Qd n T t (fun _ => μ) Bs c26 C26 →
      (∀ w j x, Measurable (fun η => Bs w (sp η) (env η) j x)) →
      AH.B26Int P Qd n T t μΦ (fun w η => Bs w (sp η) (env η)) c26 C26

/-- Node `disint_d6`: `RedrawDisint` for `muPhi2` and its (A20) extension `withA20`, from the frozen `SCB26.MuPhi2DisintStmt` (`d6phi3Final.lean` `redraw_law_given_status`). -/
def DisintD6Stmt (d : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (K : SC.Phi.PhiConst2), K.Ok →
    ∀ (P : DirectedProblem V d) (X : SC.Phi.Hid2.HidIdx V d), (∀ a, 1 ≤ SC.Phi.Hid2.ℓA X a) →
      RedrawDisint (SC.Phi.Hid2.muPhi2 K P X) (SC.Phi.Hid2.spinLaw P)
          (SC.Phi.Hid2.spinRedraw K X) (SCB26.phiEnv K X) ∧
      ∀ (A : Type) [MeasurableSpace A] [Fintype A] [MeasurableSingletonClass A] (wA : A → ℝ),
        (∀ a, 0 ≤ wA a) → ∑ a, wA a ≤ 1 →
        RedrawDisint (SC.Phi.Hid2.withA20 (SC.Phi.Hid2.muPhi2 K P X) wA) (SC.Phi.Hid2.spinLaw P)
          (fun η => SC.Phi.Hid2.spinRedraw K X η.1) (fun η => SCB26.phiEnv K X η.1)

/-- Node `spinLaw_sub`: the D6 spin law is a sub-probability law (`levels.md:3`; `SCPhi2Hid.lean:64`). -/
def SpinLawSubStmt (d : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d),
    (∀ σ, 0 ≤ SC.Phi.Hid2.spinLaw P σ) ∧ ∑ σ, SC.Phi.Hid2.spinLaw P σ ≤ 1

/-- Node `dom_int`: the integrated (R19) and (B26) bounds pass to measurable forecasts dominated on bare-simple words, the integrands being monotone (`combination.md:23-26`; `stops.md:3`). -/
def DomIntStmt (d : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (m : ℕ) (P : DirectedProblem V d)
    (Qd : AH.Quadrature d m) (n : ℕ) (T : ℝ) (t : ℕ) (Ω : Type) [MeasurableSpace Ω]
    (μΦ : Measure Ω),
    (∀ (W W' : Word d t → Ω → ℕ → ℕ → ℝ) (c19 C19 : ℝ → ℝ), (∀ b₀, 0 < b₀ → 0 ≤ c19 b₀) →
      (∀ w : Word d t, (P.bareRun w).isSome → ∀ (η : Ω) (b₀ : ℝ), 0 < b₀ →
        AH.winSumW t b₀ (W' w η) ≤ AH.winSumW t b₀ (W w η)) →
      (∀ w s' m', Measurable (fun η => W' w η s' m')) →
      AH.R19Int P Qd n T t μΦ W c19 C19 → AH.R19Int P Qd n T t μΦ W' c19 C19) ∧
    (∀ (Bs Bs' : Word d t → Ω → ℕ → Fin d → ℂ) (c26 C26 : ℝ), 0 ≤ c26 →
      (∀ w : Word d t, (P.bareRun w).isSome → ∀ η : Ω,
        AH.bslSumW t (Bs' w η) ≤ AH.bslSumW t (Bs w η)) →
      (∀ w j x, Measurable (fun η => Bs' w η j x)) →
      AH.B26Int P Qd n T t μΦ Bs c26 C26 → AH.B26Int P Qd n T t μΦ Bs' c26 C26)

/-- Node `disint_d6_atom`: `RedrawDisint` at `withA20 (muPhi2 K P X) wA` with the (A20) atom kept in the environment, from the frozen `SCB26.MuPhi2DisintStmt` (`d6phi3Final.lean` `redraw_law_given_status`; `RD14LDefs.lean:231`). -/
def DisintD6AtomStmt (d : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (K : SC.Phi.PhiConst2), K.Ok →
    ∀ (P : DirectedProblem V d) (X : SC.Phi.Hid2.HidIdx V d), (∀ a, 1 ≤ SC.Phi.Hid2.ℓA X a) →
    ∀ (A : Type) [MeasurableSpace A] [Fintype A] [MeasurableSingletonClass A] (wA : A → ℝ),
      (∀ a, 0 ≤ wA a) → ∑ a, wA a ≤ 1 →
      RedrawDisint (SC.Phi.Hid2.withA20 (SC.Phi.Hid2.muPhi2 K P X) wA) (SC.Phi.Hid2.spinLaw P)
        (fun η => SC.Phi.Hid2.spinRedraw K X η.1) (fun η => (SCB26.phiEnv K X η.1, η.2))

/-- Node `n17_mono`: (N17)-R3 passes to a score at most `k b₀ > 0` times the given one, at rate `c17/k`; with `k b₀ = e^{b₀c}` this absorbs a weight-span shift `m_i ≤ h_i + c` (`levels.md:249-253`). -/
def N17MonoStmt (d : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (t : ℕ) (Sp St : Type)
    [Fintype Sp] (μ : St → Sp → ℝ) (Zw : Word d t → ℝ) (F F' : ℝ → Word d t → Sp → St → ℝ)
    (k c17 C17 : ℝ → ℝ), (∀ τ σ, 0 ≤ μ τ σ) → (∀ b₀, 0 < b₀ → 0 < k b₀) →
    (∀ b₀, 0 < b₀ → 0 ≤ c17 b₀) →
    (∀ b₀, 0 < b₀ → ∀ w : Word d t, (P.bareRun w).isSome → ∀ σ τ,
      F' b₀ w σ τ ≤ k b₀ * F b₀ w σ τ) →
    N17R3 P t μ Zw F c17 C17 → N17R3 P t μ Zw F' (fun b₀ => c17 b₀ / k b₀) C17

/-! ## 6. The non-vacuity witness (P16) -/

/-- The toy forecast data: on `σ = true` one unit row and one unit envelope at every start, else zero (`AHM2v2Check.lean` `toyW`). -/
def toyFc (d t : ℕ) : FcData d t Bool Unit ℕ where
  rows := fun _ _ => range (t + 1)
  st := fun _ _ i => i
  len := fun _ _ _ => 1
  R := fun _ _ _ => 0
  fv := fun _ σ _ _ => if σ = true then 1 else 0
  Bv := fun _ σ _ _ => if σ = true then 1 else 0
  A := fun _ _ _ _ _ => 0
  E := fun _ _ _ _ _ => 0
  W := fun _ σ _ _ m' => if σ = true ∧ m' = 1 then 1 else 0
  Bs := fun _ _ _ _ _ => 0

/-- Node `nonvac_toy`: the toy data at the toy law `toyμ (t+1)` satisfy every hypothesis of `rd13_core` with fixed constants at every `t`, while the pathwise window sum is `(t+1)e^{−1}` (`AHM2v2Check.lean` `toy_r19Int`). -/
def NonVacStmt (d : ℕ) : Prop :=
  ∀ (Zfam : SCTransport.PathFam), SCTransport.IsPathCost d Zfam →
    ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (t : ℕ),
      (∀ σ, 0 ≤ toyμ (t + 1) σ) ∧ ∑ σ, toyμ (t + 1) σ ≤ 1 ∧
      (toyFc d t).N16 P ∧ (toyFc d t).WCover P 1 ∧ (toyFc d t).BCover P 1 0 (zWord P Zfam) ∧
      N17R3 P t (fun _ => toyμ (t + 1)) (zWord P Zfam) ((toyFc d t).score 1)
        (fun b => Real.exp b) (fun _ => Real.log 2) ∧
      RedrawDisint (jointLaw (toyμ (t + 1)) (Measure.dirac ())) (toyμ (t + 1)) Prod.fst Prod.snd ∧
      (∀ w s' m', Measurable (fun η : Bool × Unit => (toyFc d t).W w η.1 η.2 s' m')) ∧
      (∀ w j x, Measurable (fun η : Bool × Unit => (toyFc d t).Bs w η.1 η.2 j x)) ∧
      ∀ w : Word d t, AH.winSumW t 1 ((toyFc d t).W w true ()) = ((t : ℝ) + 1) * Real.exp (-1)

/-! ## 7. Target statement shapes -/

/-- **Target `rd13_core`**: route D on an abstract hidden law; (R19) and (B26) for `Σ_j R⁰_j` in the integrated M2 v2 shape from (N17)-R3, (N16), the covers and (Q1), constants first (`readout.md:45-50, 72`; `combination.md:23-26`). -/
def RD13CoreStmt (d : ℕ) : Prop :=
  ∀ (Zfam : SCTransport.PathFam), SCTransport.IsPathCost d Zfam →
  ∀ (κ' CW CBs Bdum : ℝ), 0 < κ' → 0 < CW → 0 < CBs → 0 ≤ Bdum →
  ∀ (c17 C17 : ℝ → ℝ), (∀ b, 0 < b → 0 < c17 b) → (∀ b, 0 < b → 0 ≤ C17 b) →
  ∃ (c19 C19 : ℝ → ℝ) (c26 C26 : ℝ),
    (∀ b₀, 0 < b₀ → 0 < c19 b₀ ∧ 0 ≤ C19 b₀) ∧ 0 < c26 ∧ 0 ≤ C26 ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (m : ℕ) (P : DirectedProblem V d)
      (Qd : AH.Quadrature d m) (n : ℕ) (T : ℝ) (t : ℕ), AH.admCard (Fintype.card V) n →
    ∀ (Sp St Ω ι : Type) [Fintype Sp] [MeasurableSpace Ω] (μ : Sp → ℝ) (μΦ : Measure Ω)
      (sp : Ω → Sp) (env : Ω → St) (D : FcData d t Sp St ι),
      (∀ σ, 0 ≤ μ σ) → ∑ σ, μ σ ≤ 1 → RedrawDisint μΦ μ sp env →
      D.N16 P → D.WCover P CW → D.BCover P CBs Bdum (zWord P Zfam) →
      N17R3 P t (fun _ => μ) (zWord P Zfam) (D.score κ') c17 C17 →
      (∀ w s' m', Measurable (fun η => D.W w (sp η) (env η) s' m')) →
      (∀ w j x, Measurable (fun η => D.Bs w (sp η) (env η) j x)) →
      AH.R19Int P Qd n T t μΦ (fun w η => D.W w (sp η) (env η)) c19 C19 ∧
      AH.B26Int P Qd n T t μΦ (fun w η => D.Bs w (sp η) (env η)) c26 C26

/-- **Target `rd13_fields`**: the fields `RDHyps2.r19` and `RDHyps2.b26` of any M2 v2 model whose forecasts factor through a redraw-disintegrable pair (`AHRDv2Model.lean:273-277`; `readout.md:45-50, 72`). -/
def RD13FieldsStmt (d : ℕ) : Prop :=
  ∀ (Zfam : SCTransport.PathFam), SCTransport.IsPathCost d Zfam →
  ∀ (κ' CW CBs Bdum : ℝ), 0 < κ' → 0 < CW → 0 < CBs → 0 ≤ Bdum →
  ∀ (c17 C17 : ℝ → ℝ), (∀ b, 0 < b → 0 < c17 b) → (∀ b, 0 < b → 0 ≤ C17 b) →
  ∃ (c19 C19 : ℝ → ℝ) (c26 C26 : ℝ),
    (∀ b₀, 0 < b₀ → 0 < c19 b₀ ∧ 0 ≤ C19 b₀) ∧ 0 < c26 ∧ 0 ≤ C26 ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (m : ℕ) (P : DirectedProblem V d)
      (Qd : AH.Quadrature d m) (n : ℕ) (T : ℝ) (t : ℕ), AH.admCard (Fintype.card V) n →
    ∀ (H Qlen r₁ : ℕ) (κ c : ℚ) (B : ℕ) (𝓜 : AH.RDModel2 P Qd t H Qlen r₁ κ c B)
      (Sp St ι : Type) [Fintype Sp] (μ : Sp → ℝ) (sp : 𝓜.base.ΦHid → Sp)
      (env : 𝓜.base.ΦHid → St) (D : FcData d t Sp St ι),
      (∀ σ, 0 ≤ μ σ) → ∑ σ, μ σ ≤ 1 → RedrawDisint 𝓜.base.μΦ μ sp env →
      (∀ w η, 𝓜.Wenv w η = D.W w (sp η) (env η)) → (∀ w η, 𝓜.Bsl w η = D.Bs w (sp η) (env η)) →
      D.N16 P → D.WCover P CW → D.BCover P CBs Bdum (zWord P Zfam) →
      N17R3 P t (fun _ => μ) (zWord P Zfam) (D.score κ') c17 C17 →
      (∀ w s' m', Measurable (fun η => 𝓜.Wenv w η s' m')) →
      (∀ w j x, Measurable (fun η => 𝓜.Bsl w η j x)) →
      AH.R19Int P Qd n T t 𝓜.base.μΦ 𝓜.Wenv c19 C19 ∧ AH.B26Int P Qd n T t 𝓜.base.μΦ 𝓜.Bsl c26 C26

/-- **Target `rd13_d6`**: route D at the D6 law `withA20 (muPhi2 K P X) wA`, the operating sample `spinRedraw` of law `spinLaw P` (`readout.md:45-50, 72`; PROBE3-SYNTHESIS §2.9). -/
def RD13D6Stmt (d : ℕ) : Prop :=
  ∀ (Zfam : SCTransport.PathFam), SCTransport.IsPathCost d Zfam →
  ∀ (κ' CW CBs Bdum : ℝ), 0 < κ' → 0 < CW → 0 < CBs → 0 ≤ Bdum →
  ∀ (c17 C17 : ℝ → ℝ), (∀ b, 0 < b → 0 < c17 b) → (∀ b, 0 < b → 0 ≤ C17 b) →
  ∃ (c19 C19 : ℝ → ℝ) (c26 C26 : ℝ),
    (∀ b₀, 0 < b₀ → 0 < c19 b₀ ∧ 0 ≤ C19 b₀) ∧ 0 < c26 ∧ 0 ≤ C26 ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (m : ℕ) (P : DirectedProblem V d)
      (Qd : AH.Quadrature d m) (n : ℕ) (T : ℝ) (t : ℕ), AH.admCard (Fintype.card V) n →
    ∀ (K : SC.Phi.PhiConst2), K.Ok → ∀ (X : SC.Phi.Hid2.HidIdx V d),
      (∀ a, 1 ≤ SC.Phi.Hid2.ℓA X a) →
    ∀ (A : Type) [MeasurableSpace A] [Fintype A] [MeasurableSingletonClass A] (wA : A → ℝ),
      (∀ a, 0 ≤ wA a) → ∑ a, wA a ≤ 1 →
    ∀ (ι : Type) (D : FcData d t (Finset V) (SCB26.PhiEnv K X) ι),
      D.N16 P → D.WCover P CW → D.BCover P CBs Bdum (zWord P Zfam) →
      N17R3 P t (fun _ => SC.Phi.Hid2.spinLaw P) (zWord P Zfam) (D.score κ') c17 C17 →
      (∀ w s' m', Measurable (fun η : SC.Phi.Hid2.Hid K X × A =>
        D.W w (SC.Phi.Hid2.spinRedraw K X η.1) (SCB26.phiEnv K X η.1) s' m')) →
      (∀ w j x, Measurable (fun η : SC.Phi.Hid2.Hid K X × A =>
        D.Bs w (SC.Phi.Hid2.spinRedraw K X η.1) (SCB26.phiEnv K X η.1) j x)) →
      AH.R19Int P Qd n T t (SC.Phi.Hid2.withA20 (SC.Phi.Hid2.muPhi2 K P X) wA)
          (fun w η => D.W w (SC.Phi.Hid2.spinRedraw K X η.1) (SCB26.phiEnv K X η.1)) c19 C19 ∧
        AH.B26Int P Qd n T t (SC.Phi.Hid2.withA20 (SC.Phi.Hid2.muPhi2 K P X) wA)
          (fun w η => D.Bs w (SC.Phi.Hid2.spinRedraw K X η.1) (SCB26.phiEnv K X η.1)) c26 C26

/-- **Target `rd13_core_dom`**: `rd13_core` for true forecasts `Wt`, `Bt` on the hidden space only dominated by the data at `(sp η, env η)`, so they may read explicit pins on the original sample (`stops.md:3`; `projection.md:143, 175`; `readout.md:45-50, 72`). -/
def RD13CoreDomStmt (d : ℕ) : Prop :=
  ∀ (Zfam : SCTransport.PathFam), SCTransport.IsPathCost d Zfam →
  ∀ (κ' CW CBs Bdum : ℝ), 0 < κ' → 0 < CW → 0 < CBs → 0 ≤ Bdum →
  ∀ (c17 C17 : ℝ → ℝ), (∀ b, 0 < b → 0 < c17 b) → (∀ b, 0 < b → 0 ≤ C17 b) →
  ∃ (c19 C19 : ℝ → ℝ) (c26 C26 : ℝ),
    (∀ b₀, 0 < b₀ → 0 < c19 b₀ ∧ 0 ≤ C19 b₀) ∧ 0 < c26 ∧ 0 ≤ C26 ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (m : ℕ) (P : DirectedProblem V d)
      (Qd : AH.Quadrature d m) (n : ℕ) (T : ℝ) (t : ℕ), AH.admCard (Fintype.card V) n →
    ∀ (Sp St Ω ι : Type) [Fintype Sp] [MeasurableSpace Ω] (μ : Sp → ℝ) (μΦ : Measure Ω)
      (sp : Ω → Sp) (env : Ω → St) (D : FcData d t Sp St ι)
      (Wt : Word d t → Ω → ℕ → ℕ → ℝ) (Bt : Word d t → Ω → ℕ → Fin d → ℂ),
      (∀ σ, 0 ≤ μ σ) → ∑ σ, μ σ ≤ 1 → RedrawDisint μΦ μ sp env →
      D.WDom P sp env Wt → D.BDom P sp env Bt →
      D.N16 P → D.WCover P CW → D.BCover P CBs Bdum (zWord P Zfam) →
      N17R3 P t (fun _ => μ) (zWord P Zfam) (D.score κ') c17 C17 →
      (∀ w s' m', Measurable (fun η => D.W w (sp η) (env η) s' m')) →
      (∀ w j x, Measurable (fun η => D.Bs w (sp η) (env η) j x)) →
      (∀ w s' m', Measurable (fun η => Wt w η s' m')) →
      (∀ w j x, Measurable (fun η => Bt w η j x)) →
      AH.R19Int P Qd n T t μΦ Wt c19 C19 ∧ AH.B26Int P Qd n T t μΦ Bt c26 C26

/-- **Target `rd13_fields_dom`**: the fields `RDHyps2.r19`, `RDHyps2.b26` of any M2 v2 model whose forecasts are dominated by data at a redraw-disintegrable pair (`AHRDv2Model.lean:273-277, 336-337`; `stops.md:3`). -/
def RD13FieldsDomStmt (d : ℕ) : Prop :=
  ∀ (Zfam : SCTransport.PathFam), SCTransport.IsPathCost d Zfam →
  ∀ (κ' CW CBs Bdum : ℝ), 0 < κ' → 0 < CW → 0 < CBs → 0 ≤ Bdum →
  ∀ (c17 C17 : ℝ → ℝ), (∀ b, 0 < b → 0 < c17 b) → (∀ b, 0 < b → 0 ≤ C17 b) →
  ∃ (c19 C19 : ℝ → ℝ) (c26 C26 : ℝ),
    (∀ b₀, 0 < b₀ → 0 < c19 b₀ ∧ 0 ≤ C19 b₀) ∧ 0 < c26 ∧ 0 ≤ C26 ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (m : ℕ) (P : DirectedProblem V d)
      (Qd : AH.Quadrature d m) (n : ℕ) (T : ℝ) (t : ℕ), AH.admCard (Fintype.card V) n →
    ∀ (H Qlen r₁ : ℕ) (κ c : ℚ) (B : ℕ) (𝓜 : AH.RDModel2 P Qd t H Qlen r₁ κ c B)
      (Sp St ι : Type) [Fintype Sp] (μ : Sp → ℝ) (sp : 𝓜.base.ΦHid → Sp)
      (env : 𝓜.base.ΦHid → St) (D : FcData d t Sp St ι),
      (∀ σ, 0 ≤ μ σ) → ∑ σ, μ σ ≤ 1 → RedrawDisint 𝓜.base.μΦ μ sp env →
      D.WDom P sp env 𝓜.Wenv → D.BDom P sp env 𝓜.Bsl →
      D.N16 P → D.WCover P CW → D.BCover P CBs Bdum (zWord P Zfam) →
      N17R3 P t (fun _ => μ) (zWord P Zfam) (D.score κ') c17 C17 →
      (∀ w s' m', Measurable (fun η => D.W w (sp η) (env η) s' m')) →
      (∀ w j x, Measurable (fun η => D.Bs w (sp η) (env η) j x)) →
      (∀ w s' m', Measurable (fun η => 𝓜.Wenv w η s' m')) →
      (∀ w j x, Measurable (fun η => 𝓜.Bsl w η j x)) →
      AH.R19Int P Qd n T t 𝓜.base.μΦ 𝓜.Wenv c19 C19 ∧ AH.B26Int P Qd n T t 𝓜.base.μΦ 𝓜.Bsl c26 C26

/-- **Target `rd13_d6_dom`**: route D at the D6 law `withA20 (muPhi2 K P X) wA` for dominated true forecasts, the environment keeping the (A20) atom (`readout.md:45-50, 72`; `stops.md:3`; `RD14LDefs.lean:231`). -/
def RD13D6DomStmt (d : ℕ) : Prop :=
  ∀ (Zfam : SCTransport.PathFam), SCTransport.IsPathCost d Zfam →
  ∀ (κ' CW CBs Bdum : ℝ), 0 < κ' → 0 < CW → 0 < CBs → 0 ≤ Bdum →
  ∀ (c17 C17 : ℝ → ℝ), (∀ b, 0 < b → 0 < c17 b) → (∀ b, 0 < b → 0 ≤ C17 b) →
  ∃ (c19 C19 : ℝ → ℝ) (c26 C26 : ℝ),
    (∀ b₀, 0 < b₀ → 0 < c19 b₀ ∧ 0 ≤ C19 b₀) ∧ 0 < c26 ∧ 0 ≤ C26 ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (m : ℕ) (P : DirectedProblem V d)
      (Qd : AH.Quadrature d m) (n : ℕ) (T : ℝ) (t : ℕ), AH.admCard (Fintype.card V) n →
    ∀ (K : SC.Phi.PhiConst2), K.Ok → ∀ (X : SC.Phi.Hid2.HidIdx V d),
      (∀ a, 1 ≤ SC.Phi.Hid2.ℓA X a) →
    ∀ (A : Type) [MeasurableSpace A] [Fintype A] [MeasurableSingletonClass A] (wA : A → ℝ),
      (∀ a, 0 ≤ wA a) → ∑ a, wA a ≤ 1 →
    ∀ (ι : Type) (D : FcData d t (Finset V) (SCB26.PhiEnv K X × A) ι)
      (Wt : Word d t → SC.Phi.Hid2.Hid K X × A → ℕ → ℕ → ℝ)
      (Bt : Word d t → SC.Phi.Hid2.Hid K X × A → ℕ → Fin d → ℂ),
      D.WDom P (fun η => SC.Phi.Hid2.spinRedraw K X η.1) (fun η => (SCB26.phiEnv K X η.1, η.2)) Wt →
      D.BDom P (fun η => SC.Phi.Hid2.spinRedraw K X η.1) (fun η => (SCB26.phiEnv K X η.1, η.2)) Bt →
      D.N16 P → D.WCover P CW → D.BCover P CBs Bdum (zWord P Zfam) →
      N17R3 P t (fun _ => SC.Phi.Hid2.spinLaw P) (zWord P Zfam) (D.score κ') c17 C17 →
      (∀ w s' m', Measurable (fun η : SC.Phi.Hid2.Hid K X × A =>
        D.W w (SC.Phi.Hid2.spinRedraw K X η.1) (SCB26.phiEnv K X η.1, η.2) s' m')) →
      (∀ w j x, Measurable (fun η : SC.Phi.Hid2.Hid K X × A =>
        D.Bs w (SC.Phi.Hid2.spinRedraw K X η.1) (SCB26.phiEnv K X η.1, η.2) j x)) →
      (∀ w s' m', Measurable (fun η => Wt w η s' m')) →
      (∀ w j x, Measurable (fun η => Bt w η j x)) →
      AH.R19Int P Qd n T t (SC.Phi.Hid2.withA20 (SC.Phi.Hid2.muPhi2 K P X) wA) Wt c19 C19 ∧
        AH.B26Int P Qd n T t (SC.Phi.Hid2.withA20 (SC.Phi.Hid2.muPhi2 K P X) wA) Bt c26 C26

end CritFPTAS.RD13L
