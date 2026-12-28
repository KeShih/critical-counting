import CritFPTAS.SCB26Defs
import CritFPTAS.SCLevelsStmts

/-!
# RD14 (obligation `rd14`): the (R10) counting estimate — definitions and statement shapes

Design report: `formalization/reports/RD14-design.md`.  DAG row `RD14` of
`reports/simplify/phase0/CORRECTED-DAG.md:119`.  Source: `proof/packets.md:7–20` ((R10), (R11)),
`:44` (certificate of size `h ≤ Cq` costs `C₄^q`), `:94–100` (record certificates, (N5), (N18)),
`levels.md:55` ((N5)), `levels.md:259–263` ((N18)), W-D `reports/WD-geometry.md` §2.4, §3.4 (G3).

Everything here is a definition or a `Prop`-valued statement shape (zero `sorry`).

## Contents
* `ReqSys` — the minimal request system read by (R10): Φ's hidden law, the readout hidden law, the
  success predicates (`RDModel` fields `ΦHid, μΦ, Hd, hLaw ξ, succ`); `ReqSys.reqCount` is
  `RDModel.reqCount` verbatim; `RDModel.toReqSys`.
* the inputs of (R10): `SuccCharge` (D7-Q/CERT charging), `GeoCount` ((N5)-type pathwise counts),
  `StatN18` ((N18) tilted, aggregated by radius), `SpinDisint` (σ ∼ μ(τ) inside Φ's hidden law),
  `R10Inputs` (the bundle).
* the targets' shapes: `R10FieldS`, `R10Field` (= `RDHyps2.r10`), `RD14CoreStmt`, `RD14TargetStmt`,
  `SpinDisintD6Stmt`, `GeoN5Stmt`, `GeoUnionStmt`, `NonVacStmt`.
* the node statement shapes (`*Stmt`), proved in `RD14LN_*.lean` / stated in `RD14LNodes.lean`.

## Upstream interfaces (LOCAL_WORKFLOW §4c)
* `SCB26.RD14EntropyDetStmt`, `SCB26.MuPhi2DisintStmt` (SC-B26, frozen `frozen/scb26/SCB26Defs.lean`,
  sha256 `786881858f48155b623caad1f7d7f326f168aaa5ac6830b829b3e3ec5de541f1`), referenced by name.
* `SCLevels.LVN5Stmt` (SC-LEVELS, `SCLevelsStmts.lean`, sha256
  `101ce954937edbbb38a14e3be896b0cd22b22df249f25adf79e95341d4d88337`), referenced by name.
* INTERFACE-PENDING named inputs (fields of `R10Inputs`): `SuccCharge` (D7-Q/CERT), `GeoCount`
  (CERT count half, geometric), `StatN18` (SC-LEVELS (N18), not frozen), `SpinDisint`, measurability.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.RD14L

open Finset Real MeasureTheory
open CritFPTAS.AH

/-! ## 1. The request system of (R10) -/

/-- The data read by (R10) (`packets.md:7`): Φ's hidden law, the readout hidden law, success predicates. -/
structure ReqSys (d t m Qlen : ℕ) where
  /-- Φ's hidden data and its law (`RDModel.ΦHid`, `RDModel.μΦ`) -/
  Ω : Type
  [msΩ : MeasurableSpace Ω]
  μΦ : Measure Ω
  /-- the readout hidden data and its law (`RDModel.Hd`, `RDModel.hLaw ξ`) -/
  Hd : Type
  [fHd : Fintype Hd]
  hLaw : Hd → ℝ
  /-- the success predicates (`RDModel.succ`, `packets.md:7`) -/
  succ : Word d t → (Fin t → Fin m) → Ω → Hd → Fin t → Fin (4 + 4) → List (Fin (d + 2)) → Prop

attribute [instance] ReqSys.msΩ ReqSys.fHd

/-- The index of a request: departure, request trial, labelled string (`packets.md:7`). -/
abbrev ReqIdx (t Qlen d : ℕ) := Fin t × Fin (4 + 4) × ReqLab Qlen d

namespace ReqSys

variable {d t m Qlen : ℕ} (S : ReqSys d t m Qlen)

/-- `Σ_q B^{-q} I_q` of (R10) (`packets.md:7–13`); the body of `RDModel.reqCount` verbatim. -/
noncomputable def reqCount (B : ℕ) (w : Word d t) (ρ : Fin t → Fin m) (η : S.Ω) (h : S.Hd) : ℝ := by
  classical
  exact ∑ j : Fin t, ∑ i : Fin (4 + 4), ∑ x ∈ univ.filter (fun x : ReqLab Qlen d =>
    1 ≤ (x.1 : ℕ) ∧ Fin.last (d + 1) ∉ List.ofFn x.2 ∧ S.succ w ρ η h j i (List.ofFn x.2)),
      1 / (B : ℝ) ^ (x.1 : ℕ)

/-- The successful separator-free requests of length `q`, whose number is `I_q` (`packets.md:7`). -/
noncomputable def succSet (w : Word d t) (ρ : Fin t → Fin m) (η : S.Ω) (h : S.Hd) (q : ℕ) :
    Finset (ReqIdx t Qlen d) := by
  classical
  exact univ.filter fun y => (y.2.2.1 : ℕ) = q ∧ Fin.last (d + 1) ∉ List.ofFn y.2.2.2 ∧
    S.succ w ρ η h y.1 y.2.1 (List.ofFn y.2.2.2)

end ReqSys

/-- The request system of a readout model at schedule parameter `ξ` (`AHRDModel.lean:383`). -/
def _root_.CritFPTAS.AH.RDModel.toReqSys {V : Type} [Fintype V] [DecidableEq V] {d m : ℕ}
    {P : DirectedProblem V d} {Qd : Quadrature d m} {t H Qlen r₁ : ℕ} {κ c : ℚ} {B : ℕ}
    (𝓜 : RDModel P Qd t H Qlen r₁ κ c B) (ξ : ℝ) : ReqSys d t m Qlen where
  Ω := 𝓜.ΦHid
  μΦ := 𝓜.μΦ
  Hd := 𝓜.Hd
  hLaw := 𝓜.hLaw ξ
  succ := 𝓜.succ

/-! ## 2. Certificate events and the inputs of (R10) -/

/-- The number of certificate events `(i, r)` of radius `r` (`packets.md:44`; W-D §3.4 step 2). -/
def evCnt (E : Finset (ℕ × ℕ)) (r : ℕ) : ℕ := (E.filter fun e => e.2 = r).card

/-- The weighted static count `Σ_{r<R} e^{-(C₁₈+1) r} N_r` (`packets.md:100`, weights of (N18)). -/
noncomputable def scoreS (R : ℕ) (C18 : ℝ) (E : Finset (ℕ × ℕ)) : ℝ :=
  ∑ r ∈ range R, Real.exp (-((C18 + 1) * (r : ℝ))) * (evCnt E r : ℝ)

section Inputs

variable {V : Type} [Fintype V] [DecidableEq V] {d t m Qlen : ℕ}

/-- **SuccCharge** (D7-Q/CERT, `packets.md:44, 96, 100`): every successful request of length `q` is charged to a certificate event of radius `≤ Ch q`, at most `(1+q)^Dn Cs^q` per event. -/
def SuccCharge (S : ReqSys d t m Qlen) (P : DirectedProblem V d) (Cs Ch Dn : ℕ) {Sp St : Type}
    (σf : S.Ω → Sp) (τf : S.Ω → St) (EG : Word d t → Finset (ℕ × ℕ))
    (ES : Word d t → Sp → St → Finset (ℕ × ℕ)) : Prop :=
  ∀ w : Word d t, (P.bareRun w).isSome → ∀ (ρ : Fin t → Fin m) (η : S.Ω) (h : S.Hd) (q : ℕ), 1 ≤ q →
    ∃ chg : ReqIdx t Qlen d → ℕ × ℕ,
      (∀ y ∈ S.succSet w ρ η h q, (chg y ∈ EG w ∨ chg y ∈ ES w (σf η) (τf η)) ∧ (chg y).2 ≤ Ch * q) ∧
      ∀ e, ((S.succSet w ρ η h q).filter fun y => chg y = e).card ≤ (1 + q) ^ Dn * Cs ^ q

/-- **GeoCount** (CERT count half, geometric; `packets.md:94, 96`, `levels.md:55`): `#{events of radius r} ≤ C_g e^{C_g r} Z` pathwise. -/
def GeoCount (P : DirectedProblem V d) (Zw : Word d t → ℝ) (Cg : ℝ)
    (EG : Word d t → Finset (ℕ × ℕ)) : Prop :=
  ∀ w : Word d t, (P.bareRun w).isSome → ∀ r : ℕ,
    (evCnt (EG w) r : ℝ) ≤ Cg * Real.exp (Cg * (r : ℝ)) * Zw w

/-- **StatN18** ((N18) tilted, aggregated by radius, plus `𝒴 ≥ 0`; `levels.md:261–263`, `packets.md:100`): `E_ν N_r ≤ C₁₈ e^{C₁₈ r}(KL(ν‖μ_τ) + Z + 𝒴)` for every `ν ≪ μ_τ`. -/
def StatN18 (P : DirectedProblem V d) (Zw : Word d t → ℝ) (C18 : ℝ) {Sp St : Type} [Fintype Sp]
    (μ : St → Sp → ℝ) (ES : Word d t → Sp → St → Finset (ℕ × ℕ)) : Prop :=
  ∀ w : Word d t, (P.bareRun w).isSome → ∀ (τ : St) (ν : Sp → ℝ), Probe2A5.ProbAC ν (μ τ) →
    ∀ r : ℕ, ∑ σ, ν σ * (evCnt (ES w σ τ) r : ℝ) ≤
      C18 * Real.exp (C18 * (r : ℝ)) * (SCProb.kl ν (μ τ) + (Zw w + Probe2A5.biasBare P w))

/-- The conditional spin laws are probability laws (`levels.md:3`; W-D §3.4 step 3). -/
def SpinLawProb {Sp St : Type} [Fintype Sp] (μ : St → Sp → ℝ) : Prop :=
  (∀ τ σ, 0 ≤ μ τ σ) ∧ ∀ τ, ∑ σ, μ τ σ = 1

/-- **SpinDisint**: given the environment `τ`, the spin has law `μ τ` under Φ's hidden law (W-D §3.4 step 3; `d6phi3Final.lean:45`). -/
def SpinDisint {Ω Sp St : Type} [MeasurableSpace Ω] [Fintype Sp] (μΦ : Measure Ω) (σf : Ω → Sp)
    (τf : Ω → St) (μ : St → Sp → ℝ) : Prop :=
  ∀ (g : Sp → St → ℝ) (Bd : ℝ), 0 ≤ Bd → (∀ σ τ, 0 ≤ g σ τ) →
    Measurable (fun η => g (σf η) (τf η)) → (∀ τ, ∑ σ, μ τ σ * g σ τ ≤ Bd) →
    Integrable (fun η => g (σf η) (τf η)) μΦ ∧ ∫ η, g (σf η) (τf η) ∂μΦ ≤ Bd

/-- The success predicates are measurable in Φ's hidden data (implicit in `packets.md:7`'s expectation). -/
def SuccMeas (S : ReqSys d t m Qlen) : Prop :=
  ∀ (w : Word d t) (ρ : Fin t → Fin m) (h : S.Hd) (j : Fin t) (i : Fin (4 + 4))
    (s : List (Fin (d + 2))), MeasurableSet {η | S.succ w ρ η h j i s}

/-- The static event counts are measurable in Φ's hidden data (implicit in `levels.md:261`). -/
def StatMeas {Ω Sp St : Type} [MeasurableSpace Ω] (σf : Ω → Sp) (τf : Ω → St)
    (ES : Word d t → Sp → St → Finset (ℕ × ℕ)) : Prop :=
  ∀ (w : Word d t) (r : ℕ), Measurable (fun η => (evCnt (ES w (σf η) (τf η)) r : ℝ))

/-- **The named inputs of (R10)** at one instance (`packets.md:7–13`; W-D §3.4). -/
structure R10Inputs (S : ReqSys d t m Qlen) (P : DirectedProblem V d) (Zw : Word d t → ℝ)
    (Cs Ch Dn : ℕ) (Cg C18 : ℝ) {Sp St : Type} [Fintype Sp] (σf : S.Ω → Sp) (τf : S.Ω → St)
    (μ : St → Sp → ℝ) (EG : Word d t → Finset (ℕ × ℕ))
    (ES : Word d t → Sp → St → Finset (ℕ × ℕ)) : Prop where
  /-- the readout hidden law is a subprobability (`packets.md:15`; root `hLaw_nonneg`, `hLaw_sum`) -/
  hlaw : (∀ h, 0 ≤ S.hLaw h) ∧ ∑ h, S.hLaw h ≤ 1
  succMeas : SuccMeas S
  charge : SuccCharge S P Cs Ch Dn σf τf EG ES
  geo : GeoCount P Zw Cg EG
  n18 : StatN18 P Zw C18 μ ES
  spin : SpinLawProb μ
  disint : SpinDisint S.μΦ σf τf μ
  statMeas : StatMeas σf τf ES

end Inputs

/-! ## 3. The (R10) field and the targets -/

section Targets

variable {V : Type} [Fintype V] [DecidableEq V] {d m : ℕ}

/-- **(R10) in the M2 integrated shape** for a request system (`packets.md:11`; `AHRDv2Model.lean:279`). -/
def R10FieldS {t Qlen : ℕ} (S : ReqSys d t m Qlen) (P : DirectedProblem V d) (Qd : Quadrature d m)
    (B n : ℕ) (s T : ℝ) (B10 : ℝ → ℕ) (C10 : ℝ → ℕ → ℝ) : Prop :=
  ∀ c₀, 0 < c₀ → B10 c₀ ≤ B →
    Integrable (fun η => bareE P Qd n T t (fun w ρ => ∑ h : S.Hd, S.hLaw h *
      Real.exp (c₀ * S.reqCount B w ρ η h))) S.μΦ ∧
    ∫ η, bareE P Qd n T t (fun w ρ => ∑ h : S.Hd, S.hLaw h *
      Real.exp (c₀ * S.reqCount B w ρ η h)) ∂S.μΦ ≤
      Real.exp (C10 c₀ B * (scaleL n s + T))

/-- **The field `RDHyps2.r10`** verbatim (`AHRDv2Model.lean:279–284`), with `K.B10, K.C10` as `B10, C10`. -/
def R10Field {P : DirectedProblem V d} {Qd : Quadrature d m} {t H Qlen r₁ : ℕ} {κ c : ℚ} {B : ℕ}
    (𝓜 : RDModel P Qd t H Qlen r₁ κ c B) (ξ : ℝ) (n : ℕ) (s T : ℝ) (B10 : ℝ → ℕ)
    (C10 : ℝ → ℕ → ℝ) : Prop :=
  ∀ c₀, 0 < c₀ → B10 c₀ ≤ B →
    Integrable (fun η => bareE P Qd n T t (fun w ρ => ∑ h : 𝓜.Hd, 𝓜.hLaw ξ h *
      Real.exp (c₀ * 𝓜.reqCount w ρ η h))) 𝓜.μΦ ∧
    ∫ η, bareE P Qd n T t (fun w ρ => ∑ h : 𝓜.Hd, 𝓜.hLaw ξ h *
      Real.exp (c₀ * 𝓜.reqCount w ρ η h)) ∂𝓜.μΦ ≤
      Real.exp (C10 c₀ B * (scaleL n s + T))

end Targets

/-- **TARGET RD14-CORE** (`packets.md:7–13`; W-D §2.4): constants `Z, Cs, Ch, Dn, Cg, C₁₈` first, then `B₁₀(c₀), C₁₀`, then every instance, base `B` and system with the inputs. -/
def RD14CoreStmt (d : ℕ) : Prop :=
  ∀ (Zfam : SCTransport.PathFam), SCTransport.IsPathCost d Zfam →
  ∀ (Cs Ch Dn : ℕ) (Cg C18 : ℝ), 0 ≤ Cg → 0 ≤ C18 →
  ∃ (B10 : ℝ → ℕ) (C10 : ℝ → ℕ → ℝ), (∀ c₀ B, 0 ≤ C10 c₀ B) ∧
  ∀ (V : Type) [Fintype V] [DecidableEq V] (m : ℕ) (P : DirectedProblem V d) (Qd : Quadrature d m)
    (n : ℕ) (s T : ℝ), admCard (Fintype.card V) n → 0 < s → s < 1 / 2 → 0 ≤ T →
  ∀ (t Qlen B : ℕ) (S : ReqSys d t m Qlen) (Sp St : Type) [Fintype Sp]
    (σf : S.Ω → Sp) (τf : S.Ω → St) (μ : St → Sp → ℝ)
    (EG : Word d t → Finset (ℕ × ℕ)) (ES : Word d t → Sp → St → Finset (ℕ × ℕ)),
    R10Inputs S P (Probe2A5.zWord P Zfam) Cs Ch Dn Cg C18 σf τf μ EG ES →
    R10FieldS S P Qd B n s T B10 C10

/-- **TARGET RD14** (the consumer form, `RDHyps2.r10` of `AHRDv2Model.lean:279`): as `RD14CoreStmt`, for a readout model `𝓜` through `𝓜.toReqSys ξ`. -/
def RD14TargetStmt (d : ℕ) : Prop :=
  ∀ (Zfam : SCTransport.PathFam), SCTransport.IsPathCost d Zfam →
  ∀ (Cs Ch Dn : ℕ) (Cg C18 : ℝ), 0 ≤ Cg → 0 ≤ C18 →
  ∃ (B10 : ℝ → ℕ) (C10 : ℝ → ℕ → ℝ), (∀ c₀ B, 0 ≤ C10 c₀ B) ∧
  ∀ (V : Type) [Fintype V] [DecidableEq V] (m : ℕ) (P : DirectedProblem V d) (Qd : Quadrature d m)
    (n : ℕ) (s T : ℝ), admCard (Fintype.card V) n → 0 < s → s < 1 / 2 → 0 ≤ T →
  ∀ (t H Qlen r₁ : ℕ) (κ c : ℚ) (B : ℕ) (𝓜 : RDModel P Qd t H Qlen r₁ κ c B) (ξ : ℝ)
    (Sp St : Type) [Fintype Sp] (σf : 𝓜.ΦHid → Sp) (τf : 𝓜.ΦHid → St) (μ : St → Sp → ℝ)
    (EG : Word d t → Finset (ℕ × ℕ)) (ES : Word d t → Sp → St → Finset (ℕ × ℕ)),
    R10Inputs (𝓜.toReqSys ξ) P (Probe2A5.zWord P Zfam) Cs Ch Dn Cg C18 σf τf μ EG ES →
    R10Field 𝓜 ξ n s T B10 C10

/-- **TARGET RD14-D6** (`levels.md:3`; SC-B26 node 7): the D6 v2 hidden law gives `SpinDisint` for `σ′`, `σ`, and lifts through `withA20`. -/
def SpinDisintD6Stmt (d : ℕ) : Prop :=
  (∀ (V : Type) [Fintype V] [DecidableEq V] (K : SC.Phi.PhiConst2), K.Ok →
    ∀ (P : DirectedProblem V d) (X : SC.Phi.Hid2.HidIdx V d), (∀ a, 1 ≤ SC.Phi.Hid2.ℓA X a) →
      SpinLawProb (fun _ : SCB26.PhiEnv K X => SC.Phi.Hid2.spinLaw P) ∧
      SpinDisint (SC.Phi.Hid2.muPhi2 K P X) (SC.Phi.Hid2.spinRedraw K X) (SCB26.phiEnv K X)
        (fun _ => SC.Phi.Hid2.spinLaw P) ∧
      SpinDisint (SC.Phi.Hid2.muPhi2 K P X) (SC.Phi.Hid2.spin K X) (SCB26.phiEnv K X)
        (fun _ => SC.Phi.Hid2.spinLaw P)) ∧
  (∀ (H A Sp St : Type) [MeasurableSpace H] [MeasurableSpace A] [Fintype A]
      [MeasurableSingletonClass A] [Fintype Sp] (μ : Measure H) (wA : A → ℝ) (σf : H → Sp)
      (τf : H → St) (μs : St → Sp → ℝ),
      (∀ a, 0 ≤ wA a) → ∑ a, wA a ≤ 1 → SpinLawProb μs → SpinDisint μ σf τf μs →
      SpinLawProb (fun τ : St × A => μs τ.1) ∧
      SpinDisint (SC.Phi.Hid2.withA20 μ wA) (fun p => σf p.1) (fun p => (τf p.1, p.2))
        (fun τ => μs τ.1))

/-- **TARGET RD14-N5** (`levels.md:55`; `packets.md:94, 96`): cap-certified events have `GeoCount` at the path cost of (N5). -/
def GeoN5Stmt (d : ℕ) : Prop :=
  ∃ Cg : ℝ, 0 ≤ Cg ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (t : ℕ)
      (EG : Word d t → Finset (ℕ × ℕ)),
      (∀ w : Word d t, (P.bareRun w).isSome → ∃ v : ℕ → V, SCLevels.IsBackbone P.GS v t ∧
        SCLevels.bbList v t = (SCGreen.barePath P w).reverse ∧
        ∀ e ∈ EG w, e.1 ≤ t ∧ (SC.Phi.Geo3.aMinus P.GS v e.1 ≤ (e.2 : ℕ∞) ∨
          SC.Phi.Geo3.aPlus P.GS v t e.1 ≤ (e.2 : ℕ∞))) →
      GeoCount P (Probe2A5.zWord P (SCB26.zN5Fam d)) Cg EG

/-- **TARGET RD14-UNION** (`packets.md:94–102`, the certificate kinds): `GeoCount` is closed under unions and larger path costs. -/
def GeoUnionStmt (d : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (t : ℕ)
    (Z₁ Z₂ Z : Word d t → ℝ) (C₁ C₂ : ℝ) (E₁ E₂ : Word d t → Finset (ℕ × ℕ)),
    0 ≤ C₁ → 0 ≤ C₂ → (∀ w, (P.bareRun w).isSome → Z₁ w ≤ Z w ∧ Z₂ w ≤ Z w ∧ 0 ≤ Z w) →
    GeoCount P Z₁ C₁ E₁ → GeoCount P Z₂ C₂ E₂ → GeoCount P Z (C₁ + C₂) (fun w => E₁ w ∪ E₂ w)

/-- **TARGET RD14-NONVAC** (P16 rule 5): the inputs hold for a system with genuinely successful requests (`I₁ = 8`). -/
def NonVacStmt (d : ℕ) : Prop :=
  ∀ (Zfam : SCTransport.PathFam), SCTransport.IsPathCost d Zfam →
  ∀ (V : Type) [Fintype V] [DecidableEq V] (m : ℕ) (P : DirectedProblem V d) (t Qlen : ℕ),
    1 ≤ t → 1 ≤ Qlen →
    ∃ (S : ReqSys d t m Qlen) (σf : S.Ω → Unit) (τf : S.Ω → Unit) (μ : Unit → Unit → ℝ)
      (EG : Word d t → Finset (ℕ × ℕ)) (ES : Word d t → Unit → Unit → Finset (ℕ × ℕ)),
      R10Inputs S P (Probe2A5.zWord P Zfam) 8 1 0 1 1 σf τf μ EG ES ∧
      ∀ (B : ℕ), 0 < B → ∀ w ρ η h, 0 < S.reqCount B w ρ η h

/-! ## 4. Node statement shapes -/

/-- Node `charge_card` (`packets.md:44`): a charging map with fibres `≤ M` into events of radius `≤ R` bounds `|S|`. -/
def ChargeCardStmt : Prop :=
  ∀ {α : Type} (S : Finset α) (E₁ E₂ : Finset (ℕ × ℕ)) (f : α → ℕ × ℕ) (R M : ℕ),
    (∀ y ∈ S, (f y ∈ E₁ ∨ f y ∈ E₂) ∧ (f y).2 ≤ R) →
    (∀ e, (S.filter fun y => f y = e).card ≤ M) →
    S.card ≤ M * ∑ r ∈ range (R + 1), (evCnt E₁ r + evCnt E₂ r)

/-- Node `poly_absorb` (D7 name refinement, PROBE2-SYNTHESIS §4.1 D2-10): `(1+q)^D C^q ≤ (2^D C)^q`. -/
def PolyAbsorbStmt : Prop :=
  ∀ q Dn Cs : ℕ, (1 + q) ^ Dn * Cs ^ q ≤ (2 ^ Dn * Cs) ^ q

/-- Node `count_dom` (W-D §3.4 steps 2–3; `packets.md:20`): the `B`-weighted charged count is dominated by `c_X (F_S + Z)` for `B ≥ B₀(c₀, c_X, M, Ch, Cg, C₁₈)`. -/
def CountDomStmt : Prop :=
  ∀ (c₀ cX : ℝ) (M Ch : ℕ) (Cg C18 : ℝ), 0 < c₀ → 0 < cX → 0 ≤ Cg → 0 ≤ C18 →
  ∃ B₀ : ℕ, ∀ B : ℕ, B₀ ≤ B → ∀ (Qlen : ℕ) (I NG NS : ℕ → ℝ) (Z : ℝ), 0 ≤ Z →
    (∀ r, 0 ≤ NG r) → (∀ r, 0 ≤ NS r) → (∀ r, NG r ≤ Cg * Real.exp (Cg * (r : ℝ)) * Z) →
    (∀ q ∈ Icc 1 Qlen, I q ≤ (M : ℝ) ^ q * ∑ r ∈ range (Ch * q + 1), (NG r + NS r)) →
    c₀ * ∑ q ∈ Icc 1 Qlen, ((B : ℝ)⁻¹) ^ q * I q ≤
      cX * (∑ r ∈ range (Ch * Qlen + 1), Real.exp (-((C18 + 1) * (r : ℝ))) * NS r + Z)

/-- Node `reqCount_eq` (`packets.md:7`): `Σ_q B^{-q} I_q` regrouped by length. -/
def ReqCountEqStmt (d : ℕ) : Prop :=
  ∀ (t m Qlen : ℕ) (S : ReqSys d t m Qlen) (B : ℕ) (w : Word d t) (ρ : Fin t → Fin m) (η : S.Ω)
    (h : S.Hd),
    S.reqCount B w ρ η h = ∑ q ∈ Icc 1 Qlen, ((B : ℝ)⁻¹) ^ q * ((S.succSet w ρ η h q).card : ℝ)

/-- Node `pathwise_dom` (W-D §3.4 steps 1–2): `c₀ Σ_q B^{-q} I_q ≤ c_X (F_S + Z)` pathwise, for `B ≥ B₀`. -/
def PathwiseStmt (d : ℕ) : Prop :=
  ∀ (c₀ cX : ℝ) (Cs Ch Dn : ℕ) (Cg C18 : ℝ), 0 < c₀ → 0 < cX → 0 ≤ Cg → 0 ≤ C18 →
  ∃ B₀ : ℕ, ∀ B : ℕ, B₀ ≤ B →
  ∀ (V : Type) [Fintype V] [DecidableEq V] (m : ℕ) (P : DirectedProblem V d) (t Qlen : ℕ)
    (S : ReqSys d t m Qlen) (Sp St : Type) (σf : S.Ω → Sp) (τf : S.Ω → St)
    (EG : Word d t → Finset (ℕ × ℕ)) (ES : Word d t → Sp → St → Finset (ℕ × ℕ))
    (Zw : Word d t → ℝ),
    (∀ w, 0 ≤ Zw w) → SuccCharge S P Cs Ch Dn σf τf EG ES → GeoCount P Zw Cg EG →
    ∀ w : Word d t, (P.bareRun w).isSome → ∀ ρ η h,
      c₀ * S.reqCount B w ρ η h ≤ cX * (scoreS (Ch * Qlen + 1) C18 (ES w (σf η) (τf η)) + Zw w)

/-- Node `n18_weighted` (`levels.md:263`): the `e^{-(C₁₈+1)r}`-weighted sum of (N18) counts has tilted mean `≤ 2C₁₈ A`. -/
def N18WeightedStmt : Prop :=
  ∀ {Sp : Type} [Fintype Sp] (ν : Sp → ℝ) (N : ℕ → Sp → ℝ) (C18 A : ℝ) (R : ℕ),
    (∀ σ, 0 ≤ ν σ) → 0 ≤ C18 → 0 ≤ A →
    (∀ r, ∑ σ, ν σ * N r σ ≤ C18 * Real.exp (C18 * (r : ℝ)) * A) →
    ∑ σ, ν σ * ∑ r ∈ range R, Real.exp (-((C18 + 1) * (r : ℝ))) * N r σ ≤ 2 * C18 * A

/-- Node `tilt_of_n18` (W-D §3.4 step 3): (N18) gives SC-B26's tilted hypothesis for `F_S` with `C₁ = 2C₁₈`. -/
def TiltStmt (d : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (t : ℕ) (Zw : Word d t → ℝ)
    (C18 : ℝ) (Sp St : Type) [Fintype Sp] (μ : St → Sp → ℝ)
    (ES : Word d t → Sp → St → Finset (ℕ × ℕ)) (R : ℕ),
    0 ≤ C18 → (∀ w, 0 ≤ Zw w) → SpinLawProb μ → StatN18 P Zw C18 μ ES →
    ∀ w : Word d t, (P.bareRun w).isSome → ∀ (τ : St) (ν : Sp → ℝ), Probe2A5.ProbAC ν (μ τ) →
      ∑ σ, ν σ * scoreS R C18 (ES w σ τ) ≤
        2 * C18 * (SCProb.kl ν (μ τ) + (Zw w + Probe2A5.biasBare P w))

/-- Node `hlaw_avg` (`packets.md:15`): averaging over a subprobability keeps a uniform exponential bound. -/
def HLawAvgStmt : Prop :=
  ∀ {ι : Type} [Fintype ι] (p R : ι → ℝ) (c₀ M : ℝ), (∀ i, 0 ≤ p i) → ∑ i, p i ≤ 1 →
    (∀ i, c₀ * R i ≤ M) → ∑ i, p i * Real.exp (c₀ * R i) ≤ Real.exp M

/-- Node `bareE_mono_bare` (`combination.md:23`): `bareE` is monotone on bare-simple words. -/
def BareEMonoStmt (d : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (m : ℕ) (P : DirectedProblem V d) (Qd : Quadrature d m)
    (n : ℕ) (T : ℝ) (t : ℕ) (F G : Word d t → (Fin t → Fin m) → ℝ),
    (∀ w : Word d t, (P.bareRun w).isSome → ∀ ρ, F w ρ ≤ G w ρ) →
    bareE P Qd n T t F ≤ bareE P Qd n T t G

/-- Node `int_dom`: a measurable `0 ≤ f ≤ g` with `g` integrable and `∫ g ≤ K` is integrable with `∫ f ≤ K`. -/
def IntDomStmt : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (f g : Ω → ℝ) (K : ℝ),
    Measurable f → (∀ η, 0 ≤ f η) → (∀ η, f η ≤ g η) → Integrable g μ → ∫ η, g η ∂μ ≤ K →
    Integrable f μ ∧ ∫ η, f η ∂μ ≤ K

/-- Node `exp_shape` (`packets.md:11`, `exp(C(L+T))`): `K(2n+2)^K e^{KT} ≤ exp((K + max 0 (log K))(L+T))`. -/
def ExpShapeStmt : Prop :=
  ∀ (K : ℝ), 0 ≤ K → ∀ (n : ℕ) (s T : ℝ), 0 < s → s < 1 / 2 → 0 ≤ T →
    K * (2 * (n : ℝ) + 2) ^ K * Real.exp (K * T) ≤
      Real.exp ((K + max 0 (Real.log K)) * (scaleL n s + T))

/-- Node `integrand_meas` (`packets.md:11`): the (R10) integrand is measurable in Φ's hidden data. -/
def IntegrandMeasStmt (d : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (m : ℕ) (P : DirectedProblem V d) (Qd : Quadrature d m)
    (n : ℕ) (T : ℝ) (t Qlen B : ℕ) (S : ReqSys d t m Qlen) (c₀ : ℝ), SuccMeas S →
    Measurable (fun η => bareE P Qd n T t (fun w ρ => ∑ h : S.Hd, S.hLaw h *
      Real.exp (c₀ * S.reqCount B w ρ η h)))

/-- Node `score_meas` (`levels.md:261`): the dominating score integrand is measurable in Φ's hidden data. -/
def ScoreMeasStmt (d : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (m : ℕ) (P : DirectedProblem V d) (Qd : Quadrature d m)
    (n : ℕ) (T : ℝ) (t : ℕ) (Ω Sp St : Type) [MeasurableSpace Ω] (σf : Ω → Sp) (τf : Ω → St)
    (ES : Word d t → Sp → St → Finset (ℕ × ℕ)) (R : ℕ) (C18 cX : ℝ) (Zw : Word d t → ℝ),
    StatMeas σf τf ES →
    Measurable (fun η => bareE P Qd n T t (fun w _ =>
      Real.exp (cX * (scoreS R C18 (ES w (σf η) (τf η)) + Zw w))))

end CritFPTAS.RD14L
