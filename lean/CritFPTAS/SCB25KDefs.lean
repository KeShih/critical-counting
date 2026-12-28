import CritFPTAS.SCB25XDefs
import CritFPTAS.KIDDefs
import CritFPTAS.SCB26V1Defs
import CritFPTAS.SCTiesDefs

/-!
# SC-B25 K-BD-INST on Φ v3: definitions and statement shapes (`SCB25KDefs`, sorry-free)

Obligation `scb25`, statement-review round of 2026-12-25 (design log
`formalization/reports/SCB25-design.md` §9). This layer states K-BD-INST, the instance obligation
`KBDInst` of target X3 (`SCB25X.lean`), on the **concrete Φ v3**: K-ID's `phiD3`
(`KIDDefs.lean:214`) at `Π := SCB25.permBare` (M-19) and exterior factor `extFull`.

## Concrete objects (fixed definitions, no free middle layer)
* `phiB25D3` (Φ), `zDirB25` (the `O_*`-direct placement value), `termB25` (one placement term),
  `carrierD3` (the `PhiB25Data` carrier; `Phi = phiB25D3` by `rfl`: node PHI-EQ),
  `scoreB26` (SC-B26 v1's score `ℰ_U + C₀(1 + R^obs)`).

## Frozen upstream statements used verbatim (LOCAL_WORKFLOW §4c)
* `B26IfaceStmt` = SC-B26 v1 `target_b26_iface` (`SCB26V1.lean:30`, frozen sha256 `4bd0dca1…`).
* `SCTies.H60Stmt` (imported; `SCTiesDefs.lean:448`, sha256 `e1fb6cab…`), `SCTies.M4CountStmt`.
* `W9WitnessIface` (SC-WORDS `w9_witness`, `SCB25Defs`), `SC.KID.TechOK` (K-ID pinning, frozen
  `KIDDefs` sha256 `58231e85…`).
* `B30Main` = the `∀` part of the frozen `SCB25.target_b30` (same line; `SCB25.lean:165`).

## Named INTERFACE-PENDING hypothesis
* `KBDValsStmt` (**K-BD-VALS**, owner: D6-VALS instance with SC-PLACEMENT, SC-SHORTENING,
  SC-TIES, SC-WORDS, SC-STOPS): constants first, for every tolerance package there are radii such
  that every instance has a pin `KBDPin` whose fields are **source-level** facts on Φ's own
  placements, i.e. the hypotheses (not the conclusions) of `target_b30`, `target_predX`,
  `b28_of_b27_atomic`, SC-TIES `H60Stmt` and SC-WORDS `(W9)`, plus SC-B26's (R3) for `ℰ_U`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCB25

open Finset Real MeasureTheory
open CritFPTAS.SC.Phi
open CritFPTAS.SCCube
open CritFPTAS.SCProb (pathSum)

/-! ## 1. The concrete Φ v3 at `Π = permBare` (K-ID `mkIn3Pi`/`phiD3`) -/

section Concrete

variable {V : Type} [Fintype V] [DecidableEq V] {d m t : ℕ} {Tag : Type} [Fintype Tag]
  [DecidableEq Tag]

/-- The M-19 permanent set `Π := SCB25.permBare` as a function of the word (`SCB25Defs.lean:122`). -/
def piBare (P : DirectedProblem V d) : Word d t → Finset ℕ := fun w => permBare P w

/-- `SCB25.piCountC` restated (`SCB25.lean:48`; that module imports the node skeleton). -/
def piCountCK (d : ℕ) : ℕ := 1 + 2 * (1 + (d + 1) + (d + 1) * (d + 1))

/-- The constant `C_π = 2 + C_π(d)` of target X1 (`SCB25X.lean:44`; `interpolation.md:91`). -/
def cPiB25 (d : ℕ) : ℝ := ((2 + piCountCK d : ℕ) : ℝ)

theorem cPiB25_nonneg (d : ℕ) : 0 ≤ cPiB25 d := Nat.cast_nonneg _

/-- **Concrete Φ** = K-ID `phiD3` at `Π = permBare`, `ext = extFull` (`KIDDefs.lean:214`; `combination.md:12`). -/
def phiB25D3 (K : PhiConst2) (P : DirectedProblem V d) (X : Hid3.HidIdx3 V d) (Gn : UnivGen d)
    (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V) (Dp : V → ℝ) (rb bexp n : ℕ) (T : ℝ) :
    Word d t → (Fin t → Fin m) → (Fin 3 → ℂ) → ℂ → ℂ → ℂ :=
  fun w ρ u z v =>
    SC.KID.phiD3 K P X Gn Vl (piBare P) t (SC.KID.extFull P Dp rb bexp n T t w) (w, ρ) u z v

/-- `O_*`-direct value of the concrete placement sum (`KIDDefs.lean:181`; `shortening.md:145`). -/
def zDirB25 (K : PhiConst2) (P : DirectedProblem V d) (X : Hid3.HidIdx3 V d) (Gn : UnivGen d)
    (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V) (w : Word d t) (ρ : Fin t → Fin m)
    (η : Hid2.Hid K X.toV2) (a : (SC.KID.mkIn3Pi K P X Gn Vl (piBare P)).toIn2.A20H K)
    (u : Fin 3 → ℂ) (z v : ℂ) : ℂ :=
  MvPolynomial.aeval (PhiIn.evalAt u z v)
    (SC.KID.phiPolyW3 K P X Gn Vl (piBare P) (SC.KID.zDirect3 K P X Vl (w, ρ) η) t (w, ρ) η a v)

open Classical in
/-- One placement term `(R, D)` of `zDirB25` (`KIDDefs.lean:181`; `combination.md:103`). -/
def termB25 (K : PhiConst2) (P : DirectedProblem V d) (X : Hid3.HidIdx3 V d) (Gn : UnivGen d)
    (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V) (w : Word d t) (ρ : Fin t → Fin m)
    (η : Hid2.Hid K X.toV2) (a : (SC.KID.mkIn3Pi K P X Gn Vl (piBare P)).toIn2.A20H K)
    (u : Fin 3 → ℂ) (z v : ℂ) (R D : Finset (IRec2 d)) : ℂ :=
  if PValidR3 K id id ((SC.KID.mkIn3Pi K P X Gn Vl (piBare P)).toIn2.filt (w, ρ) η)
      (piBare P w) R D then
    SC.KID.zDirect3 K P X Vl (w, ρ) η R D *
      MvPolynomial.aeval (PhiIn.evalAt u z v)
        ((∏ I ∈ R, SC.KID.wFun03 K P X Gn Vl (piBare P) (w, ρ) I η a v) *
          ∏ J ∈ D, SC.KID.wFun03 K P X Gn Vl (piBare P) (w, ρ) J η a v)
  else 0

/-- SC-B26 v1's (B26) score `ℰ_U + C₀ (1 + R^obs)` on D6 hidden data (`SCB26V1.lean:46`; `combination.md:23`). -/
def scoreB26 {A20 : Type} (K : PhiConst2) (P : DirectedProblem V d) (X : Hid3.HidIdx3 V d)
    (EU : Word d t → Finset V × Finset V → SCB26.PhiEnv K X.toV2 → A20 → ℝ) (C₀ : ℝ) :
    Word d t → Hid2.Hid K X.toV2 → A20 → ℝ :=
  fun w η a => EU w (SCB26.spinPair K X.toV2 η) (SCB26.phiEnv K X.toV2 η) a +
    C₀ * (1 + SCB26.rObs P t w)

/-- `SCB26.rObs` is `rObsB` (`SCB26Defs.lean:68`; `SCB25XDefs.lean:43`). -/
theorem rObs_eq_rObsB (P : DirectedProblem V d) (w : Word d t) :
    SCB26.rObs P t w = rObsB P t w := rfl

/-- `1 + R^obs ≤ ℰ_U + C₀ (1 + R^obs)` for `ℰ_U ≥ 0`, `C₀ ≥ 1` (`combination.md:23`; `interpolation.md:91`). -/
theorem scoreB26_ge {A20 : Type} (K : PhiConst2) (P : DirectedProblem V d) (X : Hid3.HidIdx3 V d)
    (EU : Word d t → Finset V × Finset V → SCB26.PhiEnv K X.toV2 → A20 → ℝ) {C₀ : ℝ}
    (hEU : ∀ w p τ a, 0 ≤ EU w p τ a) (hC₀ : 1 ≤ C₀) (w : Word d t) (η : Hid2.Hid K X.toV2)
    (a : A20) : 1 + rObsB P t w ≤ scoreB26 K P X EU C₀ w η a := by
  unfold scoreB26
  rw [rObs_eq_rObsB]
  have h0 := rObsB_nonneg P t w
  have h1 := hEU w (SCB26.spinPair K X.toV2 η) (SCB26.phiEnv K X.toV2 η) a
  nlinarith

theorem scoreB26_ge_one {A20 : Type} (K : PhiConst2) (P : DirectedProblem V d) (X : Hid3.HidIdx3 V d)
    (EU : Word d t → Finset V × Finset V → SCB26.PhiEnv K X.toV2 → A20 → ℝ) {C₀ : ℝ}
    (hEU : ∀ w p τ a, 0 ≤ EU w p τ a) (hC₀ : 1 ≤ C₀) (w : Word d t) (η : Hid2.Hid K X.toV2)
    (a : A20) : 1 ≤ scoreB26 K P X EU C₀ w η a :=
  le_trans (by linarith [rObsB_nonneg P t w]) (scoreB26_ge K P X EU hEU hC₀ w η a)

/-- **PHI-EQ carrier**: the `PhiB25Data` of the concrete Φ (`combination.md:9–17`; `d6phi2Final.lean:49`, `d6phi2Defs.lean:224`). -/
def carrierD3 (hd : 2 ≤ d) (K : PhiConst2) (hK : K.Ok) (P : DirectedProblem V d)
    (Qd : AH.Quadrature d m) (Dp : V → ℝ) (rb bexp n : ℕ) (T : ℝ) (X : Hid3.HidIdx3 V d)
    (hℓ : ∀ a, 1 ≤ Hid2.ℓA X.toV2 a) (Gn : UnivGen d)
    (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V)
    (score : Word d t → Hid2.Hid K X.toV2 →
      (SC.KID.mkIn3Pi K P X Gn Vl (piBare P)).toIn2.A20H K → ℝ)
    (hscore : ∀ w η a, 1 ≤ score w η a)
    (lpred : Hid2.Hid K X.toV2 → (SC.KID.mkIn3Pi K P X Gn Vl (piBare P)).toIn2.A20H K →
      (Fin 3 → ℂ) → ℂ → ℂ → List (Letter d) → Fin d → ℂ)
    (hZint : ∀ w ρ u z v,
      Integrable (fun η => ∑ a, ((SC.KID.mkIn3Pi K P X Gn Vl (piBare P)).toIn2.a20Law K a : ℂ) *
        zDirB25 K P X Gn Vl w ρ η a u z v) (X.muPhi3 K P) ∧
      Integrable (fun η => ∑ a, (SC.KID.mkIn3Pi K P X Gn Vl (piBare P)).toIn2.a20Law K a *
        ‖zDirB25 K P X Gn Vl w ρ η a u z v‖ ^ 2) (X.muPhi3 K P))
    (hb29 : ∀ u z v (χ'' : ℝ),
      Integrable (fun η => ∑ a, (SC.KID.mkIn3Pi K P X Gn Vl (piBare P)).toIn2.a20Law K a *
        AH.bareE P Qd n T t (fun w _ =>
          Real.exp (2 * pathSum (ReL rawSlot (fun _ => True) (lpred η a u z v)) (wordToList w) +
            2 * χ'' * score w η a))) (X.muPhi3 K P)) :
    PhiB25Data P Qd Dp rb bexp n t T where
  Hid0 := Hid2.Hid K X.toV2
  μ0 := X.muPhi3 K P
  probH0 := muPhi2_isProb K hK P hd X.toV2 hℓ
  A20 := (SC.KID.mkIn3Pi K P X Gn Vl (piBare P)).toIn2.A20H K
  a20Law := (SC.KID.mkIn3Pi K P X Gn Vl (piBare P)).toIn2.a20Law K
  a20_nonneg := (a20Law_prob K hK _).1
  a20_sum := (a20Law_prob K hK _).2
  Phi := phiB25D3 K P X Gn Vl Dp rb bexp n T
  Zdirect := zDirB25 K P X Gn Vl
  phi_eq := fun _ _ _ _ _ => rfl
  Zdirect_int := hZint
  score := score
  score_ge_one := hscore
  lpred := lpred
  b29_int := hb29

end Concrete

/-! ## 2. Frozen upstream statements, verbatim (LOCAL_WORKFLOW §4c) -/

section Upstream

/-- **SC-B26 v1 `target_b26_iface`** verbatim (`SCB26V1.lean:30`, frozen sha256 `4bd0dca1…`; `combination.md:23–26`). -/
def B26IfaceStmt (d : ℕ) : Prop :=
  2 ≤ d → ∀ {Zfam : SCTransport.PathFam}, SCTransport.IsPathCost d Zfam →
  ∀ {cU CU C₀ : ℝ}, 0 < cU → 0 < CU → 0 < C₀ →
    ∃ (cQ : ℝ) (CQ : ℕ) (C26 : ℝ), 0 < cQ ∧ Probe2A5.IsPathCostAt d Zfam cQ CQ ∧ 1 ≤ C26 ∧
      0 < SCB26.cTotRouteD d cU CU cQ C₀ ∧
      ∀ {V : Type} [Fintype V] [DecidableEq V] {m : ℕ} (P : DirectedProblem V d)
        (Qd : AH.Quadrature d m) (n : ℕ) (T : ℝ) (t : ℕ),
        AH.admCard (Fintype.card V) n →
        ∀ (K : SC.Phi.PhiConst2), K.Ok →
        ∀ (X : SC.Phi.Hid2.HidIdx V d), (∀ a, 1 ≤ SC.Phi.Hid2.ℓA X a) →
        ∀ {A20 : Type} [Fintype A20] (a20Law : A20 → ℝ),
          (∀ a, 0 ≤ a20Law a) → ∑ a, a20Law a ≤ 1 →
        ∀ (ℰU : Word d t → Finset V × Finset V → SCB26.PhiEnv K X → A20 → ℝ),
          (∀ w, (P.bareRun w).isSome → ∀ p τ a, 0 ≤ ℰU w p τ a) →
          (∀ w, (P.bareRun w).isSome → ∀ τ a,
            ∑ p, SCB26.jointLaw2 K P X τ p * Real.exp (cU * ℰU w p τ a) ≤
              Real.exp (CU * (Probe2A5.zWord P Zfam w + Probe2A5.biasBare P w))) →
          (∀ w a, Measurable (fun η : SC.Phi.Hid2.Hid K X =>
            ℰU w (SCB26.spinPair K X η) (SCB26.phiEnv K X η) a)) →
          SCB26.B26IntIface P Qd n T (SC.Phi.Hid2.muPhi2 K P X) a20Law
            (fun w η a => ℰU w (SCB26.spinPair K X η) (SCB26.phiEnv K X η) a +
              C₀ * (1 + SCB26.rObs P t w))
            (SCB26.cTotRouteD d cU CU cQ C₀) C26

/-- **`(B30)` main clause**: the `∀` part of the frozen `target_b30` at its constants (`SCB25.lean:165`; `combination.md:94`). -/
def B30Main (d g Ddeg : ℕ) (Cpi Cmk χ η α ξ ξL : ℝ) : Prop :=
  ∀ (M : OptModel d) {J : Type} [Fintype J]
    (X : Finset M.Site) (Del Iso : Finset M.Item) (flip : M.Item → M.Item)
    (linSum remCyc remTerm remLink : ℂ) (cLink W : J → ℝ)
    (E Z : ℝ) (nReq enlSum : ℕ),
    M.Ddeg ≤ Ddeg → M.B21Hyps η α → 0 ≤ E → Z ≤ E →
    (∀ C ∈ Del, (M.sys.supp C ∩ X).Nonempty) →
    ((X.card : ℝ) ≤ ((g + 1 : ℕ) : ℝ) * (Cpi * E) + (enlSum : ℝ)) →
    (∀ i, 0 ≤ M.sys.load η M.wEnv Finset.univ i) →
    (∀ i, M.sys.load η M.wEnv Finset.univ i ≤ M.qCyc i + M.qScal i + M.qMod i) →
    (∑ i, M.qCyc i ^ 2 ≤ (ξ / 9) * E) →
    (∑ i, M.qScal i ^ 2 ≤ (ξ / 9) * E) →
    (∑ i, M.qMod i ^ 2 ≤ (ξ / 9) * E) →
    Iso ⊆ Finset.univ →
    (∀ C ∈ Finset.univ \ Iso, flip C ∈ Finset.univ \ Iso) →
    (∀ C ∈ Finset.univ \ Iso, flip (flip C) = C) →
    (∀ C ∈ Finset.univ \ Iso, flip C ≠ C) →
    (∀ C ∈ Finset.univ \ Iso, MvPolynomial.eval 0 (M.aPol (flip C)) =
      -MvPolynomial.eval 0 (M.aPol C)) →
    (∑ C ∈ Iso, MvPolynomial.eval 0 (M.aPol C) = linSum + remCyc + remTerm + remLink) →
    ‖remCyc‖ ≤ ξL * (Z + (nReq : ℝ)) →
    ‖remTerm‖ ≤ ξL * (E + (nReq : ℝ)) →
    ‖remLink‖ ≤ ∑ j, |cLink j| * |W j| →
    (∑ j, cLink j ^ 2 ≤ ξL ^ 2 * E) →
    (∑ j, W j ^ 2 ≤ E) →
    (∑ i, M.markScale i ^ 2 ≤ Cmk * E) →
    ‖M.Zopt α Del‖ ≤ Real.exp (linSum.re + χ * (E + (nReq : ℝ)) + η * (enlSum : ℝ))

/-- **PREDX clause** of the frozen `target_predX` (i) at one `Π` (`SCB25.lean:75`; `combination.md:94`). -/
def PredXMain {d : ℕ} (K : PhiConst2) (Gn : UnivGen d) (t : ℕ) (Pi : Finset ℕ) : Prop :=
  ∀ (filt : IRec2 d → IRec2 d → Prop) (Ostar : Finset (IRec2 d)),
    SpatialLoc K Gn t → Ostar ⊆ univ2 K Gn t → ValidR3 K id filt Pi Ostar →
    PredXOpt K Gn t filt Pi Ostar

end Upstream

/-! ## 3. Pin data at one point: per-copy (B30), (M2) types, (B28) loads, decorations -/

section PinData

/-- One per-copy optional instance of `(B30)` with its PREDX link to D6 items (`combination.md:94–101`). -/
structure CopyB30 (d : ℕ) where
  M : OptModel d
  J : Type
  [fJ : Fintype J]
  X : Finset M.Site
  Del : Finset M.Item
  Iso : Finset M.Item
  flip : M.Item → M.Item
  linSum : ℂ
  remCyc : ℂ
  remTerm : ℂ
  remLink : ℂ
  cLink : J → ℝ
  W : J → ℝ
  Z : ℝ
  nReq : ℕ
  enlSum : ℕ
  /-- PREDX link: the filter, `O_*`, D6 item and site of each optional item and site. -/
  filt : IRec2 d → IRec2 d → Prop
  ostar : Finset (IRec2 d)
  itemOf : M.Item → Finset (IRec2 d)
  siteOf : M.Site → ℕ

attribute [instance] CopyB30.fJ

/-- The `target_b30` hypotheses of a copy other than the deletion clause (`SCB25.lean:165`; `combination.md:94`). -/
def CopyB30.Hyps {d : ℕ} (c : CopyB30 d) (g Ddeg : ℕ) (Cpi Cmk η α ξ ξL E : ℝ) : Prop :=
  c.M.Ddeg ≤ Ddeg ∧ c.M.B21Hyps η α ∧ 0 ≤ E ∧ c.Z ≤ E ∧
  ((c.X.card : ℝ) ≤ ((g + 1 : ℕ) : ℝ) * (Cpi * E) + (c.enlSum : ℝ)) ∧
  (∀ i, 0 ≤ c.M.sys.load η c.M.wEnv Finset.univ i) ∧
  (∀ i, c.M.sys.load η c.M.wEnv Finset.univ i ≤ c.M.qCyc i + c.M.qScal i + c.M.qMod i) ∧
  (∑ i, c.M.qCyc i ^ 2 ≤ (ξ / 9) * E) ∧
  (∑ i, c.M.qScal i ^ 2 ≤ (ξ / 9) * E) ∧
  (∑ i, c.M.qMod i ^ 2 ≤ (ξ / 9) * E) ∧
  c.Iso ⊆ Finset.univ ∧
  (∀ C ∈ Finset.univ \ c.Iso, c.flip C ∈ Finset.univ \ c.Iso) ∧
  (∀ C ∈ Finset.univ \ c.Iso, c.flip (c.flip C) = C) ∧
  (∀ C ∈ Finset.univ \ c.Iso, c.flip C ≠ C) ∧
  (∀ C ∈ Finset.univ \ c.Iso, MvPolynomial.eval 0 (c.M.aPol (c.flip C)) =
    -MvPolynomial.eval 0 (c.M.aPol C)) ∧
  (∑ C ∈ c.Iso, MvPolynomial.eval 0 (c.M.aPol C) = c.linSum + c.remCyc + c.remTerm + c.remLink) ∧
  ‖c.remCyc‖ ≤ ξL * (c.Z + (c.nReq : ℝ)) ∧
  ‖c.remTerm‖ ≤ ξL * (E + (c.nReq : ℝ)) ∧
  ‖c.remLink‖ ≤ ∑ j, |c.cLink j| * |c.W j| ∧
  (∑ j, c.cLink j ^ 2 ≤ ξL ^ 2 * E) ∧
  (∑ j, c.W j ^ 2 ≤ E) ∧
  (∑ i, c.M.markScale i ^ 2 ≤ Cmk * E)

/-- PREDX link of a copy: deleted items are `DelOpt` items, supports and `X` map injectively onto D6 sites (`combination.md:94`; `SCB25Defs.lean:230`). -/
def CopyB30.PredXLink {d : ℕ} (c : CopyB30 d) (K : PhiConst2) (Gn : UnivGen d) (t : ℕ)
    (Pi : Finset ℕ) : Prop :=
  SpatialLoc K Gn t ∧ c.ostar ⊆ univ2 K Gn t ∧ ValidR3 K id c.filt Pi c.ostar ∧
  Function.Injective c.siteOf ∧
  (∀ C ∈ c.Del, c.itemOf C ∈ optFormI K Gn t c.filt ∧ ¬ ItemValidOpt K c.filt Pi c.ostar (c.itemOf C)) ∧
  (∀ C, ∀ i ∈ suppItem K (c.itemOf C), ∃ s ∈ c.M.sys.supp C, c.siteOf s = i) ∧
  (∀ i ∈ Xobs K Pi c.ostar, ∃ s ∈ c.X, c.siteOf s = i)

/-- Per-type `(M2)` data of one two-copy required system, incl. SC-TIES `H60` data (`ties.md:50–64`; `SCTiesDefs.lean:448`). -/
structure TiesPt {Name Row Wrd SetId Comp : Type} (S : Probe2A2.CompSys Name Row Wrd SetId Comp) where
  b58 : ℝ
  b95 : ℝ
  b101 : ℝ
  r3 : ℝ
  r7 : ℝ
  EIdx : Type
  [dE : DecidableEq EIdx]
  Shp : Type
  [fShp : Fintype Shp]
  [dShp : DecidableEq Shp]
  Ext : Finset EIdx
  extOf : Comp → Option EIdx
  shp : Comp → Shp
  kσ : Shp → ℕ
  Mσ : Shp → ℕ

attribute [instance] TiesPt.dE TiesPt.fShp TiesPt.dShp

/-- Source-level per-type facts: class-1 types except `fixedRecv` within `a ℰ`, classes 2–3, and the `H60` receiver hypotheses at activity `q` (`ties.md:50–64`). -/
def TiesPt.Ok {Name Row Wrd SetId Comp : Type} [Fintype Name] [DecidableEq Name] [DecidableEq Row]
    [Fintype Comp] [DecidableEq Comp] {S : Probe2A2.CompSys Name Row Wrd SetId Comp}
    (tp : TiesPt S) (q N κ ε a E Cext piCard : ℝ) : Prop :=
  S.A.Conv ∧ S.A.CopyEdge ∧ (∀ c, S.ctype c ≠ .optional) ∧
  S.mass1 .rootHit ≤ tp.b58 ∧ S.mass1 .longCyc ≤ tp.b95 ∧ S.mass1 .shortOff ≤ tp.b101 ∧
  tp.b58 + tp.b95 + tp.b101 ≤ a * E ∧
  0 ≤ tp.r3 ∧ 0 ≤ tp.r7 ∧
  ∑ i, S.gT .unhitOrd i ^ 2 ≤ tp.r3 ^ 2 ∧ ∑ i, S.gT .shortOne i ^ 2 ≤ tp.r7 ^ 2 ∧
  (tp.r3 + tp.r7) ^ 2 ≤ a ^ 2 * E ∧
  (∀ x y : Name → ℝ, ∑ i, ∑ j, x i * S.KT i j * y j ≤
    a * Real.sqrt (∑ i, x i ^ 2) * Real.sqrt (∑ j, y j ^ 2)) ∧
  ∑ i, ∑ j, S.KT i j ^ 2 ≤ a ^ 2 * E ∧
  (∀ σ, 1 ≤ tp.kσ σ) ∧
  (∀ c, S.ctype c = .fixedRecv → ∃ x ∈ tp.Ext, tp.extOf c = some x) ∧
  (∀ c, S.ctype c = .fixedRecv → (S.rows c).card ≤ tp.kσ (tp.shp c)) ∧
  (∀ a' b' : ℕ, ((univ.filter (fun σ : tp.Shp => tp.kσ σ = a' ∧ tp.Mσ σ = b')).card : ℝ) ≤
    N ^ a' * Real.exp (ε * b')) ∧
  (∀ x ∈ tp.Ext, ∀ σ : tp.Shp,
    ∑ c ∈ univ.filter (fun c => S.ctype c = .fixedRecv ∧ tp.extOf c = some x ∧ tp.shp c = σ),
      S.w c * tieCstar ^ tp.kσ σ ≤ q ^ tp.kσ σ * Real.exp (-(κ * (tp.Mσ σ : ℝ)))) ∧
  (tp.Ext.card : ℝ) ≤ Cext * piCard

/-- Atomic `(B28)` load data at one point (`SCB25.lean:107`, `target_b29` hypotheses; `combination.md:78`). -/
structure B28Pt (d : ℕ) where
  C : Type
  [dC : DecidableEq C]
  Ty : Type
  Its : Finset C
  Rem : Finset C
  S : C → Finset ℕ
  venv : C → ℝ
  last : C → ℕ
  Tm : C → Finset Ty
  Trem : C → Finset Ty
  τv : Ty → Fin d → ℂ
  Sites : Finset ℕ

attribute [instance] B28Pt.dC

/-- The `target_b29` per-point hypotheses for predictable coefficients `lp` along `w` at rate `ξ` (`SCB25.lean:107`; `combination.md:78`). -/
def B28Pt.Ok {d t : ℕ} (b : B28Pt d) (w : Word d t) (lp : List (Letter d) → Fin d → ℂ)
    (ξ E : ℝ) : Prop :=
  b.Rem ⊆ b.Its ∧ (∀ C ∈ b.Its, 0 ≤ b.venv C) ∧ (∀ C ∈ b.Rem, b.last C ∈ b.S C) ∧
  (∀ C, b.Trem C ⊆ b.Tm C) ∧
  (∀ C ∈ b.Rem, ∑ x : Fin d, ∑ τ ∈ b.Tm C, ‖b.τv τ x‖ ≤ b.venv C) ∧
  (∀ C ∈ b.Its, b.S C ⊆ b.Sites) ∧
  (∀ j < t, ∀ x, lp ((wordToList w).take j) x =
    lcoef b.Rem b.last (fun C x => ∑ τ ∈ b.Trem C, b.τv τ x) j x) ∧
  ∑ i ∈ b.Sites, load b.Its b.S b.venv i ^ 2 ≤ ξ * E

/-- **Pin data at one point** `(w, η, a, u, z, v)`: decorations, priority lists, copies, ties, loads (`combination.md:102–114`). -/
structure KBDPt (d m t : ℕ) where
  Dec : Type
  [fDec : Fintype Dec]
  [dDec : DecidableEq Dec]
  MD : Dec → DecModel d m t
  wtD : Dec → ℝ
  kD : Dec → ℕ
  rD : Dec → ℕ
  /-- (W9) witness list of each decoration (`words.md`, `combination.md:110`). -/
  wcode : Dec → List ℕ
  /-- Decoration of each placement (DEC-ID; `combination.md:103`). -/
  decOf : (Fin t → Fin m) → Finset (IRec2 d) → Finset (IRec2 d) → Dec
  /-- Required selections of list `L` of decoration `D` with their weights and optional copies. -/
  Sel : (D : Dec) → (MD D).Lst → Type
  [fSel : ∀ D L, Fintype (Sel D L)]
  Wsel : (D : Dec) → (L : (MD D).Lst) → Sel D L → ℂ
  copy : (D : Dec) → (L : (MD D).Lst) → Sel D L → CopyB30 d
  ties : (D : Dec) → TiesPt (MD D).reqSys
  b28 : B28Pt d

attribute [instance] KBDPt.fDec KBDPt.dDec KBDPt.fSel

end PinData

/-! ## 4. Source constants, tolerances, the pin, and K-BD-VALS -/

section Pin

/-- Source constants of K-BD-INST, fixed before all tolerances (`combination.md` §3.1; PARAMS-SC rows 51a, 60–61). -/
structure KBDSrc where
  Zfam : SCTransport.PathFam
  cU : ℝ
  CU : ℝ
  C₀ : ℝ
  B0 : ℝ
  cW : ℕ
  Ddeg : ℕ
  Cmk : ℝ
  Nt : ℝ
  κt : ℝ
  εt : ℝ
  Cext : ℝ

/-- Side conditions on the source constants (`SCB26V1.lean:30`; `SCTiesDefs.lean:448`). -/
def KBDSrc.Ok (d : ℕ) (S : KBDSrc) : Prop :=
  SCTransport.IsPathCost d S.Zfam ∧ 0 < S.cU ∧ 0 < S.CU ∧ 1 ≤ S.C₀ ∧ 1 ≤ S.B0 ∧ 0 ≤ S.Cmk ∧
  0 ≤ S.Nt ∧ 0 ≤ S.εt ∧ S.εt < S.κt ∧ 0 ≤ S.Cext

/-- Tolerance package: X3's `(χ, χ', ξ, ρ)`, `(B30)`'s `(η, α, ξ₃₀, ξ_L)`, activity `q` (`combination.md:97`, §3.1). -/
structure KBDTol where
  χ : ℝ
  χ' : ℝ
  ξ : ℝ
  ρ : ℝ
  η : ℝ
  α : ℝ
  ξ30 : ℝ
  ξL : ℝ
  q : ℝ

/-- Positivity of the tolerances and `χ' ≤ 1/2` (`combination.md:97`). -/
def KBDTol.Pos (τ : KBDTol) : Prop :=
  0 < τ.χ ∧ 0 < τ.χ' ∧ τ.χ' ≤ 1 / 2 ∧ 0 < τ.ξ ∧ 0 < τ.ρ ∧ 0 < τ.η ∧ 0 < τ.α ∧ 0 < τ.ξ30 ∧
    0 < τ.ξL ∧ 0 < τ.q

variable {V : Type} [Fintype V] [DecidableEq V] {d m t : ℕ} {Tag : Type} [Fintype Tag]
  [DecidableEq Tag]

/-- **The K-BD pin** of one instance: `ℰ_U`, `lpred` and the point data (`combination.md:9–17, 102–114`). -/
structure KBDPin (K : PhiConst2) (P : DirectedProblem V d) (X : Hid3.HidIdx3 V d) (Gn : UnivGen d)
    (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V) where
  EU : Word d t → Finset V × Finset V → SCB26.PhiEnv K X.toV2 →
    (SC.KID.mkIn3Pi K P X Gn Vl (piBare P)).toIn2.A20H K → ℝ
  lpred : Hid2.Hid K X.toV2 → (SC.KID.mkIn3Pi K P X Gn Vl (piBare P)).toIn2.A20H K →
    (Fin 3 → ℂ) → ℂ → ℂ → List (Letter d) → Fin d → ℂ
  pt : Word d t → Hid2.Hid K X.toV2 → (SC.KID.mkIn3Pi K P X Gn Vl (piBare P)).toIn2.A20H K →
    (Fin 3 → ℂ) → ℂ → ℂ → KBDPt d m t

/-- Point specification of the pin: the source-level inputs of DEC-ID, P4-INST, TIES-INST, W9-INST, B28-INST (`combination.md:102–114`). -/
def KBDPt.Ok (pd : KBDPt d m t) (K : PhiConst2) (P : DirectedProblem V d) (X : Hid3.HidIdx3 V d)
    (Gn : UnivGen d) (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V) (Qd : AH.Quadrature d m)
    (Src : KBDSrc) (τ : KBDTol) (w : Word d t) (η : Hid2.Hid K X.toV2)
    (a : (SC.KID.mkIn3Pi K P X Gn Vl (piBare P)).toIn2.A20H K) (u : Fin 3 → ℂ) (z v : ℂ)
    (lp : List (Letter d) → Fin d → ℂ) (E : ℝ) : Prop :=
  -- W9: activity per insertion, witness codes (`combination.md:110`)
  (∀ D, 0 ≤ pd.wtD D ∧ pd.wtD D ≤ Src.B0 ^ (1 + pd.kD D) * τ.ρ ^ pd.kD D) ∧
  (∀ D, pd.rD D ≤ Src.cW * (1 + pd.kD D)) ∧
  (∀ D, pd.wcode D ∈ SC.Words.witnessLists K.g (permBare P w) (pd.rD D)) ∧
  (∀ D D', pd.kD D = pd.kD D' → pd.rD D = pd.rD D' → pd.wcode D = pd.wcode D' → D = D') ∧
  -- DEC: each decoration's placements sum to its weight times the priority-grouped sum (`combination.md:103`)
  (∀ ρ D₀, ∑ R ∈ ((SC.KID.mkIn3Pi K P X Gn Vl (piBare P)).toIn2.pieceSet K t).powerset,
      ∑ D ∈ ((SC.KID.mkIn3Pi K P X Gn Vl (piBare P)).toIn2.nameSet K t).powerset,
        (if pd.decOf ρ R D = D₀ then termB25 K P X Gn Vl w ρ η a u z v R D else 0) =
      (pd.wtD D₀ : ℂ) * (pd.MD D₀).Zdec ρ) ∧
  -- P4: (M4) count, centring, modulus, copies, absorbed required weights (`combination.md:102–103`)
  (∀ D, (pd.MD D).reqSys.A.CopyEdge) ∧
  (∀ D, M4CountIface (pd.MD D).T (pd.MD D).wL) ∧
  (∀ D, ∀ L, ∀ j ∈ (pd.MD D).T L, ∑ r : Fin m, (Qd.post ((w j).2 : ℕ) r : ℂ) * (pd.MD D).f L j r = 0) ∧
  (∀ D L j r, ‖(pd.MD D).f L j r‖ ≤ 1) ∧
  (∀ D L, (pd.MD D).cL L = ∑ s, pd.Wsel D L s * (pd.copy D L s).M.Zopt τ.α (pd.copy D L s).Del) ∧
  (∀ D L s, (pd.copy D L s).Hyps K.g Src.Ddeg (cPiB25 d) Src.Cmk τ.η τ.α τ.ξ30 τ.ξL E ∧
    (pd.copy D L s).PredXLink K Gn t (permBare P w) ∧
    (pd.copy D L s).linSum.re ≤ pathSum (ReL rawSlot (fun _ => True) lp) (wordToList w)) ∧
  (∀ D L, Real.sqrt ((pd.MD D).wL L) * ∑ s, ‖pd.Wsel D L s‖ *
      Real.exp (τ.χ * ((pd.copy D L s).nReq : ℝ) + τ.η * ((pd.copy D L s).enlSum : ℝ)) ≤
        Xf (pd.MD D).reqSys.tieData (compCcp (pd.MD D).reqSys) (pd.MD D).reqSys.N.isP
          ((pd.MD D).listToP L) ∧
    Real.sqrt ((pd.MD D).wL L) * ∑ s, ‖pd.Wsel D L s‖ *
      Real.exp (τ.χ * ((pd.copy D L s).nReq : ℝ) + τ.η * ((pd.copy D L s).enlSum : ℝ)) ≤
        Xt (pd.MD D).reqSys.tieData (compCcp (pd.MD D).reqSys) (pd.MD D).reqSys.N.isP
          ((pd.MD D).listToP L)) ∧
  -- TIES: per-type facts at activity `q` (`ties.md:50–64`)
  (∀ D, (pd.ties D).Ok τ.q Src.Nt Src.κt Src.εt (τ.χ' / 2) E Src.Cext ((permBare P w).card : ℝ)) ∧
  -- B28: atomic loads at rate `ξ` (`combination.md:78`)
  pd.b28.Ok w lp τ.ξ E

/-- **Pin specification** at radii `(ρu, ν, rv)`: SC-B26 (R3) for `ℰ_U`, integrability, and `KBDPt.Ok` on the ball at bare-simple masked words (`combination.md:14–17, 23`). -/
def KBDPin.Ok {K : PhiConst2} {P : DirectedProblem V d} {X : Hid3.HidIdx3 V d} {Gn : UnivGen d}
    {Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V} (pin : KBDPin K P X Gn Vl)
    (Qd : AH.Quadrature d m) (n : ℕ) (T : ℝ) (Src : KBDSrc) (τ : KBDTol) (ρu ν rv : ℝ) : Prop :=
  (∀ w p τ' a, 0 ≤ pin.EU w p τ' a) ∧
  (∀ w, (P.bareRun w).isSome → ∀ τ' a,
    ∑ p, SCB26.jointLaw2 K P X.toV2 τ' p * Real.exp (Src.cU * pin.EU w p τ' a) ≤
      Real.exp (Src.CU * (Probe2A5.zWord P Src.Zfam w + Probe2A5.biasBare P w))) ∧
  (∀ w a, Measurable (fun η : Hid2.Hid K X.toV2 =>
    pin.EU w (SCB26.spinPair K X.toV2 η) (SCB26.phiEnv K X.toV2 η) a)) ∧
  (∀ w ρ u z v,
    Integrable (fun η => ∑ a, ((SC.KID.mkIn3Pi K P X Gn Vl (piBare P)).toIn2.a20Law K a : ℂ) *
      zDirB25 K P X Gn Vl w ρ η a u z v) (X.muPhi3 K P) ∧
    Integrable (fun η => ∑ a, (SC.KID.mkIn3Pi K P X Gn Vl (piBare P)).toIn2.a20Law K a *
      ‖zDirB25 K P X Gn Vl w ρ η a u z v‖ ^ 2) (X.muPhi3 K P)) ∧
  (∀ u z v (χ'' : ℝ),
    Integrable (fun η => ∑ a, (SC.KID.mkIn3Pi K P X Gn Vl (piBare P)).toIn2.a20Law K a *
      AH.bareE P Qd n T t (fun w _ =>
        Real.exp (2 * pathSum (ReL rawSlot (fun _ => True) (pin.lpred η a u z v)) (wordToList w) +
          2 * χ'' * scoreB26 K P X pin.EU Src.C₀ w η a))) (X.muPhi3 K P)) ∧
  (∀ u : Fin 3 → ℂ, (∀ i, ‖u i‖ ≤ ρu) → ∀ z : ℂ, ‖z‖ ≤ Real.exp ν → ∀ v ∈ InterpLog.tube rv,
    ∀ w η a, (P.bareRun w).isSome = true → AH.maskBare P n T w ≠ 0 →
      (pin.pt w η a u z v).Ok K P X Gn Vl Qd Src τ w η a u z v (pin.lpred η a u z v)
        (scoreB26 K P X pin.EU Src.C₀ w η a))

/-- **K-BD-VALS** (INTERFACE-PENDING; owner D6-VALS instance): at every tolerance level the instance has a pin at the radii `rad τ` (`combination.md:97`, §3.1 "activity last"). -/
def KBDValsAt (K : PhiConst2) (P : DirectedProblem V d) (Qd : AH.Quadrature d m) (n : ℕ) (T : ℝ)
    (X : Hid3.HidIdx3 V d) (Gn : UnivGen d) (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V)
    (Src : KBDSrc) (rad : KBDTol → ℝ × ℝ × ℝ) : Prop :=
  ∀ τ : KBDTol, τ.Pos →
    ∃ pin : KBDPin K P X Gn Vl, pin.Ok Qd n T Src τ (rad τ).1 (rad τ).2.1 (rad τ).2.2

end Pin

/-! ## 5. Consumer congruence -/

/-- `KBDBody` depends on `Ψ` only at live words on the ball (`AHRDv2Model.lean:156`; `AHAssembly.lean:63`). -/
theorem kbdBody_congr {V : Type} [Fintype V] [DecidableEq V] {d m t : ℕ} (hd : 2 ≤ d)
    (P : DirectedProblem V d) (Qd : AH.Quadrature d m)
    (Ψ Ψ' : Word d t → (Fin t → Fin m) → (Fin 3 → ℂ) → ℂ → ℂ → ℂ) (ρu ν rv CB : ℝ) (n : ℕ) (T : ℝ)
    (heq : ∀ w ρ, P.live w → ∀ u, (∀ i, ‖u i‖ ≤ ρu) → ∀ z : ℂ, ‖z‖ ≤ Real.exp ν →
      ∀ v ∈ InterpLog.tube rv, Ψ w ρ u z v = Ψ' w ρ u z v)
    (h : KBDBody hd P Qd Ψ ρu ν rv CB n T) : KBDBody hd P Qd Ψ' ρu ν rv CB n T := by
  intro u hu z hz v hv
  have e : ∀ w : Word d t, AH.liveMass (P.toTree hd) w *
      ‖∑ ρ : Fin t → Fin m, (AH.postW Qd w ρ : ℂ) * Ψ' w ρ u z v‖ ^ 2 =
      AH.liveMass (P.toTree hd) w *
      ‖∑ ρ : Fin t → Fin m, (AH.postW Qd w ρ : ℂ) * Ψ w ρ u z v‖ ^ 2 := by
    intro w
    by_cases hw : P.live w
    · have : ∀ ρ, Ψ' w ρ u z v = Ψ w ρ u z v := fun ρ => (heq w ρ hw u hu z hz v hv).symm
      simp only [this]
    · have h0 : AH.liveMass (P.toTree hd) w = 0 := by
        unfold AH.liveMass
        exact if_neg hw
      rw [h0, zero_mul, zero_mul]
  rw [Finset.sum_congr rfl fun w _ => e w]
  exact h u hu z hz v hv

/-- **K-ID `kid_phi3_z12_direct`** verbatim (`KID.lean:101`, frozen sha256 `97dccb9b…`; `shortening.md:145–159`): Φ v3 is its `O_*`-direct form on bare-live paths. -/
def KIDPhiDirectStmt : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] {d m t : ℕ}
    {Tag : Type} [Fintype Tag] [DecidableEq Tag]
    (K : PhiConst2), K.Ok → ∀ (P : DirectedProblem V d) (X : Hid3.HidIdx3 V d),
    (∀ a, 1 ≤ Hid2.ℓA X.toV2 a) → ∀ (Gn : UnivGen d)
    (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V) (Pi : Word d t → Finset ℕ)
    (ext : ℝ) (p : Word d t × (Fin t → Fin m)) (u : Fin 3 → ℂ) (z v : ℂ),
    Integrable (fun η =>
      ∑ a : (SC.KID.mkIn3Pi K P X Gn Vl Pi).toIn2.A20H K,
        ((SC.KID.mkIn3Pi K P X Gn Vl Pi).toIn2.a20Law K a : ℂ) *
          MvPolynomial.aeval (PhiIn.evalAt u z v)
            ((SC.KID.mkIn3Pi K P X Gn Vl Pi).phiPoly K t p η a v)) (X.muPhi3 K P) →
    (P.bareRun p.1).isSome →
    SC.KID.Z12CodeAtBare K P X.toV2 (Vl.toVals2 P.G) p (univ2 K Gn t) →
    (SC.KID.mkIn3Pi K P X Gn Vl Pi).phi K t ext p u z v =
      SC.KID.phiD3 K P X Gn Vl Pi t ext p u z v

/-- The actual Φ v3 at `Π = permBare`, `ext = extFull` (`SCPhi3Valid.lean:357`; `KIDDefs.lean:71`). -/
def phiB25V3 {V : Type} [Fintype V] [DecidableEq V] {d m t : ℕ} {Tag : Type} [Fintype Tag]
    [DecidableEq Tag] (K : PhiConst2) (P : DirectedProblem V d) (X : Hid3.HidIdx3 V d)
    (Gn : UnivGen d) (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V) (Dp : V → ℝ)
    (rb bexp n : ℕ) (T : ℝ) : Word d t → (Fin t → Fin m) → (Fin 3 → ℂ) → ℂ → ℂ → ℂ :=
  fun w ρ u z v =>
    (SC.KID.mkIn3Pi K P X Gn Vl (piBare P)).phi K t (SC.KID.extFull P Dp rb bexp n T t w) (w, ρ) u z v

end CritFPTAS.SCB25
