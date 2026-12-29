import CritFPTAS.ahm2bDefs

/-!
# APPROXHYP milestone M2, v2 (obligation `ahm2v2`): the corrected readout interface (R-M2)

Design: `formalization/reports/AHM2V2-design.md`.  Source of the correction: probe round 2, track A5
(`reports/simplify/probe2/A5-VERDICT.md` §4.1 "R-M2", `PROBE2-SYNTHESIS.md` §2.3 and §4.2 M2-1..M2-4).

Everything in this file is a **definition** (sorry-free).  The v1 interface (`AHRDModel.lean`,
`RDModel`/`RDHyps`) stays in the root unchanged.

## What changes against v1 (A5 V1, repair R-M2)

The v1 forecast objects `fore`, `Wenv`, `Bsl` are functions of the bare word only, so the v1 fields
`r19` and `b26` assert the (R19)/(B26) moment bounds **pathwise in all hidden data, spins included**;
that is false for the true Φ (A5-VERDICT §3.5; abstract separation `Probe2A5.toy_not_pointwise`).  The
source's forecasts are functions of the hidden data `σ ∈ ΦHid` (`readout.md:5, 57, 68`;
`levels.md:69`), and (R19)/(B26) are moments **over** the hidden data (`combination.md:23–26`,
"`E[1_𝒮 M_T exp(cℰ)] ≤ C(2n+2)^C e^{CT}`").  In v2:

1. `RDModel2` = a v1 model `base` plus the **η-dependent** forecasts `fore`, `Wenv`, `Bsl`
   (`fore : Word d t → ΦHid → Name → ℂ`, …).  The v1 forecast fields `base.fore`, `base.Wenv`,
   `base.Bsl` are **not read** by anything in v2 (no `RDHyps2` field and no v2 definition mentions
   them); every v1 definition that does not read them (`Sb`, `toPD`, `bareRev`, `tabE`, `hLaw`,
   `phiLet`, `phiAt`, `reqCount`, `cHat`, …) is reused through `base`.  The class-D product, which
   reads the slot values, is redefined: `RDModel2.Db2` (same formula as v1 `Db`, with `Bsl w η`).
2. `RDHyps2`: `xsplit`, `fore`, `envBd`, `bslBd`, `locl` hold **for every η**; `r19`, `b26` are in
   the **integrated** form `R19Int`/`B26Int` (the `r10`/`CertCount` shape: `Integrable ∧ ∫ ≤`), which
   at `ΦHid = Sp × St`, `μΦ = jointLaw μ ν` is literally the probe's `Probe2A5.R19RepInt`
   (check file `AHM2v2Check.lean`); `realSD` and `meas` use `Db2`; `meas` gains the measurability of
   `η ↦ Wenv w η s m` and `η ↦ Bsl w η j x`.  All other fields are the v1 fields verbatim (at `base`);
   in particular `r18` is unchanged and forecasts stay out of `coef` (M2-4).
3. `RDModel2.ofV1` embeds a v1 model; `readoutHyp2On_of_readoutHyp` (`AHM2v2Defs.lean`) shows the v1
   hypothesis family implies the v2 one, so v2 is a **pure weakening**.
-/

namespace CritFPTAS.AH

open Finset MeasureTheory

/-! ## 1. The window and slot-value sums, and the integrated moment shapes -/

/-- The (R19) window sum `∑_{s,m} e^{−b₀m} W_{s,m}²` (`readout.md:45`; index ranges as in the v1
field `RDHyps.r19`; the same body as `Probe2A5.winSum`). -/
noncomputable def winSumW (t : ℕ) (b₀ : ℝ) (W : ℕ → ℕ → ℝ) : ℝ :=
  ∑ s' ∈ range (t + 1), ∑ m' ∈ Icc 1 (t + 1), Real.exp (-(b₀ * m')) * W s' m' ^ 2

/-- The (B26) slot-value sum `∑_j R⁰_j = ∑_j ∑_x |B_{jx}|²` (`readout.md:72`; the same body as
`Probe2A5.bslSum`). -/
noncomputable def bslSumW {d : ℕ} (t : ℕ) (Bs : ℕ → Fin d → ℂ) : ℝ :=
  ∑ j ∈ range (t + 1), ∑ x : Fin d, ‖Bs j x‖ ^ 2

section Shapes

variable {V : Type} [Fintype V] [DecidableEq V] {d m : ℕ}

/-- **(R19), integrated shape** (`readout.md:45–48`: "For every `b₀ > 0`, `∑_{s,m} e^{−b₀m}
W_{s,m}²` has the estimate of (B26) on the mask"; (B26), `combination.md:23–26`: `E[1_𝒮 M_T
exp(cℰ)] ≤ C(2n+2)^C e^{CT}`, the expectation integrating the hidden data): for every `b₀ > 0` the
hidden-data integral of the bare masked exponential moment of the window sum is bounded.  At
`Ω = Sp × St`, `μ = jointLaw μ ν` this is `Probe2A5.R19RepInt` verbatim. -/
def R19Int (P : DirectedProblem V d) (Qd : Quadrature d m) (n : ℕ) (T : ℝ) (t : ℕ) {Ω : Type*}
    [MeasurableSpace Ω] (μ : Measure Ω) (W : Word d t → Ω → ℕ → ℕ → ℝ) (c19 C19 : ℝ → ℝ) :
    Prop :=
  ∀ b₀, 0 < b₀ →
    Integrable (fun η => bareE P Qd n T t (fun w _ => Real.exp (c19 b₀ * winSumW t b₀ (W w η)))) μ ∧
    ∫ η, bareE P Qd n T t (fun w _ => Real.exp (c19 b₀ * winSumW t b₀ (W w η))) ∂μ ≤
      C19 b₀ * (2 * (n : ℝ) + 2) ^ C19 b₀ * Real.exp (C19 b₀ * T)

/-- **(B26) for `∑_j R⁰_j`, integrated shape** (`readout.md:72`: "Put `R_j⁰ = ∑_x |B_{jx}|²` …
`∑_j R_j⁰` satisfies (B26) by (N17) and the static price of dummies and empty cuts"; (B26) integrates
the hidden data, `combination.md:23–26`). -/
def B26Int (P : DirectedProblem V d) (Qd : Quadrature d m) (n : ℕ) (T : ℝ) (t : ℕ) {Ω : Type*}
    [MeasurableSpace Ω] (μ : Measure Ω) (Bs : Word d t → Ω → ℕ → Fin d → ℂ) (c26 C26 : ℝ) :
    Prop :=
  Integrable (fun η => bareE P Qd n T t (fun w _ => Real.exp (c26 * bslSumW t (Bs w η)))) μ ∧
  ∫ η, bareE P Qd n T t (fun w _ => Real.exp (c26 * bslSumW t (Bs w η))) ∂μ ≤
    C26 * (2 * (n : ℝ) + 2) ^ C26 * Real.exp (C26 * T)

end Shapes

/-! ## 2. The v2 readout model -/

/-- **The v2 readout model at one instance** (repair R-M2, A5-VERDICT §4.1 item 1): the v1 model
`base` (Φ in W-D placement form, the D7 attachments, the readout hidden laws, the records and the
realization on `readTable`), together with the **η-dependent static forecasts** (D6-VALS,
`SCPHI-design.md:305, 325`; `readout.md:45, 72`; `levels.md:69`): the terminal forecast `fore` of a
class-S name, the forecast envelopes `W_{s,m}` and the slot values `B_{jx}`, all functions of the bare
word **and of Φ's hidden data `η`**.  The forecast fields `base.fore`, `base.Wenv`, `base.Bsl` of the
v1 record are not read anywhere in v2. -/
structure RDModel2 {V : Type} [Fintype V] [DecidableEq V] {d m : ℕ} (P : DirectedProblem V d)
    (Qd : Quadrature d m) (t H Qlen r₁ : ℕ) (κ c : ℚ) (B : ℕ) where
  /-- the v1 data (its own forecast fields are superseded by the three fields below) -/
  base : RDModel P Qd t H Qlen r₁ κ c B
  /-- the terminal static forecast of a class-S name (`readout.md:33`, "terminal forecast factors") -/
  fore : Word d t → base.ΦHid → base.Name → ℂ
  /-- the forecast envelope `W_{s,m}` (`readout.md:45`) -/
  Wenv : Word d t → base.ΦHid → ℕ → ℕ → ℝ
  /-- the static terminal slot values `B_{jx}` (`readout.md:72`) -/
  Bsl : Word d t → base.ΦHid → ℕ → Fin d → ℂ

namespace RDModel2

variable {V : Type} [Fintype V] [DecidableEq V] {d m : ℕ} {P : DirectedProblem V d}
  {Qd : Quadrature d m} {t H Qlen r₁ : ℕ} {κ c : ℚ} {B : ℕ}
  (𝓜 : RDModel2 P Qd t H Qlen r₁ κ c B)

/-- **The class-D increment `w_j`** with η-dependent slot values (`readout.md:100`:
`w_j = ∑_x (1 − d 1{J_j = x}) B_{jx} ĉ_{ax}` at the assigned pivot `j`); the same formula as v1
`RDModel.wD`, with `B_{jx} = Bsl w η j x`. -/
noncomputable def wD2 (ξ : ℝ) (w : Word d t) (ρ : Fin t → Fin m) (η : 𝓜.base.ΦHid) (h : 𝓜.base.Hd)
    (hits : Fin (t + 1) → Fin (H + 1)) (a : SchedInterval (t + 1) H) : RPol :=
  ∑ x : Fin d, MvPolynomial.C ((1 - (d : ℂ) * (if slotChron w (procTime a) = some x then 1 else 0)) *
      𝓜.Bsl w η (procTime a) x) * 𝓜.base.cHat ξ w ρ η h hits a x

/-- **`D = ∏_j (1 + w_j)`** over the retained class-D intervals (`readout.md:102`), v2. -/
noncomputable def Db2 (ξ : ℝ) (w : Word d t) (ρ : Fin t → Fin m) (η : 𝓜.base.ΦHid) (h : 𝓜.base.Hd)
    (hits : Fin (t + 1) → Fin (H + 1)) : RPol :=
  ∏ a ∈ (retained h.1).filter (fun a => a.cls = true), (1 + 𝓜.wD2 ξ w ρ η h hits a)

/-- The (R19) integrand at one hidden datum: `E_bare[1_𝒮 M_T exp(c ∑_{s,m} e^{−b₀m} W_{s,m}(η)²)]`. -/
noncomputable def r19At (n : ℕ) (T c b₀ : ℝ) (η : 𝓜.base.ΦHid) : ℝ :=
  bareE P Qd n T t (fun w _ => Real.exp (c * winSumW t b₀ (𝓜.Wenv w η)))

/-- The (B26) integrand for `∑_j R⁰_j` at one hidden datum. -/
noncomputable def b26At (n : ℕ) (T c : ℝ) (η : 𝓜.base.ΦHid) : ℝ :=
  bareE P Qd n T t (fun w _ => Real.exp (c * bslSumW t (𝓜.Bsl w η)))

/-- **The embedding of a v1 model** (forecasts constant in `η`). -/
def ofV1 (𝓜₁ : RDModel P Qd t H Qlen r₁ κ c B) : RDModel2 P Qd t H Qlen r₁ κ c B :=
  ⟨𝓜₁, fun w _ n => 𝓜₁.fore w n, fun w _ s' m' => 𝓜₁.Wenv w s' m', fun w _ j x => 𝓜₁.Bsl w j x⟩

end RDModel2

/-! ## 3. The named inputs, v2 (`RDHyps2`) -/

section Hyps

variable {V : Type} [Fintype V] [DecidableEq V] {d m : ℕ}

open Classical in
/-- **The named source inputs of M2 v2 at one instance** (`AHM2V2-design.md` §4 is the ledger).
Every field is the v1 field of `RDHyps` (`AHRDModel.lean`, design `AHM2-design.md` §4.2/§10.5) at the
model `base`, except the fields marked **v2**, which read the η-dependent forecasts (repair R-M2,
A5-VERDICT §4.1). -/
structure RDHyps2 (hd : 2 ≤ d) {P : DirectedProblem V d} {Qd : Quadrature d m}
    {t H Qlen r₁ : ℕ} {κ c : ℚ} {B : ℕ} (𝓜 : RDModel2 P Qd t H Qlen r₁ κ c B) (K : RDConst)
    (ε ξ Ccap : ℝ) (Dp : V → ℝ) (rb bexp n : ℕ) (s T : ℝ) (R : ℕ) : Prop where
  /-- **(B25) identity, K-ID** (`combination.md:12`: "`Φ(u,1,1) = M_T c_* U 𝒞(u)` on live letters";
  v1 `RDHyps.kid`). -/
  kid : ∀ (α : ℕ × ℕ × ℕ) (w : Word d t), P.live w →
    ∑ ρ, (postW Qd w ρ : ℂ) * ∑ k ∈ range (𝓜.base.degZ + 1), 𝓜.base.Φv w ρ α k 1 =
      ((coefFn P Qd R Dp rb bexp n T α t w : ℝ) : ℂ)
  /-- **(B25) bound, K-BD** (`combination.md:14–17`: "`sup_{|u|≤ρ, |z|≤e^ν, v∈𝒟}
  ‖Φ(u,z,v)‖_{2,live} ≤ C(2n+2)^C e^{CT}`"; v1 `RDHyps.kbd`). -/
  kbd : ∀ u : Fin 3 → ℂ, (∀ i, ‖u i‖ ≤ K.ρu) → ∀ z : ℂ, ‖z‖ ≤ Real.exp K.ν →
    ∀ v ∈ InterpLog.tube K.rv,
      ∑ w : Word d t, liveMass (P.toTree hd) w *
          ‖∑ ρ, (postW Qd w ρ : ℂ) * 𝓜.base.phiAt w ρ u z v‖ ^ 2 ≤
        (K.CB * (2 * (n : ℝ) + 2) ^ K.CB * Real.exp (K.CB * T)) ^ 2
  /-- **Φ is holomorphic in `v` on a neighbourhood of the tube** (`combination.md:9`; v1 `hol`). -/
  hol : IsOpen 𝓜.base.dom ∧ InterpLog.tube K.rv ⊆ 𝓜.base.dom ∧
    ∀ w ρ α k, DifferentiableOn ℂ (𝓜.base.Φv w ρ α k) 𝓜.base.dom
  /-- **Φ is a polynomial in `(u, z)`** (`combination.md:3–9`; v1 `deg`). -/
  deg : ∀ w ρ (α : ℕ × ℕ × ℕ) k, α ∉ boxU 𝓜.base.degU ∨ 𝓜.base.degZ < k → 𝓜.base.Φv w ρ α k = 0
  /-- **RD4 (a): Φ in placement form** (`combination.md:9`, "Denote the resulting average by
  `Φ(u,z,v)`, including the exterior factor `M_T c_* U`"; `packets.md:83`; v1 `phidef`). -/
  phidef : ∀ (w : Word d t), P.live w → ∀ ρ (α : ℕ × ℕ × ℕ) (k β : ℕ),
    α.1 + α.2.1 + α.2.2 ≤ H → k ≤ H → β ≤ H →
    Integrable (fun η => coefRet α k β
      (∑ 𝔭 ∈ univ.filter (𝓜.base.PValid w ρ η), 𝓜.base.wPl w ρ η 𝔭)) 𝓜.base.μΦ ∧
    taylorCoef β (𝓜.base.Φv w ρ α k) =
      ((maskV P n T t w * cstar d * P.dampU Dp rb bexp t w : ℝ) : ℂ) *
        ∫ η, coefRet α k β (∑ 𝔭 ∈ univ.filter (𝓜.base.PValid w ρ η), 𝓜.base.wPl w ρ η 𝔭)
          ∂𝓜.base.μΦ
  /-- **RD4 (b): the placement laws (L1)–(L4), (L6)** (W-D §2.3; v1 `rd4`). -/
  rd4 : ∀ w ρ η, PlacementLawsCore (𝓜.base.toPD ξ w ρ η)
  /-- **RD4 (c): names and scheduled intervals** (`readout.md:11, 108`; `packets.md:110`; v1 `names`). -/
  names : ∀ n, (∀ a, 𝓜.base.nIv n = some a →
      𝓜.base.pad n = univ.filter (fun τ : Fin (t + 1) => (τ : ℕ) ∈ a.times) ∧
      (a.cls = false → a.off + 1 = a.len) ∧
      (a.cls = true ↔ ∃ x, 𝓜.base.nKind n = NKind.D x) ∧
      (a.cls = true → ((procTime a : Fin (t + 1)) : ℕ) < t)) ∧
    (𝓜.base.nIv n = none → H < (𝓜.base.pad n).card)
  /-- **v2. RD4 (d): the weight of an implicit name factors into its static coefficient and its
  terminal forecast, at every hidden datum** (`readout.md:33`, "omitting terminal forecast factors";
  `readout.md:72, 100`, "The other multipliers for slot `x` … `w_j = ∑_x (1 − d 1{J_j=x}) B_{jx}
  ĉ_{ax}`"; the forecasts are functions of the hidden data, `readout.md:57, 68`; R-M2 item 2). -/
  xsplit : ∀ w ρ η n,
    (∀ x, 𝓜.base.nKind n = NKind.D x → ∀ a, 𝓜.base.nIv n = some a →
      𝓜.base.xImp w ρ η n = MvPolynomial.C ((1 - (d : ℂ) *
        (if slotChron w (procTime a) = some x then 1 else 0)) * 𝓜.Bsl w η (procTime a) x) *
        𝓜.base.coef w ρ η n) ∧
    ((𝓜.base.nKind n = NKind.O ∨ 𝓜.base.nKind n = NKind.P) →
      𝓜.base.xImp w ρ η n = MvPolynomial.C (𝓜.fore w η n) * 𝓜.base.coef w ρ η n)
  /-- **RD4 (e): the request expansion** (`packets.md:15–29`; v1 `reqexp`). -/
  reqexp : ∀ (w : Word d t), P.live w → ∀ ρ η (h : 𝓜.base.Hd),
    (∑ x : Fin t → Fin (4 + 4) → ReqLab Qlen d,
        (((∏ j, ∏ i, (reqLabLaw d B Qlen (x j i) : ℝ)) : ℝ) : ℂ) • 𝓜.base.Qb w ρ η h x =
      truncE (cutL Ccap n s) (𝓜.base.Qiss w ρ η (𝓜.base.Wof h) (𝓜.base.ξof h))) ∧
    𝓜.base.issued w ρ η ⊆ (𝓜.base.toPD ξ w ρ η).candidates
  /-- **CERT / exhaustiveness** (`packets.md:102`, "These are exhaustive"; `packets.md:44`; v1
  `cert`). -/
  cert : ∀ w ρ η, ∀ cl ∈ (𝓜.base.toPD ξ w ρ η).candidates,
    setE1 (𝓜.base.wrec w ρ η cl.1) ≠ 0 → cl ∈ 𝓜.base.issued w ρ η
  /-- **AUX: auxiliary degrees and costs** (`combination.md:7`; `packets.md:27`; V3 R5; v1 `aux`). -/
  aux : ∀ w ρ η,
    (∀ R μ, μ ∈ (𝓜.base.wrec w ρ η R).support → μ 5 ≤ K.Caux * μ 3) ∧
    (∀ n μ, μ ∈ (𝓜.base.xImp w ρ η n).support → μ 5 = 0 ∧ (𝓜.base.pad n).card ≤ μ 3)
  /-- **(R18)** (`readout.md:33–37`: "For fixed `k,l,G` the total variation of coefficients, omitting
  terminal forecast factors and before dividing by (R16), is bounded for arbitrarily small `ε > 0` by
  `(C_ε t₀)^k e^{ε(m+l+G)} θ^l d^{-G}`, `θ < d^{-1/2}`"; v1 `r18`, unchanged — forecasts stay out of
  `coef`, M2-4). -/
  r18 : ∀ w ρ η (a : SchedInterval (t + 1) H) (k l G : ℕ) (kd : Option (Fin d)),
    ∑ n ∈ (𝓜.base.namesOf a).filter (fun n => 𝓜.base.nShape n = (k, l, G) ∧
        (match kd with
          | none => 𝓜.base.nKind n = NKind.O ∨ 𝓜.base.nKind n = NKind.P
          | some x => 𝓜.base.nKind n = NKind.D x)),
      l1Norm (𝓜.base.coef w ρ η n) ≤
      K.Cε ^ k * Real.exp (ε * ((a.len : ℝ) + l + G)) * thetaW d ^ l * ((d : ℝ) ^ G)⁻¹
  /-- **(R18), homogeneity** (`readout.md:7, 33`; v1 `r18hom`). -/
  r18hom : ∀ w ρ η n μ, μ ∈ (𝓜.base.coef w ρ η n).support →
    uDeg μ = (𝓜.base.nShape n).1 ∧ μ 4 = 0 ∧ μ 5 = 0
  /-- **LENGTH** (`readout.md:29–31`: "`k ≥ 1, 0 ≤ G ≤ m, m ≤ G + l + Ck`"; `readout.md:72, 83`; v1
  `length`). -/
  length : ∀ n a, 𝓜.base.nIv n = some a →
    1 ≤ (𝓜.base.nShape n).1 ∧ (𝓜.base.nShape n).2.2 ≤ a.len ∧
      a.len ≤ (𝓜.base.nShape n).2.2 + (𝓜.base.nShape n).2.1 + K.Clen * (𝓜.base.nShape n).1 ∧
      (∀ x, 𝓜.base.nKind n = NKind.D x → (𝓜.base.nShape n).2.2 ≤ a.off)
  /-- **v2. Forecast envelopes, at every hidden datum** (`readout.md:45`, "Let `W_{s,m}` be the
  maximum absolute static side forecast used for possible subintervals and offsets of this interval
  starting at `s` … It is bounded by a constant"; (R20): `W` for `P`, `W²` for `O`). -/
  fore : ∀ w η n a, 𝓜.base.nIv n = some a →
    (𝓜.base.nKind n = NKind.P → ‖𝓜.fore w η n‖ ≤ 𝓜.Wenv w η a.start a.len) ∧
    (𝓜.base.nKind n = NKind.O → ‖𝓜.fore w η n‖ ≤ 𝓜.Wenv w η a.start a.len ^ 2)
  /-- **v2.** The envelopes are nonnegative and bounded by a constant (`readout.md:45`, "It is
  bounded by a constant"), at every hidden datum. -/
  envBd : ∀ w η s' m', 0 ≤ 𝓜.Wenv w η s' m' ∧ 𝓜.Wenv w η s' m' ≤ K.Wmax
  /-- **v2.** The slot values are bounded (`readout.md:72`, "These quantities are bounded"), at every
  hidden datum. -/
  bslBd : ∀ w η j x, ‖𝓜.Bsl w η j x‖ ≤ K.Bmax
  /-- **v2. Locality and predictability, at every hidden datum** (`readout.md:57`, "Conditional on
  the bare path, the schedule and all hidden data except for the priority draws in the interval";
  `:72`, "All static terminal slot values `B_{jx}` … are known up to arrival there … They use just
  the `G` steps leading to `j` and the incoming information there"; V3 §6 (ii); P1): at fixed `η`, the
  forecasts and slot values depend on the bare slot path only (before the pivot for `B`); clauses 4
  and 5 (the static coefficients) are the v1 clauses verbatim. -/
  locl : ∀ w w' (ρ ρ' : Fin t → Fin m) η,
    ((∀ τ : ℕ, slotChron w τ = slotChron w' τ) → ∀ n, 𝓜.fore w η n = 𝓜.fore w' η n) ∧
    ((∀ τ : ℕ, slotChron w τ = slotChron w' τ) → ∀ s' m', 𝓜.Wenv w η s' m' = 𝓜.Wenv w' η s' m') ∧
    (∀ j, (∀ τ : ℕ, τ < j → slotChron w τ = slotChron w' τ) → ∀ x, 𝓜.Bsl w η j x = 𝓜.Bsl w' η j x) ∧
    (∀ n a, 𝓜.base.nIv n = some a → a.cls = false → (∀ τ : ℕ, slotChron w τ = slotChron w' τ) →
      (∀ k : Fin t, (k : ℕ) ∈ a.times → letterAt w k = letterAt w' k ∧ ρ (Fin.rev k) = ρ' (Fin.rev k)) →
      𝓜.base.coef w ρ η n = 𝓜.base.coef w' ρ' η n) ∧
    (∀ n a, 𝓜.base.nIv n = some a → a.cls = true →
      (∀ k : Fin t, (k : ℕ) < procTime a → letterAt w k = letterAt w' k ∧
        ρ (Fin.rev k) = ρ' (Fin.rev k)) →
      𝓜.base.coef w ρ η n = 𝓜.base.coef w' ρ' η n)
  /-- **PCENT: the priority words are centred** (`readout.md:62`; `pivots.md:138`; P1; v1 `pcent`). -/
  pcent : ∀ n a, 𝓜.base.nIv n = some a → 𝓜.base.nKind n = NKind.P →
    ∀ (w : Word d t) (ρ : Fin t → Fin m) (η : 𝓜.base.ΦHid),
    ∑ w' : Word d t, ∑ ρ' : Fin t → Fin m,
      (if (∀ τ : ℕ, slotChron w τ = slotChron w' τ) ∧
          (∀ k : Fin t, (k : ℕ) ∉ a.times → letterAt w k = letterAt w' k ∧
            ρ (Fin.rev k) = ρ' (Fin.rev k))
        then ((∏ k ∈ univ.filter (fun k : Fin t => (k : ℕ) ∈ a.times),
          (d : ℝ) * genLaw Qd (letterAt w' k) (ρ' (Fin.rev k)) : ℝ) : ℂ) else 0) •
        𝓜.base.coef w' ρ' η n = 0
  /-- **v2. (R19), integrated over Φ's hidden data** (`readout.md:45–48`: "For every `b₀ > 0`,
  `∑_{s,m} e^{−b₀m} W_{s,m}²` has the estimate of (B26) on the mask"; (B26), `combination.md:23–26`:
  `E[1_𝒮 M_T exp(cℰ)] ≤ C(2n+2)^C e^{CT}`, the expectation including the hidden data; repair R-M2
  item 4, shape `Probe2A5.R19RepInt`; route D: from (N17) at `b₀/2`, `Probe2A5.r19rep_of_n17`). -/
  r19 : R19Int P Qd n T t 𝓜.base.μΦ 𝓜.Wenv K.c19 K.C19
  /-- **v2. (B26) for `∑_j R⁰_j`, integrated over Φ's hidden data** (`readout.md:72`, "`∑_j R_j⁰`
  satisfies (B26) by (N17) and the static price of dummies and empty cuts"; repair R-M2 item 4;
  `Probe2A5.b26rep_of_n17` for the per-status-datum form). -/
  b26 : B26Int P Qd n T t 𝓜.base.μΦ 𝓜.Bsl K.c26 K.C26
  /-- **(R10)** (`packets.md:7–13`; v1 `r10`, unchanged). -/
  r10 : ∀ c₀, 0 < c₀ → K.B10 c₀ ≤ B →
    Integrable (fun η => bareE P Qd n T t (fun w ρ => ∑ h : 𝓜.base.Hd, 𝓜.base.hLaw ξ h *
      Real.exp (c₀ * 𝓜.base.reqCount w ρ η h))) 𝓜.base.μΦ ∧
    ∫ η, bareE P Qd n T t (fun w ρ => ∑ h : 𝓜.base.Hd, 𝓜.base.hLaw ξ h *
      Real.exp (c₀ * 𝓜.base.reqCount w ρ η h)) ∂𝓜.base.μΦ ≤
      Real.exp (K.C10 c₀ B * (scaleL n s + T))
  /-- **A hit is a successful request** (`packets.md:15`; v1 `hitsucc`). -/
  hitsucc : ∀ w ρ η h j x, 𝓜.base.hitb w ρ η h j x → ∃ i, firstPiece (List.ofFn (x i).2) ≠ [] ∧
    𝓜.base.succ w ρ η h j i (firstPiece (List.ofFn (x i).2))
  /-- **v2. Realization of `S` and `D` on the readout table** (`readout.md:43, 131`; `pivots.md:144`;
  v1 `realSD` with the v2 product `Db2`). -/
  realSD : ∀ η (Hh : V × MoveType V d → Fin m) (h : 𝓜.base.Hd) (y : Fin 6 → ℂ),
    y ∈ polyDisc (K.ru B) (K.rz B) (K.rvv B) (K.re B) → ∀ w : Word d t, P.live w →
    ∀ D ∈ jointSupp P (readTable P H κ c B Qlen r₁) t w,
      pathScalar P (readTable P H κ c B Qlen r₁) (𝓜.base.yS η Hh h y) t w D =
        MvPolynomial.aeval y (𝓜.base.Sb ξ w (fun j => Hh (depKey P w j)) η h
          (revHits P H κ c B Qlen r₁ w D)) ∧
      pathScalar P (readTable P H κ c B Qlen r₁) (𝓜.base.yD η Hh h y) t w D =
        MvPolynomial.aeval y (𝓜.Db2 ξ w (fun j => Hh (depKey P w j)) η h
          (revHits P H κ c B Qlen r₁ w D))
  /-- **Realization of `Q` by contractions with a hit counter** (`packets.md:27–29`; v1 `realQ`). -/
  realQ : ∀ η (Hh : V × MoveType V d → Fin m) (h : 𝓜.base.Hd) (y : Fin 6 → ℂ),
    y ∈ polyDisc (K.ru B) (K.rz B) (K.rvv B) (K.re B) → ∀ w : Word d t, P.live w →
    ∀ D ∈ jointSupp P (readTable P H κ c B Qlen r₁) t w,
    ∀ x : Fin t → (readLabKernel P H κ c B Qlen r₁).Lab,
      (∀ j, labStepW P (readLabKernel P H κ c B Qlen r₁) (stepHist t w j).2 (w j) (D j) (x j) ≠ 0) →
      (𝓜.base.scaleQ : ℂ) * inner ℂ 𝓜.base.vQ
          (labJointProd P (𝓜.base.MQ η Hh h y) t w D x 𝓜.base.uQ) =
        MvPolynomial.aeval y (𝓜.base.Qb w (fun j => Hh (depKey P w j)) η h x) ∧
      labHitCount P (𝓜.base.hitQ η Hh h) t w D x =
        (univ.filter fun j => 𝓜.base.hitb w (fun j => Hh (depKey P w j)) η h j (x j)).card
  /-- **The other readout hidden laws are probability laws** (`packets.md:70`; v1 `oth`). -/
  oth : (∀ o, 0 ≤ 𝓜.base.othLaw o) ∧ ∑ o, 𝓜.base.othLaw o = 1
  /-- **The truncated auxiliary shift** (`packets.md:29`; v1 `qdeg`). -/
  qdeg : ∀ w ρ η (h : 𝓜.base.Hd) x μ, μ ∈ (𝓜.base.Qb w ρ η h x).support → μ 5 ≤ cutL Ccap n s
  /-- **Norms of the record transitions — an ANALYTIC D7 input** (`packets.md:27–29`; v1 `normQ`). -/
  normQ : ‖𝓜.base.uQ‖ ≤ 1 ∧ ‖𝓜.base.vQ‖ ≤ 1 ∧ 0 ≤ 𝓜.base.scaleQ ∧
    𝓜.base.scaleQ ≤ Real.exp (K.CQs B Ccap * scaleL n s) ∧
    ∀ η Hh h y, y ∈ polyDisc (K.ru B) (K.rz B) (K.rvv B) (K.re B) → ∀ t' p c' ℓ x o,
      ‖𝓜.base.MQ η Hh h y t' p c' ℓ x o‖ ≤ if 𝓜.base.hitQ η Hh h t' p c' ℓ x o then 2 else 1
  /-- **v2. Measurability in Φ's hidden data** (implicit in the source's expectations; v1 `meas` with
  the v2 product `Db2`, plus the measurability of the η-dependent envelopes and slot values,
  R-M2 item 3). -/
  meas : (∀ (w : Word d t) (ρ : Fin t → Fin m) (h : 𝓜.base.Hd) (hits : Fin (t + 1) → Fin (H + 1))
      (y : Fin 6 → ℂ),
      Measurable (fun η => MvPolynomial.aeval y (𝓜.base.Sb ξ w ρ η h hits)) ∧
      Measurable (fun η => MvPolynomial.aeval y (𝓜.Db2 ξ w ρ η h hits))) ∧
    (∀ (w : Word d t) (ρ : Fin t → Fin m) (h : 𝓜.base.Hd) (x : Fin t → Fin (4 + 4) → ReqLab Qlen d)
      (y : Fin 6 → ℂ), Measurable (fun η => MvPolynomial.aeval y (𝓜.base.Qb w ρ η h x))) ∧
    (∀ w ρ (h : 𝓜.base.Hd) j x, MeasurableSet {η | 𝓜.base.hitb w ρ η h j x}) ∧
    (∀ (Hh : V × MoveType V d → Fin m) (h : 𝓜.base.Hd) (y : Fin 6 → ℂ) t' p c' ℓ o,
      Measurable (fun η => 𝓜.base.yS η Hh h y t' p c' ℓ o) ∧
      Measurable (fun η => 𝓜.base.yD η Hh h y t' p c' ℓ o)) ∧
    (∀ (Hh : V × MoveType V d → Fin m) (h : 𝓜.base.Hd) (y : Fin 6 → ℂ) (w : Word d t) D x,
      Measurable (fun η => inner ℂ 𝓜.base.vQ (labJointProd P (𝓜.base.MQ η Hh h y) t w D x 𝓜.base.uQ))) ∧
    (∀ (Hh : V × MoveType V d → Fin m) (h : 𝓜.base.Hd) (w : Word d t) D x (M : ℕ),
      MeasurableSet {η | labHitCount P (𝓜.base.hitQ η Hh h) t w D x ≤ M}) ∧
    (∀ (w : Word d t) (s' m' : ℕ), Measurable (fun η => 𝓜.Wenv w η s' m')) ∧
    (∀ (w : Word d t) (j : ℕ) (x : Fin d), Measurable (fun η => 𝓜.Bsl w η j x))

end Hyps

end CritFPTAS.AH
