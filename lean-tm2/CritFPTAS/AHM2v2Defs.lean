import CritFPTAS.AHRDv2Adapt
import CritFPTAS.ahm2bN_rd8_S
import CritFPTAS.IntegT4MPSB

/-!
# M2 v2 (obligation `ahm2v2`): the hypothesis family, the consumer interface, v1 ⇒ v2 (sorry-free)

Design: `formalization/reports/AHM2V2-design.md` §3 (targets) and §4 (ledger).

## Contents

* `admAll`, `admCard` — the two instance-admissibility clauses: none, and `Fintype.card V ≤ n` (A5 V4,
  M2-3; the `card V` repair itself is the parallel line rq1 and is not touched here).
* `ReadoutHyp2On … Adm` — the v2 hypothesis family (the quantifier order of v1 `ReadoutHyp`, with
  `RDModel2`/`RDHyps2` and the extra instance clause `Adm (card V) n`); `ReadoutHyp2` is the form with
  `admCard` (the dischargeable one, A5 V4).
* `CoefReadOn … Adm` — M1's readout interface `CoefRead` (`AHM1.lean`) with the same extra instance
  clause; `coefRead_of_coefReadOn_all` identifies `CoefReadOn … admAll` with `CoefRead`.
* `V6ReadoutHyp2On`, `V6CoefReadOn` — the paired forms (shape of `V6ReadoutHyp`, `V6CoefRead`).
* **Proved:** `rdHyps2_ofV1`, `readoutHyp2On_of_readoutHyp`, `v6ReadoutHyp2On_of_v6ReadoutHyp` — the v1
  hypothesis family implies the v2 one (for every admissibility clause), so v2 is weaker;
  `bareE_nonneg'`, `r19At_nonneg`, `b26At_nonneg`.
-/

namespace CritFPTAS.AH

open Finset MeasureTheory

/-! ## Admissibility clauses -/

/-- No restriction on the instance. -/
def admAll : ℕ → ℕ → Prop := fun _ _ => True

/-- The A5 V4 clause `Fintype.card V ≤ n` ((Q1) is formal in `card V`, `SCTransportDefs.IsPathCost`). -/
def admCard : ℕ → ℕ → Prop := fun cV n => cV ≤ n

/-! ## The v2 hypothesis family -/

/-- **The v2 readout hypothesis family** (`ReadoutHyp` of `ahm2bDefs.lean` with the v2 model and
inputs, repair R-M2; quantifier order unchanged: damping, static loss, constants, readout parameters,
instance; the instance carries the extra admissibility clause `Adm (Fintype.card V) n`, which only
weakens the hypothesis). -/
def ReadoutHyp2On (d : ℕ) (hd : 2 ≤ d) {m : ℕ} (Qd : Quadrature d m) (R : ℕ)
    (Adm : ℕ → ℕ → Prop) : Prop :=
  ∃ rb₀ : ℕ, ∀ rb : ℕ, rb₀ ≤ rb → ∃ bexp₀ : ℕ, ∀ bexp : ℕ, bexp₀ ≤ bexp →
  ∀ ε : ℝ, 0 < ε →
  ∃ K : RDConst, K.Ok ∧
  ∀ (ξ : ℝ) (κ c : ℚ) (B : ℕ) (CH CQ Ccap : ℝ) (r₁ : ℕ),
    ReadoutAdm d K rb ξ κ c B CH CQ Ccap r₁ →
  ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (Dp : V → ℚ) (n t : ℕ)
    (s T : ℝ), 0 < s → s < 1 / 2 → P.S.card ≤ n → Adm (Fintype.card V) n →
    P.DampSandwich (fun v => (Dp v : ℝ)) n → 0 ≤ T →
    ∃ 𝓜 : RDModel2 P Qd t (cutL CH n s) (cutL CQ n s) r₁ κ c B,
      RDHyps2 hd 𝓜 K ε ξ Ccap (fun v => (Dp v : ℝ)) rb bexp n s T R

/-- **`ReadoutHyp_v2`**: the v2 family with the clause `Fintype.card V ≤ n` (A5 V4). -/
def ReadoutHyp2 (d : ℕ) (hd : 2 ≤ d) {m : ℕ} (Qd : Quadrature d m) (R : ℕ) : Prop :=
  ReadoutHyp2On d hd Qd R admCard

/-- The paired form (shape of `V6ReadoutHyp`): at every `δ`, the window of (V6) with the v2 readout
hypothesis at that window. -/
def V6ReadoutHyp2On (d : ℕ) (hd : 2 ≤ d) {m : ℕ} (Qd : Quadrature d m) (Adm : ℕ → ℕ → Prop) :
    Prop :=
  ∃ (cZ CZ : ℝ), 0 < cZ ∧ ∀ δ : ℝ, 0 < δ → ∃ R : ℕ, V6At d Qd cZ CZ δ R ∧ ReadoutHyp2On d hd Qd R Adm

/-! ## The consumer interface with an admissibility clause -/

/-- **`CoefRead` with an instance clause** (`AHM1.CoefRead` verbatim, with `Adm (Fintype.card V) n`
inserted after `P.S.card ≤ n`; at `Adm = admAll` it is `CoefRead`, `coefRead_of_coefReadOn_all`). -/
def CoefReadOn (d : ℕ) (hd : 2 ≤ d) {m : ℕ} (Qd : Quadrature d m) (R : ℕ) (Adm : ℕ → ℕ → Prop) :
    Prop :=
  ∃ rb₀ : ℕ, ∀ rb : ℕ, rb₀ ≤ rb → ∃ bexp₀ : ℕ, ∀ bexp : ℕ, bexp₀ ≤ bexp →
  ∀ (CT Cd D₀ : ℝ),
    ∃ (κ c : ℚ) (B : ℕ) (aA2 CH CQ : ℝ) (r₁ : ℕ) (C₁ : ℝ),
      (0 < κ ∧ κ < 1) ∧ (0 < c ∧ c * ((d : ℚ) + 1) * κ ≤ (d : ℚ) * (1 - κ)) ∧ 0 < aA2 ∧
      (κ : ℝ) * Real.exp aA2 < 1 ∧ ((d : ℝ) + 2) ^ 2 * Real.exp aA2 < B ∧ 0 ≤ C₁ ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (Dp : V → ℚ)
        (n t : ℕ) (s : ℝ), 0 < s → s < 1 / 2 → P.S.card ≤ n → Adm (Fintype.card V) n →
        P.DampSandwich (fun v => (Dp v : ℝ)) n →
        ∀ T : ℝ, 0 ≤ T → T ≤ CT * scaleL n s →
        ∀ α : ℕ × ℕ × ℕ, ((α.1 + α.2.1 + α.2.2 : ℕ) : ℝ) ≤ Cd * scaleL n s →
          ∃ f : Fn d,
            InGaugeT P (readTable P (cutL CH n s) κ c B (cutL CQ n s) r₁) (gaugeExp C₁ n s) f ∧
            (P.toTree hd).levelNormSq (fun tt w =>
                f tt w - coefFn P Qd R (fun v => (Dp v : ℝ)) rb bexp n T α tt w) t ≤
              Real.exp (-D₀ * scaleL n s) ^ 2

/-- The paired consumer form (shape of `V6CoefRead`). -/
def V6CoefReadOn (d : ℕ) (hd : 2 ≤ d) {m : ℕ} (Qd : Quadrature d m) (Adm : ℕ → ℕ → Prop) :
    Prop :=
  ∃ (cZ CZ : ℝ), 0 < cZ ∧ ∀ δ : ℝ, 0 < δ → ∃ R : ℕ, V6At d Qd cZ CZ δ R ∧ CoefReadOn d hd Qd R Adm

/-- `CoefReadOn … admAll` is `CoefRead`. -/
theorem coefRead_of_coefReadOn_all (d : ℕ) (hd : 2 ≤ d) {m : ℕ} (Qd : Quadrature d m) (R : ℕ)
    (h : CoefReadOn d hd Qd R admAll) : CoefRead d hd Qd R := by
  obtain ⟨rb₀, hrb⟩ := h
  refine ⟨rb₀, fun rb hrb' => ?_⟩
  obtain ⟨bexp₀, hb⟩ := hrb rb hrb'
  refine ⟨bexp₀, fun bexp hbexp CT Cd D₀ => ?_⟩
  obtain ⟨κ, c, B, aA2, CH, CQ, r₁, C₁, h1, h2, h3, h4, h5, h6, h7⟩ := hb bexp hbexp CT Cd D₀
  exact ⟨κ, c, B, aA2, CH, CQ, r₁, C₁, h1, h2, h3, h4, h5, h6,
    fun V _ _ P Dp n t s hs0 hs1 hn => h7 V P Dp n t s hs0 hs1 hn trivial⟩

/-- The paired form at `admAll` is `V6CoefRead`. -/
theorem v6CoefRead_of_v6CoefReadOn_all (d : ℕ) (hd : 2 ≤ d) {m : ℕ} (Qd : Quadrature d m)
    (h : V6CoefReadOn d hd Qd admAll) : V6CoefRead d hd Qd := by
  obtain ⟨cZ, CZ, hcZ, h⟩ := h
  exact ⟨cZ, CZ, hcZ, fun δ hδ => (h δ hδ).imp fun R hR =>
    ⟨hR.1, coefRead_of_coefReadOn_all d hd Qd R hR.2⟩⟩

/-! ## Elementary facts on `bareE` (adapted from `Probe2A5.bareE_nonneg`, which is outside the root) -/

section BareFacts

variable {V : Type} [Fintype V] [DecidableEq V] {d m : ℕ}

theorem bareE_nonneg' (P : DirectedProblem V d) (Qd : Quadrature d m) (n : ℕ) (T : ℝ) (t : ℕ)
    (F : Word d t → (Fin t → Fin m) → ℝ) (hF : ∀ w ρ, 0 ≤ F w ρ) : 0 ≤ bareE P Qd n T t F := by
  unfold bareE
  refine sum_nonneg fun w _ => ?_
  split_ifs
  · refine mul_nonneg (mul_nonneg ?_ (N.RD8S.maskBare_nonneg P n T w))
      (sum_nonneg fun ρ _ => mul_nonneg (postW_nonneg Qd w ρ) (hF w ρ))
    unfold mass; positivity
  · exact le_rfl

/-- Under the empty mask (`T < 0`) every bare expectation vanishes (adapted from
`Probe2A5.bareE_eq_zero_of_neg`). -/
theorem bareE_eq_zero_of_neg' (P : DirectedProblem V d) (Qd : Quadrature d m) (n : ℕ) {T : ℝ}
    (hT : T < 0) (t : ℕ) (F : Word d t → (Fin t → Fin m) → ℝ) : bareE P Qd n T t F = 0 := by
  unfold bareE
  refine sum_eq_zero fun w _ => ?_
  have hm : maskBare P n T w = 0 := by
    unfold maskBare
    rw [if_neg]
    intro h
    have : (0 : ℝ) ≤ (((∑ k : Fin t, ⌈((n : ℝ) + 1) * vertexCost P (pivAt P w k)⌉₊ : ℕ) : ℝ) /
        ((n : ℝ) + 1)) := by positivity
    linarith
  rw [hm]
  split_ifs <;> simp

/-- A bare expectation of a function with values in `[0, c]` is at most `c` (total mass `1`,
`I4.card_word_mass`; `postW_sum`; the mask is at most `1`). -/
theorem bareE_le_const (hd : 2 ≤ d) (P : DirectedProblem V d) (Qd : Quadrature d m) (n : ℕ)
    (T : ℝ) (t : ℕ) (F : Word d t → (Fin t → Fin m) → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (hF0 : ∀ w ρ, 0 ≤ F w ρ) (hF : ∀ w ρ, F w ρ ≤ c) : bareE P Qd n T t F ≤ c := by
  unfold bareE
  have hm : 0 ≤ mass d t := by unfold mass; positivity
  calc ∑ w : Word d t, (if (P.bareRun w).isSome then
        mass d t * maskBare P n T w * ∑ ρ, postW Qd w ρ * F w ρ else 0)
      ≤ ∑ _w : Word d t, mass d t * c := by
        refine Finset.sum_le_sum fun w _ => ?_
        have hmask0 := N.RD8S.maskBare_nonneg P n T w
        have hmask1 : maskBare P n T w ≤ 1 := by unfold maskBare; split_ifs <;> norm_num
        have hs : ∑ ρ, postW Qd w ρ * F w ρ ≤ c := by
          calc ∑ ρ, postW Qd w ρ * F w ρ ≤ ∑ ρ, postW Qd w ρ * c :=
                Finset.sum_le_sum fun ρ _ => mul_le_mul_of_nonneg_left (hF w ρ) (postW_nonneg Qd w ρ)
            _ = c := by rw [← Finset.sum_mul, postW_sum Qd hd w, one_mul]
        have hs0 : 0 ≤ ∑ ρ, postW Qd w ρ * F w ρ :=
          Finset.sum_nonneg fun ρ _ => mul_nonneg (postW_nonneg Qd w ρ) (hF0 w ρ)
        split_ifs
        · calc mass d t * maskBare P n T w * ∑ ρ, postW Qd w ρ * F w ρ ≤ mass d t * 1 * c := by
                gcongr
            _ = mass d t * c := by ring
        · exact mul_nonneg hm hc
    _ = c := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
          I4.card_word_mass (by omega) t, one_mul]

theorem RDModel2.r19At_nonneg {P : DirectedProblem V d} {Qd : Quadrature d m} {t H Qlen r₁ : ℕ}
    {κ c : ℚ} {B : ℕ} (𝓜 : RDModel2 P Qd t H Qlen r₁ κ c B) (n : ℕ) (T c' b₀ : ℝ)
    (η : 𝓜.base.ΦHid) : 0 ≤ 𝓜.r19At n T c' b₀ η :=
  bareE_nonneg' P Qd n T t _ fun _ _ => (Real.exp_pos _).le

theorem RDModel2.b26At_nonneg {P : DirectedProblem V d} {Qd : Quadrature d m} {t H Qlen r₁ : ℕ}
    {κ c : ℚ} {B : ℕ} (𝓜 : RDModel2 P Qd t H Qlen r₁ κ c B) (n : ℕ) (T c' : ℝ)
    (η : 𝓜.base.ΦHid) : 0 ≤ 𝓜.b26At n T c' η :=
  bareE_nonneg' P Qd n T t _ fun _ _ => (Real.exp_pos _).le

end BareFacts

/-! ## v1 ⇒ v2 (the v2 family is weaker) -/

section OfV1

variable {V : Type} [Fintype V] [DecidableEq V] {d m : ℕ}

/-- **A v1 instance is a v2 instance** (forecasts constant in `η`; the integrated (R19)/(B26) of a
constant integrand against the probability law `μΦ` is the pointwise one, cf.
`Probe2A5.r19rep_of_frozen`). -/
theorem rdHyps2_ofV1 (hd : 2 ≤ d) {P : DirectedProblem V d} {Qd : Quadrature d m}
    {t H Qlen r₁ : ℕ} {κ c : ℚ} {B : ℕ} {𝓜 : RDModel P Qd t H Qlen r₁ κ c B} {K : RDConst}
    {ε ξ Ccap : ℝ} {Dp : V → ℝ} {rb bexp n : ℕ} {s T : ℝ} {R : ℕ}
    (hH : RDHyps hd 𝓜 K ε ξ Ccap Dp rb bexp n s T R) :
    RDHyps2 hd (RDModel2.ofV1 𝓜) K ε ξ Ccap Dp rb bexp n s T R where
  kid := hH.kid
  kbd := hH.kbd
  hol := hH.hol
  deg := hH.deg
  phidef := hH.phidef
  rd4 := hH.rd4
  names := hH.names
  xsplit := hH.xsplit
  reqexp := hH.reqexp
  cert := hH.cert
  aux := hH.aux
  r18 := hH.r18
  r18hom := hH.r18hom
  length := hH.length
  fore := fun w _ n a ha => hH.fore w n a ha
  envBd := fun w _ s' m' => hH.envBd w s' m'
  bslBd := fun w _ j x => hH.bslBd w j x
  locl := fun w w' ρ ρ' η => hH.locl w w' ρ ρ' η
  pcent := hH.pcent
  r19 := by
    intro b₀ hb₀
    refine ⟨integrable_const (bareE P Qd n T t (fun w _ => Real.exp (K.c19 b₀ *
      winSumW t b₀ (fun s' m' => 𝓜.Wenv w s' m')))), ?_⟩
    show ∫ _ : 𝓜.ΦHid, bareE P Qd n T t (fun w _ => Real.exp (K.c19 b₀ *
        winSumW t b₀ (fun s' m' => 𝓜.Wenv w s' m'))) ∂𝓜.μΦ ≤ _
    rw [integral_const]
    simp only [probReal_univ, one_smul]
    exact hH.r19 b₀ hb₀
  b26 := by
    refine ⟨integrable_const (bareE P Qd n T t (fun w _ => Real.exp (K.c26 *
      bslSumW t (fun j x => 𝓜.Bsl w j x)))), ?_⟩
    show ∫ _ : 𝓜.ΦHid, bareE P Qd n T t (fun w _ => Real.exp (K.c26 *
        bslSumW t (fun j x => 𝓜.Bsl w j x))) ∂𝓜.μΦ ≤ _
    rw [integral_const]
    simp only [probReal_univ, one_smul]
    exact hH.b26
  r10 := hH.r10
  hitsucc := hH.hitsucc
  realSD := hH.realSD
  realQ := hH.realQ
  oth := hH.oth
  qdeg := hH.qdeg
  normQ := hH.normQ
  meas := ⟨hH.meas.1, hH.meas.2.1, hH.meas.2.2.1, hH.meas.2.2.2.1, hH.meas.2.2.2.2.1,
    hH.meas.2.2.2.2.2, fun _ _ _ => measurable_const, fun _ _ _ => measurable_const⟩

/-- **v1 ⇒ v2**: the v1 readout hypothesis implies the v2 one, for every admissibility clause. -/
theorem readoutHyp2On_of_readoutHyp (d : ℕ) (hd : 2 ≤ d) {m : ℕ} (Qd : Quadrature d m) (R : ℕ)
    (Adm : ℕ → ℕ → Prop) (h : ReadoutHyp d hd Qd R) : ReadoutHyp2On d hd Qd R Adm := by
  obtain ⟨rb₀, hrb⟩ := h
  refine ⟨rb₀, fun rb hrb' => ?_⟩
  obtain ⟨bexp₀, hb⟩ := hrb rb hrb'
  refine ⟨bexp₀, fun bexp hbexp ε hε => ?_⟩
  obtain ⟨K, hK, hmod⟩ := hb bexp hbexp ε hε
  refine ⟨K, hK, fun ξ κ c B CH CQ Ccap r₁ hadm V _ _ P Dp n t s T hs0 hs1 hn _ hD hT => ?_⟩
  obtain ⟨𝓜, hH⟩ := hmod ξ κ c B CH CQ Ccap r₁ hadm V P Dp n t s T hs0 hs1 hn hD hT
  exact ⟨RDModel2.ofV1 𝓜, rdHyps2_ofV1 hd hH⟩

/-- The paired form: `V6ReadoutHyp ⇒ V6ReadoutHyp2On … Adm`. -/
theorem v6ReadoutHyp2On_of_v6ReadoutHyp (d : ℕ) (hd : 2 ≤ d) {m : ℕ} (Qd : Quadrature d m)
    (Adm : ℕ → ℕ → Prop) (h : V6ReadoutHyp d hd Qd) : V6ReadoutHyp2On d hd Qd Adm := by
  obtain ⟨cZ, CZ, hcZ, h⟩ := h
  exact ⟨cZ, CZ, hcZ, fun δ hδ => (h δ hδ).imp fun R hR =>
    ⟨hR.1, readoutHyp2On_of_readoutHyp d hd Qd R Adm hR.2⟩⟩

end OfV1

end CritFPTAS.AH
