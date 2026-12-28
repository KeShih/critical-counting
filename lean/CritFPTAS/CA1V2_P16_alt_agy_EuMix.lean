import CritFPTAS.CA1V2_P16_alt_agy_SiteGas
import CritFPTAS.CA1V2_P16_alt_agy_Units
import CritFPTAS.SCStopsFinal

/-!
# CA-1 v2, P16 (`altAgy`). Mixing Exponentially Paid Units & Span-Discounted `hiSq` Combinators

Provides clean, D0-preserving combinators for enlarging `Predict.Units` without modifying `D0.u7`
or `D0.b26`:

1. **Jensen + Cauchy–Schwarz mixing (`sum_exp_mix_le`, `mixUnits`, `mixUnits_nonneg`,
   `mixUnits_paid`)**: given any `f₁ : Predict.Units` paid at `D0.u7`'s exact `(cU₀, CU₀)` and
   any nonnegative `f₂ : Predict.Units` satisfying an exponential moment bound at ANY positive
   constants `(c₂, C₂)`, the linear combination
   `mixUnits c₂ C₂ f₁ f₂ = (1 / 2) * f₁ + mixCoeff c₂ C₂ * f₂`
   satisfies `Predict.Nonneg` AND `Predict.Paid` at `D0.u7`'s exact `(cU₀, CU₀)` while dominating
   both `f₁ ≤ 2 * mixUnits` and `f₂ ≤ (mixCoeff c₂ C₂)⁻¹ * mixUnits` (and `scoreEOf` monotonicity).
2. **Span-discounted family aggregation (`hiSq_family_exp_moment`)**: lifts per-family exponential
   moment bounds on `hiSq` (from `SCStops.Sys.u3_high`) across all `(len, off)` families with
   `exp(-δ' * len)` span discount via `SCStops.Sys.u7_moment` (no `U1Diff` / `K6Bd` / `U6Diff`
   needed!).
3. **Deterministic `(U3)` low-term domination (`aux_dlo_sq_sum_le_Z`)**: bounds the deterministic
   low-depth `F_i < N_g` sum on `D6.auxiliary` via `SCStops.Sys.u3_low` + `D0.count5`.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.altAgy

open Finset MeasureTheory AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words Predict P16
open CritFPTAS.CA1V2J.P16.altAgy.W2

set_option maxHeartbeats 800000
set_option maxRecDepth 4096

/-! ## 1. Finite-measure Jensen + Cauchy–Schwarz mixing at exact `D0.u7` constants -/

section MixPaid

variable {d m : ℕ} (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε)

/-- Positive exponential-moment rate `cU₀` exported by `D0.u7 hd ε h`. -/
def u7_cU : ℝ := (D0.u7 hd ε h).choose

/-- Positive exponential-moment constant `CU₀` exported by `D0.u7 hd ε h`. -/
def u7_CU : ℝ := (D0.u7 hd ε h).choose_spec.choose

lemma u7_cU_pos : 0 < u7_cU hd ε h :=
  (D0.u7 hd ε h).choose_spec.choose_spec.choose_spec.choose_spec.1

lemma u7_CU_pos : 0 < u7_CU hd ε h :=
  (D0.u7 hd ε h).choose_spec.choose_spec.choose_spec.choose_spec.2.1

/-- Core finite-measure Jensen + Cauchy–Schwarz mixing inequality:
preserves exact `(c₁, C₁)` exponential moment when mixing in any `(c₂, C₂)` paid term. -/
theorem sum_exp_mix_le {Ω : Type*} [Fintype Ω] (μ : Ω → ℝ)
    (hμ : ∀ s, 0 ≤ μ s) (hμ1 : ∑ s, μ s ≤ 1)
    {X c₁ C₁ c₂ C₂ : ℝ} (hX : 0 ≤ X) (hc₁ : 0 < c₁) (hC₁ : 0 < C₁)
    (_hc₂ : 0 < c₂) (hC₂ : 0 ≤ C₂)
    (f₁ f₂ : Ω → ℝ)
    (h₁ : ∑ s, μ s * Real.exp (c₁ * f₁ s) ≤ Real.exp (C₁ * X))
    (h₂ : ∑ s, μ s * Real.exp (c₂ * f₂ s) ≤ Real.exp (C₂ * X)) :
    let r := min (1 : ℝ) (C₁ / (C₂ + 1))
    let α := r * c₂ / (2 * c₁)
    ∑ s, μ s * Real.exp (c₁ * ((1 / 2 : ℝ) * f₁ s + α * f₂ s)) ≤ Real.exp (C₁ * X) := by
  dsimp only
  set r : ℝ := min (1 : ℝ) (C₁ / (C₂ + 1))
  set α : ℝ := r * c₂ / (2 * c₁)
  have hr0 : 0 ≤ r := le_min zero_le_one (div_nonneg hC₁.le (by linarith))
  have hr1 : r ≤ 1 := min_le_left _ _
  have hrC : r * C₂ ≤ C₁ := by
    have hle : r ≤ C₁ / (C₂ + 1) := min_le_right _ _
    have hmul : r * (C₂ + 1) ≤ C₁ := (le_div_iff₀ (by linarith)).mp hle
    nlinarith
  have hrate : ∑ s, μ s * Real.exp (r * (c₂ * f₂ s)) ≤ Real.exp (r * (C₂ * X)) :=
    Probe2A5.sum_exp_rate_le μ hμ hμ1 (fun s => c₂ * f₂ s) hr0 hr1 h₂
  -- Rewrite LHS as inner product of square roots and apply Cauchy–Schwarz
  have hsplit : ∀ s, μ s * Real.exp (c₁ * ((1 / 2 : ℝ) * f₁ s + α * f₂ s)) =
      (Real.sqrt (μ s) * Real.exp (c₁ * f₁ s / 2)) *
        (Real.sqrt (μ s) * Real.exp (r * (c₂ * f₂ s) / 2)) := by
    intro s
    have harg : c₁ * ((1 / 2 : ℝ) * f₁ s + α * f₂ s) =
        c₁ * f₁ s / 2 + r * (c₂ * f₂ s) / 2 := by
      dsimp only [α]; field_simp [hc₁.ne']
    rw [harg, Real.exp_add]
    have hsq : Real.sqrt (μ s) * Real.sqrt (μ s) = μ s := Real.mul_self_sqrt (hμ s)
    calc μ s * (Real.exp (c₁ * f₁ s / 2) * Real.exp (r * (c₂ * f₂ s) / 2))
        = (Real.sqrt (μ s) * Real.sqrt (μ s)) *
            (Real.exp (c₁ * f₁ s / 2) * Real.exp (r * (c₂ * f₂ s) / 2)) := by rw [hsq]
      _ = _ := by ring
  have hsq1 : ∑ s, (Real.sqrt (μ s) * Real.exp (c₁ * f₁ s / 2)) ^ 2 =
      ∑ s, μ s * Real.exp (c₁ * f₁ s) := by
    refine sum_congr rfl fun s _ => ?_
    rw [mul_pow, Real.sq_sqrt (hμ s), sq, ← Real.exp_add]
    congr 2; ring
  have hsq2 : ∑ s, (Real.sqrt (μ s) * Real.exp (r * (c₂ * f₂ s) / 2)) ^ 2 =
      ∑ s, μ s * Real.exp (r * (c₂ * f₂ s)) := by
    refine sum_congr rfl fun s _ => ?_
    rw [mul_pow, Real.sq_sqrt (hμ s), sq, ← Real.exp_add]
    congr 2; ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset Ω)
    (fun s => Real.sqrt (μ s) * Real.exp (c₁ * f₁ s / 2))
    (fun s => Real.sqrt (μ s) * Real.exp (r * (c₂ * f₂ s) / 2))
  simp_rw [← hsplit] at hcs
  rw [hsq1, hsq2] at hcs
  have hprod : (∑ s, μ s * Real.exp (c₁ * f₁ s)) * (∑ s, μ s * Real.exp (r * (c₂ * f₂ s))) ≤
      (Real.exp (C₁ * X)) ^ 2 := by
    have h1nn : 0 ≤ ∑ s, μ s * Real.exp (c₁ * f₁ s) :=
      sum_nonneg fun s _ => mul_nonneg (hμ s) (Real.exp_pos _).le
    have h2nn : 0 ≤ ∑ s, μ s * Real.exp (r * (c₂ * f₂ s)) :=
      sum_nonneg fun s _ => mul_nonneg (hμ s) (Real.exp_pos _).le
    calc (∑ s, μ s * Real.exp (c₁ * f₁ s)) * (∑ s, μ s * Real.exp (r * (c₂ * f₂ s)))
        ≤ Real.exp (C₁ * X) * Real.exp (r * (C₂ * X)) :=
          mul_le_mul h₁ hrate h2nn (Real.exp_pos _).le
      _ = Real.exp ((C₁ + r * C₂) * X) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp ((C₁ + C₁) * X) := Real.exp_le_exp.mpr (by nlinarith)
      _ = (Real.exp (C₁ * X)) ^ 2 := by rw [sq, ← Real.exp_add]; congr 1; ring
  exact le_of_sq_le_sq (hcs.trans hprod) (Real.exp_pos _).le

/-- Positive mixing coefficient `α = min(1, CU₀ / (C₂ + 1)) * c₂ / (2 * cU₀)`. -/
def mixCoeff (c₂ C₂ : ℝ) : ℝ :=
  min (1 : ℝ) (u7_CU hd ε h / (C₂ + 1)) * c₂ / (2 * u7_cU hd ε h)

lemma mixCoeff_pos {c₂ C₂ : ℝ} (hc₂ : 0 < c₂) (hC₂ : 0 ≤ C₂) :
    0 < mixCoeff hd ε h c₂ C₂ := by
  have hcU := u7_cU_pos hd ε h
  have hCU := u7_CU_pos hd ε h
  have hr : 0 < min (1 : ℝ) (u7_CU hd ε h / (C₂ + 1)) := lt_min one_pos (div_pos hCU (by linarith))
  unfold mixCoeff
  positivity

/-- Mixed `Predict.Units`: `(1 / 2) * f₁ + mixCoeff c₂ C₂ * f₂`. -/
def mixUnits (Q : Quadrature d m) (p : Par) (x : Instc d) (c₂ C₂ : ℝ)
    (f₁ f₂ : Predict.Units hd Q ε h p x) : Predict.Units hd Q ε h p x :=
  fun w a q => (1 / 2 : ℝ) * f₁ w a q + mixCoeff hd ε h c₂ C₂ * f₂ w a q

lemma mixUnits_nonneg (Q : Quadrature d m) (p : Par) (x : Instc d)
    {c₂ C₂ : ℝ} (hc₂ : 0 < c₂) (hC₂ : 0 ≤ C₂)
    {f₁ f₂ : Predict.Units hd Q ε h p x}
    (hf₁ : Predict.Nonneg hd Q ε h p x f₁) (hf₂ : Predict.Nonneg hd Q ε h p x f₂) :
    Predict.Nonneg hd Q ε h p x (mixUnits hd ε h Q p x c₂ C₂ f₁ f₂) := fun w a q =>
  add_nonneg (mul_nonneg (by norm_num) (hf₁ w a q))
    (mul_nonneg (mixCoeff_pos hd ε h hc₂ hC₂).le (hf₂ w a q))

lemma mixUnits_ge_left (Q : Quadrature d m) (p : Par) (x : Instc d)
    {c₂ C₂ : ℝ} (hc₂ : 0 < c₂) (hC₂ : 0 ≤ C₂)
    {f₁ f₂ : Predict.Units hd Q ε h p x}
    (hf₂ : Predict.Nonneg hd Q ε h p x f₂) (w : Word d x.t) (a : D7.Cover (plan hd Q ε h) p x)
    (q : Score.View hd Q ε h p x) :
    f₁ w a q ≤ 2 * mixUnits hd ε h Q p x c₂ C₂ f₁ f₂ w a q := by
  unfold mixUnits
  have h2 := mul_nonneg (mixCoeff_pos hd ε h hc₂ hC₂).le (hf₂ w a q)
  linarith

lemma mixUnits_ge_right (Q : Quadrature d m) (p : Par) (x : Instc d)
    {c₂ C₂ : ℝ} (hc₂ : 0 < c₂) (hC₂ : 0 ≤ C₂)
    {f₁ f₂ : Predict.Units hd Q ε h p x}
    (hf₁ : Predict.Nonneg hd Q ε h p x f₁) (w : Word d x.t) (a : D7.Cover (plan hd Q ε h) p x)
    (q : Score.View hd Q ε h p x) :
    f₂ w a q ≤ (mixCoeff hd ε h c₂ C₂)⁻¹ * mixUnits hd ε h Q p x c₂ C₂ f₁ f₂ w a q := by
  have hα := mixCoeff_pos hd ε h hc₂ hC₂
  have h1 : 0 ≤ (1 / 2 : ℝ) * f₁ w a q := mul_nonneg (by norm_num) (hf₁ w a q)
  unfold mixUnits
  rw [mul_add, inv_mul_cancel_left₀ hα.ne']
  linarith [mul_nonneg (inv_nonneg.mpr hα.le) h1]

/-- **`mixUnits` preserves `Predict.Paid` at `D0.u7`'s exact `(cU₀, CU₀)`**. -/
theorem mixUnits_paid (Q : Quadrature d m) (p : Par) (x : Instc d)
    {c₂ C₂ : ℝ} (hc₂ : 0 < c₂) (hC₂ : 0 ≤ C₂)
    {f₁ f₂ : Predict.Units hd Q ε h p x}
    (hp₁ : Predict.Paid hd Q ε h p x f₁)
    (hp₂ : ∀ w, (x.P.bareRun w).isSome → ∀ τ a,
      ∑ s, SCB26.jointLaw2 (D6.Grid (plan hd Q ε h) p x) (D7.PS x)
          (D6.hidden x (plan hd Q ε h) p).toV2 τ s *
          Real.exp (c₂ * Predict.pay hd Q ε h p x f₂ w s τ a) ≤
        Real.exp (C₂ * (Probe2A5.zWord x.P (D0.path hd ε) w + Probe2A5.biasBare x.P w))) :
    Predict.Paid hd Q ε h p x (mixUnits hd ε h Q p x c₂ C₂ f₁ f₂) := by
  intro w hw τ a
  have hμ := (SCB26.N.jointLaw2_facts hd x.V (D6.Grid (plan hd Q ε h) p x) (D7.PS x)
    (D6.hidden x (plan hd Q ε h) p).toV2 τ).1
  have hX : 0 ≤ Probe2A5.zWord x.P (D0.path hd ε) w + Probe2A5.biasBare x.P w :=
    add_nonneg (Score.z_nonneg hd ε x w) (Probe2A5.biasBare_nonneg x.P w)
  exact sum_exp_mix_le _ hμ.1 hμ.2.le hX (u7_cU_pos hd ε h) (u7_CU_pos hd ε h) hc₂ hC₂
    (fun s => Predict.pay hd Q ε h p x f₁ w s τ a)
    (fun s => Predict.pay hd Q ε h p x f₂ w s τ a)
    (hp₁ w hw τ a) (hp₂ w hw τ a)

/-- `scoreEOf` monotonicity under pointwise domination `f₁ ≤ c * f₂` (`1 ≤ c`). -/
theorem scoreEOf_mono (Q : Quadrature d m) (p : Par) (x : Instc d)
    {f₁ f₂ : Predict.Units hd Q ε h p x} {c : ℝ} (hc : 1 ≤ c)
    (hdom : ∀ w a q, f₁ w a q ≤ c * f₂ w a q)
    (w : Word d x.t) (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x) :
    scoreEOf hd Q ε h p x f₁ w η a ≤ c * scoreEOf hd Q ε h p x f₂ w η a := by
  unfold scoreEOf SCB25.scoreB26 Predict.pay
  have hob : 0 ≤ D0.obstacle hd ε * (1 + SCB26.rObs x.P x.t w) := by
    have h1 : (1 : ℝ) ≤ D0.obstacle hd ε := by
      unfold D0.obstacle; linarith [Nat.cast_nonneg (α := ℝ) (D0.padding hd ε)]
    have h2 : 0 ≤ SCB26.rObs x.P x.t w := ((SCB26.target_rObs hd).2 x.V x.P x.t).1 w
    positivity
  have h1 := hdom w a (Score.view hd Q ε h p x η)
  change f₁ w a (Score.view hd Q ε h p x η) + D0.obstacle hd ε * (1 + SCB26.rObs x.P x.t w) ≤
    c * (f₂ w a (Score.view hd Q ε h p x η) + D0.obstacle hd ε * (1 + SCB26.rObs x.P x.t w))
  nlinarith

/-- Any nonnegative unit is dominated pointwise by `scoreEOf` itself. -/
theorem units_le_scoreEOf (Q : Quadrature d m) (p : Par) (x : Instc d)
    (f : Predict.Units hd Q ε h p x)
    (w : Word d x.t) (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x) :
    f w a (Score.view hd Q ε h p x η) ≤ scoreEOf hd Q ε h p x f w η a := by
  unfold scoreEOf SCB25.scoreB26 Predict.pay
  have h1 : (1 : ℝ) ≤ D0.obstacle hd ε := by
    unfold D0.obstacle; linarith [Nat.cast_nonneg (α := ℝ) (D0.padding hd ε)]
  have h2 : 0 ≤ SCB26.rObs x.P x.t w := ((SCB26.target_rObs hd).2 x.V x.P x.t).1 w
  change f w a (Score.view hd Q ε h p x η) ≤
    f w a (Score.view hd Q ε h p x η) + D0.obstacle hd ε * (1 + SCB26.rObs x.P x.t w)
  nlinarith

/-- `scoreEOf` of `mixUnits` dominates `scoreEOf f₁` up to factor `2`. -/
theorem scoreEOf_mix_ge_left (Q : Quadrature d m) (p : Par) (x : Instc d)
    {c₂ C₂ : ℝ} (hc₂ : 0 < c₂) (hC₂ : 0 ≤ C₂)
    {f₁ f₂ : Predict.Units hd Q ε h p x} (hf₂ : Predict.Nonneg hd Q ε h p x f₂)
    (w : Word d x.t) (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x) :
    scoreEOf hd Q ε h p x f₁ w η a ≤
      2 * scoreEOf hd Q ε h p x (mixUnits hd ε h Q p x c₂ C₂ f₁ f₂) w η a :=
  scoreEOf_mono hd ε h Q p x (by norm_num) (mixUnits_ge_left hd ε h Q p x hc₂ hC₂ hf₂) w η a

/-- `scoreEOf` of `mixUnits` dominates `f₂` pointwise up to `(mixCoeff c₂ C₂)⁻¹`. -/
theorem units_right_le_scoreEOf_mix (Q : Quadrature d m) (p : Par) (x : Instc d)
    {c₂ C₂ : ℝ} (hc₂ : 0 < c₂) (hC₂ : 0 ≤ C₂)
    {f₁ f₂ : Predict.Units hd Q ε h p x} (hf₁ : Predict.Nonneg hd Q ε h p x f₁)
    (w : Word d x.t) (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x) :
    f₂ w a (Score.view hd Q ε h p x η) ≤
      (mixCoeff hd ε h c₂ C₂)⁻¹ *
        scoreEOf hd Q ε h p x (mixUnits hd ε h Q p x c₂ C₂ f₁ f₂) w η a := by
  have h1 := mixUnits_ge_right hd ε h Q p x hc₂ hC₂ (f₂ := f₂) hf₁ w a (Score.view hd Q ε h p x η)
  have h2 := units_le_scoreEOf hd ε h Q p x (mixUnits hd ε h Q p x c₂ C₂ f₁ f₂) w η a
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr (mixCoeff_pos hd ε h hc₂ hC₂).le))

end MixPaid

/-! ## 2. Span-discounted `hiSq` aggregation via `SCStops.Sys.u3_high` + `u7_moment` -/

section HiSqAgg

/-- Lifts `SCStops.u3mom` (`dlo²` + `hiSq`) across all `k : K` families with `OffCount c0` and
span discount `exp(-δ' * spanK k)` into a single exponential moment bound using
`SCStops.Sys.u7_moment` (requires NO `U1Diff`, `K6Bd`, `U6Diff`, `N9pIface`, `N17Iface`, or `Z2Iface`). -/
theorem dsc_span_exp_moment (d CB M Nst c0 : ℕ) (β κ κ₁ Cobs Cg bp C5 C15 κN δ' : ℝ)
    (hM : 1 ≤ M) (hβ : 0 ≤ β) (hκ : 0 < κ) (hκκ : 2 * κ < κ₁) (hκ₁N : κ₁ < κN / 4)
    (hCg : 0 ≤ Cg) (hMCg : 4 * Cg ≤ M * κN) (hCobs : 0 ≤ Cobs) (hbp : bp * M < β)
    (hC5 : 0 ≤ C5) (hC15 : 0 ≤ C15) (hδ' : 0 < δ') :
    ∃ cU CU : ℝ, 0 < cU ∧ 0 ≤ CU ∧
      ∀ {Ω ι Λ Y Ex P K : Type} [Fintype Ω] [Fintype ι] [Fintype Λ] [Fintype Ex] [Nonempty Ex]
        [Fintype K] [DecidableEq K] (μ : Ω → ℝ) (X : SCStops.Sys Ω ι Λ Y Ex P K) (Z : ℝ),
        SCStops.IsProb μ → 0 ≤ Z → X.OffCount c0 → X.TUnit → X.ObsCard Cobs Cg →
        (∀ k, X.FCount (univ.filter fun i => X.win i = k) bp C5 Z) →
        (∀ k, X.N15Iface M Nst (univ.filter fun i => X.win i = k) X.obs μ C15 Cg κN Z) →
        ∑ σ, μ σ * Real.exp (cU *
            ∑ i, Real.exp (-(δ' * (X.spanK (X.win i) : ℝ))) *
              X.dsc CB M Nst β κ κ₁ i σ ^ 2) ≤
          Real.exp (CU * Z) := by
  obtain ⟨c3, C3, hc3, hC3, hu3⟩ := SCStops.u3mom CB M Nst β κ κ₁ Cobs Cg bp C5 C15 κN
    hM hβ hκ hκκ hκ₁N hCg hMCg hCobs hbp hC5 hC15
  obtain ⟨cU, CU, hcU, hCU, hu7⟩ := SCStops.Sys.u7_moment
    c3 C3 1 0 1 0 0 0 0 δ' c0 hc3 hC3 one_pos le_rfl one_pos le_rfl le_rfl le_rfl le_rfl hδ'
  refine ⟨cU, CU, hcU, hCU, ?_⟩
  intro Ω ι Λ Y Ex P K _ _ _ _ _ _ _ μ X Z hμ hZ hoff hT hO hF hN15
  let X' : SCStops.Sys Ω ι Λ Y Ex P K :=
    { X with
      gaps := fun _ => ∅
      tr := fun _ _ _ => SCStops.pD d
      short := fun _ => false
      bstar := fun _ => 0
      extra := fun _ => 0 }
  have hdsc_eq : ∀ i σ, X'.dsc CB M Nst β κ κ₁ i σ = X.dsc CB M Nst β κ κ₁ i σ :=
    fun _ _ => rfl
  have hn17_zero : ∀ σ, X'.n17score d 0 0 σ = 0 := by
    intro σ
    unfold SCStops.Sys.n17score
    refine sum_eq_zero fun i _ => ?_
    have hBn : X'.Bn d i σ = 0 := by simp [SCStops.Sys.Bn, X']
    have hJn : X'.Jn d i σ = 0 := by simp [SCStops.Sys.Jn, X']
    have hdt : ∀ r, X'.dtr i r σ = 0 := fun r => by simp [SCStops.Sys.dtr, X']
    have hAn : ∀ r, X'.An i r σ = 0 := fun r => by simp [SCStops.Sys.An, hdt]
    have hEn : ∀ r, X'.En i r σ = 0 := fun r => by simp [SCStops.Sys.En, hdt]
    simp [hBn, hJn, hAn, hEn]
  have hu7_in : X'.U7In d μ 0 0 1 0 0 0 0 Z 0 := by
    refine ⟨?_, ?_, ?_⟩
    · unfold SCStops.Sys.N17Iface
      simp only [hn17_zero, mul_zero, Real.exp_zero, mul_one, hμ.2, zero_mul, le_refl]
    · intro k; simp [X']
    · intro k; simp [X']
  have hTsq0 : ∀ k, ∑ σ, μ σ * Real.exp (1 * ∑ i ∈ univ.filter (fun i => X'.win i = k),
      ∑ g ∈ X'.gaps i, X'.Tsq 0 i g σ) ≤ Real.exp (0 * Z) := by
    intro k
    simp only [X', sum_empty, sum_const_zero, mul_zero, zero_mul, Real.exp_zero, mul_one, hμ.2, le_refl]
  have hmain := hu7 μ X' d CB M Nst β κ κ₁ 0 0 0 0 Z 0 hμ hZ le_rfl le_rfl hoff
    (fun k => hu3 μ X' (univ.filter fun i => X'.win i = k) Z hμ hZ ⟨hT, hO, hF k, hN15 k⟩)
    hTsq0 hu7_in
  rw [add_zero] at hmain
  refine le_trans (sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (hμ.1 σ)) hmain
  refine mul_le_mul_of_nonneg_left ?_ hcU.le
  unfold SCStops.Sys.EU
  rw [hn17_zero, add_zero, add_zero]
  have hsum_eq : ∑ i, Real.exp (-(δ' * (X'.spanK (X'.win i) : ℝ))) *
        (X'.dsc CB M Nst β κ κ₁ i σ ^ 2 + ∑ g ∈ X'.gaps i, X'.Tsq 0 i g σ + X'.bstar i ^ 2 +
          X'.extra i ^ 2) =
      ∑ i, Real.exp (-(δ' * (X.spanK (X.win i) : ℝ))) * X.dsc CB M Nst β κ κ₁ i σ ^ 2 := by
    refine sum_congr rfl fun i _ => ?_
    simp [X', hdsc_eq]
  rw [hsum_eq]
  linarith

/-- Pointwise domination: `hiSq` and `dlo²` are each bounded by `dsc²` (since `1 ≤ cKap`). -/
lemma hiSq_le_dsc_sq {Ω ι Λ Y Ex P K : Type} [Fintype Ω] [Fintype Λ]
    (X : SCStops.Sys Ω ι Λ Y Ex P K) (CB M Nst : ℕ) {β κ κ₁ : ℝ} (h2κ : 2 * κ < κ₁)
    (i : ι) (σ : Ω) :
    X.hiSq CB M Nst κ₁ i σ ≤ X.dsc CB M Nst β κ κ₁ i σ ^ 2 := by
  have hdlo : 0 ≤ X.dlo CB M Nst β i := by unfold SCStops.Sys.dlo; positivity
  have hhi : 0 ≤ X.hiSq CB M Nst κ₁ i σ := X.hiSq_nonneg CB M Nst κ₁ i σ
  have hckap : 1 ≤ SCStops.cKap κ κ₁ := by
    unfold SCStops.cKap
    have h1 : Real.exp (-(κ₁ - 2 * κ)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have h0 : 0 < Real.exp (-(κ₁ - 2 * κ)) := Real.exp_pos _
    exact Real.one_le_sqrt.mpr ((le_div_iff₀ (by linarith)).mpr (by linarith))
  have hdhi : Real.sqrt (X.hiSq CB M Nst κ₁ i σ) ≤ X.dhi CB M Nst κ κ₁ i σ := by
    unfold SCStops.Sys.dhi
    exact le_mul_of_one_le_left (Real.sqrt_nonneg _) hckap
  have hsq : Real.sqrt (X.hiSq CB M Nst κ₁ i σ) ≤ X.dsc CB M Nst β κ κ₁ i σ := by
    unfold SCStops.Sys.dsc; linarith
  calc X.hiSq CB M Nst κ₁ i σ
      = Real.sqrt (X.hiSq CB M Nst κ₁ i σ) ^ 2 := (Real.sq_sqrt hhi).symm
    _ ≤ X.dsc CB M Nst β κ κ₁ i σ ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsq 2

lemma dlo_sq_le_dsc_sq {Ω ι Λ Y Ex P K : Type} [Fintype Λ]
    (X : SCStops.Sys Ω ι Λ Y Ex P K) (CB M Nst : ℕ) {β κ κ₁ : ℝ}
    (i : ι) (σ : Ω) :
    X.dlo CB M Nst β i ^ 2 ≤ X.dsc CB M Nst β κ κ₁ i σ ^ 2 := by
  have hdlo : 0 ≤ X.dlo CB M Nst β i := by unfold SCStops.Sys.dlo; positivity
  have hdhi : 0 ≤ X.dhi CB M Nst κ κ₁ i σ := by
    unfold SCStops.Sys.dhi SCStops.cKap
    exact mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hle : X.dlo CB M Nst β i ≤ X.dsc CB M Nst β κ κ₁ i σ := by
    unfold SCStops.Sys.dsc; linarith
  exact pow_le_pow_left₀ hdlo hle 2

end HiSqAgg

end CritFPTAS.CA1V2J.P16.altAgy
end
