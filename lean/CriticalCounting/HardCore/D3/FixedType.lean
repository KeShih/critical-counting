import CriticalCounting.HardCore.Forecast.PrefixDensityTelescope
import CriticalCounting.HardCore.Forecast.PrefixReversal
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# (U19) by the prefix-density route: the integrated fixed-type bound (D)

Paper (App. D.3, lines ~1428–1452):

> For a run ending at σ₀ put Q_t = E_t Σ_{s=t}^{σ₀−1} (M_t + M_s)^{r−2} b_s² conditional on the
> prefix before the current slot, and zero if M_t = 0. Except on probability e^{−AL},
>   (Σ_{t<σ₀} b_t)² ≤ p Σ_{t<σ₀} M_t^{2−r} Q_t + e^{−AL}.                            (U19)
> … Centered corrected increments have norm O(M_t) … bound squared centered sums by
> p Σ M_t² + e^{−AL} off negligible mass. This also pays telescope endpoints. Use Cauchy over runs.

and (U20) (line ~1455):

> The probability of the local-source stop is at most τ^{−1}(R+1)H_{pt}, H_{pt} = G_{V_0,≤2W+R}(a_t, v).

The refereed Dot note `D3-prefix-density` replaces the pathwise (U19) and the centered-sum
paragraph, after integrating against the fresh-word law, by (A) (centered increments,
`PrefixDensity.stopped_telescope`) and (C) (predicted absolute drift,
`PrefixDensity.Reversal.prefix_reversal`), and combines them into the fixed-type bound

>   ∫‖Z_{pχ}u‖² dν ≤ p(L)[e^{−AL} + ∫Σ_t M_t² dν + ∫Σ_{t ordinary} M_t^{2−r} Q_t dν].   (D)

Main results.
* `norm_add3_sq`: `‖a+b+c‖² ≤ 3(‖a‖²+‖b‖²+‖c‖²)`.
* `fixed_type`: **(A) + (C) ⇒ (D)** in the abstract trajectory setting of the PrefixDensity
  modules (finite trajectory space `Ω`, raw law `P`, fresh sublaw `ν ≤ K P`, history maps `h t`):
  if on the good set `G` the complete response decomposes as
  `Y = Σ_t 1_{t<τ} X_t + Σ_s W_s + Cor` with `X_t` raw-centred, `‖X_t‖ ≤ m_t`, `‖W_s‖ ≤ b_s`
  and `‖Cor‖² ≤ C_cor Σ_t M_t²`, then `∫_G ‖Y‖² dν` is at most three times the sum of the
  right sides of (A), (C) and `C_cor ∫_G Σ_t M_t² dν`.
* `U19Pathwise`, `U20Source`: the paper's pathwise (U19) and (U20) as `Prop`s on the same
  abstract trajectory space (not proved; the integrated route above replaces (U19)).
* `u21_interface`: the scalar link from (U11) at floor `a = M_t`, (U20) and the split of
  `E‖Z_σ‖^r` by stop type to the per-launch term `M_t^{2−r}(H + E‖Tu‖^r) + E Σ I` of (U21).

Deviations. The physical identification (`X_t = g_t(J_t) − d^{−1}Σ_i g_t(i)`, `m_t = 2C_d M_t`,
`W_s` the slot means of the κ-corrected (U17) responses, `Cor` the telescope endpoints and
exceptional departures, the covering tests `A t s` and tags by run and dyadic bin) is not
formalized; neither is `L_t ≤ 3^{2−r} M_t^{2−r} Q_t` nor the mass of `Gᶜ`.

Review note (adversarial referee, 2026-12-13). `fixed_type` composes (A) and (C) into (D) on an
abstract trajectory space; `u21_interface` is scalar algebra. `U19Pathwise` is not faithful (free
weights `Wt` replace `(M_t+M_s)^{r−2}·1[t≤s<σ₀]`, and the sums run over `range N`, not `t < σ₀`);
`U19Pathwise` and `U20Source` are unused.
-/

noncomputable section

open Finset Real

namespace CriticalCounting.HardCore.D3

open CriticalCounting.PrefixDensity CriticalCounting.PrefixDensity.Reversal

section Norm

variable {E : Type*} [NormedAddCommGroup E]

theorem norm_add3_sq (a b c : E) : ‖a + b + c‖ ^ 2 ≤ 3 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2) := by
  have h1 : ‖a + b + c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ :=
    (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  have h0 : 0 ≤ ‖a + b + c‖ := norm_nonneg _
  have h2 := pow_le_pow_left₀ h0 h1 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖a‖ - ‖c‖)]

end Norm

variable {γ Ω κ E : Type*} [Fintype γ] [DecidableEq γ] [Fintype Ω] [Fintype κ] [DecidableEq κ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **(A) + (C) ⇒ (D)**, the integrated replacement of (U19) for one fixed type. -/
theorem fixed_type {η K : ℝ} {P ν : Ω → ℝ} (hη : 0 < η) (hP : ∀ i, 0 ≤ P i)
    (hν : ∀ i, 0 ≤ ν i) (hK : 0 ≤ K) (hdom : ∀ i, ν i ≤ K * P i)
    (N : ℕ) (h : ℕ → Ω → κ)
    -- centered increments, (A)
    (τ : Ω → ℕ) (X : ℕ → Ω → E) (m : ℕ → Ω → ℝ)
    (href1 : ∀ t < N, Known (h (t + 1)) (h t))
    (hstop : ∀ t < N, ∀ i j, h t i = h t j → (t < τ i ↔ t < τ j))
    (hX : ∀ t < N, Known (h (t + 1)) (X t))
    (hm : ∀ t < N, Known (h t) (m t))
    (hc : ∀ t < N, ∀ w, t < τ w → ∑ i ∈ block (h t) (h t w), P i • X t i = 0)
    (hbX : ∀ t < N, ∀ i, t < τ i → ‖X t i‖ ≤ m t i)
    -- predicted absolute drift, (C)
    (A : ℕ → ℕ → Ω → ℝ) (b : ℕ → Ω → ℝ) (G : Finset Ω) (tag : Ω → ℕ → γ)
    (href : ∀ s < N, ∀ t ≤ s, Known (h s) (h t))
    (hA : ∀ t < N, ∀ s < N, Known (h s) (A t s))
    (hb : ∀ s < N, Known (h s) (b s))
    (hA0 : ∀ t < N, ∀ s < N, ∀ i, 0 ≤ A t s i)
    (hcausal : ∀ t < N, ∀ s < t, ∀ i, A t s i = 0)
    (hcover : ∀ i ∈ G, ∀ s < N, ∀ t ≤ s, tag i t = tag i s → 1 ≤ A t s i)
    -- the decomposition of the complete response on the good set
    (Y : Ω → E) (Wm : ℕ → Ω → E) (Cor : Ω → E) (Mx : ℕ → Ω → ℝ) {Ccor : ℝ}
    (hY : ∀ i ∈ G, Y i = (∑ t ∈ range N, if t < τ i then X t i else 0) +
      (∑ s ∈ range N, Wm s i) + Cor i)
    (hW : ∀ i ∈ G, ∀ s < N, ‖Wm s i‖ ≤ b s i)
    (hCor : ∀ i ∈ G, ‖Cor i‖ ^ 2 ≤ Ccor * ∑ t ∈ range N, Mx t i ^ 2) :
    ∑ i ∈ G, ν i * ‖Y i‖ ^ 2 ≤
      3 * ((2 + 16 * width η K) * ∑ t ∈ range N, ∑ i,
            (ν i + η * P i) * (if t < τ i then m t i else 0) ^ 2 +
        ((Fintype.card γ : ℝ) * (log (η + (N : ℝ) * K) - log η)) *
          (η * (∑ s ∈ range N, ∑ i, P i * b s i ^ 2) +
           ∑ t ∈ range N, ∑ i, ν i *
              predict P (h t) (fun j => ∑ s ∈ range N, A t s j * b s j ^ 2) i) +
        Ccor * ∑ i ∈ G, ν i * ∑ t ∈ range N, Mx t i ^ 2) := by
  set SX : Ω → E := fun i => ∑ t ∈ range N, if t < τ i then X t i else 0
  have hAbound := stopped_telescope hη hP hν hK hdom N h τ X m href1 hstop hX hm hc hbX
  have hCbound := prefix_reversal hη hP hν hK hdom N h A b G tag href hA hb hA0 hcausal hcover
  have hpt (i : Ω) (hi : i ∈ G) : ν i * ‖Y i‖ ^ 2 ≤
      3 * (ν i * ‖SX i‖ ^ 2 + ν i * (∑ s ∈ range N, b s i) ^ 2 +
        Ccor * (ν i * ∑ t ∈ range N, Mx t i ^ 2)) := by
    rw [hY i hi]
    have h3 := norm_add3_sq (SX i) (∑ s ∈ range N, Wm s i) (Cor i)
    have hWs : ‖∑ s ∈ range N, Wm s i‖ ≤ ∑ s ∈ range N, b s i :=
      (norm_sum_le _ _).trans (sum_le_sum fun s hs => hW i hi s (mem_range.mp hs))
    have hWs2 : ‖∑ s ∈ range N, Wm s i‖ ^ 2 ≤ (∑ s ∈ range N, b s i) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hWs 2
    have h4 := mul_le_mul_of_nonneg_left h3 (hν i)
    have h5 := mul_le_mul_of_nonneg_left hWs2 (hν i)
    have h6 := mul_le_mul_of_nonneg_left (hCor i hi) (hν i)
    nlinarith
  have hXG : ∑ i ∈ G, ν i * ‖SX i‖ ^ 2 ≤ ∑ i, ν i * ‖SX i‖ ^ 2 :=
    sum_le_sum_of_subset_of_nonneg (subset_univ G) fun i _ _ =>
      mul_nonneg (hν i) (sq_nonneg _)
  calc ∑ i ∈ G, ν i * ‖Y i‖ ^ 2
      ≤ ∑ i ∈ G, 3 * (ν i * ‖SX i‖ ^ 2 + ν i * (∑ s ∈ range N, b s i) ^ 2 +
          Ccor * (ν i * ∑ t ∈ range N, Mx t i ^ 2)) := sum_le_sum hpt
    _ = 3 * (∑ i ∈ G, ν i * ‖SX i‖ ^ 2 + ∑ i ∈ G, ν i * (∑ s ∈ range N, b s i) ^ 2 +
          Ccor * ∑ i ∈ G, ν i * ∑ t ∈ range N, Mx t i ^ 2) := by
        rw [← mul_sum, sum_add_distrib, sum_add_distrib, ← mul_sum]
    _ ≤ _ := by
        have := hXG.trans hAbound
        linarith

section Props

variable (P ν : Ω → ℝ)

/-- **(U19)**, pathwise, for one fixed type: off a set of `ν`-mass at most `δ`
(`δ = e^{−AL}`), `(Σ_{t<σ₀} b_t)² ≤ p Σ_t M_t^{2−r} Q_t + δ`, with `Q_t` the raw prediction
on the prefix atom of the future weighted squares (zero when `M_t = 0`). -/
def U19Pathwise [DecidableEq Ω] (N : ℕ) (h : ℕ → Ω → κ) (b Mx : ℕ → Ω → ℝ) (Wt : ℕ → ℕ → Ω → ℝ)
    (r p δ : ℝ) : Prop :=
  ∃ G : Finset Ω, ∑ i ∈ univ \ G, ν i ≤ δ ∧
    ∀ i ∈ G, (∑ t ∈ range N, b t i) ^ 2 ≤
      p * ∑ t ∈ range N, (if Mx t i = 0 then 0 else
        Mx t i ^ (2 - r) * predict P (h t) (fun j => ∑ s ∈ range N, Wt t s j * b s j ^ 2) i) + δ

/-- **(U20)**: under the independent reroll from an ordinary launch (finite law `pr` on
continuations), the probability of the local-source stop is at most `τ^{−1}(R+1)H`. -/
def U20Source {Γ : Type*} [Fintype Γ] (pr : Γ → ℝ) (sourceStop : Γ → Prop)
    [DecidablePred sourceStop] (τ : ℝ) (R : ℕ) (H : ℝ) : Prop :=
  ∑ g ∈ univ.filter sourceStop, pr g ≤ τ⁻¹ * ((R : ℝ) + 1) * H

end Props

section Interface

/-- **The (U11)/(U20) link of (U21)** (the "remaining interface" of the Dot note
`D3-prefix-density`): at a launch with `M_t > 0`, (U11) at the fixed floor `a = M_t`
(`Q ≤ p₁₁(E‖Z_σ‖^r + M_t^{r−2} E Σ I)`, using `b_s² ≤ 2(e_s² + D_s²)` inside `p₁₁`), the split of
`E‖Z_σ‖^r` by stop type (fixed failure 0, source/frontier bounded response `C_M^r`, ordinary
terminal `E‖Tu‖^r`) and (U20) give
`M_t^{2−r} Q_t ≤ p₁₁[M_t^{2−r}(C_M^r τ^{−1}(R+1)H + E‖Tu‖^r) + M_t^{2−r} C_M^r δ_g + E Σ I]`;
here `M_t^{2−r} a^{r−2} = 1`. -/
theorem u21_interface {Mt r Q p11 Er EI CMr Psrc δg ET τ H : ℝ} {R : ℕ}
    (hMt : 0 < Mt) (hp : 0 ≤ p11) (hCM : 0 ≤ CMr)
    (hU11 : Q ≤ p11 * (Er + Mt ^ (r - 2) * EI))
    (hsplit : Er ≤ CMr * Psrc + CMr * δg + ET)
    (hU20 : Psrc ≤ τ⁻¹ * ((R : ℝ) + 1) * H) :
    Mt ^ (2 - r) * Q ≤
      p11 * (Mt ^ (2 - r) * (CMr * (τ⁻¹ * ((R : ℝ) + 1) * H) + ET) +
        Mt ^ (2 - r) * (CMr * δg) + EI) := by
  have hpos : 0 < Mt ^ (2 - r) := rpow_pos_of_pos hMt _
  have hone : Mt ^ (2 - r) * Mt ^ (r - 2) = 1 := by
    rw [← rpow_add hMt]; simp
  have h1 := mul_le_mul_of_nonneg_left hU11 hpos.le
  have h2 : Er ≤ CMr * (τ⁻¹ * ((R : ℝ) + 1) * H) + CMr * δg + ET :=
    hsplit.trans (by have := mul_le_mul_of_nonneg_left hU20 hCM; linarith)
  have h3 := mul_le_mul_of_nonneg_left h2 hpos.le
  calc Mt ^ (2 - r) * Q ≤ Mt ^ (2 - r) * (p11 * (Er + Mt ^ (r - 2) * EI)) := h1
    _ = p11 * (Mt ^ (2 - r) * Er + (Mt ^ (2 - r) * Mt ^ (r - 2)) * EI) := by ring
    _ ≤ _ := by
        rw [hone, one_mul]
        refine mul_le_mul_of_nonneg_left ?_ hp
        nlinarith

end Interface

end CriticalCounting.HardCore.D3
