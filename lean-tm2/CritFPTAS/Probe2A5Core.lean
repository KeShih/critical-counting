import CritFPTAS.SCProbDV
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Probe 2, track A5: the abstract (B26) deduction from (U7) and (Q1)

Probe file, **outside the root** (`CritFPTAS.lean` does not import it).  Report:
`formalization/reports/simplify/probe2/A5-lean.md`.  Inputs: the two independent derivations
`reports/simplify/probe2/A5-derivation-A.md` (§§7–11) and `-B.md` (§§6–10).

## The model (finite, fibrewise)

* `Ω` — the bare histories at a fixed length (finite); `wt ω ≥ 0` is the **original** mass of a
  bare-simple history (`combination.md:27`, "The left side here and below uses the original mass
  before the priority restriction"), `M ω ∈ [0,1]` the rounded mask `M_T` (`pivots.md:106`).
* `Sp` — the spin sample (finite); `μ ω σ` is its conditional law given the path (sub-probability
  weights).  In the source `σ ∼ μ_{G,λ_c}` independently of the path and of the status data
  (W-L §4.2; `projection.md:104, 175`), i.e. `μ ω = μ` — the general form costs nothing.
* The **status datum** `τ` (cube, promotion table, thresholds) is held fixed throughout; every
  theorem here is pointwise in `τ`, with constants chosen before `τ` (`levels.md:3`; repair R3).
* `Z ω ≥ 0` a (Q1) path cost, `Y ω ≥ 0` the bias charge `𝒴` (`static.md:7`).

## Named hypotheses (each one step of the source)

* **(U7)/(N17), conditional form (R3):** `Σ_σ μ ω σ e^{c₁ F ω σ} ≤ e^{C₁ (Z ω + Y ω)}` on the support
  (`stops.md:93`, "`log E_μ e^{cℰ} ≤ C(Z+𝒴)`"; `levels.md:249–251` for (N17)).
* **(Q1):** `Σ_ω wt ω e^{c_Q Z ω} ≤ N_Q` (`transport.md:3`).
* **mask:** `M ω ≠ 0 → Y ω ≤ T` (`pivots.md:106`; formal for the bare words in `Probe2A5Bare`).
* **pathwise domination** `X ≤ A F + B Z` (only for derived scores, e.g. (R19): `readout.md:48–50`).

## Main results (all sorry-free)

1. `sum_exp_rate_le` — Jensen in the spins: `E_μ e^{u} ≤ e^{L} ⇒ E_μ e^{θu} ≤ e^{θL}`, `θ ∈ [0,1]`.
2. `adm_of_cond` — the master deduction: conditional moment + domination + mask + (Q1) give
   `Σ_ω wt M Σ_σ μ e^{c X} ≤ N_Q e^{c_Q T}` at the explicit rate
   `admRate c₁ C₁ A B c_Q = min(c₁/A, c_Q/(A C₁/c₁ + B))`.
3. `b26_of_u7` — **(B26)** for `ℰ_U` at `c* = c_U · min(1, c_Q/C_U)` (`cstar`; P5 with the minimum
   explicit, derivations A §8.1 and B §7 step 1); `admRate_one_zero` identifies the two rates;
   `b26_of_u7_le` at every smaller rate.
4. `adm_finsum` — **finite sums of admissible scores** (A5.5, G8 N3): rate `min_k c_k / K`, bound the
   average of the parts; `b26_tot` — the three-part score `ℰ_U + C₀(1 + R^obs) + ℰ_RO` at
   `min(c_U*, c_RO, a/C₀)/3` (derivation A §8.1, repair R1a: `R^obs` at a fixed radius).
   `u7_absorb_const` (fixed additive constants in (U7) are absorbed since `Z ≥ 1`);
   `cstar_eq_p5` (`c* = c_U c_Q/C_U` when `c_Q ≤ C_U`); `p5_literal_fails` (the minimum is necessary).
5. `condMoment_entropy` / `condMoment_of_entropy` — the (R3) log-moment form is equivalent, up to
   constants, to the entropy-duality form `E_ν F ≤ C(KL(ν‖μ) + Z + 𝒴)` in which `levels.md:255`
   proves (N17) (root `dv_gibbs`, `dv_min`).
6. Toy (`toyμ`, `toyF`): `toy_r3` (R3 holds with fixed constants for every `t`), `toy_not_pointwise`
   (no constants make the σ-pointwise form hold), `toy_adm` (all hypotheses of `adm_of_cond`
   hold in a non-degenerate instance: non-vacuity).

Reused: `SCProb.kl`, `SCProb.tilt`, `SCProb.dv_gibbs`, `SCProb.dv_min` (root `SCProbDV`);
Mathlib `convexOn_exp`, `ConvexOn.map_sum_le`.  The kernel-model tower (`ex_add`) and `mart` do not
enter: (B26) is Jensen + convexity + mask + (Q1), and the spin average is a finite fibre sum.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CritFPTAS.Probe2A5

open Finset Real

/-! ## 1. Convexity and rate lowering -/

/-- `e^{θx} ≤ θ e^x + (1 − θ)` for `θ ∈ [0,1]` (convexity of `exp` on `[0, x]`). -/
theorem exp_mul_le_convex {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (x : ℝ) :
    Real.exp (θ * x) ≤ θ * Real.exp x + (1 - θ) := by
  have h := convexOn_exp.2 (Set.mem_univ x) (Set.mem_univ 0) h0 (by linarith : (0 : ℝ) ≤ 1 - θ)
    (by ring)
  simpa [smul_eq_mul] using h

/-- **Rate lowering (Jensen in the spins).** For sub-probability weights `μ`, if `E_μ e^{u} ≤ e^{L}`
then `E_μ e^{θu} ≤ e^{θL}` for every `θ ∈ [0,1]`.  Source: derivation A §8.1 step 1, B §7 step 1
("By Jensen in σ, `E_μ e^{cℰ_U} ≤ (E_μ e^{c_Uℰ_U})^{c/c_U}`"). -/
theorem sum_exp_rate_le {Sp : Type*} [Fintype Sp] (μ : Sp → ℝ) (hμ : ∀ σ, 0 ≤ μ σ)
    (hμ1 : ∑ σ, μ σ ≤ 1) (u : Sp → ℝ) {θ L : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1)
    (h : ∑ σ, μ σ * Real.exp (u σ) ≤ Real.exp L) :
    ∑ σ, μ σ * Real.exp (θ * u σ) ≤ Real.exp (θ * L) := by
  have key : ∀ σ, Real.exp (θ * u σ) ≤
      θ * Real.exp ((θ - 1) * L) * Real.exp (u σ) + (1 - θ) * Real.exp (θ * L) := by
    intro σ
    have hc := exp_mul_le_convex h0 h1 (u σ - L)
    have e1 : Real.exp (θ * u σ) = Real.exp (θ * (u σ - L)) * Real.exp (θ * L) := by
      rw [← Real.exp_add]; ring_nf
    have e2 : Real.exp (u σ - L) * Real.exp (θ * L) = Real.exp ((θ - 1) * L) * Real.exp (u σ) := by
      rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    calc Real.exp (θ * u σ) = Real.exp (θ * (u σ - L)) * Real.exp (θ * L) := e1
      _ ≤ (θ * Real.exp (u σ - L) + (1 - θ)) * Real.exp (θ * L) :=
          mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le
      _ = θ * (Real.exp (u σ - L) * Real.exp (θ * L)) + (1 - θ) * Real.exp (θ * L) := by ring
      _ = _ := by rw [e2]; ring
  have hA : 0 ≤ θ * Real.exp ((θ - 1) * L) := mul_nonneg h0 (Real.exp_pos _).le
  have hB : 0 ≤ (1 - θ) * Real.exp (θ * L) := mul_nonneg (by linarith) (Real.exp_pos _).le
  calc ∑ σ, μ σ * Real.exp (θ * u σ)
      ≤ ∑ σ, μ σ * (θ * Real.exp ((θ - 1) * L) * Real.exp (u σ) +
          (1 - θ) * Real.exp (θ * L)) :=
        sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left (key σ) (hμ σ)
    _ = θ * Real.exp ((θ - 1) * L) * ∑ σ, μ σ * Real.exp (u σ) +
          (1 - θ) * Real.exp (θ * L) * ∑ σ, μ σ := by
        rw [mul_sum, mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun σ _ => by ring
    _ ≤ θ * Real.exp ((θ - 1) * L) * Real.exp L + (1 - θ) * Real.exp (θ * L) * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left h hA) (mul_le_mul_of_nonneg_left hμ1 hB)
    _ = Real.exp (θ * L) := by
        rw [mul_assoc, ← Real.exp_add]; ring_nf

/-! ## 2. The master deduction -/

/-- The explicit rate of `adm_of_cond`: `min(c₁/A, c_Q/(A C₁/c₁ + B))`. -/
def admRate (c₁ C₁ A B cQ : ℝ) : ℝ := min (c₁ / A) (cQ / (A * C₁ / c₁ + B))

/-- The (B26) rate `c* = c_U · min(1, c_Q/C_U)` (P5, `c_U c_Q/C_U` when `C_U ≥ c_Q`). -/
def cstar (cU CU cQ : ℝ) : ℝ := cU * min 1 (cQ / CU)

theorem admRate_spec {c₁ C₁ A B cQ : ℝ} (hc₁ : 0 < c₁) (hC₁ : 0 ≤ C₁) (hA : 0 < A) (hB : 0 ≤ B)
    (hcQ : 0 < cQ) :
    0 ≤ admRate c₁ C₁ A B cQ ∧ admRate c₁ C₁ A B cQ * A ≤ c₁ ∧
      admRate c₁ C₁ A B cQ * (A * C₁ / c₁ + B) ≤ cQ := by
  set D := A * C₁ / c₁ + B with hD
  have hD0 : 0 ≤ D := by rw [hD]; positivity
  have h0 : 0 ≤ admRate c₁ C₁ A B cQ := le_min (by positivity) (div_nonneg hcQ.le hD0)
  refine ⟨h0, ?_, ?_⟩
  · have := min_le_left (c₁ / A) (cQ / D)
    calc admRate c₁ C₁ A B cQ * A ≤ c₁ / A * A := mul_le_mul_of_nonneg_right this hA.le
      _ = c₁ := by field_simp
  · rcases hD0.eq_or_lt with hz | hpos
    · rw [← hz, mul_zero]; exact hcQ.le
    · have := min_le_right (c₁ / A) (cQ / D)
      calc admRate c₁ C₁ A B cQ * D ≤ cQ / D * D := mul_le_mul_of_nonneg_right this hD0
        _ = cQ := by field_simp

theorem admRate_pos {c₁ C₁ A B cQ : ℝ} (hc₁ : 0 < c₁) (hC₁ : 0 ≤ C₁) (hA : 0 < A) (hB : 0 ≤ B)
    (hcQ : 0 < cQ) (hpos : 0 < C₁ ∨ 0 < B) : 0 < admRate c₁ C₁ A B cQ := by
  have hD : 0 < A * C₁ / c₁ + B := by
    rcases hpos with h | h
    · have : 0 < A * C₁ / c₁ := by positivity
      linarith
    · have : 0 ≤ A * C₁ / c₁ := by positivity
      linarith
  exact lt_min (by positivity) (by positivity)

/-- `admRate c_U C_U 1 0 c_Q = c* = c_U · min(1, c_Q/C_U)`. -/
theorem admRate_one_zero {cU CU cQ : ℝ} (hcU : 0 < cU) (hCU : 0 < CU) :
    admRate cU CU 1 0 cQ = cstar cU CU cQ := by
  unfold admRate cstar
  rw [mul_min_of_nonneg _ _ hcU.le, mul_one, div_one, one_mul, add_zero]
  congr 1
  field_simp

theorem cstar_pos {cU CU cQ : ℝ} (hcU : 0 < cU) (hCU : 0 < CU) (hcQ : 0 < cQ) :
    0 < cstar cU CU cQ := by
  rw [← admRate_one_zero hcU hCU]
  exact admRate_pos hcU hCU.le one_pos le_rfl hcQ (Or.inl hCU)

/-- When `c_Q ≤ C_U`, `c*` is P5's literal `c_U c_Q / C_U`. -/
theorem cstar_eq_p5 {cU CU cQ : ℝ} (hCU : 0 < CU) (hle : cQ ≤ CU) :
    cstar cU CU cQ = cU * cQ / CU := by
  unfold cstar
  rw [min_eq_right ((div_le_one hCU).2 hle)]
  ring

/-- **Absorbing additive constants** in the (U7) right side (start/terminal pivot conventions,
derivation A §8.1 step 2: `𝒴 ≤ T + (d+2)`): since `Z ≥ 1`, `C(Z + 𝒴 + y₀) ≤ C(1 + y₀)(Z + 𝒴)`.
So the hypothesis form `e^{C(Z+𝒴)}` used below is implied by the form with any fixed additive
constant, at the constant `C(1+y₀)`. -/
theorem u7_absorb_const {C y₀ Z Y : ℝ} (hC : 0 ≤ C) (hy₀ : 0 ≤ y₀) (hZ : 1 ≤ Z) (hY : 0 ≤ Y) :
    Real.exp (C * (Z + Y + y₀)) ≤ Real.exp (C * (1 + y₀) * (Z + Y)) := by
  rw [Real.exp_le_exp]
  have : Z + Y + y₀ ≤ (1 + y₀) * (Z + Y) := by nlinarith
  calc C * (Z + Y + y₀) ≤ C * ((1 + y₀) * (Z + Y)) := mul_le_mul_of_nonneg_left this hC
    _ = C * (1 + y₀) * (Z + Y) := by ring

section Master

variable {Ω Sp : Type*} [Fintype Ω] [Fintype Sp]

/-- **The master deduction** (derivation A §10 "sufficient condition", B §9 "conditional scores").
Hypotheses, each one named step:
* `hcond` — the conditional exponential moment of a base score `F` in the (R3) form
  ((U7) `stops.md:93`; (N17) `levels.md:249–251`): on every path of the support,
  `Σ_σ μ ω σ e^{c₁F} ≤ e^{C₁(Z+𝒴)}`;
* `hdom` — the pathwise domination of the target score `X ≤ A F + B Z` (for `X = ℰ_U` take
  `A = 1`, `B = 0`; for (R19), `readout.md:48–50`);
* `hmask` — on the mask `𝒴 ≤ T` (`pivots.md:106`);
* `hQ1` — (Q1) at rate `c_Q` (`transport.md:3`).
Conclusion: `E[1_𝒮 M_T E_μ e^{cX}] ≤ N_Q e^{c_Q T}` at `c = admRate c₁ C₁ A B c_Q`. -/
theorem adm_of_cond (wt M Z Y : Ω → ℝ) (μ : Ω → Sp → ℝ) (F X : Ω → Sp → ℝ)
    {c₁ C₁ A B cQ NQ T : ℝ} (hc₁ : 0 < c₁) (hC₁ : 0 ≤ C₁) (hA : 0 < A) (hB : 0 ≤ B)
    (hcQ : 0 < cQ) (hwt : ∀ ω, 0 ≤ wt ω) (hM0 : ∀ ω, 0 ≤ M ω) (hM1 : ∀ ω, M ω ≤ 1)
    (hZ : ∀ ω, 0 ≤ Z ω) (hY : ∀ ω, 0 ≤ Y ω) (hμ : ∀ ω σ, 0 ≤ μ ω σ)
    (hμ1 : ∀ ω, ∑ σ, μ ω σ ≤ 1)
    (hmask : ∀ ω, wt ω ≠ 0 → M ω ≠ 0 → Y ω ≤ T)
    (hcond : ∀ ω, wt ω ≠ 0 →
      ∑ σ, μ ω σ * Real.exp (c₁ * F ω σ) ≤ Real.exp (C₁ * (Z ω + Y ω)))
    (hdom : ∀ ω, wt ω ≠ 0 → ∀ σ, X ω σ ≤ A * F ω σ + B * Z ω)
    (hQ1 : ∑ ω, wt ω * Real.exp (cQ * Z ω) ≤ NQ) :
    ∑ ω, wt ω * M ω * ∑ σ, μ ω σ * Real.exp (admRate c₁ C₁ A B cQ * X ω σ) ≤
      NQ * Real.exp (cQ * T) := by
  obtain ⟨hc0, hcA, hcD⟩ := admRate_spec hc₁ hC₁ hA hB hcQ
  set c := admRate c₁ C₁ A B cQ with hc
  set θ := c * A / c₁ with hθ
  have hθ0 : 0 ≤ θ := by positivity
  have hθ1 : θ ≤ 1 := by rw [hθ, div_le_one hc₁]; exact hcA
  have hθC : θ * C₁ + c * B ≤ cQ := by
    calc θ * C₁ + c * B = c * (A * C₁ / c₁ + B) := by rw [hθ]; field_simp
      _ ≤ cQ := hcD
  have hθC' : θ * C₁ ≤ cQ := by nlinarith [mul_nonneg hc0 hB]
  have term : ∀ ω, wt ω * M ω * ∑ σ, μ ω σ * Real.exp (c * X ω σ) ≤
      Real.exp (cQ * T) * (wt ω * Real.exp (cQ * Z ω)) := by
    intro ω
    by_cases hw : wt ω = 0
    · rw [hw]; simp
    by_cases hm : M ω = 0
    · rw [hm, mul_zero, zero_mul]
      exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (hwt ω) (Real.exp_pos _).le)
    have hYT := hmask ω hw hm
    have hT0 : 0 ≤ T := (hY ω).trans hYT
    -- the spin average at the lowered rate
    have hsum : ∑ σ, μ ω σ * Real.exp (c * X ω σ) ≤
        Real.exp (c * B * Z ω) * Real.exp (θ * (C₁ * (Z ω + Y ω))) := by
      have h1 : ∑ σ, μ ω σ * Real.exp (c * X ω σ) ≤
          ∑ σ, μ ω σ * (Real.exp (c * B * Z ω) * Real.exp (θ * (c₁ * F ω σ))) := by
        refine sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left ?_ (hμ ω σ)
        rw [← Real.exp_add, Real.exp_le_exp]
        have hX := hdom ω hw σ
        have e : c * B * Z ω + θ * (c₁ * F ω σ) = c * (A * F ω σ + B * Z ω) := by
          rw [hθ]; field_simp; ring
        rw [e]; exact mul_le_mul_of_nonneg_left hX hc0
      have h2 := sum_exp_rate_le (μ ω) (hμ ω) (hμ1 ω) (fun σ => c₁ * F ω σ) hθ0 hθ1 (hcond ω hw)
      calc ∑ σ, μ ω σ * Real.exp (c * X ω σ)
          ≤ ∑ σ, μ ω σ * (Real.exp (c * B * Z ω) * Real.exp (θ * (c₁ * F ω σ))) := h1
        _ = Real.exp (c * B * Z ω) * ∑ σ, μ ω σ * Real.exp (θ * (c₁ * F ω σ)) := by
            rw [mul_sum]; exact sum_congr rfl fun σ _ => by ring
        _ ≤ Real.exp (c * B * Z ω) * Real.exp (θ * (C₁ * (Z ω + Y ω))) :=
            mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
    have hexp : Real.exp (c * B * Z ω) * Real.exp (θ * (C₁ * (Z ω + Y ω))) ≤
        Real.exp (cQ * T) * Real.exp (cQ * Z ω) := by
      rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
      have hZ' := hZ ω
      have hY' := hY ω
      have k1 : (θ * C₁ + c * B) * Z ω ≤ cQ * Z ω := mul_le_mul_of_nonneg_right hθC hZ'
      have k2 : θ * C₁ * Y ω ≤ cQ * T := by
        calc θ * C₁ * Y ω ≤ cQ * Y ω :=
              mul_le_mul_of_nonneg_right hθC' hY'
          _ ≤ cQ * T := mul_le_mul_of_nonneg_left hYT hcQ.le
      nlinarith
    have hS0 : 0 ≤ ∑ σ, μ ω σ * Real.exp (c * X ω σ) :=
      sum_nonneg fun σ _ => mul_nonneg (hμ ω σ) (Real.exp_pos _).le
    calc wt ω * M ω * ∑ σ, μ ω σ * Real.exp (c * X ω σ)
        ≤ wt ω * 1 * ∑ σ, μ ω σ * Real.exp (c * X ω σ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hM1 ω) (hwt ω)) hS0
      _ ≤ wt ω * 1 * (Real.exp (cQ * T) * Real.exp (cQ * Z ω)) :=
          mul_le_mul_of_nonneg_left (hsum.trans hexp) (by simpa using hwt ω)
      _ = Real.exp (cQ * T) * (wt ω * Real.exp (cQ * Z ω)) := by ring
  calc ∑ ω, wt ω * M ω * ∑ σ, μ ω σ * Real.exp (c * X ω σ)
      ≤ ∑ ω, Real.exp (cQ * T) * (wt ω * Real.exp (cQ * Z ω)) := sum_le_sum fun ω _ => term ω
    _ = Real.exp (cQ * T) * ∑ ω, wt ω * Real.exp (cQ * Z ω) := by rw [mul_sum]
    _ ≤ Real.exp (cQ * T) * NQ := mul_le_mul_of_nonneg_left hQ1 (Real.exp_pos _).le
    _ = NQ * Real.exp (cQ * T) := by ring

/-- **(B26) from (U7) and (Q1)** at `c* = c_U · min(1, c_Q/C_U)` (`combination.md:23–26`, "By
conditional expectation in (U7) and Hölder"; P5).  Hypotheses: (U7) conditional on the path
(`stops.md:93`, R3 form), the mask (`pivots.md:106`) and (Q1) (`transport.md:3`). -/
theorem b26_of_u7 (wt M Z Y : Ω → ℝ) (μ : Ω → Sp → ℝ) (ℰ : Ω → Sp → ℝ)
    {cU CU cQ NQ T : ℝ} (hcU : 0 < cU) (hCU : 0 < CU) (hcQ : 0 < cQ)
    (hwt : ∀ ω, 0 ≤ wt ω) (hM0 : ∀ ω, 0 ≤ M ω) (hM1 : ∀ ω, M ω ≤ 1)
    (hZ : ∀ ω, 0 ≤ Z ω) (hY : ∀ ω, 0 ≤ Y ω) (hμ : ∀ ω σ, 0 ≤ μ ω σ)
    (hμ1 : ∀ ω, ∑ σ, μ ω σ ≤ 1)
    (hmask : ∀ ω, wt ω ≠ 0 → M ω ≠ 0 → Y ω ≤ T)
    (hU7 : ∀ ω, wt ω ≠ 0 →
      ∑ σ, μ ω σ * Real.exp (cU * ℰ ω σ) ≤ Real.exp (CU * (Z ω + Y ω)))
    (hQ1 : ∑ ω, wt ω * Real.exp (cQ * Z ω) ≤ NQ) :
    ∑ ω, wt ω * M ω * ∑ σ, μ ω σ * Real.exp (cstar cU CU cQ * ℰ ω σ) ≤
      NQ * Real.exp (cQ * T) := by
  rw [← admRate_one_zero hcU hCU]
  exact adm_of_cond wt M Z Y μ ℰ ℰ hcU hCU.le one_pos le_rfl hcQ hwt hM0 hM1 hZ hY hμ hμ1 hmask
    hU7 (fun ω _ σ => by simp) hQ1

/-- (B26) at every smaller rate `0 ≤ c ≤ c*` (nonnegative score). -/
theorem b26_of_u7_le (wt M Z Y : Ω → ℝ) (μ : Ω → Sp → ℝ) (ℰ : Ω → Sp → ℝ)
    {cU CU cQ NQ T c : ℝ} (hcU : 0 < cU) (hCU : 0 < CU) (hcQ : 0 < cQ)
    (hwt : ∀ ω, 0 ≤ wt ω) (hM0 : ∀ ω, 0 ≤ M ω) (hM1 : ∀ ω, M ω ≤ 1)
    (hZ : ∀ ω, 0 ≤ Z ω) (hY : ∀ ω, 0 ≤ Y ω) (hμ : ∀ ω σ, 0 ≤ μ ω σ)
    (hμ1 : ∀ ω, ∑ σ, μ ω σ ≤ 1) (hℰ : ∀ ω σ, 0 ≤ ℰ ω σ)
    (hmask : ∀ ω, wt ω ≠ 0 → M ω ≠ 0 → Y ω ≤ T)
    (hU7 : ∀ ω, wt ω ≠ 0 →
      ∑ σ, μ ω σ * Real.exp (cU * ℰ ω σ) ≤ Real.exp (CU * (Z ω + Y ω)))
    (hQ1 : ∑ ω, wt ω * Real.exp (cQ * Z ω) ≤ NQ) (hc : c ≤ cstar cU CU cQ) :
    ∑ ω, wt ω * M ω * ∑ σ, μ ω σ * Real.exp (c * ℰ ω σ) ≤ NQ * Real.exp (cQ * T) := by
  refine le_trans (sum_le_sum fun ω _ => ?_)
    (b26_of_u7 wt M Z Y μ ℰ hcU hCU hcQ hwt hM0 hM1 hZ hY hμ hμ1 hmask hU7 hQ1)
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun σ _ => ?_) (mul_nonneg (hwt ω) (hM0 ω))
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hc (hℰ ω σ)))
    (hμ ω σ)

/-! ## 3. Finite sums of admissible scores (A5.5) -/

/-- **Finite sums** (A5.5; G8 N3; `static.md:9`, "Finite positive linear combinations … are allowed
by Hölder and Jensen"): if every part `X_k ≥ 0` (`k ∈ s`, `|s| = K`) has
`E[1_𝒮 M_T E_μ e^{c_k X_k}] ≤ N_k`, then at any rate `c₀` with `K c₀ ≤ c_k` the sum has
`E[1_𝒮 M_T E_μ e^{c₀ Σ_k X_k}] ≤ (Σ_k N_k)/K` (convexity of `exp`; no Hölder needed). -/
theorem adm_finsum {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (wt M : Ω → ℝ)
    (μ : Ω → Sp → ℝ) (X : ι → Ω → Sp → ℝ) (c N : ι → ℝ) {c₀ : ℝ}
    (hwt : ∀ ω, 0 ≤ wt ω) (hM0 : ∀ ω, 0 ≤ M ω) (hμ : ∀ ω σ, 0 ≤ μ ω σ)
    (hX : ∀ k ∈ s, ∀ ω σ, 0 ≤ X k ω σ) (hc₀ : 0 ≤ c₀) (hck : ∀ k ∈ s, (s.card : ℝ) * c₀ ≤ c k)
    (hk : ∀ k ∈ s, ∑ ω, wt ω * M ω * ∑ σ, μ ω σ * Real.exp (c k * X k ω σ) ≤ N k) :
    ∑ ω, wt ω * M ω * ∑ σ, μ ω σ * Real.exp (c₀ * ∑ k ∈ s, X k ω σ) ≤
      (∑ k ∈ s, N k) / s.card := by
  have hK : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  have pt : ∀ ω σ, Real.exp (c₀ * ∑ k ∈ s, X k ω σ) ≤
      ∑ k ∈ s, (s.card : ℝ)⁻¹ * Real.exp (c k * X k ω σ) := by
    intro ω σ
    have hJ := (convexOn_exp).map_sum_le (t := s) (w := fun _ => (s.card : ℝ)⁻¹)
      (p := fun k => (s.card : ℝ) * c₀ * X k ω σ) (fun _ _ => by positivity)
      (by rw [sum_const, nsmul_eq_mul]; field_simp) (fun _ _ => Set.mem_univ _)
    simp only [smul_eq_mul] at hJ
    have e : ∑ k ∈ s, (s.card : ℝ)⁻¹ * ((s.card : ℝ) * c₀ * X k ω σ) = c₀ * ∑ k ∈ s, X k ω σ := by
      rw [mul_sum]; exact sum_congr rfl fun k _ => by field_simp
    rw [e] at hJ
    refine hJ.trans (sum_le_sum fun k hk' => mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (hck k hk') (hX k hk' ω σ))
  calc ∑ ω, wt ω * M ω * ∑ σ, μ ω σ * Real.exp (c₀ * ∑ k ∈ s, X k ω σ)
      ≤ ∑ ω, wt ω * M ω * ∑ σ, μ ω σ *
          ∑ k ∈ s, (s.card : ℝ)⁻¹ * Real.exp (c k * X k ω σ) := by
        refine sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (sum_le_sum fun σ _ => ?_)
          (mul_nonneg (hwt ω) (hM0 ω))
        exact mul_le_mul_of_nonneg_left (pt ω σ) (hμ ω σ)
    _ = (s.card : ℝ)⁻¹ * ∑ k ∈ s,
          ∑ ω, wt ω * M ω * ∑ σ, μ ω σ * Real.exp (c k * X k ω σ) := by
        simp_rw [mul_sum]
        conv_rhs => rw [sum_comm]
        refine sum_congr rfl fun ω _ => ?_
        conv_rhs => rw [sum_comm]
        exact sum_congr rfl fun σ _ => sum_congr rfl fun k _ => by ring
    _ ≤ (s.card : ℝ)⁻¹ * ∑ k ∈ s, N k :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun k hk' => hk k hk') (by positivity)
    _ = (∑ k ∈ s, N k) / s.card := by rw [div_eq_inv_mul]

/-- **The three-part score `ℰ_tot = ℰ_U + C₀(1 + R^obs) + ℰ_RO`** (derivation A §8.1, repair R1a;
B §7 steps 2–3).  Inputs: (B26) for `ℰ_U` at rate `c_U*` (e.g. `b26_of_u7`); the readout part at
rate `c_RO` (e.g. `adm_of_cond` with (N17) at `b₀/2`); the fixed-radius obstacle count `R^obs` with
`E_bare e^{a R^obs} ≤ N_R` under the bare law (scale (11) at a **fixed** radius, `scale.md:266–270`,
`words.md:15`).  Rate `min(c_U*, c_RO, a/C₀)/3`. -/
theorem b26_tot (wt M : Ω → ℝ) (μ : Ω → Sp → ℝ) (ℰU ℰRO : Ω → Sp → ℝ) (R : Ω → ℝ)
    {C₀ cU' cRO a NU NRO NR : ℝ} (hwt : ∀ ω, 0 ≤ wt ω) (hM0 : ∀ ω, 0 ≤ M ω)
    (hM1 : ∀ ω, M ω ≤ 1) (hμ : ∀ ω σ, 0 ≤ μ ω σ) (hμ1 : ∀ ω, ∑ σ, μ ω σ ≤ 1)
    (hℰU : ∀ ω σ, 0 ≤ ℰU ω σ) (hℰRO : ∀ ω σ, 0 ≤ ℰRO ω σ) (hR : ∀ ω, 0 ≤ R ω)
    (hC₀ : 0 < C₀) (hcU' : 0 < cU') (hcRO : 0 < cRO) (ha : 0 < a)
    (hU : ∑ ω, wt ω * M ω * ∑ σ, μ ω σ * Real.exp (cU' * ℰU ω σ) ≤ NU)
    (hRO : ∑ ω, wt ω * M ω * ∑ σ, μ ω σ * Real.exp (cRO * ℰRO ω σ) ≤ NRO)
    (hRobs : ∑ ω, wt ω * Real.exp (a * R ω) ≤ NR) :
    ∑ ω, wt ω * M ω * ∑ σ, μ ω σ *
        Real.exp (min (min cU' cRO) (a / C₀) / 3 * (ℰU ω σ + C₀ * (1 + R ω) + ℰRO ω σ)) ≤
      (NU + Real.exp a * NR + NRO) / 3 := by
  set c₀ := min (min cU' cRO) (a / C₀) / 3 with hc₀
  have hm := min_le_left (min cU' cRO) (a / C₀)
  have hm1 := min_le_left cU' cRO
  have hm2 := min_le_right cU' cRO
  have hm3 := min_le_right (min cU' cRO) (a / C₀)
  have hpos : 0 < min (min cU' cRO) (a / C₀) := lt_min (lt_min hcU' hcRO) (by positivity)
  set X : Fin 3 → Ω → Sp → ℝ := ![ℰU, fun ω _ => C₀ * (1 + R ω), ℰRO] with hXdef
  set cc : Fin 3 → ℝ := ![cU', a / C₀, cRO] with hccdef
  set NN : Fin 3 → ℝ := ![NU, Real.exp a * NR, NRO] with hNNdef
  have hR' : ∑ ω, wt ω * M ω * ∑ σ, μ ω σ * Real.exp (a / C₀ * (C₀ * (1 + R ω))) ≤
      Real.exp a * NR := by
    calc ∑ ω, wt ω * M ω * ∑ σ, μ ω σ * Real.exp (a / C₀ * (C₀ * (1 + R ω)))
        ≤ ∑ ω, Real.exp a * (wt ω * Real.exp (a * R ω)) := by
          refine sum_le_sum fun ω _ => ?_
          have e : a / C₀ * (C₀ * (1 + R ω)) = a + a * R ω := by field_simp
          simp only [e, Real.exp_add]
          rw [← sum_mul]
          have hS : ∑ σ, μ ω σ ≤ 1 := hμ1 ω
          have hE : 0 ≤ Real.exp a * Real.exp (a * R ω) := by positivity
          calc wt ω * M ω * ((∑ σ, μ ω σ) * (Real.exp a * Real.exp (a * R ω)))
              ≤ wt ω * 1 * (1 * (Real.exp a * Real.exp (a * R ω))) := by
                refine mul_le_mul (mul_le_mul_of_nonneg_left (hM1 ω) (hwt ω))
                  (mul_le_mul_of_nonneg_right hS hE) (mul_nonneg (sum_nonneg fun σ _ => hμ ω σ) hE)
                  (by simpa using hwt ω)
            _ = Real.exp a * (wt ω * Real.exp (a * R ω)) := by ring
      _ = Real.exp a * ∑ ω, wt ω * Real.exp (a * R ω) := by rw [mul_sum]
      _ ≤ Real.exp a * NR := mul_le_mul_of_nonneg_left hRobs (Real.exp_pos _).le
  have key := adm_finsum (univ : Finset (Fin 3)) univ_nonempty wt M μ X cc NN (c₀ := c₀) hwt hM0 hμ
    (fun k _ ω σ => by
      fin_cases k
      · exact hℰU ω σ
      · simp only [hXdef, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
        have := hR ω; positivity
      · exact hℰRO ω σ)
    (by rw [hc₀]; positivity)
    (fun k _ => by
      simp only [card_univ, Fintype.card_fin, Nat.cast_ofNat]
      fin_cases k
      · simp only [hccdef, Fin.zero_eta, Matrix.cons_val_zero]; rw [hc₀]; linarith
      · simp only [hccdef, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
        rw [hc₀]; linarith
      · simp only [hccdef, Fin.reduceFinMk, Matrix.cons_val]; rw [hc₀]; linarith)
    (fun k _ => by
      fin_cases k
      · exact hU
      · exact hR'
      · exact hRO)
  simp only [Fin.sum_univ_three, card_univ, Fintype.card_fin, Nat.cast_ofNat, hXdef, hNNdef,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons] at key
  exact key

end Master

/-! ## 4. The (R3) hypothesis shape and entropy duality (root `dv_gibbs`, `dv_min`) -/

section Duality

open CritFPTAS.SCProb (kl tilt dv_gibbs dv_min)

variable {Sp : Type*} [Fintype Sp]

/-- **(R3), at one path and one status datum**: the spin sample `σ ∼ μ` is integrated inside the
moment, `Σ_σ μ σ e^{cF σ} ≤ e^L` (`L = C(Z+𝒴)`). -/
def CondMoment (μ F : Sp → ℝ) (c L : ℝ) : Prop := ∑ σ, μ σ * Real.exp (c * F σ) ≤ Real.exp L

/-- A probability law `ν ≪ μ` on the spins. -/
def ProbAC (ν μ : Sp → ℝ) : Prop :=
  (∀ σ, 0 ≤ ν σ) ∧ ∑ σ, ν σ = 1 ∧ ∀ σ, μ σ = 0 → ν σ = 0

theorem condMoment_iff_log (μ F : Sp → ℝ) (hμ : ∀ σ, 0 ≤ μ σ) (hpos : 0 < ∑ σ, μ σ) (c L : ℝ) :
    CondMoment μ F c L ↔ Real.log (∑ σ, μ σ * Real.exp (c * F σ)) ≤ L := by
  have hS : 0 < ∑ σ, μ σ * Real.exp (c * F σ) := by
    obtain ⟨σ, hσ⟩ : ∃ σ, 0 < μ σ := by
      by_contra h; simp only [not_exists, not_lt] at h
      have : ∑ σ, μ σ = 0 := sum_eq_zero fun σ _ => le_antisymm (h σ) (hμ σ)
      linarith
    exact lt_of_lt_of_le (mul_pos hσ (Real.exp_pos _))
      (single_le_sum (fun σ _ => mul_nonneg (hμ σ) (Real.exp_pos _).le) (mem_univ σ))
  unfold CondMoment
  exact (Real.log_le_iff_le_exp hS).symm

/-- **(R3) ⇒ the entropy form** (root `dv_gibbs`): if `E_μ e^{cF} ≤ e^L` then
`c E_ν F ≤ KL(ν‖μ) + L` for every probability `ν ≪ μ`. -/
theorem condMoment_entropy (μ F : Sp → ℝ) (hμ : ∀ σ, 0 ≤ μ σ) {c L : ℝ}
    (h : CondMoment μ F c L) (ν : Sp → ℝ) (hν : ProbAC ν μ) :
    c * ∑ σ, ν σ * F σ ≤ kl ν μ + L := by
  obtain ⟨hν0, hν1, hac⟩ := hν
  have hpos : 0 < ∑ σ, μ σ := by
    by_contra hneg
    have h0 : ∀ σ, μ σ = 0 := fun σ =>
      (sum_eq_zero_iff_of_nonneg fun σ _ => hμ σ).1 (le_antisymm (not_lt.1 hneg)
        (sum_nonneg fun σ _ => hμ σ)) σ (mem_univ σ)
    have : ∑ σ, ν σ = 0 := sum_eq_zero fun σ _ => hac σ (h0 σ)
    linarith
  have hd := dv_gibbs ν μ (fun σ => c * F σ) hν0 hν1 hμ hac
  have hl := (condMoment_iff_log μ F hμ hpos c L).1 h
  have e : ∑ σ, ν σ * (c * F σ) = c * ∑ σ, ν σ * F σ := by
    rw [mul_sum]; exact sum_congr rfl fun σ _ => by ring
  rw [e] at hd
  linarith

/-- **The entropy form ⇒ (R3)** (root `dv_min`; `levels.md:255`, "(P2) via entropy duality
controls the actual squared observations … under `ν` by `C_η(K+𝒴+e^{ηm}Z)` … use entropy duality
again"): if `E_ν F ≤ C₁(KL(ν‖μ) + A)` for every probability `ν ≪ μ`, then for every `c > 0` with
`c C₁ < 1`, `E_μ e^{cF} ≤ e^{c C₁ A}`. -/
theorem condMoment_of_entropy (μ F : Sp → ℝ) (hμ : ∀ σ, 0 ≤ μ σ) (hμ1 : ∑ σ, μ σ = 1)
    {C₁ A c : ℝ} (hc : 0 < c) (hcC : c * C₁ < 1)
    (h : ∀ ν, ProbAC ν μ → ∑ σ, ν σ * F σ ≤ C₁ * (kl ν μ + A)) :
    CondMoment μ F c (c * C₁ * A) := by
  set G : Sp → ℝ := fun σ => c * F σ with hG
  have hZ : 0 < ∑ σ, μ σ * Real.exp (G σ) := by
    obtain ⟨σ, hσ⟩ : ∃ σ, 0 < μ σ := by
      by_contra hcon; simp only [not_exists, not_lt] at hcon
      have : ∑ σ, μ σ = 0 := sum_eq_zero fun σ _ => le_antisymm (hcon σ) (hμ σ)
      linarith
    exact lt_of_lt_of_le (mul_pos hσ (Real.exp_pos _))
      (single_le_sum (fun σ _ => mul_nonneg (hμ σ) (Real.exp_pos _).le) (mem_univ σ))
  have hν : ProbAC (tilt μ G) μ := by
    refine ⟨fun σ => div_nonneg (mul_nonneg (hμ σ) (Real.exp_pos _).le) hZ.le, ?_, ?_⟩
    · simp only [tilt]; rw [← sum_div, div_self hZ.ne']
    · intro σ h0; simp [tilt, h0]
  have h1 := h (tilt μ G) hν
  have h2 : ∑ σ, tilt μ G σ * G σ ≤ (c * C₁) * (A + kl (tilt μ G) μ) := by
    have e : ∑ σ, tilt μ G σ * G σ = c * ∑ σ, tilt μ G σ * F σ := by
      rw [mul_sum]; exact sum_congr rfl fun σ _ => by simp only [hG]; ring
    rw [e]
    calc c * ∑ σ, tilt μ G σ * F σ ≤ c * (C₁ * (kl (tilt μ G) μ + A)) :=
          mul_le_mul_of_nonneg_left h1 hc.le
      _ = (c * C₁) * (A + kl (tilt μ G) μ) := by ring
  have h3 := dv_min μ G hμ hμ1 hcC h2
  unfold CondMoment
  rw [← Real.exp_log hZ]
  exact Real.exp_le_exp.2 h3

end Duality

/-! ## 5. Toy: (R3) is strictly weaker than the σ-pointwise form; non-vacuity -/

section Toy

/-- Toy spin law at size `t`: a rare configuration `true` of probability `e^{-t}`. -/
def toyμ (t : ℕ) : Bool → ℝ := fun b => if b then Real.exp (-(t : ℝ)) else 1 - Real.exp (-(t : ℝ))

/-- Toy score at size `t`: `t` on the rare configuration, `0` otherwise. -/
def toyF (t : ℕ) : Bool → ℝ := fun b => if b then (t : ℝ) else 0

theorem toyμ_nonneg (t : ℕ) (b : Bool) : 0 ≤ toyμ t b := by
  cases b
  · simp only [toyμ, Bool.false_eq_true, if_false, sub_nonneg]
    exact Real.exp_le_one_iff.2 (by simp)
  · simp only [toyμ, if_true]; exact (Real.exp_pos _).le

theorem toyμ_sum (t : ℕ) : ∑ b, toyμ t b = 1 := by
  simp [toyμ]

/-- (R3) holds in the toy family with the fixed constants `c = 1`, `C = log 2`, `Z = 1`, `𝒴 = 0`. -/
theorem toy_r3 (t : ℕ) : CondMoment (toyμ t) (toyF t) 1 (Real.log 2 * (1 + 0)) := by
  unfold CondMoment
  rw [Fintype.sum_bool]
  simp only [toyμ, toyF, if_true, Bool.false_eq_true, if_false, one_mul, mul_zero, Real.exp_zero,
    mul_one, add_zero]
  rw [← Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  have : Real.exp (-(t : ℝ) + t) = 1 := by rw [neg_add_cancel, Real.exp_zero]
  rw [this]
  have := Real.exp_pos (-(t : ℝ))
  linarith

/-- No constants make the σ-pointwise (η-free) form hold in the toy family. -/
theorem toy_not_pointwise :
    ¬ ∃ c C : ℝ, 0 < c ∧ ∀ (t : ℕ) (b : Bool), Real.exp (c * toyF t b) ≤ Real.exp (C * (1 + 0)) := by
  rintro ⟨c, C, hc, h⟩
  obtain ⟨t, ht⟩ := exists_nat_gt (C / c)
  have h1 := h t true
  simp only [toyF, if_true, add_zero, mul_one, Real.exp_le_exp] at h1
  have : C < c * t := by rwa [div_lt_iff₀ hc, mul_comm] at ht
  linarith

/-- The toy score is non-constant for `t ≥ 1`. -/
theorem toyF_nonconst {t : ℕ} (ht : 1 ≤ t) : toyF t true ≠ toyF t false := by
  simp only [toyF, if_true, Bool.false_eq_true, if_false]
  exact_mod_cast (by omega : t ≠ 0)

/-- **Non-vacuity of `adm_of_cond`** (and so of `b26_of_u7`): all its hypotheses hold in the toy
instance `Ω = Unit`, `wt = M = 1`, `Z = 1`, `𝒴 = 0`, `T = 0`, `F = X = toyF t`, `c₁ = A = 1`,
`B = 0`, `C₁ = log 2`, `c_Q = 1`, `N_Q = e` (a non-constant score of positive mass, `toyF_nonconst`);
the instance is discharged by `adm_of_cond` itself. -/
theorem toy_adm (t : ℕ) :
    ∑ _ω : Unit, (1 : ℝ) * 1 * ∑ σ, toyμ t σ *
        Real.exp (admRate 1 (Real.log 2) 1 0 1 * toyF t σ) ≤ Real.exp 1 * Real.exp (1 * 0) := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  exact adm_of_cond (Ω := Unit) (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 0)
    (fun _ => toyμ t) (fun _ => toyF t) (fun _ => toyF t) one_pos hl.le one_pos le_rfl one_pos
    (fun _ => zero_le_one) (fun _ => zero_le_one) (fun _ => le_rfl) (fun _ => zero_le_one)
    (fun _ => le_rfl) (fun _ => toyμ_nonneg t) (fun _ => (toyμ_sum t).le)
    (fun _ _ _ => le_rfl) (fun _ _ => toy_r3 t) (fun _ _ σ => by simp) (by simp)

/-- **The minimum in `c*` is necessary.**  P5's literal rate `c_U c_Q/C_U` exceeds `c_U` when
`C_U < c_Q`, and then the deduction fails: with `c_U = C_U = 1`, `c_Q = 2`, one path of mass one,
`Z = 1`, `𝒴 = 0`, `T = 0`, `N_Q = e²`, a two-point spin law satisfies (U7) and (Q1), but the moment at
the literal rate `2` exceeds `N_Q e^{c_Q T} = e²`.  (At `c* = 1` the bound holds by `b26_of_u7`.) -/
theorem p5_literal_fails :
    let E := Real.exp 1
    let p := (E - 1) / E ^ 2
    let μ : Bool → ℝ := fun b => if b then p else 1 - p
    let ℰ : Bool → ℝ := fun b => if b then 2 else 0
    (∀ b, 0 ≤ μ b) ∧ ∑ b, μ b = 1 ∧
      ∑ b, μ b * Real.exp (1 * ℰ b) ≤ Real.exp (1 * (1 + 0)) ∧
      (1 : ℝ) * Real.exp (2 * 1) ≤ Real.exp 2 ∧
      Real.exp 2 * Real.exp (2 * 0) < ∑ b, μ b * Real.exp (1 * 2 / 1 * ℰ b) := by
  intro E p μ ℰ
  have hE : 2 < E := by
    have := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0); simp only [E]; linarith
  have hE0 : 0 < E := by linarith
  have e2 : Real.exp 2 = E ^ 2 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ← Real.exp_one_pow]
  have e4 : Real.exp 4 = E ^ 4 := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, ← Real.exp_one_pow]
  have hpE : p * E ^ 2 = E - 1 := by simp only [p]; field_simp
  have hp0 : 0 ≤ p := by simp only [p]; exact div_nonneg (by linarith) (by positivity)
  have hp1 : p < 1 := by
    simp only [p]; rw [div_lt_one (by positivity)]; nlinarith
  refine ⟨fun b => by cases b <;> simp [μ] <;> linarith, by simp [μ], ?_, by simp, ?_⟩
  · simp only [Fintype.sum_bool, μ, ℰ, if_true, Bool.false_eq_true, if_false, one_mul, mul_zero,
      Real.exp_zero, mul_one, add_zero]
    rw [e2, hpE]
    simp only [E]; linarith
  · simp only [Fintype.sum_bool, μ, ℰ, if_true, Bool.false_eq_true, if_false, mul_zero,
      Real.exp_zero, mul_one]
    rw [show 1 * 2 / 1 * (2 : ℝ) = 4 by norm_num, e4, e2]
    have h4 : p * E ^ 4 = (E - 1) * E ^ 2 := by rw [show E ^ 4 = E ^ 2 * E ^ 2 by ring, ← mul_assoc, hpE]
    rw [h4]
    nlinarith [sq_nonneg E]

end Toy

end CritFPTAS.Probe2A5
