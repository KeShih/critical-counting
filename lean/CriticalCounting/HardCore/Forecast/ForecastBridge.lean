import CriticalCounting.HardCore.Forecast.LayerEnergy
import CriticalCounting.HardCore.Wiring.SpecProjection

/-! # Forecast bridge: from per-level sector energies to `ForecastEstimate`

Status (review). This module is pure bookkeeping, conditional on per-level energy bounds; it does not prove the forecast estimate. `common_error` shows that the explicit SpecProjection approximant `Σ_{τ∈D(h)} projC μ h f τ · 1_τ` (the same coefficients used by `Wiring.hardcore_correct_of_forecast`) has squared `L²(pmass μ)` error equal to the total real-plus-imaginary energy of the ANOVA sectors of size `> h`. `span_of_levels` and `span_of_dyadic` bound that tail by the union bound over the cover {terminal seed} ∪ {seeds of 2-adic birth level r}. Hence `forecast_of_levels` derives exactly `P.ForecastEstimate s L h U B` (same seed law, same tests `D_t(h)`, same targets, tolerance `e^{-L}`, all `t : ℕ`) from `LevelBudget`. `LevelBudget μ f h δ` is one aggregated hypothesis per time and target, not a separate hypothesis per level. It asks for `k : Fin b → ℕ` with `1 + Σ_r k_r ≤ h` (the `1` pays for the terminal seed) such that `Σ_r Σ_{A : |A ∩ level r| > k_r} (E_μ(Re f, A) + E_μ(Im f, A)) ≤ δ²`; `k` may depend on `t` and on the readout. This is sufficient for, and in general stronger than, the total-degree statement. It is implied by Appendix E's per-scale estimates: a support meeting at most `k_r` interval interiors at scale `2^{r+1}` uses at most `k_r` seeds born at level `r`. Still missing for `ForecastTheorem`: (i) a glue lemma that applies `LayerEnergy.branch_energy` to `Re f` and `Im f` and sums the `b = padExp t` level bounds into `e^{-2L}`; (ii) the physical hypotheses of `branch_energy`, `selector_recovery` and `tail_weighted`/`replacement_bound` (order induction (I)/(II), the pushforward `hpush`, the domination `hdom`, and the discard/virtual-readout cost `d`); (iii) the choice `k_r = poly(L)` and `b = O(L)` for `t ≤ n+1`, giving `h = ⌈L^C⌉` uniformly over graphs, roots and readouts in `AnalyticReadout d U B`; (iv) the case `t > n+1` via dead histories (`f ≡ 0`, `curAngle_dead`/`readoutVal_dead`).

Contributed through the Dot helper handoff resumed-forecast-20261213/validity; rechecked here (its `SpecProjection` dependency is byte-identical to the integrated one, sha256 9a8f2044...).
-/

noncomputable section

namespace CriticalCounting.ForecastLayers

open Finset Integration Integration.Selector Seeds Wiring

variable {m : ℕ} {Ω : Fin m → Type*} [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)]
  {μ : ∀ i, Ω i → ℝ}

/-- Exact real-plus-imaginary squared error at one sector. -/
def cEnergy (μ : ∀ i, Ω i → ℝ) (f : (∀ i, Ω i) → ℂ) (A : Finset (Fin m)) : ℝ :=
  energy μ (fun x => (f x).re) A + energy μ (fun x => (f x).im) A

/-- The same complex coefficient kernel for every readout. -/
theorem common_error (hμ1 : ∀ i, ∑ ω, μ i ω = 1) (f : (∀ i, Ω i) → ℂ) (h : ℕ) :
    ∑ x, pmass μ x * ‖f x - ∑ τ : BaseTest Ω h, projC μ h f τ.1 * (testFn τ.1 x : ℂ)‖^2 =
      ∑ A ∈ univ.filter (fun A : Finset (Fin m) => h.succ ≤ A.card), cEnergy μ f A := by
  unfold cEnergy
  rw [Finset.sum_add_distrib]
  unfold energy pmass
  rw [← anova_trunc_error_eq hμ1 (fun x => (f x).re) h,
    ← anova_trunc_error_eq hμ1 (fun x => (f x).im) h, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  have sq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  rw [sq, Complex.sub_re, Complex.sub_im,
    ← sum_projR_baseTest μ (le_refl h) (fun y => (f y).re) x,
    ← sum_projR_baseTest μ (le_refl h) (fun y => (f y).im) x]
  simp [Complex.re_sum, Complex.im_sum, re_projC, im_projC, mul_add]

/-- Sufficient also in the presence of zero-probability seed symbols. -/
theorem span_of_levels (hμ0 : ∀ i ω, 0 ≤ μ i ω) (hμ1 : ∀ i, ∑ ω, μ i ω = 1)
    (f : (∀ i, Ω i) → ℂ) {b : ℕ} (T : Finset (Fin m)) (S : Fin b → Finset (Fin m))
    (cover : ∀ i, i ∈ T ∨ ∃ r, i ∈ S r) (k : Fin b → ℕ) {h : ℕ}
    (budget : T.card + ∑ r, k r ≤ h) {δ : ℝ} (hδ : 0 ≤ δ)
    (err : ∑ r, ∑ A ∈ over (S r) (k r), cEnergy μ f A ≤ δ^2) :
    SpanApprox (pmass μ) (fun τ : BaseTest Ω h => testFn τ.1) f δ := by
  refine ⟨fun τ => projC μ h f τ.1, ?_⟩
  rw [common_error hμ1]
  apply (Real.sqrt_le_iff).mpr
  exact ⟨hδ, (union_bound T S cover k budget (cEnergy μ f)
    (fun A => add_nonneg (energy_nonneg hμ0 _ A) (energy_nonneg hμ0 _ A))).trans err⟩

def LevelBudget {b : ℕ} {Ω : Fin (2^b) → Type*} [∀ i, Fintype (Ω i)]
    [∀ i, DecidableEq (Ω i)] (μ : ∀ i, Ω i → ℝ) (f : (∀ i, Ω i) → ℂ)
    (h : ℕ) (δ : ℝ) : Prop :=
  ∃ k : Fin b → ℕ, 1 + ∑ r, k r ≤ h ∧
    ∑ r, ∑ A ∈ over (midpoints r) (k r), cEnergy μ f A ≤ δ^2

theorem span_of_dyadic {b : ℕ} {Ω : Fin (2^b) → Type*} [∀ i, Fintype (Ω i)]
    [∀ i, DecidableEq (Ω i)] {μ : ∀ i, Ω i → ℝ} (hμ0 : ∀ i ω, 0 ≤ μ i ω)
    (hμ1 : ∀ i, ∑ ω, μ i ω = 1) (f : (∀ i, Ω i) → ℂ) {h : ℕ} {δ : ℝ}
    (hδ : 0 ≤ δ) (hb : LevelBudget (b := b) μ f h δ) :
    SpanApprox (pmass μ) (fun τ : BaseTest Ω h => testFn τ.1) f δ := by
  obtain ⟨k, budget, err⟩ := hb
  exact span_of_levels hμ0 hμ1 f {terminal b} midpoints (dyadic_cover b) k
    (by simpa using budget) hδ err

/-- Conditional forecast bridge. The level hypotheses apply to the same
physical function for every r. They are not claims about the derivative bounds. -/
theorem forecast_of_levels {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (P : PortNumbering G d) (s : HState V d) (L : ℝ) (h : ℕ)
    (U : Set (Fin d → ℂ)) (B : ℝ)
    (hcur : ∀ t, LevelBudget (b := PortNumbering.padExp t) (P.nomSeedLaw (rootDart s) t)
      (fun σ => ((P.curAngle G (lamC d) s t (P.nomDecode (rootDart s) t σ) : ℝ) : ℂ))
      h (Real.exp (-L)))
    (hread : ∀ t, ∀ Gf ∈ AnalyticReadout d U B,
      LevelBudget (b := PortNumbering.padExp t) (P.nomSeedLaw (rootDart s) t)
        (fun σ => P.readoutVal G (lamC d) s t Gf (P.nomDecode (rootDart s) t σ))
        h (Real.exp (-L))) :
    P.ForecastEstimate s L h U B := by
  intro t
  have hn : ∀ j b, 0 ≤ P.nomSeedLaw (rootDart s) t j b := fun j b => (seedLaw_pos _ _ j b).le
  have hu : ∀ j, ∑ b, P.nomSeedLaw (rootDart s) t j b = 1 := fun j => sum_seedLaw _ _ j
  exact ⟨span_of_dyadic hn hu _ (Real.exp_pos _).le (hcur t),
    fun Gf hGf => span_of_dyadic hn hu _ (Real.exp_pos _).le (hread t Gf hGf)⟩

end CriticalCounting.ForecastLayers

