import CriticalCounting.Walks.Prop31.Word.Second
import CriticalCounting.Walks.Prop31.Word.Short

/-!
# Walks Prop 3.1, lane L13: (eq:one) with the first two terms of (eq:remaining) bounded

Paper (*Critical Ising and hard-core counting by compressing walks*, §9.2, tex 816–823):

> [...] reduce (eq:one) to bounding `𝒮 M_t² + 𝒮(M_t^{2−r} H_{pt}) + 𝒮(E_γ Σ_{s<σ} I_s)`. [...]
> The first term is (eq:M). [...] Hölder with (eq:M) bounds the second term.

This file combines `reduction_remaining` (B4.2.13–B4.2.14) with the bounds of the first two terms
(`eqM`, B4.2.2; `secondTerm_young` + `secondTerm_Hq`, B4.2.16), leaving only the third term
`𝒮(1_{ord} E_γ Σ_{s<σ} I_s)` (lane L14) and the explicit error terms.

## Main statement
* **`oneWord_le_third`**: `oneWord ≤ Cᴴ·(B₁ + B₂) + Cᴵ·𝒮(1_{ord}E_γΣI) + Cᴹ·B₁ + Cᶜ·(B₁ + Σ_pP(p)Σ_jℓ_j) + Err`,
  where `B₁` bounds `𝒮 M²` (supply `eqM`) and `B₂` bounds `𝒮 H_{pt}^{2/r}` (supply `secondTerm_Hq`).
* `rpow_le_one_add_sq`: `x^{2−r} ≤ 1 + x²`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CriticalCounting.Walks.Prop31.Word

open CriticalCounting CriticalCounting.Walks.HardCore CriticalCounting.Walks.Prop31.Lift
  CriticalCounting.Walks.Prop31.Scale CriticalCounting.Walks.Prop31.Predict

lemma rpow_le_one_add_sq {x r : ℝ} (hx : 0 ≤ x) (hr0 : 0 < r) (hr2 : r ≤ 2) :
    x ^ (2 - r) ≤ 1 + x ^ 2 := by
  have h := young_rpow hx zero_le_one hr0 hr2
  rw [mul_one, Real.one_rpow, Real.rpow_two] at h
  nlinarith [sq_nonneg x]

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} (P : PortNumbering G d) (Sst : Finset V) {m : ℕ} {ℓ : Fin m → ℕ}
  (σ : Fin m → Dart V d) (q : Fin m → V) (ρ : Anova.PW (fun j => Word d (ℓ j)))

/-- **(eq:one) up to the third term of (eq:remaining).** -/
theorem oneWord_le_third (hd2 : 2 ≤ d) (c0 : Ctx V d (Supp ρ)) (hρw : c0.ρw = rhoS ρ)
    (Ret : Pref d → Prop) [DecidablePred Ret] (H : ℕ)
    (I : Pref d → (j : Fin m) → ℕ → Word d (ℓ j) → Word d H → ℕ → ℝ)
    {Ccv Ccr Dens Cβ CM C η r Pc ε₁ εP Crb CMr εcut B₁ B₂ : ℝ} {k jc N : ℕ}
    (hT : ∀ p ∈ prefTree P c0.st, Ret p → ∀ j, TypeHyps P ρ (ctxOf σ ρ c0 p j) (by omega)
      (ρ.p j) (termOf P Sst σ q ρ c0 p j) Ccv Ccr Dens Cβ CM C r Pc ε₁ N
      (fun t χ => (ctxOf σ ρ c0 p j).Rrem P (by omega) H (I p j t χ) Crb CMr εcut r χ t))
    (hcrude : ∀ p j χ, ρ.p j χ ≠ 0 → termOf P Sst σ q ρ c0 p j χ ≤ Ccr)
    (hI : ∀ p j t χ γ s, 0 ≤ I p j t χ γ s) (hε₁ : 0 ≤ ε₁)
    (hnr : ∑ p ∈ (prefTree P c0.st).filter (fun p => ¬ Ret p), Hist.mu P c0.st p.1 p.2 ≤ εP)
    (hT1 : sumS P c0.st ρ (fun p j χ t => (ctxOf σ ρ c0 p j).μC P χ t ^ 2) ≤ B₁)
    (hT2 : sumS P c0.st ρ (fun p j χ t => (ctxOf σ ρ c0 p j).Hpt P χ t ^ (2 / r)) ≤ B₂)
    (hCcv : 0 ≤ Ccv) (hC : 0 < C) (hCβ : 0 < Cβ) (hη : 0 < η) (hr1 : 1 ≤ r) (hr2 : r ≤ 2)
    (hk : 1 ≤ k) (hCcr : 0 ≤ Ccr) (hDens : 0 ≤ Dens) (hCrb : 0 ≤ Crb) (hCMr : 0 ≤ CMr)
    (hεcut : 0 ≤ εcut) (hτ₀ : 0 ≤ c0.τ₀) :
    (sysOf P Sst ℓ σ q ρ).oneWord c0.α c0.s c0.sg c0.st c0.D c0.u ≤
      6 * (N + 1) * Ccv * coefR (d := d) Cβ CM η Pc k * Crb * CMr ^ r * c0.τ₀⁻¹ * (c0.R₀ + 1) *
          (B₁ + B₂) +
      6 * (N + 1) * Ccv * coefR (d := d) Cβ CM η Pc k * Crb *
          sumS P c0.st ρ (fun p j χ t => if (ctxOf σ ρ c0 p j).oC P χ t then
            (ctxOf σ ρ c0 p j).EIc P (by omega) H (I p j t χ) χ t else 0) +
      6 * (N + 1) * Ccv * coefM (d := d) C jc * B₁ +
      6 * (N + 1) * Ccv * coefR (d := d) Cβ CM η Pc k * Crb * CMr ^ r * εcut *
          (B₁ + ∑ p ∈ prefTree P c0.st, Hist.mu P c0.st p.1 p.2 * ∑ j, (ℓ j : ℝ)) +
      (∑ p ∈ prefTree P c0.st, Hist.mu P c0.st p.1 p.2 * ∑ j,
          (6 * (N + 1) * (N + 1) * Ccv * errW (d := d) Pc C η jc (ℓ j) +
            errT Ccr Dens Cβ CM η ε₁ k jc (ℓ j)) + Ccr * m * εP) := by
  have hr0 : 0 < r := by linarith
  have h := reduction_remaining P Sst σ q ρ hd2 c0 hρw Ret H I hT hcrude hI hε₁ hnr hCcv hC hCβ hη
    hr1 hr2 hk hCcr hDens hCrb hCMr hεcut hτ₀ (jc := jc)
  refine h.trans ?_
  -- coefficients are nonnegative
  have hcR : 0 ≤ coefR (d := d) Cβ CM η Pc k := by unfold coefR; positivity
  have hcM : 0 ≤ coefM (d := d) C jc := by
    unfold coefM; have := sq_nonneg (kappa d); positivity
  have hN : (0 : ℝ) ≤ 6 * (N + 1) * Ccv := by positivity
  have hτ : 0 ≤ c0.τ₀⁻¹ := inv_nonneg.2 hτ₀
  have hCr : 0 ≤ CMr ^ r := Real.rpow_nonneg hCMr r
  -- the second term
  have hS2 : sumS P c0.st ρ (fun p j χ t => if (ctxOf σ ρ c0 p j).oC P χ t then
      (ctxOf σ ρ c0 p j).μC P χ t ^ (2 - r) * (ctxOf σ ρ c0 p j).Hpt P χ t else 0) ≤ B₁ + B₂ :=
    (secondTerm_young P σ ρ c0 hr0 hr2).trans (add_le_add hT1 hT2)
  -- the cutoff term
  have hS4 : sumS P c0.st ρ (fun p j χ t => if (ctxOf σ ρ c0 p j).oC P χ t then
      (ctxOf σ ρ c0 p j).μC P χ t ^ (2 - r) else 0) ≤
      B₁ + ∑ p ∈ prefTree P c0.st, Hist.mu P c0.st p.1 p.2 * ∑ j, (ℓ j : ℝ) := by
    have h1 := sumS_lin P (V' := V) ρ c0.st 1 1 0 (fun p j χ t => (ctxOf σ ρ c0 p j).μC P χ t ^ 2)
      (fun _ _ _ _ => 1) (fun _ _ _ _ => 0)
    simp only [one_mul, zero_mul, add_zero] at h1
    have hone : sumS P c0.st ρ (fun _ _ _ _ => (1 : ℝ)) =
        ∑ p ∈ prefTree P c0.st, Hist.mu P c0.st p.1 p.2 * ∑ j, (ℓ j : ℝ) := by
      unfold sumS
      refine sum_congr rfl fun p _ => congrArg _ (sum_congr rfl fun j _ => ?_)
      simp only [sum_const, card_range, nsmul_eq_mul, mul_one]
      rw [← sum_mul, ρ.sum_one, one_mul]
    calc _ ≤ sumS P c0.st ρ (fun p j χ t => (ctxOf σ ρ c0 p j).μC P χ t ^ 2 + 1) := by
          refine sumS_mono P c0.st ρ fun p j χ t => ?_
          have hμ : 0 ≤ (ctxOf σ ρ c0 p j).μC P χ t := (Real.sqrt_nonneg _).trans (le_max_left _ _)
          split_ifs
          · linarith [rpow_le_one_add_sq hμ hr0 hr2]
          · positivity
      _ = _ := h1
      _ ≤ _ := by rw [hone]; linarith
  gcongr

end CriticalCounting.Walks.Prop31.Word
