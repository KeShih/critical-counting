import CritFPTAS.SCPositiveSplit
import CritFPTAS.SCPositiveN_f5

/-!
# SC-POSITIVE node `[MINIMAX]` from `[MM-SION]` (sorry-free)

Design report: `formalization/reports/SCPOSITIVE-design.md` §14 (node table §14.1, hint §14.2).
Proves `minimax_proof : PosMMSionStmt d → PosMinimaxStmt d`. AI work, not human-reviewed.

Source (positive.md §3): "Apply bilinear minimax on the two compact convex sets to obtain a common
`η` with `T^⊤T≼C(L+η)`. Use `τ=min(1,η)`. … Hence `T^⊤T≼C(L+τ)`."

Proof. `[MM-SION]` gives `η ≥ 0`, `Ση² ≤ Θ` and `‖Tg‖² ≤ C₀(𝓔(g) + Σηg²)` for all `g`. Put
`τ = min(1,η)`, so `0 ≤ τ ≤ 1` and `Στ² ≤ Ση² ≤ Θ`. Split `g = g₁ + g₂` with
`g₁ = g·1{η ≤ 1}`, `g₂ = g·1{η > 1}`. Then
* `‖Tg‖² ≤ 2‖Tg₁‖² + 2‖Tg₂‖²` (`rowAp` is linear in `g`; `(a+b)² ≤ 2a²+2b²`);
* `‖Tg₁‖² ≤ C₀(𝓔(g₁) + Σηg₁²)` (`[MM-SION]`), with `Σηg₁² ≤ Στg²` (`η = τ` on `{η ≤ 1}`) and
  `𝓔(g₁) = 𝓔(g + (−g₂)) ≤ 2𝓔(g) + 2𝓔(−g₂) ≤ 2𝓔(g) + 4‖g₂‖²`;
* `‖Tg₂‖² ≤ C_T‖g₂‖²` (third clause of `IsF6`), with `‖g₂‖² ≤ Στg²` (`τ = 1` on `{η > 1}`).
Altogether `‖Tg‖² ≤ 4C₀𝓔(g) + (10C₀ + 2C_T)Στg² ≤ (10C₀ + 2C_T)(𝓔(g) + Στg²)`.

Reused: `energyP0_add_le`, `energyP0_le_two_f5` (`SCPositiveN_f5`), `energyP0_nonneg`
(`SCPositiveBasic`), `rowAp`, `IsF6` (`SCPositiveDefs`), `PosMMSionStmt` (`SCPositiveSplit`),
`PosMinimaxStmt` (`SCPositiveStmts`); Mathlib `add_sq_le`, `pow_le_pow_left₀`, `min_le_left`,
`min_le_right`, `min_eq_left`, `min_eq_right`, `mul_le_mul_of_nonneg_left`. Helper names carry the
prefix `minimax_` (assembly imports all proof files together).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCPositive

open Finset

section minimax_aux

variable {V : Type} [Fintype V] [DecidableEq V] {ι : Type} [Fintype ι] [DecidableEq ι]

/-- `T(f + g) = Tf + Tg` row by row. -/
lemma minimax_rowAp_add (T : ι → V → ℝ) (f g : V → ℝ) (i : ι) :
    rowAp T (fun x => f x + g x) i = rowAp T f i + rowAp T g i := by
  unfold rowAp
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun y _ => by ring

/-- `‖T(f + g)‖² ≤ 2‖Tf‖² + 2‖Tg‖²`. -/
lemma minimax_sq_add_le (T : ι → V → ℝ) (f g : V → ℝ) :
    ∑ i, rowAp T (fun x => f x + g x) i ^ 2 ≤
      2 * ∑ i, rowAp T f i ^ 2 + 2 * ∑ i, rowAp T g i ^ 2 := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [minimax_rowAp_add, ← mul_add]
  exact add_sq_le

end minimax_aux

/-- **[MINIMAX] from [MM-SION]** (positive.md §3: "Apply bilinear minimax on the two compact convex
sets to obtain a common `η` with `T^⊤T≼C(L+η)`. Use `τ=min(1,η)`. … Hence `T^⊤T≼C(L+τ)`.").
The constant is `C = 10 C₀ + 2 C_T`, `C₀` the constant of `[MM-SION]` at `C_T`. -/
theorem minimax_proof {d : ℕ} (hd : 2 ≤ d) (h_mm_sion : PosMMSionStmt d) : PosMinimaxStmt d := by
  intro CT hCT
  obtain ⟨C₀, hC₀, H⟩ := h_mm_sion CT hCT
  refine ⟨10 * C₀ + 2 * CT, by positivity, fun V _ _ G _ hdeg Θ hΘ ι _ _ T hT => ?_⟩
  obtain ⟨η, hη0, hηΘ, hηT⟩ := H V G hdeg Θ hΘ ι T hT
  have hτ0 : ∀ x, 0 ≤ min 1 (η x) := fun x => le_min zero_le_one (hη0 x)
  refine ⟨fun x => min 1 (η x), fun x => ⟨hτ0 x, min_le_left _ _⟩, ?_, ?_⟩
  · -- `Σ τ² ≤ Σ η² ≤ Θ`
    refine le_trans (Finset.sum_le_sum fun x _ => ?_) hηΘ
    exact pow_le_pow_left₀ (hτ0 x) (min_le_right _ _) 2
  · intro g
    -- the split `g = g₁ + g₂` on `{η ≤ 1}`
    set g₁ : V → ℝ := fun x => if η x ≤ 1 then g x else 0 with hg₁
    set g₂ : V → ℝ := fun x => if η x ≤ 1 then 0 else g x with hg₂
    set g₃ : V → ℝ := fun x => -g₂ x with hg₃
    set S : ℝ := ∑ x, min 1 (η x) * g x ^ 2 with hS
    have hsplit : g = fun x => g₁ x + g₂ x := by
      funext x; simp only [hg₁, hg₂]; split_ifs <;> ring
    have hg13 : g₁ = fun x => g x + g₃ x := by
      funext x; simp only [hg₁, hg₂, hg₃]; split_ifs <;> ring
    -- `𝓔(g₁) ≤ 2𝓔(g) + 4‖g₂‖²`
    have hg3sq : ∑ x, g₃ x ^ 2 = ∑ x, g₂ x ^ 2 :=
      Finset.sum_congr rfl fun x _ => by simp only [hg₃]; ring
    have hE1 : SCGen.energyP0 G d g₁ ≤ 2 * SCGen.energyP0 G d g + 4 * ∑ x, g₂ x ^ 2 := by
      have h1 := energyP0_add_le G d g g₃
      have h2 := energyP0_le_two_f5 G d hdeg g₃
      rw [← hg13] at h1
      rw [hg3sq] at h2
      linarith
    -- `Σ η g₁² ≤ Σ τ g²`
    have hη1 : ∑ x, η x * g₁ x ^ 2 ≤ S := by
      refine Finset.sum_le_sum fun x _ => ?_
      simp only [hg₁]
      split_ifs with hx
      · rw [min_eq_right hx]
      · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
        exact mul_nonneg (hτ0 x) (sq_nonneg _)
    -- `‖g₂‖² ≤ Σ τ g²`
    have hg2S : ∑ x, g₂ x ^ 2 ≤ S := by
      refine Finset.sum_le_sum fun x _ => ?_
      simp only [hg₂]
      split_ifs with hx
      · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
        exact mul_nonneg (hτ0 x) (sq_nonneg _)
      · rw [min_eq_left (le_of_lt (not_le.mp hx)), one_mul]
    have hT1 := hηT g₁
    have hT2 := hT.2.2 g₂
    have hadd := minimax_sq_add_le T g₁ g₂
    have hlhs : ∑ i, rowAp T g i ^ 2 = ∑ i, rowAp T (fun x => g₁ x + g₂ x) i ^ 2 := by
      rw [← hsplit]
    have hE0 := energyP0_nonneg G d g
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun x _ => mul_nonneg (hτ0 x) (sq_nonneg _)
    have hA : SCGen.energyP0 G d g₁ + ∑ x, η x * g₁ x ^ 2 ≤ 2 * SCGen.energyP0 G d g + 5 * S := by
      linarith
    have hB := mul_le_mul_of_nonneg_left hA hC₀
    have hB2 := mul_le_mul_of_nonneg_left hg2S hCT
    rw [hlhs]
    nlinarith [mul_nonneg hC₀ hE0, mul_nonneg hCT hE0]

end CritFPTAS.SCPositive
