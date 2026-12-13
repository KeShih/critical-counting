import CriticalCounting.HardCore.Algorithm

/-! Merging bounded Gram approximations from the live-slot patterns. No conditioning
on a rare event and no random rejection. The normalization is rational whenever
the tolerances and the empirical weights are rational. -/
noncomputable section
namespace CriticalCounting.Product
open Finset
variable {Ω ι β : Type*} [Fintype Ω] [Fintype β]

/-- Sum the empirical measures over pieces, with a deterministic slack factor. -/
def guardedMerge (ν : β → Ω → ℝ) (ε : ℝ) (ω : Ω) : ℝ :=
  (∑ b, ν b ω) / (1 + Fintype.card β * ε)

lemma piecewise_gram (μ ν : β → Ω → ℝ) (ψ : ι → Ω → ℝ)
    {ε : ℝ} (h : ∀ b i j, |gram (μ b) ψ i j - gram (ν b) ψ i j| ≤ ε)
    (i j : ι) :
    |gram (fun ω => ∑ b, μ b ω) ψ i j - gram (fun ω => ∑ b, ν b ω) ψ i j|
      ≤ Fintype.card β * ε := by
  have sumGram (w : β → Ω → ℝ) :
      gram (fun ω => ∑ b, w b ω) ψ i j = ∑ b, gram (w b) ψ i j := by
    simp only [gram, Finset.sum_mul]
    exact Finset.sum_comm
  rw [sumGram, sumGram, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ b, |gram (μ b) ψ i j - gram (ν b) ψ i j| ≤ ∑ _b : β, ε :=
        Finset.sum_le_sum fun b _ => h b i j
    _ = _ := by simp

/-- Entrywise loss at most twice the sum of the per-pattern tolerances.
The true weights are a subprobability only IN TOTAL; the empirical ones need
not even be subprobabilities. It is essential that the list contain 1. -/
theorem guardedMerge_correct (μ ν : β → Ω → ℝ) (ψ : ι → Ω → ℝ)
    (hμ : ∀ b ω, 0 ≤ μ b ω) (hν : ∀ b ω, 0 ≤ ν b ω)
    (hm : ∑ ω, (∑ b, μ b ω) ≤ 1)
    (hψ : ∀ i ω, |ψ i ω| ≤ 1) (u : ι) (hu : ∀ ω, ψ u ω = 1)
    {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ b i j, |gram (μ b) ψ i j - gram (ν b) ψ i j| ≤ ε) :
    (∀ ω, 0 ≤ guardedMerge ν ε ω) ∧ (∑ ω, guardedMerge ν ε ω ≤ 1) ∧
      (∀ i j, |gram (fun ω => ∑ b, μ b ω) ψ i j - gram (guardedMerge ν ε) ψ i j|
        ≤ 2 * (Fintype.card β * ε)) := by
  let z : ℝ := Fintype.card β * ε
  have hz : 0 ≤ z := by unfold z; positivity
  have hp : 0 < 1 + z := by positivity
  let w := fun ω => ∑ b, μ b ω
  let v := fun ω => ∑ b, ν b ω
  have hv : ∑ ω, v ω ≤ 1 + z := by
    have hc : |(∑ ω, w ω) - (∑ ω, v ω)| ≤ z := by
      simpa only [gram, hu, one_mul, mul_one] using piecewise_gram μ ν ψ h u u
    have hh : ∑ ω, w ω ≤ 1 := hm
    linarith [(abs_le.mp hc).1]
  refine ⟨fun ω => div_nonneg (sum_nonneg fun b _ => hν b ω) hp.le, ?_, ?_⟩
  · change ∑ ω, v ω / (1 + z) ≤ 1
    rw [← Finset.sum_div, div_le_iff₀ hp, one_mul]
    exact hv
  intro i j
  have bound : |gram w ψ i j| ≤ 1 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_ hm)
    apply Finset.sum_le_sum
    intro ω _
    have hw : 0 ≤ w ω := Finset.sum_nonneg fun b _ => hμ b ω
    rw [abs_mul, abs_of_nonneg hw, abs_mul]
    exact mul_le_of_le_one_right hw
      ((mul_le_mul (hψ i ω) (hψ j ω) (abs_nonneg _) zero_le_one).trans_eq (one_mul _))
  have norm : gram (guardedMerge ν ε) ψ i j = gram v ψ i j / (1 + z) := by
    unfold gram
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro ω _
    exact div_mul_eq_mul_div (v ω) (1 + z) _
  have err : |gram w ψ i j - gram v ψ i j| ≤ z := piecewise_gram μ ν ψ h i j
  rw [norm]
  change |gram w ψ i j - gram v ψ i j / (1 + z)| ≤ 2 * z
  rw [sub_div' hp.ne', abs_div, abs_of_pos hp, div_le_iff₀ hp]
  rw [show gram w ψ i j * (1 + z) - gram v ψ i j =
    (gram w ψ i j - gram v ψ i j) + gram w ψ i j * z by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg hz]
  nlinarith [mul_le_mul_of_nonneg_right bound hz, sq_nonneg z]

/-- Allocate a total Gram budget over the 2^d live-slot indicators, including
the all-dead pattern. The denominator is nonzero also for d = 0. -/
lemma pattern_budget (d : ℕ) (εG : ℝ) :
    2 * ((Fintype.card (Fin d → Bool) : ℝ) * (εG / (2 * (2 : ℝ) ^ d))) = εG := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  push_cast
  field_simp

end CriticalCounting.Product

