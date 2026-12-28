import CritFPTAS.SCClkSibMajN_bad_ll_pair

/-!
# BAD-L helper (private split of `bad_ll`): small facts for the final assembly

The decomposition of `κ` into its scale part and its prefix part, the large side as the left side of
`badll_c13`, and the comparisons `Φ(i)+Φ(i') ≤ Σ_{children} Φ`, `W*(i') ≤ Σ_{dist ≤ 1} W*`.
AI work, not human-reviewed.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace CritFPTAS
namespace SCClkSib
namespace SM

open Finset SimpleGraph SCClkRows SCClkRows.NP

/-- The scale part of `κ` (the factor of `2^{-Q₁}`). -/
def badllA1 (d : ℕ) (Cb cb Cm cm c CJ J θ : ℝ) (D₁ p : ℕ) : ℝ :=
  rdCR d ^ 2 * (badllPre d Cb (D₁ + p) * badllPre d Cm 0 *
      (4 * (Real.sqrt CJ * (((2 * p + 8).factorial : ℝ) * (2 / min cb (c / 2)) ^ (2 * p + 8) +
        2 ^ J) * 4 ^ p))) +
    rdCR d ^ 2 * (badllPre d Cb (D₁ + p) * badllPre d Cm 0 *
      (4 * (((2 * p + 8).factorial : ℝ) * (2 / min cb cm) ^ (2 * p + 8) * 4 ^ p))) +
    θ * (rdCR d ^ 2 * (badllPre d Cm 0 * Real.sqrt CJ * badllPre d Cb (D₁ + p) * (4 ^ p * 2)))

/-- The prefix part of `κ` times `L`. -/
def badllZ (d : ℕ) (Cb Cm : ℝ) (D₁ p Q₁ Q₂ : ℕ) : ℝ :=
  rdCR d ^ 2 * (badllPre d Cb (D₁ + p + 1) * (2 * badllPre d Cm 1)) *
    (2 * badllK0 Q₁ Q₁ p + badllK0 Q₁ Q₂ p)

theorem badllKappa_eq (d : ℕ) (Cb cb Cm cm c CJ J θ : ℝ) (D₁ p Q₁ Q₂ L : ℕ) :
    badllKappa d Cb cb Cm cm c CJ J θ D₁ p Q₁ Q₂ L =
      badllA1 d Cb cb Cm cm c CJ J θ D₁ p * ((1 : ℝ) / 2) ^ Q₁ +
        badllZ d Cb Cm D₁ p Q₁ Q₂ / L := by
  unfold badllKappa badllA1 badllZ
  ring

theorem badllA1_nonneg (d : ℕ) {Cb cb Cm cm c CJ J θ : ℝ} (hCb : 0 ≤ Cb) (hcb : 0 < cb)
    (hCm : 0 ≤ Cm) (hcm : 0 < cm) (hc : 0 < c) (hθ : 0 ≤ θ) (D₁ p : ℕ) :
    0 ≤ badllA1 d Cb cb Cm cm c CJ J θ D₁ p := by
  have h1 : 0 < min cb (c / 2) := lt_min hcb (by positivity)
  have h2 : 0 < min cb cm := lt_min hcb hcm
  have hA := badllPre_nonneg d hCb (D₁ + p)
  have hB := badllPre_nonneg d hCm 0
  unfold badllA1
  refine add_nonneg (add_nonneg ?_ ?_) ?_
  · exact mul_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg hA hB) (mul_nonneg (by norm_num)
      (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (add_nonneg (mul_nonneg (Nat.cast_nonneg _)
        (pow_nonneg (div_nonneg (by norm_num) h1.le) _)) (Real.rpow_nonneg (by norm_num) _)))
          (pow_nonneg (by norm_num) _))))
  · exact mul_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg hA hB) (mul_nonneg (by norm_num)
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (div_nonneg (by norm_num) h2.le) _))
        (pow_nonneg (by norm_num) _))))
  · exact mul_nonneg hθ (mul_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg (mul_nonneg hB
      (Real.sqrt_nonneg _)) hA) (by positivity)))

theorem badllZ_nonneg (d : ℕ) {Cb Cm : ℝ} (hCb : 0 ≤ Cb) (hCm : 0 ≤ Cm) (D₁ p Q₁ Q₂ : ℕ) :
    0 ≤ badllZ d Cb Cm D₁ p Q₁ Q₂ := by
  have := badllPre_nonneg d hCb (D₁ + p + 1)
  have := badllPre_nonneg d hCm 1
  have := badllK0_nonneg Q₁ Q₁ p
  have := badllK0_nonneg Q₁ Q₂ p
  unfold badllZ; positivity

theorem badllKappa_nonneg (d : ℕ) {Cb cb Cm cm c CJ J θ : ℝ} (hCb : 0 ≤ Cb) (hcb : 0 < cb)
    (hCm : 0 ≤ Cm) (hcm : 0 < cm) (hc : 0 < c) (hθ : 0 ≤ θ) (D₁ p Q₁ Q₂ L : ℕ) :
    0 ≤ badllKappa d Cb cb Cm cm c CJ J θ D₁ p Q₁ Q₂ L := by
  rw [badllKappa_eq]
  have := badllA1_nonneg d hCb hcb hCm hcm hc hθ D₁ p (CJ := CJ) (J := J)
  have := badllZ_nonneg d hCb hCm D₁ p Q₁ Q₂
  positivity

theorem badllKb_nonneg (d : ℕ) {Cb Cm : ℝ} (hCb : 0 ≤ Cb) (hCm : 0 ≤ Cm) (D₁ p Q₁ Q₂ : ℕ) :
    0 ≤ badllKb d Cb Cm D₁ p Q₁ Q₂ := by
  have := badllPre_nonneg d hCb (D₁ + p)
  have := badllPre_nonneg d hCm 0
  have := badllK0_nonneg Q₁ Q₁ p
  have := badllK0_nonneg Q₁ Q₂ p
  unfold badllKb; positivity

section facts

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The integrated squared large-row arm is the left side of `badll_c13`. -/
theorem badll_I2_eq {T : Finset V} {b : V → ℝ} {α δ : ℝ} {d j : ℕ} (A M' : ℝ) (x : V) :
    badllI2 G T b α δ d j
      (badllU G T b α δ d j (fun m w => IsLargeRow G d A M' (Nat.log 2 m) w) x) =
    ∑ k ∈ range (j + 1), ∑ r ∈ (rdM G T b δ j).recs k,
      (rdM G T b δ j).recordProb r * (rdM G T b δ j).ε *
        ∑ z, (∑ w, sibBt G T b α δ d j r x w * badllFL G T b α δ d A M' j r w z) ^ 2 := by
  unfold badllI2
  refine sum_congr rfl fun k hk => sum_congr rfl fun r hr => ?_
  congr 1
  refine sum_congr rfl fun z _ => ?_
  have hk' : k ≤ j := Nat.lt_succ_iff.mp (mem_range.mp hk)
  rw [← badll_aggL_eq x A M' hr hk' z]
  rfl

theorem badll_two_le_sum {s : Finset V} {f : V → ℝ} (hf : ∀ x, 0 ≤ f x) {i i' : V} (hne : i ≠ i')
    (hi : i ∈ s) (hi' : i' ∈ s) : f i + f i' ≤ ∑ x ∈ s, f x := by
  rw [← sum_pair hne]
  exact sum_le_sum_of_subset_of_nonneg (by
    intro x hx; rw [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption)
    (fun x _ _ => hf x)

theorem badll_le_ballSum1 {f : V → ℝ} (hf : ∀ x, 0 ≤ f x) {v i : V} (hvi : G.Adj v i) :
    f i ≤ ballSum G f 1 v := by
  unfold ballSum
  refine single_le_sum (f := f) (fun y _ => hf y) ?_
  simp only [ballG, mem_filter, mem_univ, true_and]
  exact ⟨SimpleGraph.Walk.cons hvi SimpleGraph.Walk.nil, by simp⟩

theorem badll_ballSum_nonneg {f : V → ℝ} (hf : ∀ x, 0 ≤ f x) (r : ℕ) (v : V) :
    0 ≤ ballSum G f r v := sum_nonneg fun y _ => hf y

end facts

end SM
end SCClkSib
end CritFPTAS
