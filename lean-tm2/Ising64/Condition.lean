import DegreeFree.Ising.Gram

/-! Divide the Gram entries by the mass of the table key. A key of
mass zero gives all zeroes. This avoids a factor equal to the number
of keys in the sum of local errors. -/
namespace CriticalCounting.Threshold.Spin.Fast
open Finset Slot CriticalCounting.Walks.Ising CriticalCounting.Walks.Ising.Lists
variable {E : Type} [DecidableEq E] [Fintype E] {d : ℕ} [NeZero d]

def oracle (L : Layout E d) (a : Slot E) (S : Finset E) : Oracle E d :=
  fun h k l r => L.oracle a S h k l r / L.avoid a S k h ∅

noncomputable section
def conditional (μ : Finset E → ℝ) (x : Finset E) := μ x / ∑ y, μ y

variable {μ : Finset E → ℝ}

omit [DecidableEq E] in
theorem cond_nonneg (hμ : ∀ x, 0 ≤ μ x) (x) : 0 ≤ conditional μ x :=
  div_nonneg (hμ _) (sum_nonneg fun y _ => hμ y)

omit [DecidableEq E] in
theorem cond_le (μ : Finset E → ℝ) : ∑ x, conditional μ x ≤ 1 := by
  unfold conditional
  rw [← sum_div]
  by_cases h : (∑ y, μ y) = 0
  · simp [h]
  · rw [div_self h]

omit [DecidableEq E] in
theorem uncondition (hμ : ∀ x, 0 ≤ μ x) {f : Finset E → ℝ} {q : ℝ}
    (h : ∑ x, conditional μ x * f x ≤ q) :
    ∑ x, μ x * f x ≤ (∑ x, μ x) * q := by
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h (sum_nonneg fun y _ => hμ y))
  rw [mul_sum]
  refine sum_congr rfl (fun x hx => ?_)
  by_cases hz : (∑ y, μ y) = 0
  · have he : μ x = 0 := le_antisymm ((single_le_sum (f := μ) (fun y _ => hμ y) hx).trans_eq hz) (hμ x)
    rw [hz,zero_mul,he,zero_mul]
  · rw [conditional,← mul_assoc,mul_div_cancel₀ _ hz]

def Accurate (P : Program E d) (G : Oracle E d) (a : Slot E) (S : Finset E) : Prop :=
  ∀ h k, Represents (network E) (conditional (P.layout.law a S h k)) (G h k)

theorem accurate (P : Program E d) (a : Slot E) (S : Finset E) :
    Accurate P (oracle P.layout a S) a S := by
  intro h k l r
  have he : (P.layout.avoid a S k h ∅ : ℝ) = ∑ T, P.layout.law a S h k T := by
    simp [P.layout.avoid_sum]
  rw [oracle,Rat.cast_div,he,P.exact_oracle a S h k l r,sum_div]
  exact sum_congr rfl fun T _ => by unfold conditional; ring

#print axioms accurate
end
end CriticalCounting.Threshold.Spin.Fast
