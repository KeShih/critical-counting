import DegreeFree.Ising.Rule
import CriticalCounting.Walks.Ising.Lists

/-!
At most one coordinate of the projected-away part is used in a retry.
The sum of the numerator perturbation and the price perturbation is
therefore at most the child error, without a dimension factor.
-/

namespace CriticalCounting.Threshold.Spin
open Finset CriticalCounting.Walks.Ising CriticalCounting.Walks.Ising.Lists
open CriticalCounting.Walks.Ising.TurnNet (l1)
noncomputable section
variable {D : Type} [Fintype D]

theorem l1_triangle (u v w : D → ℝ) :
    l1 (u - w) ≤ l1 (u - v) + l1 (v - w) := by
  classical
  simpa only [sub_add_sub_cancel] using l1_add_le (u-v) (v-w)

theorem l1_sub (u v : D → ℝ) : l1 (u-v) ≤ l1 u + l1 v := by
  classical
  simpa only [sub_eq_add_neg,l1_neg] using l1_add_le u (-v)

def sizeFactor (D : Type) [Fintype D] : ℝ := 3 * Fintype.card D + 1

theorem sizeFactor_ge (D : Type) [Fintype D] : 1 ≤ sizeFactor D := by
  unfold sizeFactor
  exact le_add_of_nonneg_left (by positivity)

theorem sizeFactor_pos (D : Type) [Fintype D] : 0 < sizeFactor D :=
  zero_lt_one.trans_le (sizeFactor_ge D)

def gap (u v : D → ℝ) : ℝ := l1 (u - v) / sizeFactor D

theorem gap_nonneg (u v : D → ℝ) : 0 ≤ gap u v := by
  classical
  exact div_nonneg (l1_nonneg _) (sizeFactor_pos _).le

theorem gap_le {u v : D → ℝ} (hu : l1 u ≤ 1) (hv : ∀ c, |v c| ≤ 3) :
    gap u v ≤ 1 := by
  have h' : l1 v ≤ ∑ _ : D, (3:ℝ) := sum_le_sum fun c _ => hv _
  rw [sum_const,card_univ,nsmul_eq_mul] at h'
  rw [gap,div_le_iff₀ (sizeFactor_pos D),one_mul,sizeFactor]
  linarith only [hu,h',l1_sub u v]

namespace Rule.Valid
variable [DecidableEq D] {r : Rule D}

theorem perturb (h : r.Valid) (x y : D → ℝ) :
    l1 (r.base x - r.base y) + |r.price x - r.price y| ≤ l1 (x-y) := by
  have hh : |r.price x - r.price y| ≤ |x r.retry - y r.retry| := by
    rw [price,price,← mul_sub,abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) h.rate
  have he : (∑ c : D, if c = r.retry then |r.price x - r.price y| else 0) =
      |r.price x - r.price y| := by simp
  rw [← he,l1,l1,← sum_add_distrib]
  apply sum_le_sum
  intro c _
  simp only [Pi.sub_apply]
  by_cases hc : c ∈ r.cut
  · by_cases hr : c = r.retry
    · subst c
      simpa [base,mask,hc] using hh
    · simp [base,mask,hc,hr]
  · have hz : (if c = r.retry then |r.price x - r.price y| else 0) = 0 := by
      rcases h.disjoint with hm|hm
      · simp [price,hm]
      · exact ite_eq_right (fun heq : c = r.retry => hc (heq.symm ▸ hm))
    rw [hz,add_zero,base,base]
    simp only [mask,hc,ite_false,add_sub_add_left_eq_sub,← mul_sub,abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) h.gain

theorem step_difference (h : r.Valid) (x y z w : D → ℝ) (hz : l1 z ≤ 1) :
    l1 (r.step x z - r.step y w) ≤ l1 (x-y) + |r.price y| * l1 (z-w) := by
  have he : r.step x z - r.step y w =
      (r.base x - r.base y - (r.price x - r.price y) • z) - r.price y • (z-w) := by
    funext c
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,step]
    ring
  rw [he]
  refine (l1_sub _ _).trans ?_
  rw [l1_smul]
  apply add_le_add_left
  refine (l1_sub _ _).trans ?_
  rw [l1_smul]
  exact (add_le_add le_rfl (mul_le_of_le_one_right (abs_nonneg _) hz)).trans (h.perturb x y)

theorem advance (h : r.Valid) {x y z u : D → ℝ} (hp : |r.price y| ≤ 1/3)
    (hz : l1 z ≤ 1) : gap u (r.solve y) ≤
    gap x y + |r.price y| * gap z (r.solve y) + l1 (u - r.step x z) := by
  have ht := (l1_triangle u (r.step x z) (r.solve y)).trans
    (add_le_add le_rfl ((congrArg (fun v => l1 (r.step x z - v)) (solved hp)).le.trans
      (h.step_difference _ _ _ _ hz)))
  have hg := div_le_div_of_nonneg_right ht (sizeFactor_pos D).le
  rw [add_div,add_div,mul_div_assoc] at hg
  have hf : l1 (u - r.step x z) / sizeFactor D ≤ l1 (u - r.step x z) :=
    div_le_self (l1_nonneg _) (sizeFactor_ge _)
  unfold gap
  linarith only [hg,hf]

end Rule.Valid
end
end CriticalCounting.Threshold.Spin
