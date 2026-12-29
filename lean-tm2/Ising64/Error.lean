import Ising64.Unit

/-! The true and approximate branch answers have one-norm at most
one. The resulting cap of two holds before integrating any noise. -/
namespace CriticalCounting.Threshold.Spin.Fast
open Finset Slot CriticalCounting.Walks.Ising CriticalCounting.Walks.Ising.Lists
open CriticalCounting.Walks.Ising.TurnNet (l1)
noncomputable section
variable {D : Type} [Fintype D] {d : ℕ}

def err (x y : D → ℝ) := l1 (x-y)

theorem err_nonneg (x y : D → ℝ) : 0 ≤ err x y := by classical exact l1_nonneg _

theorem err_eq (x y : D → ℝ) : err x y = gap x y * sizeFactor D :=
  (div_mul_cancel₀ _ (sizeFactor_pos D).ne').symm

@[simp] theorem err_zero (x : D → ℝ) : err x x = 0 := by simp [err,l1]

theorem convex (j : Fin d) (x y x' y' : D → ℝ) :
    err (blended d j.val x y) (blended d j.val x' y') ≤
      blend d j.val (err x x') (err y y') := by
  rw [err_eq,err_eq x,err_eq y]
  refine (mul_le_mul_of_nonneg_right (gap_blend j x y x' y') (sizeFactor_pos _).le).trans_eq ?_
  unfold blend
  ring

theorem advance [DecidableEq D] {r : Rule D} (h : r.Valid) {x y z u : D → ℝ}
    (hp : |r.price y| ≤ 1/3) (hz : l1 z ≤ 1) :
    err u (r.solve y) ≤ err x y + |r.price y| * err z (r.solve y) + l1 (u-r.step x z) := by
  rw [add_comm]
  refine (l1_triangle u (r.step x z) (r.solve y)).trans (add_le_add le_rfl ?_)
  exact (congrArg (fun v => l1 (r.step x z - v)) (Rule.solved hp)).le.trans
    (h.step_difference _ _ _ _ hz)

variable {E : Type} [Fintype E] [DecidableEq E] [NeZero d]
theorem root_err (v : Deck E d) (a : Slot E) (S : Finset E) (y : Slot E → ℝ) :
    err (answer (rootMix v a) S) y ≤
      average d (fun i => err (answer (v (start a i)) S) y) := by
  simp only [err_eq]
  refine (mul_le_mul_of_nonneg_right (rootMix_gap v a S y) (sizeFactor_pos _).le).trans_eq ?_
  rw [average,average,← sum_mul]
  ring

#print axioms root_err
end
end CriticalCounting.Threshold.Spin.Fast
