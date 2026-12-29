import Ising64.BatchNorm

/-! Squared one-norm cost of a balanced compression in a unit-mass law. -/
namespace CriticalCounting.Threshold.Spin.Fast
open Finset CriticalCounting.Walks.Ising CriticalCounting.Walks.Ising.Lists

variable {D V : Type} [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V]
  (N : TurnNet V D ℚ) {μ : Finset V → ℝ} {G : Gram D} {M : ℕ} {m : Mix D}

theorem batch_sq (hμ : ∀ S, 0 ≤ μ S) (h1 : ∑ S, μ S ≤ 1)
    (hG : Represents N μ G) (hM : 1 ≤ M) (hm : IsProb m) (h : ℕ) :
    ∑ S, μ S * ∑ i, (mans N (batch G M h m) S i - mans N m S i)^2 ≤
      ((h:ℝ)+1)^2 / M := by
  rw [← encode_sq N μ hμ]
  have hh := pow_le_pow_left₀ (norm_nonneg _) (encode_batch N μ hμ h1 hG hM hm.1 h) 2
  rw [hm.2,Rat.cast_one,one_mul,mul_pow,Real.sq_sqrt (by positivity),← mul_div_assoc,mul_one] at hh
  exact hh

theorem batch_error (hμ : ∀ S, 0 ≤ μ S) (h1 : ∑ S, μ S ≤ 1)
    (hG : Represents N μ G) (hM : 1 ≤ M) (hm : IsProb m) (h : ℕ) :
    ∑ S, μ S * TurnNet.l1 (mans N (batch G M h m) S - mans N m S)^2 ≤
      (Fintype.card D : ℝ) * (((h:ℝ)+1)^2 / M) := by
  have hcs (f : D → ℝ) : TurnNet.l1 f ^ 2 ≤ (Fintype.card D : ℝ) * ∑ e, f e ^ 2 := by
    simpa [TurnNet.l1,sq_abs] using sq_sum_le_card_mul_sum_sq
      (s := (univ : Finset D)) (f := fun e => |f e|)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (batch_sq N hμ h1 hG hM hm h)
    (Nat.cast_nonneg _))
  rw [mul_sum]
  refine sum_le_sum (fun S _ => ?_)
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hcs _) (hμ S)

#print axioms batch_error
end CriticalCounting.Threshold.Spin.Fast
