import CriticalCounting.Threshold.Block
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# The 3/2 moment over arbitrarily many blocks

We work with finite sums. Each state specifies two orientations, each with d
starting positions and d take positions. After absorption one can use a state
of mass one with zero coefficients and self-transitions. The comparison with
the all-positive system is expressed by `Walk.dominated`.
-/

namespace CriticalCounting.Threshold
open Finset
noncomputable section

/-- One factor of the 3/2 power of the amplification. -/
def factor (p : ℝ) := 1 / Real.sqrt ((1 - |p|)^3)

lemma factor_nonneg (p : ℝ) : 0 ≤ factor p :=
  div_nonneg zero_le_one (Real.sqrt_nonneg _)

theorem factor_le {p a : ℝ} (hp : |p| ≤ a) (ha : a ≤ 1 / 3) :
    factor p ≤ 1 / (1 - 3/2 * a) := by
  have h₀ : 0 ≤ a := (abs_nonneg _).trans hp
  have h₁ : 0 < 1 - 3/2 * a := by linarith
  have h₂ : (1 - 3/2*a)^2 ≤ (1 - a)^3 := by
    linarith only [mul_nonneg (sq_nonneg a) (show 0 ≤ 3/4 - a by linarith)]
  have h₃ : (1 - a)^3 ≤ (1 - |p|)^3 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 3
  have hp1 : 0 ≤ 1 - |p| := by linarith
  have h₄ : 1 - 3/2*a ≤ Real.sqrt ((1 - |p|)^3) := by
    nlinarith only [h₂, h₃, Real.sqrt_nonneg ((1 - |p|)^3),
      Real.sq_sqrt (show 0 ≤ (1 - |p|)^3 by positivity)]
  exact one_div_le_one_div_of_le h₁ h₄

variable {d : ℕ}

theorem Row.prefix_bound (s : Row d) (hd : 2 ≤ d) (p : ℕ → ℝ)
    (hp : ∀ j < d, |p j| ≤ s.a j) (n : ℕ) (hn : n ≤ d) :
    (∏ j ∈ range n, factor (p j)) ≤ 1 / denom s.a n := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  rw [one_div, denom, ← prod_inv_distrib]
  apply prod_le_prod (fun j _ => factor_nonneg _)
  intro j hj
  have hjd := lt_of_lt_of_le (mem_range.mp hj) hn
  obtain ⟨hw, _, hu, h₁⟩ := s.pair j hjd
  rw [← one_div]
  exact factor_le (hp j hjd) (by nlinarith)

/-- Local information needed by the moment argument. The state space is arbitrary.
A state may record the entire history of the walk. -/
structure Walk (X : Type) (d : ℕ) where
  block : X → Bool → Block d
  mass : X → ℝ
  common : ∀ x o, (block x o).initial = mass x
  next : X → Bool → Fin d → Fin d → X
  restart : ∀ x o i j, mass (next x o i j) = ((block x o).row i).r j.val
  p : X → Bool → Fin d → ℕ → ℝ
  dominated : ∀ x o i j, j < d → |p x o i j| ≤ ((block x o).row i).a j

namespace Walk
variable {X : Type} (s : Walk X d)

/-- Expectation for a fixed orientation of the next block, with continuation f. -/
def atOrder (x : X) (o : Bool) (f : X → ℝ) : ℝ :=
  (∑ i : Fin d, ∑ j : Fin d,
    (∏ k ∈ range (j.val + 1), factor (s.p x o i k)) * f (s.next x o i j)) / (d : ℝ)^2

/-- Expected product of the 3/2 factors over the first n blocks. -/
def moment : ℕ → X → ℝ
  | 0, _ => 1
  | n+1, x => (s.atOrder x false (moment n) + s.atOrder x true (moment n)) / 2

lemma atOrder_le (hd : 2 ≤ d) (x : X) (o : Bool) (f : X → ℝ)
    (hf : ∀ y, f y ≤ 99 * (K - s.mass y)) :
    s.atOrder x o f ≤ 99 * (K - s.mass x) := by
  have h := (s.block x o).potential hd
  rw [s.common] at h
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 99))
  rw [atOrder, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  rw [mul_sum]
  apply sum_le_sum
  intro j _
  let r := (s.block x o).row i
  have h₁ := r.prefix_bound hd (s.p x o i) (s.dominated x o i) (j.val+1) j.isLt
  have h₂ := hf (s.next x o i j)
  rw [s.restart] at h₂
  have h₃ : 0 ≤ 99 * (K - r.r j.val) := by
    have hb := (r.r_bound j.val j.isLt).2
    unfold K
    linarith
  refine (mul_le_mul_of_nonneg_left h₂
    (prod_nonneg (fun _ _ => factor_nonneg _))).trans ?_
  refine (mul_le_mul_of_nonneg_right h₁ h₃).trans ?_
  change 1 / denom r.a (j.val+1) * (99 * (K - r.r j.val)) ≤ 99 * r.exitCost j.val
  unfold Row.exitCost
  exact le_of_eq (by ring)

theorem moment_le_potential (hd : 2 ≤ d) (n : ℕ) (x : X) :
    s.moment n x ≤ 99 * (K - s.mass x) := by
  induction n generalizing x with
  | zero =>
    let i : Fin d := ⟨0, by omega⟩
    have hb := (((s.block x false).row i).b_bound 0 (Nat.zero_le d)).2
    rw [(s.block x false).start, s.common] at hb
    rw [moment, K]
    linarith
  | succ n ih =>
    rw [moment]
    linarith only [s.atOrder_le hd x false _ ih, s.atOrder_le hd x true _ ih]

/-- The moment bound is uniform in d, the initial state and the horizon. -/
theorem moment_le (hd : 2 ≤ d) (n : ℕ) (x : X) : s.moment n x ≤ 100 := by
  let i : Fin d := ⟨0, by omega⟩
  have hb := (((s.block x false).row i).b_bound 0 (Nat.zero_le d)).1
  rw [(s.block x false).start, s.common] at hb
  have h := s.moment_le_potential hd n x
  unfold K at h
  linarith

end Walk
end
end CriticalCounting.Threshold
