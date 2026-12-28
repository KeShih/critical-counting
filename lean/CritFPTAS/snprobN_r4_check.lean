import CritFPTAS.SCProbMart
import CritFPTAS.SCProbDV

/-!
# SCPROB node `r4_check` (CONSUMER-CHECKS: the (R4) composition check of `mcdiarmid` + Jensen)

Node file for the frozen statement `CritFPTAS.SCProb.r4_check` (`SCProbNodes.lean:423`);
design report `formalization/reports/SCPROB-design.md` §11.4 and §12 (proving plan).
`may_assume`: none.

* `N.r4_check` — the frozen statement, verbatim (assembly name, §12.2 convention).
* `N.r4_check_proof` — the same statement under the name requested by the prover task.

Source (`proof/chain.md:79`): "The independent bounded-difference estimate and Jensen give the
required estimate of the log average over the bits."

Proof.  Write `w x = ∏_i p_i(x_i)` (product weights, `w ≥ 0`, `Σ_x w x = 1` by
`Fintype.prod_sum`), `E = Σ_x w x f x`.
* Lower bound (Jensen): the DV inequality `SCProb.dv_gibbs` with `ν = μ = w`, `F = f`, and
  `KL(w‖w) = 0` (each term is `w log(w/w) = 0`: `div_self` and `Real.log_one` on positive weights,
  `0 * _ = 0` on null weights).
* Upper bound: `SCProb.mcdiarmid p hp hp1 f c hf 1` gives `Σ_x w x e^{f x − E} ≤ e^{Σc²/2}`;
  `Σ_x w x e^{f x − E} = e^{−E} Σ_x w x e^{f x}` (`Real.exp_add`, `Finset.mul_sum`), so
  `Σ_x w x e^{f x} ≤ e^{E} e^{Σc²/2} = e^{E + Σc²/2}`, and `Real.log_le_iff_le_exp` (positivity of
  `Σ_x w x e^{f x}` as in `Check.i8_check`) concludes.

Reused (exact names): `CritFPTAS.SCProb.mcdiarmid` (`SCProbMart`), `CritFPTAS.SCProb.dv_gibbs`,
`CritFPTAS.SCProb.kl` (`SCProbDV`); positivity argument of `CritFPTAS.SCProb.Check.i8_check`
(`SCProbChecks`, text adapted, not imported); Mathlib `Fintype.prod_sum`, `Finset.prod_nonneg`,
`Finset.single_le_sum`, `Finset.sum_eq_zero`, `Finset.mul_sum`, `Finset.sum_congr`, `div_self`,
`Real.log_one`, `Real.exp_add`, `Real.exp_zero`, `Real.exp_pos`, `Real.log_le_iff_le_exp`,
`mul_le_mul_of_nonneg_left`.  No hypotheses beyond the frozen statement; no helper declarations;
no `sorry`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCProb.N

open Finset Real

/-- **(R4) composition check** (`mcdiarmid` + Jensen): the log average of `e^f` over independent
coordinates is within `Σ c_i²/2` above the mean of `f`.
Source (`proof/chain.md:79`): "The independent bounded-difference estimate and Jensen give the
required estimate of the log average over the bits." -/
theorem r4_check {α : Type*} [Fintype α] {n : ℕ} (p : Fin n → α → ℝ) (hp : ∀ i a, 0 ≤ p i a)
    (hp1 : ∀ i, ∑ a, p i a = 1) (f : (Fin n → α) → ℝ) (c : Fin n → ℝ)
    (hf : ∀ x i a, |f (Function.update x i a) - f x| ≤ c i) :
    ∑ x, (∏ i, p i (x i)) * f x ≤ Real.log (∑ x, (∏ i, p i (x i)) * Real.exp (f x)) ∧
      Real.log (∑ x, (∏ i, p i (x i)) * Real.exp (f x)) ≤
        ∑ x, (∏ i, p i (x i)) * f x + (∑ i, c i ^ 2) / 2 := by
  -- the product weights: nonnegative, total mass one
  have hw0 : ∀ x : Fin n → α, 0 ≤ ∏ i, p i (x i) := fun x => prod_nonneg fun i _ => hp i (x i)
  have hw1 : ∑ x : Fin n → α, ∏ i, p i (x i) = 1 := by
    rw [← Fintype.prod_sum (fun i a => p i a)]; simp [hp1]
  -- the partition function `Σ_x w x e^{f x}` is positive
  have hZpos : 0 < ∑ x, (∏ i, p i (x i)) * Real.exp (f x) := by
    obtain ⟨x, hx⟩ : ∃ x : Fin n → α, 0 < ∏ i, p i (x i) := by
      by_contra hcon; simp only [not_exists, not_lt] at hcon
      have : ∑ x : Fin n → α, ∏ i, p i (x i) = 0 :=
        sum_eq_zero fun x _ => le_antisymm (hcon x) (hw0 x)
      linarith
    exact lt_of_lt_of_le (mul_pos hx (Real.exp_pos _))
      (single_le_sum (f := fun y : Fin n → α => (∏ i, p i (y i)) * Real.exp (f y))
        (fun y _ => mul_nonneg (hw0 y) (Real.exp_pos _).le) (mem_univ x))
  constructor
  · -- Jensen = DV with `ν = μ = w`, `KL(w‖w) = 0`
    have hkl : kl (fun x : Fin n → α => ∏ i, p i (x i)) (fun x => ∏ i, p i (x i)) = 0 := by
      simp only [kl]
      refine sum_eq_zero fun x _ => ?_
      rcases (hw0 x).eq_or_lt with h0 | hpos
      · rw [← h0]; simp
      · rw [div_self hpos.ne', Real.log_one, mul_zero]
    have h := dv_gibbs (fun x : Fin n → α => ∏ i, p i (x i)) (fun x => ∏ i, p i (x i)) f
      hw0 hw1 hw0 (fun _ h => h)
    rw [hkl, zero_add] at h
    exact h
  · -- McDiarmid at `l = 1`, then factor `e^{−E}`
    set E := ∑ x, (∏ i, p i (x i)) * f x with hE
    have hM := SCProb.mcdiarmid p hp hp1 f c hf 1
    simp only [one_mul, one_pow] at hM
    have heq : ∑ x, (∏ i, p i (x i)) * Real.exp (f x - E) =
        Real.exp (-E) * ∑ x, (∏ i, p i (x i)) * Real.exp (f x) := by
      rw [mul_sum]
      refine sum_congr rfl fun x _ => ?_
      rw [sub_eq_add_neg, Real.exp_add]; ring
    have hM' : Real.exp (-E) * ∑ x, (∏ i, p i (x i)) * Real.exp (f x) ≤
        Real.exp ((∑ i, c i ^ 2) / 2) := by
      rw [← heq]; exact hM
    rw [Real.log_le_iff_le_exp hZpos]
    have hsplit : ∑ x, (∏ i, p i (x i)) * Real.exp (f x) =
        Real.exp E * (Real.exp (-E) * ∑ x, (∏ i, p i (x i)) * Real.exp (f x)) := by
      rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    rw [hsplit, Real.exp_add]
    exact mul_le_mul_of_nonneg_left hM' (Real.exp_pos _).le

/-- `N.r4_check` under the name requested by the prover task (same type, frozen statement). -/
theorem r4_check_proof {α : Type*} [Fintype α] {n : ℕ} (p : Fin n → α → ℝ) (hp : ∀ i a, 0 ≤ p i a)
    (hp1 : ∀ i, ∑ a, p i a = 1) (f : (Fin n → α) → ℝ) (c : Fin n → ℝ)
    (hf : ∀ x i a, |f (Function.update x i a) - f x| ≤ c i) :
    ∑ x, (∏ i, p i (x i)) * f x ≤ Real.log (∑ x, (∏ i, p i (x i)) * Real.exp (f x)) ∧
      Real.log (∑ x, (∏ i, p i (x i)) * Real.exp (f x)) ≤
        ∑ x, (∏ i, p i (x i)) * f x + (∑ i, c i ^ 2) / 2 :=
  r4_check p hp hp1 f c hf

end CritFPTAS.SCProb.N
