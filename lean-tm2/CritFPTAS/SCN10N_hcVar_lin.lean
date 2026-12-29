import CritFPTAS.SCN10Defs

/-!
# SCN10 node proof: `hcVar_lin`

Proves the frozen node `SCN10Nodes.hcVar_lin` (`proof/levels.md:133`).
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CritFPTAS.SCN10

open Finset CritFPTAS.SCClock

section Static

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

private lemma hcVar_lin_hcE_sum {α : Type*} (b : V → ℝ) (T : Finset V) (S : Finset α)
    (F : α → Finset V → ℝ) :
    hcE G b T (fun J => ∑ a ∈ S, F a J) = ∑ a ∈ S, hcE G b T (F a) := by
  unfold hcE
  rw [← sum_div]
  congr 1
  simp_rw [mul_sum]
  exact sum_comm

private lemma hcVar_lin_hcE_congr (b : V → ℝ) (T : Finset V) {f f' : Finset V → ℝ}
    (hf : ∀ J ∈ indepSets G T, f J = f' J) :
    hcE G b T f = hcE G b T f' := by
  unfold hcE
  congr 1
  exact sum_congr rfl fun J hJ => by rw [hf J hJ]

/-- `proof/levels.md:133`: the variance of `⟨h, σ⟩` is the covariance quadratic form. -/
theorem hcVar_lin_proof {b : V → ℝ} (hb : ∀ v, 0 ≤ b v) (T : Finset V) (h : V → ℝ) :
    hcVar G b T (linStat h) = ∑ x ∈ T, ∑ y ∈ T, h x * h y * hcCov G b T (occ x) (occ y) := by
  have _ := hb
  have hlin : ∀ J ∈ indepSets G T, linStat h J = ∑ z ∈ T, h z * occ z J := by
    intro J hJ
    have hJT : J ⊆ T := (mem_indepSets.mp hJ).1
    unfold linStat occ
    calc ∑ z ∈ J, h z
        = ∑ z ∈ J, h z * (if z ∈ J then (1 : ℝ) else 0) :=
          sum_congr rfl fun z hz => by simp [hz]
      _ = ∑ z ∈ T, h z * (if z ∈ J then (1 : ℝ) else 0) :=
          sum_subset hJT fun z _ hz => by simp [hz]
  have hmean : hcE G b T (linStat h) = ∑ x ∈ T, h x * hcE G b T (occ x) := by
    rw [hcVar_lin_hcE_congr b T hlin, hcVar_lin_hcE_sum]
    exact sum_congr rfl fun x _ => hcE_const_mul b T (h x) (occ x)
  have hsq : hcE G b T (fun J => linStat h J ^ 2) =
      ∑ x ∈ T, ∑ y ∈ T, h x * h y * hcE G b T (fun J => occ x J * occ y J) := by
    have hpt : ∀ J ∈ indepSets G T,
        linStat h J ^ 2 = ∑ x ∈ T, ∑ y ∈ T, h x * h y * (occ x J * occ y J) := by
      intro J hJ
      rw [sq, hlin J hJ, sum_mul_sum]
      exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
    rw [hcVar_lin_hcE_congr b T hpt, hcVar_lin_hcE_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [hcVar_lin_hcE_sum]
    exact sum_congr rfl fun y _ => hcE_const_mul b T (h x * h y) (fun J => occ x J * occ y J)
  have hmean_sq : hcE G b T (linStat h) ^ 2 =
      ∑ x ∈ T, ∑ y ∈ T, h x * h y * (hcE G b T (occ x) * hcE G b T (occ y)) := by
    rw [hmean, sq, sum_mul_sum]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
  unfold hcVar hcCov
  rw [hsq, hmean_sq, ← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun y _ => by ring

end Static

end CritFPTAS.SCN10
