import CritFPTAS.SCB26Defs

/-!
# SC-B26 node proof: `rObs_q1Word`

Proves `SCB26.N.rObs_q1Word` (`SCB26Nodes.lean:20`, `scale.md:266`, `interpolation.md:5, 91`).
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CritFPTAS.SCB26.N

open Finset Real
open CritFPTAS.SCB26
open CritFPTAS.Probe2A5 (Q1Word)

private lemma rObsR_nonneg {V : Type*} [DecidableEq V] {d : ℕ} (r : ℕ) (P : DirectedProblem V d) :
    ∀ (t : ℕ) (w : Word d t), 0 ≤ rObsR r P t w
  | 0, _ => le_rfl
  | t + 1, w => by
    unfold rObsR cumSum
    refine add_nonneg (rObsR_nonneg r P t (Fin.tail w)) ?_
    split_ifs
    · unfold DirectedProblem.bareCloseInd; split_ifs <;> norm_num
    · exact le_rfl

/-- Node proof for `rObs_q1Word` (`scale.md:266`, `interpolation.md:5, 91`). -/
theorem rObs_q1Word_proof {d : ℕ} (hd : 2 ≤ d) : RObsQ1Stmt d := by
  intro r hr
  have hrpos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have ha : 0 < aObsR d r := by unfold aObsR; positivity
  refine ⟨ha, fun V _ _ P t => ?_⟩
  have hnonneg : ∀ w : Word d t, 0 ≤ rObsR r P t w := rObsR_nonneg r P t
  have hθM_eq : aObsR d r * ((r : ℝ) * (d : ℝ) ^ r) = 1 / 2 := by
    unfold aObsR; field_simp
  have hnom : nomE (fun tt w => Real.exp (aObsR d r * rObsR r P tt w)) t ≤ 2 := by
    have h := ordered_moments P.bareLiveP P.bareLive_closed (P.bareCloseInd r)
      (fun _ w => by unfold DirectedProblem.bareCloseInd; split_ifs <;> norm_num)
      (P.bareClose_sum hd r) ha.le (by rw [hθM_eq]; norm_num) t
    rw [hθM_eq] at h
    norm_num at h
    exact h
  have hq1 : Q1Word P t (rObsR r P t) (aObsR d r) 2 := by
    refine le_trans ?_ hnom
    unfold nomE
    refine Finset.sum_le_sum fun w _ => ?_
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (Probe2A5.mass_nonneg d t) (Real.exp_pos _).le
  have hq1_one : Q1Word P t (fun w => 1 + rObsR r P t w) (aObsR d r) (2 * Real.exp (aObsR d r)) := by
    unfold Q1Word at hq1 ⊢
    calc ∑ w : Word d t,
          (if (P.bareRun w).isSome then mass d t * Real.exp (aObsR d r * (1 + rObsR r P t w)) else 0)
        = Real.exp (aObsR d r) * ∑ w : Word d t,
            (if (P.bareRun w).isSome then mass d t * Real.exp (aObsR d r * rObsR r P t w) else 0) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun w _ => ?_
          split_ifs
          · rw [mul_add, mul_one, Real.exp_add]; ring
          · ring
      _ ≤ Real.exp (aObsR d r) * 2 := mul_le_mul_of_nonneg_left hq1 (Real.exp_pos _).le
      _ = 2 * Real.exp (aObsR d r) := by ring
  exact ⟨hnonneg, hnom, hq1, hq1_one⟩

end CritFPTAS.SCB26.N
