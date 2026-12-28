import CritFPTAS.engaN_herdPoolM_time_le
import CritFPTAS.MSARunN_mixUVM_val
import CritFPTAS.CompCSem
import CritFPTAS.LOPercLemmas

namespace CritFPTAS.MSARun

open Matrix
open CriticalCounting.Ising.Cost
open CriticalCounting.Ising.Cost.TimeM
open CriticalCounting.Walks.Cost (foldlL_val sumF sumF_val tabF tabF_val hc_leQ)
open CriticalCounting.Walks.Solve (tabM_val readM readM_val isZeroQ_val)

section
variable {r : ℕ}

theorem matMulM_val (A B : Matrix (Fin r) (Fin r) ℚ) : (matMulM A B).val = A * B := by
  funext i j
  simp only [matMulM, tabM_val, sumF_val, val_bind, readM_val, mulQ, val_charge, Matrix.mul_apply]

theorem trSqM_val (A : Matrix (Fin r) (Fin r) ℚ) : (trSqM A).val = CompC.trSq A := by
  simp only [trSqM, CompC.trSq, sumF_val, val_bind, readM_val, mulQ, val_charge]

theorem bestColM_val (A : Matrix (Fin r) (Fin r) ℚ) : (bestColM A).val = CompC.bestCol A := by
  have sq (k : Fin r) : (colSqM A k).val = CompC.colOf A k ⬝ᵥ CompC.colOf A k := by
    simp only [colSqM, sumF_val, val_bind, readM_val, mulQ, val_charge, dotProduct, CompC.colOf]
  have ray (k : Fin r) : (rayQM A k).val = CompC.rayQ A (CompC.colOf A k) := by
    simp only [rayQM, val_bind, tabF_val, sumF_val, sq, readM_val, readF, mulQ, divQ, val_charge]
    rfl
  unfold bestColM CompC.bestCol
  refine foldlL_val _ _ ?_ _ _
  intro acc k
  cases acc <;>
    simp only [val_bind, sq, isZeroQ_val, ray, ltQ_val, decide_eq_true_eq, apply_ite TimeM.val,
      val_pure]

theorem supNormM_val (c : Fin r → ℚ) : (supNormM c).val = CompC.supNorm c := by
  unfold supNormM CompC.supNorm
  refine foldlL_val _ _ ?_ _ _
  intro m i
  simp only [val_bind, readF, val_charge, absQM_val', LOPerc.maxQM_val, LOPerc.maxQ, max_def_lt]

theorem gridRoundM_val (N : ℕ) (x : Fin r → ℚ) :
    (gridRoundM N x).val = CompC.gridRound N x := by
  simp only [gridRoundM, val_bind, castQ, CriticalCounting.Walks.Cost.floorQ,
    CriticalCounting.Walks.Cost.castZ, tabF_val, readF, mulQ, divQ, val_charge]
  rfl

theorem selColM_val (A : Matrix (Fin r) (Fin r) ℚ) (k : Fin r) :
    (tabF (fun i => readM A i k)).val = CompC.colOf A k := by
  simp only [tabF_val, readM_val]
  rfl

theorem selScaleM_val (sn : ℚ) (c : Fin r → ℚ) :
    (tabF (fun i => do
      let a ← readF c i
      mulQ (1 / sn) a)).val = sn⁻¹ • c := by
  simp only [tabF_val, val_bind, readF, val_charge, mulQ, one_div]
  rfl

theorem selDotSelfM_val (b : Fin r → ℚ) :
    (sumF (fun i => do
      let a ← readF b i
      mulQ a a)).val = b ⬝ᵥ b := by
  simp only [sumF_val, val_bind, readF, val_charge, mulQ, dotProduct]

theorem selStepM_val (C : Matrix (Fin r) (Fin r) ℚ) (θ : ℚ) (N : ℕ)
    (Q : Matrix (Fin r) (Fin r) ℚ) :
    (selStepM C θ N Q).val = CompC.selStep C θ N Q := by
  rw [selStepM, CompC.selStep, CompC.matA_eq]
  rw [val_bind, matMulM_val, val_bind, matMulM_val, val_bind, trSqM_val, val_bind]
  simp only [hc_leQ, val_charge, decide_eq_true_eq]
  split
  · rfl
  rw [val_bind, bestColM_val]
  cases CompC.bestCol (Q * C * Q) with
  | none => rfl
  | some k =>
    rw [val_bind, selColM_val, val_bind, supNormM_val, val_bind]
    simp only [divQ, val_charge]
    rw [val_bind, selScaleM_val, val_bind, gridRoundM_val,
      val_bind, KLA.mulVecM_val, val_bind, selDotSelfM_val, val_bind, isZeroQ_val]
    simp only [decide_eq_true_eq, apply_ite TimeM.val, val_pure, CompC.vecA_eq]

end

/-- RUN-M V8 computes the selection loop of `CompCDefs.lean:172`. -/
theorem selHSM_val_proof {r : ℕ} (C : Matrix (Fin r) (Fin r) ℚ) (θ : ℚ) (N f : ℕ)
    (Q : Matrix (Fin r) (Fin r) ℚ) (bs : List (Fin r → ℚ)) :
    (selHSM C θ N f Q bs).val = CompC.selHS C θ N f Q bs := by
  induction f generalizing Q bs with
  | zero => rfl
  | succ f ih =>
    rw [selHSM, CompC.selHS, val_bind, selStepM_val]
    cases CompC.selStep C θ N Q with
    | none => rfl
    | some b =>
      simp only [val_bind, KLA.projRankOneM_val, CompC.matA_eq,
        EngA.N.herdPoolM_time_le_appendM_val, ih]

end CritFPTAS.MSARun
