import CritFPTAS.MSARunDefs

/-!
# RUN-M nodes V6 `mixUVM_val` and V7 `fAM_val` (proofs)

Frozen statements: `MSARunNodes.lean` (V6, V7). Unfolding; `|·|`, `sgnQ`, `sqrtLo`, the block
diagonal `Matrix.blockDiagonal'` through `finSigmaFinEquiv`.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS.MSARun

open CriticalCounting.Ising.Cost
open CriticalCounting.Ising.Cost.TimeM
open CriticalCounting.Walks.Cost (tabF tabF_val)
open CriticalCounting.Walks.Solve (readM readV tabM tabM_val readM_val)

variable {d : ℕ} {V : Type} [Fintype V] [DecidableEq V]

theorem absQM_val' (x : ℚ) : (CITNM.absQM x).val = |x| := by
  unfold CITNM.absQM
  by_cases h : x < 0
  · simp [ltQ, h, subQ, abs_of_neg h]
  · simp [ltQ, h, abs_of_nonneg (not_lt.mp h)]

theorem sgn_val (c : ℚ) :
    (if decide (c < 0) = true then (-1 : ℚ) else 1) = CompC.sgnQ c := by
  unfold CompC.sgnQ
  by_cases h : c < 0
  · simp [h, not_le.mpr h]
  · simp [h, not_lt.mp h]

theorem mixUVM_val_proof (m : MixRepT V d) (τ : ℚ) :
    (mixUVM m τ).val = ((CompC.mixQ m τ).u, (CompC.mixQ m τ).v) := by
  simp only [mixUVM, val_bind, val_pure, tabF_val, readF, val_charge, absQM_val', KLA.sqrtLoM_val,
    mulQ, ltQ]
  refine Prod.ext ?_ ?_
  · funext X
    simp only [CompC.mixQ, LOT.reV, Function.comp_apply]
  · funext X
    simp only [CompC.mixQ, LOT.reV, Function.comp_apply]
    show (if decide (m.coef (finSigmaFinEquiv.symm X).1 < 0) = true then (pure (-1) : TimeM ℚ)
        else pure 1).val * KLA.sqrtLo |m.coef (finSigmaFinEquiv.symm X).1| τ *
        (m.comp (finSigmaFinEquiv.symm X).1).v (finSigmaFinEquiv.symm X).2 =
      CompC.sgnQ (m.coef (finSigmaFinEquiv.symm X).1) *
        KLA.sqrtLo |m.coef (finSigmaFinEquiv.symm X).1| τ *
        (m.comp (finSigmaFinEquiv.symm X).1).v (finSigmaFinEquiv.symm X).2
    rw [apply_ite TimeM.val, val_pure, val_pure, sgn_val]

theorem fAM_val_proof (ce : ℕ) (m : MixRepT V d) (τ : ℚ) (κ : TKey V d) :
    (fAM ce m κ).val = (CompC.mixQ m τ).A κ := by
  funext X Y
  simp only [fAM, Costfix.checkedM_eq, tabM_val, val_bind, val_charge, eqN, CompC.mixQ, LOT.reM,
    Matrix.submatrix_apply, Matrix.blockDiagonal'_apply]
  rw [apply_dite TimeM.val]
  by_cases h : (finSigmaFinEquiv.symm X).1 = (finSigmaFinEquiv.symm Y).1
  · rw [dif_pos h, dif_pos h]
    simp only [val_bind, KLA.matM_val, readM_val]
  · rw [dif_neg h, dif_neg h, val_pure]

end CritFPTAS.MSARun
