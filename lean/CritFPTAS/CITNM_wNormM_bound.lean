import CritFPTAS.CITNMN_val
import CritFPTAS.CITNM_wNorm_bound

/-!
# CN-M2 helper: the value of `wNormM` at the mirror's cut list (input of `MA3M` in `coreM`)

`(wNormM (cutAtM P (citCutsM P (mkPar …) h).val t).val).val = wNorm (cutAt P (citCuts …) t)`
(`NV.cutAtM_val`, `NV.wNormM_val`, `CITNMN_val.lean:394,494`), bounded by
`WB.wNorm_cutAt_le` (`CITNM_wNorm_bound.lean`).
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS.CITNM.WB

open CritFPTAS CritFPTAS.CITN CritFPTAS.CITNM

/-- **`wNormM` at the mirror's cuts** (`coreM`'s `wa`, `wb`), any `d`, any `t`. -/
theorem wNormM_cutAtM_le {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
    (P : DirectedProblem V d) (p : Prec) (n h : ℕ) (η : ℚ) (t : ℕ) :
    (wNormM (cutAtM P (citCutsM P (mkPar p n h η) h).val t).val).val ≤
      ((Fintype.card (WSt V) * Mcen p (Xb n h η) h : ℕ) : ℚ) ^ 2 +
        2 * ((Fintype.card (WSt V) * Mcen p (Xb n h η) h : ℕ) : ℚ) *
          ((Xb n h η : ℕ) : ℚ) ^ (2 * (2 * p.kp + 4)) + 2 := by
  rw [NV.cutAtM_val, NV.wNormM_val]
  exact wNorm_cutAt_le P p n h η t

end CritFPTAS.CITNM.WB
