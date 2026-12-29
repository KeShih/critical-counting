import CritFPTAS.SCB25KDefs

/-!
# SC-B25 K-layer node `p4_clause4_of_copies` (`combination.md:103`; `SCTiesDefs.lean:731`)
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCB25

/-- Proof of node `p4_clause4_of_copies` (`combination.md:103`). -/
theorem p4_clause4_of_copies_proof {d m t : ℕ} (M : DecModel d m t) (L : M.Lst) {Mext linRe χ E : ℝ}
    (hw : 0 ≤ M.wL L) (hM : 0 ≤ Mext)
    (hMext : Mext ^ 2 ≤ Real.exp (2 * linRe + 2 * χ * E))
    (hf : Real.sqrt (M.wL L) * ‖M.cL L‖ ≤
      Mext * Xf M.reqSys.tieData (compCcp M.reqSys) M.reqSys.N.isP (M.listToP L))
    (ht : Real.sqrt (M.wL L) * ‖M.cL L‖ ≤
      Mext * Xt M.reqSys.tieData (compCcp M.reqSys) M.reqSys.N.isP (M.listToP L)) :
    M.wL L * ‖M.cL L‖ ^ 2 ≤ Real.exp (2 * linRe + 2 * χ * E) *
      Xf M.reqSys.tieData (compCcp M.reqSys) M.reqSys.N.isP (M.listToP L) *
      Xt M.reqSys.tieData (compCcp M.reqSys) M.reqSys.N.isP (M.listToP L) := by
  have hxf : 0 ≤ Xf M.reqSys.tieData (compCcp M.reqSys) M.reqSys.N.isP (M.listToP L) := by
    unfold Xf
    exact Finset.sum_nonneg fun S _ => Finset.prod_nonneg fun c _ => M.reqSys.tieData.w_nonneg c
  have hxt : 0 ≤ Xt M.reqSys.tieData (compCcp M.reqSys) M.reqSys.N.isP (M.listToP L) := by
    unfold Xt
    exact Finset.sum_nonneg fun S _ => Finset.prod_nonneg fun c _ => M.reqSys.tieData.w_nonneg c
  set A := Real.sqrt (M.wL L) * ‖M.cL L‖ with hA
  set xf := Xf M.reqSys.tieData (compCcp M.reqSys) M.reqSys.N.isP (M.listToP L)
  set xt := Xt M.reqSys.tieData (compCcp M.reqSys) M.reqSys.N.isP (M.listToP L)
  have hA0 : 0 ≤ A := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  have hsq : M.wL L * ‖M.cL L‖ ^ 2 = A * A := by
    rw [hA]
    have := Real.mul_self_sqrt hw
    calc M.wL L * ‖M.cL L‖ ^ 2 = (Real.sqrt (M.wL L) * Real.sqrt (M.wL L)) * ‖M.cL L‖ ^ 2 := by
          rw [this]
      _ = Real.sqrt (M.wL L) * ‖M.cL L‖ * (Real.sqrt (M.wL L) * ‖M.cL L‖) := by ring
  have hprod : A * A ≤ (Mext * xf) * (Mext * xt) := mul_le_mul hf ht hA0 (hA0.trans hf)
  rw [hsq]
  calc A * A ≤ (Mext * xf) * (Mext * xt) := hprod
    _ = Mext ^ 2 * (xf * xt) := by ring
    _ ≤ Real.exp (2 * linRe + 2 * χ * E) * (xf * xt) :=
        mul_le_mul_of_nonneg_right hMext (mul_nonneg hxf hxt)
    _ = Real.exp (2 * linRe + 2 * χ * E) * xf * xt := by ring

end CritFPTAS.SCB25
