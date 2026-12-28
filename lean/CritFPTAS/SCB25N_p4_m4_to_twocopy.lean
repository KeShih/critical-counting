import CritFPTAS.SCB25Defs

/-!
# SC-B25 node `p4_m4_to_twocopy` (`proof/combination.md:102`; A2-VERDICT §6 `P-4'`)
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCB25

open Finset CritFPTAS.SCCube

/-- Proof of node `p4_m4_to_twocopy` (`proof/combination.md:102`). -/
theorem p4_m4_to_twocopy_proof {d m t : ℕ} (hd : 2 ≤ d) (Qd : AH.Quadrature d m) (w : Word d t)
    (M : DecModel d m t) (hcopy : M.reqSys.A.CopyEdge) {linRe χ E : ℝ}
    (hP4 : M.P4Hyps Qd w linRe χ E) :
    ∑ ρ : Fin t → Fin m, AH.postW Qd w ρ * ‖M.Zdec ρ‖ ^ 2 ≤
      2 * Real.exp (2 * linRe + 2 * χ * E) * M.reqSys.tieData.total ∅ := by
  obtain ⟨⟨hwpos, hB2⟩, hcent, hbd, hdom⟩ := hP4
  have hμ0 : ∀ (j : Fin t) (r : Fin m), 0 ≤ Qd.post ((w j).2 : ℕ) r := fun j r =>
    Qd.post_nonneg _ _
  have hμ1 : ∀ j : Fin t, ∑ r : Fin m, Qd.post ((w j).2 : ℕ) r = 1 := fun j =>
    Qd.post_sum (by omega) (by have := (w j).2.isLt; omega)
  have hm4 := SCCube.m4_two (fun j r => Qd.post ((w j).2 : ℕ) r) hμ0 hμ1 M.T M.f hcent hbd
    M.cL M.wL hwpos hB2
  have hlhs : ∑ ρ : Fin t → Fin m, AH.postW Qd w ρ * ‖M.Zdec ρ‖ ^ 2 =
      SCCube.prodAvgR (fun j r => Qd.post ((w j).2 : ℕ) r)
        (fun ρ => ‖∑ L : M.Lst, M.cL L * SCCube.chi (M.T L) (M.f L) ρ‖ ^ 2) := rfl
  rw [hlhs]
  have hXf_nn : ∀ P : Finset M.Name,
      0 ≤ Xf M.reqSys.tieData (compCcp M.reqSys) M.reqSys.N.isP P := fun P =>
    sum_nonneg fun S _ => prod_nonneg fun c _ => M.reqSys.tieData.w_nonneg c
  have hXt_nn : ∀ P : Finset M.Name,
      0 ≤ Xt M.reqSys.tieData (compCcp M.reqSys) M.reqSys.N.isP P := fun P =>
    sum_nonneg fun S _ => prod_nonneg fun c _ => M.reqSys.tieData.w_nonneg c
  have hsumL : ∑ L : M.Lst, M.wL L * ‖M.cL L‖ ^ 2 ≤
      Real.exp (2 * linRe + 2 * χ * E) * M.reqSys.tieData.total ∅ := by
    calc ∑ L : M.Lst, M.wL L * ‖M.cL L‖ ^ 2
        ≤ ∑ L : M.Lst, Real.exp (2 * linRe + 2 * χ * E) *
            Xf M.reqSys.tieData (compCcp M.reqSys) M.reqSys.N.isP (M.listToP L) *
            Xt M.reqSys.tieData (compCcp M.reqSys) M.reqSys.N.isP (M.listToP L) :=
          sum_le_sum fun L _ => hdom L
      _ = Real.exp (2 * linRe + 2 * χ * E) *
            ∑ L : M.Lst,
              Xf M.reqSys.tieData (compCcp M.reqSys) M.reqSys.N.isP (M.listToP L) *
              Xt M.reqSys.tieData (compCcp M.reqSys) M.reqSys.N.isP (M.listToP L) := by
          rw [Finset.mul_sum]; refine sum_congr rfl fun L _ => by ring
      _ ≤ Real.exp (2 * linRe + 2 * χ * E) *
            ∑ P : Finset M.Name,
              Xf M.reqSys.tieData (compCcp M.reqSys) M.reqSys.N.isP P *
              Xt M.reqSys.tieData (compCcp M.reqSys) M.reqSys.N.isP P := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
          have himg : ∑ L : M.Lst,
                Xf M.reqSys.tieData (compCcp M.reqSys) M.reqSys.N.isP (M.listToP L) *
                Xt M.reqSys.tieData (compCcp M.reqSys) M.reqSys.N.isP (M.listToP L) =
              ∑ P ∈ Finset.univ.image M.listToP,
                Xf M.reqSys.tieData (compCcp M.reqSys) M.reqSys.N.isP P *
                Xt M.reqSys.tieData (compCcp M.reqSys) M.reqSys.N.isP P :=
            (Finset.sum_image
              (f := fun P => Xf M.reqSys.tieData (compCcp M.reqSys) M.reqSys.N.isP P *
                Xt M.reqSys.tieData (compCcp M.reqSys) M.reqSys.N.isP P)
              (fun a _ b _ h => M.listToP_inj h)).symm
          rw [himg]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun P _ _ =>
            mul_nonneg (hXf_nn P) (hXt_nn P)
      _ = Real.exp (2 * linRe + 2 * χ * E) * M.reqSys.tieData.total ∅ := by
          rw [total_two_copy (comp_copyLocal M.reqSys hcopy) (comp_jCopy M.reqSys)]
  calc SCCube.prodAvgR (fun j r => Qd.post ((w j).2 : ℕ) r)
          (fun ρ => ‖∑ L : M.Lst, M.cL L * SCCube.chi (M.T L) (M.f L) ρ‖ ^ 2)
      ≤ 2 * ∑ L : M.Lst, M.wL L * ‖M.cL L‖ ^ 2 := hm4
    _ ≤ 2 * (Real.exp (2 * linRe + 2 * χ * E) * M.reqSys.tieData.total ∅) :=
        mul_le_mul_of_nonneg_left hsumL (by norm_num)
    _ = 2 * Real.exp (2 * linRe + 2 * χ * E) * M.reqSys.tieData.total ∅ := by ring

end CritFPTAS.SCB25
