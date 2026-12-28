import CritFPTAS.SCCutsULDefs
import CritFPTAS.snprobFinal

/-!
# CUTS-UL node `flip_ratio_lamOK` (proved leaf node)

Proves `FlipRatioLamOKStmt d` (`proof/cuts.md:138`): any hard-core measure with activities in
`{0} ∪ [lamLo, lamc d]` (`SCCutsPre.LamOK d lamLo lam`) has comparable flip endpoints with ratio
`min lamLo (lamc d)⁻¹`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CritFPTAS.SCCutsUL.N

open CritFPTAS.SCCutsUL

/-- Flip-ratio bound from `LamOK` activities (`proof/cuts.md:138`). -/
theorem flip_ratio_lamOK_proof {d : ℕ} (hd : 2 ≤ d) : FlipRatioLamOKStmt d := by
  intro lamLo hlo V _ _ G _ lam hlam σ z h1 h0
  have hlam0 : ∀ v, 0 ≤ lam v := fun v => by
    rcases hlam v with h | ⟨h', _⟩
    · rw [h]
    · linarith
  have hZpos : 0 < ∑ τ, SCProb.hcWeight G lam τ := by
    have h0' : SCProb.hcWeight G lam (fun _ => false) = 1 := by
      simp [SCProb.hcWeight, SCProb.occSet, IsIndep]
    refine lt_of_lt_of_le one_pos ?_
    rw [← h0']
    refine Finset.single_le_sum (fun τ _ => ?_) (Finset.mem_univ _)
    unfold SCProb.hcWeight
    split_ifs
    · exact Finset.prod_nonneg fun y _ => hlam0 y
    · exact le_rfl
  set σ1 := Function.update σ z true with hσ1
  set σ0 := Function.update σ z false with hσ0
  have hw1_pos : 0 < SCProb.hcWeight G lam σ1 := by
    unfold SCProb.hcMu at h1
    exact (div_pos_iff_of_pos_right hZpos).1 h1
  have hw0_pos : 0 < SCProb.hcWeight G lam σ0 := by
    unfold SCProb.hcMu at h0
    exact (div_pos_iff_of_pos_right hZpos).1 h0
  have hind1 : IsIndep G (SCProb.occSet σ1) := by
    unfold SCProb.hcWeight at hw1_pos
    by_contra hni; rw [if_neg hni] at hw1_pos; exact lt_irrefl 0 hw1_pos
  have hind0 : IsIndep G (SCProb.occSet σ0) := by
    unfold SCProb.hcWeight at hw0_pos
    by_contra hni; rw [if_neg hni] at hw0_pos; exact lt_irrefl 0 hw0_pos
  have hz_not0 : z ∉ SCProb.occSet σ0 := by
    simp [SCProb.occSet, hσ0]
  have hocc_eq : SCProb.occSet σ1 = insert z (SCProb.occSet σ0) := by
    ext y
    by_cases hyz : y = z
    · subst hyz; simp [SCProb.occSet, hσ1, hσ0]
    · simp [SCProb.occSet, hσ1, hσ0, hyz]
  have hw_rel : SCProb.hcWeight G lam σ1 = lam z * SCProb.hcWeight G lam σ0 := by
    unfold SCProb.hcWeight
    rw [if_pos hind1, if_pos hind0, hocc_eq, Finset.prod_insert hz_not0]
  have hmu_rel : SCProb.hcMu G lam σ1 = lam z * SCProb.hcMu G lam σ0 := by
    unfold SCProb.hcMu
    rw [hw_rel, mul_div_assoc]
  have hlamz_pos : 0 < lam z := by
    rcases (hlam0 z).eq_or_lt with hz0 | hzpos
    · rw [← hz0, zero_mul] at hw_rel; linarith
    · exact hzpos
  have hlamz_bnd : lamLo ≤ lam z ∧ lam z ≤ lamc d := by
    rcases hlam z with hz0 | h
    · linarith
    · exact h
  have hlc_pos : 0 < lamc d := lamc_pos hd
  have hcr_le_lo : min lamLo (lamc d)⁻¹ ≤ lamLo := min_le_left _ _
  have hcr_le_inv : min lamLo (lamc d)⁻¹ ≤ (lamc d)⁻¹ := min_le_right _ _
  rw [hmu_rel]
  constructor
  · exact mul_le_mul_of_nonneg_right (hcr_le_lo.trans hlamz_bnd.1) h0.le
  · have hprod : min lamLo (lamc d)⁻¹ * lam z ≤ 1 := by
      calc min lamLo (lamc d)⁻¹ * lam z
          ≤ (lamc d)⁻¹ * lamc d :=
            mul_le_mul hcr_le_inv hlamz_bnd.2 hlamz_pos.le (inv_nonneg.2 hlc_pos.le)
        _ = 1 := inv_mul_cancel₀ hlc_pos.ne'
    calc min lamLo (lamc d)⁻¹ * (lam z * SCProb.hcMu G lam σ0)
        = (min lamLo (lamc d)⁻¹ * lam z) * SCProb.hcMu G lam σ0 := by ring
      _ ≤ 1 * SCProb.hcMu G lam σ0 := mul_le_mul_of_nonneg_right hprod h0.le
      _ = SCProb.hcMu G lam σ0 := one_mul _

end CritFPTAS.SCCutsUL.N
