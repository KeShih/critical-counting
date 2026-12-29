import CritFPTAS.RD14LDefs
import CritFPTAS.SCHrelN_counts
import CritFPTAS.SCCutsPreN_p8

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.RD14L.N

open Finset Real MeasureTheory
open CritFPTAS.AH CritFPTAS.RD14L

/-- Node proof for `geo_n5` (`levels.md:55`, `packets.md:94, 96`). -/
theorem geo_n5_proof {d : ℕ} (hd : 2 ≤ d) (hN5 : SCLevels.LVN5Stmt d) : GeoN5Stmt d := by
  obtain ⟨C, hC0, hC⟩ := hN5
  set K : ℝ := 2 * C * (d : ℝ) * ((6 : ℕ).factorial : ℝ) * Real.exp 1 / (1 : ℝ) ^ 6
  set b : ℝ := 2 * Real.log (d : ℝ) + 1
  refine ⟨max K b, le_trans (by positivity) (le_max_left _ _), ?_⟩
  intro V _ _ P t EG hEG w hw r
  obtain ⟨v, hbb, hlist, hev⟩ := hEG w hw
  have hdeg : ∀ x, P.GS.degree x ≤ d + 1 := P.GS_degree_le
  have hZeq : SCLevels.zN5 P.GS d (SCLevels.bbList v t) =
      Probe2A5.zWord P (SCB26.zN5Fam d) w := by
    unfold SCLevels.zN5 Probe2A5.zWord SCB26.zN5Fam
    rw [hlist]
  have hZ0 : 0 ≤ Probe2A5.zWord P (SCB26.zN5Fam d) w := by
    rw [← hZeq]
    exact add_nonneg (SC.Hrel.N.pcN1a_nonneg hd P.GS _)
      (Finset.sum_nonneg fun x _ => (SCCutsPre.N.p8_aux.V0c_pos hd P.GS hdeg x).le)
  have hpoly : ∀ h : ℕ, (evCnt (EG w) h : ℝ) ≤
      (2 * C) * (1 + (h : ℝ)) ^ 6 * (d : ℝ) ^ (2 * h + 1) *
        Probe2A5.zWord P (SCB26.zN5Fam d) w := by
    intro h
    have hcard : evCnt (EG w) h ≤ SCLevels.capCntM P.GS v t h + SCLevels.capCntP P.GS v t h := by
      unfold evCnt SCLevels.capCntM SCLevels.capCntP
      refine le_trans ?_ (Finset.card_union_le _ _)
      rw [← Finset.card_image_of_injOn (f := Prod.fst) (fun e₁ he₁ e₂ he₂ h1 =>
        Prod.ext h1 ((Finset.mem_filter.1 he₁).2.trans (Finset.mem_filter.1 he₂).2.symm))]
      refine Finset.card_le_card fun i hi => ?_
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hi
      obtain ⟨heEG, he2⟩ := Finset.mem_filter.1 he
      obtain ⟨he1, hcap⟩ := hev e heEG
      rw [he2] at hcap
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      have hmem : e.1 ∈ range (t + 1) := Finset.mem_range.2 (Nat.lt_succ_of_le he1)
      exact hcap.imp (fun hm => ⟨hmem, hm⟩) (fun hp => ⟨hmem, hp⟩)
    obtain ⟨hM, hP⟩ := hC V P.GS hdeg v t hbb h
    rw [hZeq] at hM hP
    calc (evCnt (EG w) h : ℝ)
        ≤ (SCLevels.capCntM P.GS v t h : ℝ) + (SCLevels.capCntP P.GS v t h : ℝ) := by
          exact_mod_cast hcard
      _ ≤ C * (1 + (h : ℝ)) ^ 6 * (d : ℝ) ^ (2 * h + 1) * Probe2A5.zWord P (SCB26.zN5Fam d) w +
          C * (1 + (h : ℝ)) ^ 6 * (d : ℝ) ^ (2 * h + 1) * Probe2A5.zWord P (SCB26.zN5Fam d) w :=
          add_le_add hM hP
      _ = (2 * C) * (1 + (h : ℝ)) ^ 6 * (d : ℝ) ^ (2 * h + 1) *
          Probe2A5.zWord P (SCB26.zN5Fam d) w := by ring
  have hexp := Probe3LEVELS.n5_exp_of_poly (by positivity : 0 ≤ 2 * C)
    (by exact_mod_cast (by omega : 1 ≤ d) : (1 : ℝ) ≤ (d : ℝ)) hZ0 one_pos hpoly r
  have hK : K ≤ max K b := le_max_left _ _
  have hb : b ≤ max K b := le_max_right _ _
  have hK0 : 0 ≤ K := by positivity
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  exact hexp.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul hK (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hb hr0))
      (Real.exp_pos _).le (le_trans hK0 hK)) hZ0)

end CritFPTAS.RD14L.N
