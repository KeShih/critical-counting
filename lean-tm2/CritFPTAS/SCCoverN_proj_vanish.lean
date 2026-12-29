import CritFPTAS.SCCoverDefs
import CritFPTAS.d6phi2Final
import CritFPTAS.d6phi2N_muPhi2_isProb

/-!
# SC-COVER node proof: `proj_vanish` (`proof/cover.md:30`; `proof/projection.md:176`)
-/

namespace CritFPTAS.SC.Cover.N

open Finset MeasureTheory CritFPTAS.SCAn.Poisson

/-- Projection §4 vanishing for physical `D_z` and auxiliary `ρ_q − 1` (`proof/cover.md:30`; `proof/projection.md:176`). -/
theorem proj_vanish_proof : ProjVanishStmt := by
  constructor
  · intro V _ G _ S lam hlam z hz F hF
    classical
    set g : hcΩ G S → ℂ := fun I => if z ∈ I.1 then 1 else 0 with hg
    have hFe : ∀ J, F J = F (J.erase z) := by
      intro J
      by_cases hJ : z ∈ J
      · conv_lhs => rw [← Finset.insert_erase hJ]
        rw [hF, Finset.erase_idem]
      · rw [Finset.erase_eq_of_notMem hJ]
    have key : ∀ I : hcΩ G S,
        (hcD G lam z I.1 : ℂ) = g I - condExp (hcWt G S lam) (hcAgree G S) z g I := by
      intro I
      rw [hc_flip G hlam hz g I]
      obtain ⟨hIS, hII⟩ := (mem_indepSets_iff G).1 I.2
      have herase : I.1.erase z ∈ CritFPTAS.indepSets G S :=
        (mem_indepSets_iff G).2 ⟨(Finset.erase_subset _ _).trans hIS,
          fun x hx y hy => hII x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy)⟩
      have h0 : gExt G g (I.1.erase z) = 0 := by
        simp only [gExt, dif_pos herase, hg, Finset.notMem_erase, if_false]
      rw [h0, sub_zero]
      by_cases hins : insert z (I.1.erase z) ∈ CritFPTAS.indepSets G S
      · simp only [gExt, dif_pos hins, hg, Finset.mem_insert_self, if_true, mul_one]
        rfl
      · simp only [gExt, dif_neg hins, mul_zero]
        have hzI : z ∉ I.1 := by
          intro hzI; apply hins; rw [Finset.insert_erase hzI]; exact I.2
        have hadj : ¬ ∀ w ∈ I.1, ¬ G.Adj z w := by
          intro hno; apply hins
          refine (mem_indepSets_iff G).2
            ⟨Finset.insert_subset hz ((Finset.erase_subset _ _).trans hIS), ?_⟩
          intro x hx y hy
          rw [Finset.mem_insert] at hx hy
          rcases hx with rfl | hx <;> rcases hy with rfl | hy
          · exact G.irrefl
          · exact hno y (Finset.mem_of_mem_erase hy)
          · exact fun h => hno x (Finset.mem_of_mem_erase hx) h.symm
          · exact hII x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy)
        simp only [hcD, if_neg hzI, if_neg hadj]
        simp
    have hcen := sum_mul_sub_condExp (𝕜 := ℂ) (hcWt_pos G hlam) (hcAgree_equiv G S z)
      (fun I : hcΩ G S => F I.1) g (by
        intro a b hab
        simp only [hcAgree] at hab
        rw [hFe a.1, hFe b.1, hab])
    rw [← hcen]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [key I, mul_right_comm]
    rfl
  · intro c
    have : IsProbabilityMeasure SC.Phi.Hid2.phaseLaw1 := SC.Phi.N2.phaseLaw1_prob
    have hcont : Continuous SC.Phi.Hid2.phaseVal := by
      unfold SC.Phi.Hid2.phaseVal
      fun_prop
    have hbd : ∀ φ : ℝ, ‖SC.Phi.Hid2.phaseVal φ‖ ≤ 2 := by
      intro φ
      unfold SC.Phi.Hid2.phaseVal
      rw [norm_mul, Complex.norm_ofNat, mul_comm Complex.I (φ : ℂ),
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have hint : Integrable SC.Phi.Hid2.phaseVal SC.Phi.Hid2.phaseLaw1 :=
      Integrable.of_bound hcont.aestronglyMeasurable 2 (Filter.Eventually.of_forall hbd)
    rw [integral_mul_const, integral_sub hint (integrable_const (1 : ℂ)),
      SC.Phi.phaseLaw1_moments.1, integral_const, MeasureTheory.probReal_univ]
    simp

end CritFPTAS.SC.Cover.N
