import CritFPTAS.CA1V2_P7K_S6_g_2_cx_Wiring

/-! Reindex the permutation sum by the selected matrix set. Source projection.md:134–169, adapted from CA1V2_P7_alt_agy_R_K10_Group.lean:791–847. -/

noncomputable section
namespace CritFPTAS.CA1V2J.P7K.S6.G.CX
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words D8 P7K P7K.S6
open AH.N.RD8S (slotL)

set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
set_option pp.maxSteps 1600
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false


open Classical in
theorem choice_sum {d : ℕ} (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)
    (s0 : Fin d) (σ : Finset x.V) (r : Replay d x.t) (js : List (Option ℕ))
    (u φ : D8.Dart x → ℝ) (bs : List (D4.Block d)) :
    GroupChoiceF L p x w s0 σ r js u φ bs =
      ∑ a ∈ (univ : Finset (Σ c : Choice x w r js, Equiv.Perm (Jc x c))).filter
          (fun a => GoodCh x bs a.1 a.2),
        (((Equiv.Perm.sign a.2 : ℤ) : ℂ) * ((2 : ℂ) ^ (Jc x a.1).card)⁻¹) *
          ∏ k : Inc r, optVal L p x w s0 σ r u φ k (rowAt x w a.1 k) := by
  classical
  unfold GroupChoiceF ChoiceSumP choiceSumP
  simp only [Finset.mul_sum,mul_ite,mul_zero,Finset.sum_filter,Fintype.sum_sigma]
  conv_lhs =>
    arg 2
    ext J
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_eq_single (Jc x c)]
  · refine Finset.sum_congr rfl fun π _ => ?_
    by_cases hc : GoodCh x bs c π
    · conv_rhs => rw [if_pos hc]
      unfold GoodCh at hc
      rw [if_pos hc]; rfl
    · conv_rhs => rw [if_neg hc]
      unfold GoodCh at hc
      rw [if_neg hc]
  · intro J _ hne
    refine Finset.sum_eq_zero fun π _ => ?_
    rw [if_neg]
    intro ha
    apply hne
    ext k
    rw [Jc, mem_filter, and_iff_right (mem_univ _)]
    exact ha.1.1 k
  · exact fun h => (h (mem_univ _)).elim

end CritFPTAS.CA1V2J.P7K.S6.G.CX
