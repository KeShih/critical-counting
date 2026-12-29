import CritFPTAS.RD13LDefs

/-!
# RD13 node proof: `rep_int19` (`combination.md:23-26`); measurability as `Probe2A5.r19repInt_of_rep`
-/

noncomputable section

namespace CritFPTAS.RD13L.N

open Finset Real MeasureTheory CritFPTAS.RD13L

/-- Per-status-datum (R19) and `RedrawDisint` give the integrated field `AH.R19Int` (`combination.md:23-26`). -/
theorem rep_int19_proof (d : ℕ) : RepInt19Stmt d := by
  intro V _ _ m P Qd n T t Sp St Ω _ _ μΦ μ sp env hdis W c19 C19 hC19 hR hmeas b₀ hb₀
  have hC := hC19 b₀ hb₀
  have hgm : Measurable (fun η => AH.bareE P Qd n T t
      (fun w _ => Real.exp (c19 b₀ * AH.winSumW t b₀ (W w (sp η) (env η))))) := by
    unfold AH.bareE AH.winSumW
    refine Finset.measurable_sum _ fun w _ => ?_
    split_ifs
    · refine measurable_const.mul (Finset.measurable_sum _ fun ρ _ => measurable_const.mul ?_)
      refine Measurable.exp (measurable_const.mul ?_)
      refine Finset.measurable_sum (f := fun s' η => ∑ m' ∈ Icc 1 (t+1),
        Real.exp (-(b₀ * m')) * W w (sp η) (env η) s' m' ^ 2) (range (t+1)) fun s' _ => ?_
      refine Finset.measurable_sum (f := fun (m' : ℕ) η => Real.exp (-(b₀ * m')) * W w (sp η) (env η) s' m' ^ 2)
        (Icc 1 (t+1)) fun m' _ => ?_
      exact measurable_const.mul ((hmeas w s' m').pow_const 2)
    · exact measurable_const
  exact hdis (fun σ τ => AH.bareE P Qd n T t
      (fun w _ => Real.exp (c19 b₀ * AH.winSumW t b₀ (W w σ τ)))) _ (by positivity)
    (fun σ τ => AH.bareE_nonneg' P Qd n T t _ fun _ _ => (Real.exp_pos _).le) hgm
    (fun τ => by rw [Probe2A5.sum_mul_bareE]; exact hR b₀ hb₀ τ)

end CritFPTAS.RD13L.N
