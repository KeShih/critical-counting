import CritFPTAS.RD13LDefs

/-!
# RD13 node proof: `rep_int26` (`combination.md:23-26`); measurability as `AHM2v2Check.b26Int_of_B26Rep`
-/

noncomputable section

namespace CritFPTAS.RD13L.N

open Finset Real MeasureTheory CritFPTAS.RD13L

/-- Per-status-datum (B26) for `Σ_j R⁰_j` and `RedrawDisint` give the integrated field `AH.B26Int` (`combination.md:23-26`). -/
theorem rep_int26_proof (d : ℕ) : RepInt26Stmt d := by
  intro V _ _ m P Qd n T t Sp St Ω _ _ μΦ μ sp env hdis Bs c26 C26 hC26 hR hmeas
  have hgm : Measurable (fun η => AH.bareE P Qd n T t
      (fun w _ => Real.exp (c26 * AH.bslSumW t (Bs w (sp η) (env η))))) := by
    unfold AH.bareE AH.bslSumW
    refine Finset.measurable_sum _ fun w _ => ?_
    split_ifs
    · refine measurable_const.mul (Finset.measurable_sum _ fun ρ _ => measurable_const.mul ?_)
      refine Measurable.exp (measurable_const.mul ?_)
      refine Finset.measurable_sum (f := fun j η => ∑ x : Fin d, ‖Bs w (sp η) (env η) j x‖ ^ 2)
        (range (t+1)) fun j _ => ?_
      refine Finset.measurable_sum (f := fun x η => ‖Bs w (sp η) (env η) j x‖ ^ 2) univ fun x _ => ?_
      exact ((hmeas w j x).norm).pow_const 2
    · exact measurable_const
  exact hdis (fun σ τ => AH.bareE P Qd n T t
      (fun w _ => Real.exp (c26 * AH.bslSumW t (Bs w σ τ)))) _ (by positivity)
    (fun σ τ => AH.bareE_nonneg' P Qd n T t _ fun _ _ => (Real.exp_pos _).le) hgm
    (fun τ => by rw [Probe2A5.sum_mul_bareE]; exact hR τ)

end CritFPTAS.RD13L.N
