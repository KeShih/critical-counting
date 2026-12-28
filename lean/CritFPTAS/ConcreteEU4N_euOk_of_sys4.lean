import CritFPTAS.ConcreteEU4Defs
import CritFPTAS.ConcreteBN_euOk_of_sys
import CritFPTAS.SCB26Final

/-! # ConcreteEU4 node proof: `euOk_of_sys4` (reuses v3 `ConcreteB.euOk_of_sys_proof` + rate monotonicity) -/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.ConcreteEU4.N

open Finset Real
open CritFPTAS.ConcreteEU4
open CritFPTAS.SC.Phi
open CritFPTAS.SCB25
open CritFPTAS.AH

/-- **Node 2 (`euOk_of_sys4`)**: re-points v3 `ConcreteB.euOk_of_sys_proof` to v4 types with rate
monotonicity (`SrcRateOK Src cU CU`) and root `SCB26.N.score_EU_nonneg`. -/
theorem euOk_of_sys4_proof {d : ℕ} (hd : 2 ≤ d) : EUOkOfSys4Stmt d := by
  intro V _ _ m t Tag _ _ K P X Gn Vl Src hZpc ι Λ Y Ex P' K' iι iΛ iEx inEx iP' iK' dP' dK' Sy
    CB M Nst β κ κ₁ κU δ' ε' κ'' Kw Cb δW cU CU CM3 CU7 hRate hst hmeas
  obtain ⟨_, _, _, hZat⟩ := hZpc
  have hZ0 : ∀ w : Word d t, 0 ≤ Probe2A5.zWord P Src.Zfam w := fun w =>
    le_trans zero_le_one ((hZat V P.GS P.GS_degree_le).1 _)
  have hY0 : ∀ w : Word d t, 0 ≤ Probe2A5.biasBare P w := fun w => Probe2A5.biasBare_nonneg P w
  have hst' : ∀ w : Word d t, (P.bareRun w).isSome → ∀ τ a,
      (Sy w τ a).U7M3Concl d CB M Nst β κ κ₁ κU δ' ε' κ'' Kw Cb δW (SCB26.jointLaw2 K P X.toV2 τ)
        (Probe2A5.zWord P Src.Zfam w) (Probe2A5.biasBare P w) Src.cU Src.CU CM3 CU7 := by
    intro w hw τ a
    obtain ⟨h1, h2, h3, h4⟩ := hst w hw τ a
    refine ⟨h1, h2, h3, ?_⟩
    have hprob := (SCB26.N.jointLaw2_facts hd V K P X.toV2 τ).1
    have hEU0 : ∀ p, 0 ≤ (Sy w τ a).EU d CB M Nst β κ κ₁ κU δ' ε' κ''
        (Probe2A5.zWord P Src.Zfam w) (Probe2A5.biasBare P w) p := fun p =>
      SCB26.N.score_EU_nonneg (Sy w τ a) d CB M Nst β κ κ₁ κU δ' ε' κ'' _ _ (hZ0 w) (hY0 w) p
    calc ∑ p, SCB26.jointLaw2 K P X.toV2 τ p *
            Real.exp (Src.cU * (Sy w τ a).EU d CB M Nst β κ κ₁ κU δ' ε' κ''
              (Probe2A5.zWord P Src.Zfam w) (Probe2A5.biasBare P w) p)
        ≤ ∑ p, SCB26.jointLaw2 K P X.toV2 τ p *
            Real.exp (cU * (Sy w τ a).EU d CB M Nst β κ κ₁ κU δ' ε' κ''
              (Probe2A5.zWord P Src.Zfam w) (Probe2A5.biasBare P w) p) := by
          refine sum_le_sum fun p _ => mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hRate.1 (hEU0 p))) (hprob.1 p)
      _ ≤ Real.exp (CU * (Probe2A5.zWord P Src.Zfam w + Probe2A5.biasBare P w)) := h4
      _ ≤ Real.exp (Src.CU * (Probe2A5.zWord P Src.Zfam w + Probe2A5.biasBare P w)) :=
          Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hRate.2 (add_nonneg (hZ0 w) (hY0 w)))
  exact @ConcreteB.euOk_of_sys_proof SCB26.N.score_EU_nonneg V _ _ d m t Tag _ _ K P X Gn Vl Src
    ι Λ Y Ex P' K' iι iΛ iEx inEx iP' iK' dP' dK' Sy
    CB M Nst β κ κ₁ κU δ' ε' κ'' Kw Cb δW CM3 CU7 hZ0 hY0 hst' hmeas

end CritFPTAS.ConcreteEU4.N
