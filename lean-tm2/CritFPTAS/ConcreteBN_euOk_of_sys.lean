import CritFPTAS.ConcreteBDefs

/-! Proof of node `euOk_of_sys` (`ConcreteBNodes.lean`). -/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.ConcreteB

open Finset Real MeasureTheory
open CritFPTAS.SC.Phi
open CritFPTAS.SCB25
open CritFPTAS.SCCube
open CritFPTAS.SCProb (pathSum)

/-- EU-SYS: ConcreteD's SC-STOPS family with `U7M3Concl` on bare words gives `EUOk` for its `ℰ_U` (`stops.md:93`; `combination.md:23`). -/
theorem euOk_of_sys_proof (hEU0 : SCB26.EUNonnegStmt) {V : Type} [Fintype V] [DecidableEq V] {d m t : ℕ}
    {Tag : Type} [Fintype Tag] [DecidableEq Tag] (K : PhiConst2) (P : DirectedProblem V d)
    (X : Hid3.HidIdx3 V d) (Gn : UnivGen d) (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V)
    (Src : KBDSrc)
    (ι Λ Y Ex P' K' : Word d t → SCB26.PhiEnv K X.toV2 →
      (SC.KID.mkIn3Pi K P X Gn Vl (piBare P)).toIn2.A20H K → Type)
    [∀ w τ a, Fintype (ι w τ a)] [∀ w τ a, Fintype (Λ w τ a)] [∀ w τ a, Fintype (Ex w τ a)]
    [∀ w τ a, Nonempty (Ex w τ a)] [∀ w τ a, Fintype (P' w τ a)] [∀ w τ a, Fintype (K' w τ a)]
    [∀ w τ a, DecidableEq (P' w τ a)] [∀ w τ a, DecidableEq (K' w τ a)]
    (Sy : ∀ w τ a, SCStops.Sys (Finset V × Finset V) (ι w τ a) (Λ w τ a) (Y w τ a) (Ex w τ a)
      (P' w τ a) (K' w τ a))
    (CB M Nst : ℕ) (β κ κ₁ κU δ' ε' κ'' Kw Cb δW CM3 CU7 : ℝ)
    (hZ : ∀ w : Word d t, 0 ≤ Probe2A5.zWord P Src.Zfam w)
    (hY : ∀ w : Word d t, 0 ≤ Probe2A5.biasBare P w)
    (hst : ∀ w : Word d t, (P.bareRun w).isSome → ∀ τ a,
      (Sy w τ a).U7M3Concl d CB M Nst β κ κ₁ κU δ' ε' κ'' Kw Cb δW (SCB26.jointLaw2 K P X.toV2 τ)
        (Probe2A5.zWord P Src.Zfam w) (Probe2A5.biasBare P w) Src.cU Src.CU CM3 CU7)
    (hmeas : ∀ (w : Word d t) a, Measurable (fun η : Hid2.Hid K X.toV2 =>
      (Sy w (SCB26.phiEnv K X.toV2 η) a).EU d CB M Nst β κ κ₁ κU δ' ε' κ''
        (Probe2A5.zWord P Src.Zfam w) (Probe2A5.biasBare P w) (SCB26.spinPair K X.toV2 η))) :
    EUOk K P X Gn Vl Src (fun w p τ a => (Sy w τ a).EU d CB M Nst β κ κ₁ κU δ' ε' κ''
      (Probe2A5.zWord P Src.Zfam w) (Probe2A5.biasBare P w) p) := by
  refine ⟨fun w p τ a => hEU0 (Sy w τ a) d CB M Nst β κ κ₁ κU δ' ε' κ'' _ _ (hZ w) (hY w) p,
    fun w hw τ a => (hst w hw τ a).2.2.2, hmeas⟩

end CritFPTAS.ConcreteB
