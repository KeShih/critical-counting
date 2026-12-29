import CritFPTAS.ReadoutAsm4Defs
import CritFPTAS.KID4N_phi4_eval_coef

/-!
# Proof of `phiAt_model4` (`ReadoutAsm4N_phiAt_model4`)

Reuses `SC.KID.phi4_eval_coef_proof`; the readout `phiAt` sum is definitionally its coefficient expansion.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.ReadoutAsm4.N

open Finset MeasureTheory CritFPTAS.SC.Phi CritFPTAS.AH CritFPTAS.ReadoutAsm CritFPTAS.ReadoutAsm4

section Model

variable {V : Type} [Fintype V] [DecidableEq V] {d m : ℕ} (P : DirectedProblem V d)
  (Qd : Quadrature d m) (t H Qlen r₁ : ℕ) (κ c : ℚ) (B : ℕ) {Tag : Type} [Fintype Tag]
  [DecidableEq Tag] (K : PhiConst2) (X : Hid3.HidIdx3 V d) (Gn : UnivGen d)
  (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V) [IsProbabilityMeasure (RD4V4.muH4 K P X Gn Vl)]
  (certEv : Word d t × (Fin t → Fin m) → Hid2.Hid K X.toV2 → ℕ → ℕ → Prop)
  (Ci : RD4L.ImpCoef d m (Hid2.Hid0 X.toV2)) (cap : ℕ)
  (rq : Word d t → (Fin t → Fin m) → RD4L.HdT K X (Tag := Tag) →
    RD4L.ReqDatum (Finset (RD4V4.PcT K P X Gn Vl) × Finset (RD4V4.NmT K P X Gn Vl)) t Qlen d)
  (R7 : RD4L.D7Rest m P t H Qlen r₁ κ c B (Hid2.Hid0 X.toV2) (RD4L.HdT K X (Tag := Tag))
    (RD4V4.NmT K P X Gn Vl) (wK (RD4V4.N4 K P X Gn Vl)))

/-- The frozen `phiAt_model4` statement, proved by `KID4N_phi4_eval_coef.lean:126`. -/
theorem phiAt_model4_proof (Dp : V → ℝ) (rb bexp n : ℕ) (T : ℝ) (S : Set ℂ)
    (hdeg : ∀ (q : Word d t × (Fin t → Fin m)), ∀ v ∈ S,
      SC.KID.Phi4DegBound K (RD4V4.In4 K P X Gn Vl) t R7.degU R7.degZ q v) :
    ∀ w ρ u z, ∀ v ∈ S,
      (RD4V4.model4 P Qd t H Qlen r₁ κ c B K X Gn Vl (SC.KID.extFull P Dp rb bexp n T t) certEv Ci cap
        rq R7).base.phiAt w ρ u z v = SCB25.phiB25V4 K P X Gn Vl Dp rb bexp n T w ρ u z v := by
  intro w ρ u z v hv
  exact (SC.KID.phi4_eval_coef_proof K (RD4V4.In4 K P X Gn Vl) t R7.degU R7.degZ
    (SC.KID.extFull P Dp rb bexp n T t w) (w, ρ) v (hdeg (w, ρ) v hv)).1 u z |>.symm

end Model

end CritFPTAS.ReadoutAsm4.N
