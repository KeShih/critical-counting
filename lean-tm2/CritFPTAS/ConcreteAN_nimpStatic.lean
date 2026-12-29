import CritFPTAS.ConcreteADefs

/-! # ConcreteA node N-STATIC (proof; design log `reports/CONCRETEA-design.md` §4) -/

namespace CritFPTAS.ConcreteA

open CritFPTAS.SC.Phi

theorem gateC_pin_const {d : ℕ} {I : IRec2 d} (himp : I.base.implicitShape = true) (r : ℝ) (f : ℂ → ℂ)
    (z : ℂ) : gateC r (pin I f) z = gateC r (pin I f) 0 := by
  classical
  unfold gateC
  split_ifs <;> simp [pin, himp]

theorem gateV_pin_const {d : ℕ} {I : IRec2 d} (himp : I.base.implicitShape = true) {Hd : Type}
    [MeasurableSpace Hd] (r : ℝ) (g : Hd → ℂ → ℂ) (η : Hd) (z : ℂ) :
    gateV r (fun η' => pin I (g η')) η z = gateV r (fun η' => pin I (g η')) η 0 := by
  classical
  unfold gateV
  split_ifs <;> simp [pin, himp]

/-- N-STATIC: implicit values are static in `v` by `pin` (`readout.md:7`; `RD4LDefs.lean:348`). -/
theorem nimpStatic_proof : NImpStatic := by
  classical
  intro V _ _ d m t Tag _ _ C M20 K P X Gn Vl p I hI η0 v
  have himp : I.base.implicitShape = true := by
    unfold PhiIn2.nameRecR PhiIn2.nameSet at hI
    simp only [Finset.mem_filter] at hI
    exact hI.1.2
  simp only [Vals2.val0, Vals3.Vals.toVals2, nfVl, nfVals2]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [gateC_pin_const himp C.rHolN (Vl.coefW β p I) v,
    gateV_pin_const himp C.rHolN (fun η' => Vl.multW β p η' I) η0 v,
    Finset.prod_congr rfl fun i _ =>
      gateV_pin_const himp C.rHolN (fun η' => Vl.base.rowVal β p η' I i) η0 v]

end CritFPTAS.ConcreteA
