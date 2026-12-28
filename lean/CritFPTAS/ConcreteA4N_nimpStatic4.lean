import CritFPTAS.ConcreteA4Defs
import CritFPTAS.ConcreteAN_nimpStatic

/-! # ConcreteA v4 node N4-STATIC (proof; design log `reports/CONCRETEA4-design.md`; v3 lemmas
`gateC_pin_const`, `gateV_pin_const` of `ConcreteAN_nimpStatic.lean` reused) -/

namespace CritFPTAS.ConcreteA4

open CritFPTAS.SC.Phi CritFPTAS.ConcreteA

/-- N4-STATIC: implicit values are static in `v` by `pin` (`readout.md:7`; `RD4V4Defs.lean:225`). -/
theorem nimpStatic4_proof : NImpStatic4 := by
  classical
  intro V _ _ d m t Tag _ _ C M20 K P X Gn Vl p I hI η0 v
  have himp : I.base.implicitShape = true := by
    unfold PhiIn4.nameRecR4 PhiIn4.nameSet4 at hI
    simp only [Finset.mem_filter] at hI
    exact hI.1.2
  simp only [Vals2.val0, Vals3.Vals.toVals2, nfVl, nfVals2]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [gateC_pin_const himp C.rHolN (Vl.coefW β p I) v,
    gateV_pin_const himp C.rHolN (fun η' => Vl.multW β p η' I) η0 v,
    Finset.prod_congr rfl fun i _ =>
      gateV_pin_const himp C.rHolN (fun η' => Vl.base.rowVal β p η' I i) η0 v]

end CritFPTAS.ConcreteA4
