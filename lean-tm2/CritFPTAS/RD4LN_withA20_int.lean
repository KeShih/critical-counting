import CritFPTAS.RD4LDefs

/-!
# Proof of node `withA20_int` (`RD4LN_withA20_int`, sorry-free)

Source: `SCPhi2Hid.lean:198`.
-/

namespace CritFPTAS.RD4L

open Finset MeasureTheory CritFPTAS.SC.Phi

/-- D1: integrals against `Hid2.withA20` (`SCPhi2Hid.lean:198`). -/
theorem withA20_int_proof : NWithA20Int := by
  intro Hh A _ _ _ _ μ wt hwt f hf
  have hcomp : ∀ a ∈ (univ : Finset A),
      Integrable f (ENNReal.ofReal (wt a) • μ.map fun η : Hh => (η, a)) := fun a _ =>
    ((measurableEmbedding_prod_mk_right a).integrable_map_iff.2 (hf a)).smul_measure
      ENNReal.ofReal_ne_top
  refine ⟨by rw [Hid2.withA20]; exact integrable_finsetSum_measure.2 hcomp, ?_⟩
  rw [Hid2.withA20, integral_finsetSum_measure hcomp]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_smul_measure, ENNReal.toReal_ofReal (hwt a), Complex.real_smul,
    (measurableEmbedding_prod_mk_right a).integral_map]

end CritFPTAS.RD4L
