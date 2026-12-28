import CritFPTAS.KIDDefs

/-!
# Node proof `cube_law_eq_unitCube` (`KIDN_cube_law_eq_unitCube`)

Proves `KIDNodes.cube_law_eq_unitCube` verbatim (`SCPhi2Hid.lean:77`, `SCCubeCalc.lean:67`).
-/

noncomputable section

namespace CritFPTAS.SC.KID

open MeasureTheory
open CritFPTAS.SC.Phi

/-- Product uniform measure on `[0, 1]^Q` equals Lebesgue measure restricted to `unitCube Q` (`SCPhi2Hid.lean:77`, `SCCubeCalc.lean:67`). -/
theorem cube_law_eq_unitCube_proof (Q : Type) [Fintype Q] :
    (Measure.pi fun _ : Q => Hid2.unitLaw) = volume.restrict (SCCube.unitCube Q) := by
  have hpi : (Set.univ.pi fun _ : Q => Set.Icc (0 : ℝ) 1) = SCCube.unitCube Q := by
    ext u
    simp only [Set.mem_pi, Set.mem_univ, forall_const, SCCube.unitCube, Set.mem_Icc,
      Pi.le_def, Pi.zero_apply, Pi.one_apply]
    exact ⟨fun h => ⟨fun q => (h q).1, fun q => (h q).2⟩, fun ⟨h0, h1⟩ q => ⟨h0 q, h1 q⟩⟩
  rw [← hpi]
  unfold Hid2.unitLaw
  rw [← Measure.restrict_pi_pi]
  rfl

end CritFPTAS.SC.KID
