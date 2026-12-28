import CritFPTAS.SCShortDefs

/-!
# Proof of `g9_contact` (`SCShortN_g9_contact`, sorry-free)

Source: `proof/shortening.md:34`, `SCGeomShape:179`, root `SCPhi2Const.PhiConst2.g9_slope`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCShort

open CritFPTAS.Probe2Layout
open CritFPTAS.SC.Proj

/-- Proof of node `g9_contact` (`proof/shortening.md:34`). -/
theorem g9_contact_proof (n : ℕ) : I4Stmt n → G9SlopeStmt n := by
  intro hI4 K hK hn lam hlam hlam1 V _ G v geo hgeo i o T0 R Ostar mult θ
    hθ hmult s ws g m offBackbone hS ⟨ds, hds, hle⟩
  have hL : 1 ≤ K.Lblk := hK.2.1
  have hB : Blast K.Lblk K.bblk ≤ K.Blast := hK.2.2.1
  have hp : ProbeG9.ParamOK K.deltaZ1 K.omegaK4 := hK.param
  have hdist := hI4 K.Lblk K.bblk K.Blast K.Bbuf K.deltaZ1 K.omegaK4 lam
    hn hL hB hp hlam hlam1 G v geo hgeo i o T0 R Ostar mult θ hθ hmult s ws g offBackbone hS ds hds
  have haff : K.deltaZ1 * ((s.length + 1 : ℕ) : ℝ) ≤ (m : ℝ) + (K.Dc : ℝ) + K.CZ := by
    have hcz : ProbeG9.CZ K.deltaZ1 (K.Blast + 1) = K.CZ := rfl
    rw [hcz] at hdist
    exact ProbeG9.g9_affine hdist hle
  have hslope : s.length + 1 ≤ K.S9 * (m + K.K9) := K.g9_slope hK haff
  refine ⟨haff, hslope, ?_⟩
  exact_mod_cast hslope

end CritFPTAS.SCShort
