import CritFPTAS.SCShortDefs

/-!
# Proof of `site_disp` (`SCShortN_site_disp`, sorry-free)

Source: `proof/shortening.md:30–34`, `G9-VERDICT` S4, root `ProbeG9.theorem_I4_param`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCShort

open CritFPTAS.Probe2Layout
open CritFPTAS.SC.Proj

/-- Proof of node `site_disp` (`proof/shortening.md:32`). -/
theorem site_disp_proof (n : ℕ) : NatWalkRootStmt n → I4Stmt n := by
  intro hNR L b B Bbuf δ ω lam hn hL hB hp hlam hlam1 V _ G v geo hgeo i o T0 R Ostar mult θ
    hθ hmult s ws g offBackbone hS ds hds
  obtain ⟨y, wy, hy_pre, hdisp, hs_lab, hy_lab, hreach_s, hreach_y, htri, hroot⟩ := hS.hpiece
  have hfin : G.edist wy (v o) ≠ ⊤ := SimpleGraph.edist_ne_top_iff_reachable.mpr hreach_y
  obtain ⟨dy, hdy⟩ : ∃ dy : ℕ, G.edist wy (v o) = (dy : ℕ∞) :=
    ⟨(G.edist wy (v o)).toNat, (ENat.natCast_toNat hfin).symm⟩
  have hylen : y.length ≤ s.length := List.IsPrefix.length_le hy_pre
  have htri_nat : dy ≤ ds + (s.length + 1 - (y.length + 1)) := by
    rw [hdy, hds] at htri
    have heq : s.length + 1 - (y.length + 1) = s.length - y.length := by omega
    rw [heq]
    exact_mod_cast htri
  have hSite : ProbeG9.SiteSteps (B + 1) (s.length + 1) (y.length + 1) ds dy :=
    ⟨by omega, by omega, htri_nat⟩
  have hβ : (0 : ℝ) < ((4 * Bbuf + 4 : ℕ) : ℝ) := by positivity
  have hy_disj : y.length + 1 ≤ 1 ∨
      ∃ (natural offB : Prop) (j N lag g' : ℕ),
        ProbeG9.RootSteps δ ω ((4 * Bbuf + 4 : ℕ) : ℝ) (y.length + 1) dy
          natural offB j N lag g' := by
    rcases hroot with rfl | hRR
    · exact Or.inl (by simp)
    · right
      obtain ⟨natural, j, N, lag, hsteps⟩ :=
        hNR L b B Bbuf δ ω lam hn hL hB hlam hlam1 G v geo hgeo i o T0 R Ostar mult θ
          hθ hmult y wy g offBackbone hRR dy hdy
      exact ⟨natural, offBackbone, j, N, lag, g, hsteps⟩
  exact ProbeG9.theorem_I4_param hp hβ hSite hy_disj

end CritFPTAS.SCShort
