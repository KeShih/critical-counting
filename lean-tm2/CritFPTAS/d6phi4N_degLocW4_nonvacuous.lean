import CritFPTAS.d6phi4Defs

/-!
# Node proof `degLocW4_nonvacuous` (d6phi4; frozen statement in `d6phi4Nodes`)

Proves the frozen node verbatim as `CritFPTAS.SC.Phi.N4.degLocW4_nonvacuous`; imports the sorry-free
`d6phi4Defs` only.  The v4 universe of the run generator is the run wall (`univ4_GnRun`), whose
specified span `[0, t]` has `t + 1` positions.
-/

namespace CritFPTAS.SC.Phi.N4

open Finset

/-- **Node DEGLOC-NONVAC** (frozen statement, verbatim; **proved**). -/
theorem degLocW4_nonvacuous (K : PhiConst2) (hg : 1 ≤ K.g) {d : ℕ} (hd : 0 < d) (t : ℕ) :
    DegLocW4 K (GnRun hd t (0, 0, (d - 1) * t)) t ∧
      (wallRun hd t (0, 0, (d - 1) * t)).base.udeg.2.2 = (d - 1) * t ∧
      ¬ DegLocW4 K (GnRun hd t (0, 0, (d - 1) * (t + 1) + 1)) t := by
  refine ⟨fun I hI => ?_, rfl, fun h => ?_⟩
  · rw [univ4_GnRun hg, mem_singleton] at hI
    subst hI
    simp only [wallRun_udeg, wallRun_last, wallRun_first, Nat.sub_zero]
    exact Nat.mul_le_mul_left _ (by omega)
  · have h1 := h _ (mem_univ4_GnRun hg)
    simp only [wallRun_udeg, wallRun_last, wallRun_first, Nat.sub_zero] at h1
    omega

end CritFPTAS.SC.Phi.N4
