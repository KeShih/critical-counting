import CritFPTAS.SCB25V4Defs

/-!
# SC-B25 v4 node `predX4_nonvacuous` (LOCAL_WORKFLOW §2; `words.md:15–17`; COMP-T14 §2.2)

The end-sentinel run wall `[0, t]` (D6 v4 `wallRun`, run generator `GnRun`) alone meets every hypothesis
of `predX_d6_v4` and is not a v3 record.  Reused: `univ4_GnRun`, `pad_wallRun`, `pad_nonempty4`,
`pvalidR4_wallRun`, `not_wf2_wallRun` (d6phi4Defs), `mem_univ2`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCB25

open Finset
open CritFPTAS.SC.Phi

/-- Proof of node `predX4_nonvacuous`. -/
theorem predX4_nonvacuous_proof {d : ℕ} (hd : 0 < d) (K : PhiConst2) (hg : 1 ≤ K.g) (t : ℕ)
    (δ : ℕ × ℕ × ℕ) (Pi : Finset ℕ) (h0 : 0 ∈ Pi) (hPi : Pi ⊆ range (t + 1))
    (filt : IRec2 d → IRec2 d → Prop) (hf : filt (wallRun hd t δ) (wallRun hd t δ)) :
    SpatialLoc4 K (GnRun hd t δ) t ∧
    ({wallRun hd t δ} : Finset (IRec2 d)) ⊆ univ4 K (GnRun hd t δ) t ∧
    ValidR4 K id filt Pi {wallRun hd t δ} ∧
    ¬ ({wallRun hd t δ} : Finset (IRec2 d)) ⊆ univ2 K (GnRun hd t δ) t := by
  have hU : univ4 K (GnRun hd t δ) t = {wallRun hd t δ} := univ4_GnRun hg
  refine ⟨⟨?_, ?_, ?_⟩, ?_, (pvalidR4_wallRun (K := K) h0 hPi filt hf).1, ?_⟩
  · intro I hI
    rw [hU, mem_singleton] at hI
    subst hI
    intro x hx
    have hx0 : x = 0 := by simpa [IRec.marks, wallRun] using hx
    subst hx0
    rw [pad_wallRun]
    simp
  · intro I hI J hJ hdis
    rw [hU, mem_singleton] at hI hJ
    subst hI
    subst hJ
    exfalso
    obtain ⟨x, hx⟩ := pad_nonempty4 (K := K) (I := wallRun hd t δ) (by simp)
    exact Finset.disjoint_left.mp hdis hx hx
  · intro I hI q hq
    rw [hU, mem_singleton] at hI
    subst hI
    simp [wallRun] at hq
  · rw [hU]
  · intro h
    exact not_wf2_wallRun (K := K) (mem_univ2 (h (mem_singleton_self _))).2

end CritFPTAS.SCB25
