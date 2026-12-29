import CritFPTAS.SCGeomDefs
import CritFPTAS.SCHrelFinal
import CritFPTAS.SCLevelsStmts
import CritFPTAS.SCN10Final

/-!
# GLUE-A, root part: adapters whose whole import closure is in the root (fully proved)

Composition task GLUE-A (`reports/COMPOSITION-PLAN.md` §3, `reports/INTERFACES.md` §4 T3, T9/E6).
Every import is a module of the committed root `lean/CritFPTAS.lean`, so this file is **root-ready**.
No hypotheses remain: both theorems are closed by root (fully proved) producers.

* `ifG3FirstActualSh_of_hrel` (T3, scratch `comp/Comp3.lean` E4′): the frozen SC-GEOMETRY interface
  `SCGeom.IfG3FirstActualSh` (`SCGeomDefs.lean:217`) from the root H-REL target
  `SC.Hrel.g3_first_actual_sh` (`SCHrelFinal.lean:402`). The producer's support premise is weaker
  (`IsStarWg`), so the adapter converts with `SC.Hrel.isStarWg_of_isStarW` (`SCHrelDefs.lean:368`).
* `n10ExpIface` (T9/E6, scratch `comp/Comp3.lean` E6): the SC-LEVELS interface
  `SCLevels.N10ExpIface d` (`SCLevelsStmts.lean:59`) from the root (N10) target
  `SCN10.n10_exp` (`SCN10Final.lean:573`) at universe `0`.
-/

namespace CritFPTAS.GlueA

/-- **T3**: `(G3)₁` short-path interface of SC-GEOMETRY (`SCGeomDefs.lean:217`) from the root H-REL
target `SC.Hrel.g3_first_actual_sh` (`SCHrelFinal.lean:402`), via `isStarWg_of_isStarW`
(`SCHrelDefs.lean:368`). -/
theorem ifG3FirstActualSh_of_hrel : SCGeom.IfG3FirstActualSh := by
  intro V _ d hd Cext Cpiv Csup hCe hCp hCs _ X _ Dc G0 β hX Λ₁ Λ₂ _ _ N₁ R μ₁ μ₂ hμ₁ hμ₂ hext hpiv
    Aker hsup hsupp
  refine SC.Hrel.g3_first_actual_sh hd hCe hCp hCs X hX N₁ R μ₁ μ₂ hμ₁ hμ₂ hext hpiv Aker hsup ?_
  intro x y hxy
  obtain ⟨Ω, h | h⟩ := hsupp x y hxy
  · exact ⟨Ω, Or.inl (SC.Hrel.isStarWg_of_isStarW X h.1 h.2)⟩
  · exact ⟨Ω, Or.inr h⟩

/-- **T9/E6**: SC-LEVELS `(N10)` exponential interface (`SCLevelsStmts.lean:59`) from the root target
`SCN10.n10_exp` (`SCN10Final.lean:573`) at universe `0`. -/
theorem n10ExpIface (d : ℕ) (hd : 2 ≤ d) : SCLevels.N10ExpIface d :=
  SCN10.n10_exp.{0} d hd

end CritFPTAS.GlueA
