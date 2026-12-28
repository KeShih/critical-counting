import CritFPTAS.d6phi4Defs

/-!
# Node proof `end_sentinel_nonvacuous` (d6phi4; frozen statement in `d6phi4Nodes`)

Proves the frozen node verbatim as `CritFPTAS.SC.Phi.N4.end_sentinel_nonvacuous`; imports the
sorry-free `d6phi4Defs` only.  Assembled from `Path4.fullObs_permBare`, `Path4.fullObs_permD`,
`mem_univ4_GnRun`, `pad_wallRun`, `not_wf2_wallRun`, `pvalidR4_wallRun`, `permBare_subset_range`,
`permD_subset_range`, `zero_mem_permD`, `SCB25.mem_permBare_ends`, `wallCore4_full`.
-/

namespace CritFPTAS.SC.Phi.N4

open Finset

/-- **Node END-SENTINEL** (frozen statement, verbatim; **proved**). -/
theorem end_sentinel_nonvacuous (K : PhiConst2) (hg : 1 ≤ K.g) {d : ℕ} (hd2 : 2 ≤ d) (hd : 0 < d)
    (N t : ℕ) (δ : ℕ × ℕ × ℕ) :
    (Icc 0 t ⊆ SCB25.permBare (Path4.pathP N d hd) (Path4.wC d t hd) ∧
      Icc 0 t ⊆ permD (Path4.pathP N d hd) (Path4.wC d t hd)) ∧
    wallRun hd t δ ∈ univ4 K (GnRun hd t δ) t ∧ (wallRun hd t δ).base.tkind = OKind.wall ∧
    (wallRun hd t δ).base.udeg = δ ∧
    (wallRun hd t δ).base.first = 0 ∧ (wallRun hd t δ).base.last = t ∧
    (wallRun hd t δ).base.pad K.toV1 = Icc 0 (t + K.g - 1) ∧
    ¬ WF2 K t (wallRun hd t δ) ∧
    (∀ filt : IRec2 d → IRec2 d → Prop, filt (wallRun hd t δ) (wallRun hd t δ) →
      PValidR4 K id id filt (SCB25.permBare (Path4.pathP N d hd) (Path4.wC d t hd))
          {wallRun hd t δ} (∅ : Finset (IRec2 d)) ∧
        PValidR4 K id id filt (permD (Path4.pathP N d hd) (Path4.wC d t hd))
          {wallRun hd t δ} (∅ : Finset (IRec2 d))) ∧
    ∀ I : IRec2 d, WF4 K t I →
      WallCore4 K (SCB25.permBare (Path4.pathP N d hd) (Path4.wC d t hd)) I →
        I.base.term.s = 0 ∧ I.base.term.e = t := by
  refine ⟨⟨Path4.fullObs_permBare N d hd2 hd t, Path4.fullObs_permD N d hd2 hd t⟩,
    mem_univ4_GnRun hg, rfl, rfl, rfl, rfl, pad_wallRun, not_wf2_wallRun, ?_, ?_⟩
  · intro filt hf
    exact ⟨pvalidR4_wallRun (SCB25.mem_permBare_ends _ _).1 (permBare_subset_range _ _) filt hf,
      pvalidR4_wallRun (zero_mem_permD _ _) (permD_subset_range _ _) filt hf⟩
  · intro I hwf hc
    exact wallCore4_full hg (Path4.fullObs_permBare N d hd2 hd t) hwf hc

end CritFPTAS.SC.Phi.N4
