import CritFPTAS.ConcreteDDefs
import CritFPTAS.sngreenN_bare_path_mass

/-! # ConcreteD node proof: `bb_backbone` (`levels.md:26`; root `SCGreen.bare_path_mass_spec`) -/

namespace CritFPTAS.ConcreteD.N

/-- The bare path is a levels backbone (`levels.md:7`; `ScaleLocal.lean:1159` `bareRun`). -/
theorem bb_backbone_proof {d : ℕ} : BbBackboneStmt d := by
  intro V _ _ P t w hw
  obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.1 hw
  obtain ⟨⟨_, hnodup, hchain⟩, hlen, -⟩ := SCGreen.bare_path_mass_spec P w bs hbs
  set l : List V := (SCGreen.barePath P w).reverse with hl_def
  have hl_len : l.length = t + 1 := by simp [hl_def, hlen]
  have hl_nodup : l.Nodup := List.nodup_reverse.2 hnodup
  have hl_chain : l.IsChain P.GS.Adj :=
    List.isChain_reverse.2 (hchain.imp fun _ _ h => h.symm)
  have hbb : ∀ (i : ℕ) (hi : i ≤ t), bbOf P w i = l[i]'(by omega) := fun i hi =>
    List.getD_eq_getElem l P.root (by omega)
  refine ⟨⟨fun k hk => ?_, fun i j hi hj hij => ?_⟩, ?_⟩
  · rw [hbb k (by omega), hbb (k + 1) (by omega)]
    exact List.isChain_iff_getElem.1 hl_chain k (by omega)
  · rw [hbb i hi, hbb j hj] at hij
    exact hl_nodup.getElem_inj_iff.1 hij
  · refine List.ext_getElem (by simp [SCLevels.bbList, hl_len]) fun i _ hi => ?_
    simp only [SCLevels.bbList, List.getElem_map, List.getElem_range]
    exact hbb i (by omega)

end CritFPTAS.ConcreteD.N
