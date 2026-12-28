import CritFPTAS.SCShortDefs

/-!
# Proof of `switch_vanish_large_g` (`SCShortN_switch_vanish_large_g`, sorry-free)

Source: `proof/shortening.md:107`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCShort

open Finset
open CritFPTAS.Probe2Layout CritFPTAS.Probe2Layout.PTree
open CritFPTAS.SC.Proj

private lemma mem_allPos_of_sub_some {n : ℕ} :
    ∀ (T : PTree n) (p : Pos n) (s : PTree n), T.sub p = some s → p ∈ allPos T
  | .leaf, [], s, _ => by simp [allPos, leaves]
  | .leaf, _ :: _, _, h => by simp [PTree.sub] at h
  | .node _, [], _, _ => by simp [allPos, nodes]
  | .node c, i :: p, s, h => by
      simp only [PTree.sub] at h
      have ih := mem_allPos_of_sub_some (c i) p s h
      simp only [allPos, nodes, leaves, Finset.mem_union] at ih ⊢
      rcases ih with hnd | hlf
      · left
        exact Finset.mem_insert_of_mem
          (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_image_of_mem _ hnd⟩)
      · right
        exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_image_of_mem _ hlf⟩

private lemma k4case2_eq_b_of_lt_la {n : ℕ} (L b Bbuf : ℕ) (ω : ℝ) (g : ℕ)
    (T0 : PTree n) (R : ℕ) (J : ℕ → Fin (n + 1)) (stopped : Pos n → Prop)
    (hR : ∀ p ∈ allPos T0, p.length ≤ R) (hlt : R < la L (lamK ω g Bbuf)) :
    SC.Phi.K4.k4case2 L b Bbuf ω g T0 J stopped = .b := by
  unfold SC.Phi.K4.k4case2
  set lA := la L (lamK ω g Bbuf)
  have hne : lA ≠ 0 := by omega
  have hex : SC.Phi.K4.exitsAt T0 J lA := by
    right
    cases hsub : T0.sub (SC.Phi.K4.chainPath J lA) with
    | none => rfl
    | some s =>
        have hmem := mem_allPos_of_sub_some T0 (SC.Phi.K4.chainPath J lA) s hsub
        have hlen := hR _ hmem
        simp [SC.Phi.K4.chainPath] at hlen
        omega
  have hcond : (∃ k ≤ lA / L, SC.Phi.K4.notRegAt L b T0 J k) ∨
      (∃ j ≤ lA, SC.Phi.K4.exitsAt T0 J j) := Or.inr ⟨lA, le_rfl, hex⟩
  simp [hne, hcond]

/-- Proof of node `switch_vanish_large_g` (`proof/shortening.md:107`). -/
theorem switch_vanish_large_g_proof (n : ℕ) : SwitchVanishStmt n := by
  intro L b Bbuf ω g T0 R J stopped st σu σs w z hR hlt
  have hb1 := k4case2_eq_b_of_lt_la L b Bbuf ω g T0 R J (fun p => stopped p = true) hR hlt
  have hb2 := k4case2_eq_b_of_lt_la L b Bbuf ω g T0 R J (fun _ => False) hR hlt
  have hDel : z4Delta L b Bbuf ω g T0 J stopped st σu σs w z = 0 := by
    simp [z4Delta, z4K, hb1]
  have hDelO : z4DeltaOrig L b Bbuf ω g T0 J st σu σs z = 0 := by
    simp [z4DeltaOrig, z4KOrig, k4C, hb2]
  have hU : z4U L b Bbuf ω g T0 J stopped st σu σs w = 0 := by
    simp [z4U, hb1]
  have hUO : z4UOrig L b Bbuf ω g T0 J st σu σs = 0 := by
    simp [z4UOrig, k4U, hb2]
  refine ⟨hb1, hb2, hDel, ?_, hU, ?_⟩
  · simp [z4DO_Delta, hDel, hDelO]
  · simp [z4DO_U, hU, hUO]

end CritFPTAS.SCShort
