import CritFPTAS.RD4LDefs
import CritFPTAS.d6phi2N_ok_satisfiable

/-!
# Proof of node `univ_witness` (`RD4LN_univ_witness`, sorry-free)

Source: `SCPhi2Place.lean:463`; ConvP.2 `cover.md:8`.
-/

namespace CritFPTAS.RD4L

open Finset CritFPTAS.SC.Phi

private def uwRec : Rec 2 := ⟨1, 1, 0, 0, 0, 0, 0, 0, 0, 0, [], []⟩
private def uwWord : WWord 2 := { toRec := uwRec, st := .CD 1, mrk := false }
private def uwFinal : List (Item 2) := [.wd uwWord]

private def uwBase : IRec 2 where
  str := []
  strPiv := []
  term := uwRec
  tkind := .D
  tmark := 1
  tslot := 0
  rows := []
  dec := 0
  udeg := (0, 0, 0)
  aux := 0
  sgn := false

private def uwIRec : IRec2 2 := ⟨uwBase, []⟩
private def uwGen : UnivGen 2 := ⟨{uwFinal}, fun _ => {uwIRec}⟩

private lemma uwFinal_mem_finals (g : ℕ) : some uwFinal ∈ finals g uwFinal := by
  unfold finals
  cases pot uwFinal with
  | zero => simp [exec]
  | succ n =>
    simp [exec, unfinishedAny, uwFinal, uwWord, Item.isUnf, WSt.unfinished]

private lemma uwIRec_wf (K : PhiConst2) : WF2 K K.g uwIRec := by
  refine ⟨rfl, le_rfl, le_rfl, by simp [uwIRec, uwBase], Nat.zero_le _, by simp [uwIRec, uwBase],
    ?_, ?_, by simp [uwIRec, uwBase], by simp [uwIRec]⟩
  · intro _
    simp [uwIRec, IRec2.emits]
  · intro x hx
    simp only [uwIRec, uwBase, IRec.supp, IRec.pad, IRec.wins, IRec.tgts, IRec.first, IRec.last,
      uwRec, padIv, ell0, PhiConst2.toV1, List.map_nil, List.foldr_nil, List.filterMap_nil,
      List.toFinset_nil, union_empty, mem_Icc, mem_range] at hx ⊢
    omega

private lemma uwIRec_mem_univ2 (K : PhiConst2) : uwIRec ∈ univ2 K uwGen K.g := by
  classical
  unfold univ2
  rw [Finset.mem_filter]
  refine ⟨?_, ⟨uwFinal, mem_singleton_self _, uwFinal, uwFinal_mem_finals K.g, ?_⟩, uwIRec_wf K⟩
  · refine Finset.mem_biUnion.mpr ⟨uwFinal, mem_singleton_self _,
      Finset.mem_biUnion.mpr ⟨uwFinal, ?_, mem_singleton_self _⟩⟩
    exact List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨some uwFinal, uwFinal_mem_finals K.g, rfl⟩)
  · exact ⟨rfl, [], [], [], by simp, rfl, rfl, Or.inl ⟨uwWord, rfl, rfl, rfl, rfl, rfl⟩⟩

private lemma eq_uwIRec_of_mem_univ2 {K : PhiConst2} {I : IRec2 2}
    (hI : I ∈ univ2 K uwGen K.g) : I = uwIRec := by
  classical
  unfold univ2 at hI
  rcases Finset.mem_biUnion.mp (Finset.mem_filter.mp hI).1 with ⟨_, _, hsrc⟩
  rcases Finset.mem_biUnion.mp hsrc with ⟨_, _, hf⟩
  exact Finset.mem_singleton.mp hf

/-- H4 (`SCPhi2Place.lean:463`; ConvP.2 `cover.md:8`). -/
theorem univ_witness_proof : NUnivWitness := by
  obtain ⟨K, hK⟩ := SC.Phi.N2.ok_satisfiable
  refine ⟨2, K.g, K, uwGen, hK, le_rfl, ⟨?_, ?_⟩, ⟨uwIRec, uwIRec_mem_univ2 K⟩⟩
  · intro I hI x hx
    obtain rfl := eq_uwIRec_of_mem_univ2 hI
    simp [uwIRec, uwBase, IRec.marks] at hx
    subst hx
    simp [uwIRec, uwBase, IRec.first, IRec.last, uwRec, ell0]
  · intro I hI J hJ _
    obtain rfl := eq_uwIRec_of_mem_univ2 hI
    obtain rfl := eq_uwIRec_of_mem_univ2 hJ
    simp [IRec2.rids, uwIRec]

end CritFPTAS.RD4L
