import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P16K_P1
import CritFPTAS.CA1V2_P22K_A2_2b1_cx

/-!
# P16K P1b. Separating placements with decorated obstacles

The P22 deletion lemmas project a grouped history onto either side of a
disjoint split. The projected histories can have new branch indices. The
union of their canonical parts recovers the original occurrence, so the
split is injective (words.md:142, packets.md:94).
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K
namespace SplitCX
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words P16 P1 altAgy
open Classical
open P22.K.A22
open private W2.defaultRho' from CritFPTAS.CA1V2_P16_alt_agy_W2ReqComp
set_option maxHeartbeats 900000
set_option maxRecDepth 4096

section
variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
local notation "L₀" => (plan hd Q ε h)
local notation "C₀" => (D8.placements L₀ p x w)

/-- Recover the selected parts and their event keys (words.md:142). -/
theorem project (hx : OK (L₀).K ε p x) (hw : x.P.live w) (wall : CX.DeleteWall)
    (i : Fin (C₀).length) (sel : Part d x.t → Bool)
    (hdj : Disjoint (Fibre.footprint L₀ (((C₀).get i).filter sel))
      (Fibre.footprint L₀ (((C₀).get i).filter fun I => !sel I))) :
    ∃ j : Fin (C₀).length,
      List.Forall₂ (altAgy.PartEquiv L₀ p x w) (((C₀).get i).filter sel) ((C₀).get j) ∧
      (((C₀).get i).filter sel).map (W2.canonPart L₀ p) =
        ((C₀).get j).map (W2.canonPart L₀ p) := by
  let z := ePl hd Q ε h p x w hx i
  have hp : (z.val.1,(C₀).get i) ∈ P21.Occurrence.placed L₀ p x w := by
    rw [← ePl_spec hd Q ε h p x w hx]
    exact z.property
  obtain ⟨a,ha,he⟩ := CX.project hd Q ε h p x hx w hw wall (W2.defaultRho' Q x) hp sel hdj
  obtain ⟨j,hj⟩ := List.mem_iff_get.mp ha
  refine ⟨j,?_⟩
  rw [hj,List.forall₂_map_right_iff,List.forall₂_same,List.map_map]
  exact ⟨fun I hi => (he I hi).1.toSites,List.map_congr_left fun I hi => (he I hi).2⟩

/-- Project both sides. Their canonical sets recover the original occurrence
even if the re-encoded branch indices changed (words.md:142). -/
theorem split (hx : OK (L₀).K ε p x) (hw : x.P.live w) (wall : CX.DeleteWall)
    (T : Finset (Fin (x.t + 1))) :
    ∃ f, WallSpec hd Q ε h p x w f T := by
  let sel := selT hd Q ε h x T
  let keys := fun j : Fin (C₀).length => (((C₀).get j).map (W2.canonPart L₀ p)).toFinset
  let dom := fun i : Fin (C₀).length => WallSplittable hd Q ε h x T ((C₀).get i)
  have pair (i : Fin (C₀).length) : ∃ u : Fin (C₀).length × Fin (C₀).length, dom i →
      keys i = keys u.1 ∪ keys u.2 ∧
      List.Forall₂ (altAgy.PartEquiv L₀ p x w) (((C₀).get i).filter sel) ((C₀).get u.1) ∧
      List.Forall₂ (altAgy.PartEquiv L₀ p x w)
        (((C₀).get i).filter fun I => !sel I) ((C₀).get u.2) := by
    by_cases hi : dom i
    · obtain ⟨j,hj,ej⟩ := project hd Q ε h p x w hx hw wall i sel hi.1
      obtain ⟨k,hk,ek⟩ := project hd Q ε h p x w hx hw wall i (fun I => !sel I)
        (by simpa only [Bool.not_not] using hi.1.symm)
      refine ⟨(j,k),fun _ => ⟨?_,hj,hk⟩⟩
      have he := List.toFinset_eq_of_perm _ _ ((W2.perm_filter_append_not ((C₀).get i) sel).map
        (W2.canonPart L₀ p))
      rw [List.map_append,ej,ek,List.toFinset_append] at he
      exact he
    · exact ⟨(i,i),fun h => (hi h).elim⟩
  choose f hf using pair
  refine ⟨f,?_,fun i hi => (hf i hi).2⟩
  intro i hi j hj e
  apply (ePl hd Q ε h p x w hx).injective
  apply W2.placed_canon_toFinset_injective hd Q ε h p x w hx
  rw [ePl_spec,ePl_spec]
  change keys i = keys j
  rw [(hf i hi).1,(hf j hj).1,e]

end

theorem wallSplit_of_delete (wall : CX.DeleteWall) : P1.WallSplit := by
  intro d m hd Q ε h p x hx _ _ w hw _ T
  exact split hd Q ε h p x w hx hw wall T

end SplitCX

open P22.K.A22

/-- Structural factorization of required components (words.md:142). -/
theorem p1b_proof_cx : P1b :=
  P1.p1b_of_wallSplit (SplitCX.wallSplit_of_delete (CX.deleteWall_of_wallOnly
    (CX.wallOnly_of_path (CX.wallPath_of_script CX.wallMoves CX.wallGroup))))

end CritFPTAS.CA1V2J.P16.P16K
end
