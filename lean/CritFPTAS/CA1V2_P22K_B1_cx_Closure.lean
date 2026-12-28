import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P22K_B1_cx_Cloud
import CritFPTAS.CA1V2_P22K_B1_cx_Fields
import CritFPTAS.CA1V2_P22K_B1_cx_Schedule

/-! # P22K B1. The tour bound and the remaining schedule inequality -/
noncomputable section
namespace CritFPTAS.CA1V2J.P22.K.B1.CX.Branches
open Finset AH AH.N ReadoutAsm CA2 SC.Phi SCLevelsN1518
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

theorem skeleton_proof_cx : PieceSkeleton := by
  intro d m hd Q ε h p x hx s _ _
  have hg : 2 ≤ (plan hd Q ε h).block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  refine ⟨_,cloud_paid hd Q ε h hx.1 s.mem,?_⟩
  intro I hi
  let b : Issuer s.v s.recd I := ⟨hx.1,hg,s.live,s.mem,hi⟩
  exact ⟨zone s.v s.recd I,compOf_subset _ _ _,b.connected,b.supports b.landings b.declared⟩

theorem pieceParts_proof_cx : PieceParts := pieceParts_of_skeleton skeleton_proof_cx

end CritFPTAS.CA1V2J.P22.K.B1.CX.Branches

namespace CritFPTAS.CA1V2J.P22.K.B1.CX

theorem tour_proof_cx : RowTour rate :=
  tour_of_cover_fields (cover_of_part_footprints Branches.pieceParts_proof_cx) pieceFields_proof_cx

theorem pieceB1_of_long (hl : PieceLong) : B2.PieceB1 :=
  pieceB1_proof_cx tour_proof_cx hl

theorem pieceB1_of_parts_excess (hp : PieceParts) (he : PieceExcess 1376) : B2.PieceB1 :=
  pieceB1_of_excess hp pieceFields_proof_cx he

theorem pieceB1_of_schedule (he : PieceExcess 1376) : B2.PieceB1 :=
  pieceB1_of_parts_excess Branches.pieceParts_proof_cx he

open Finset AH AH.N ReadoutAsm CA2 SC.Phi

/-- The only encoder-specific upper bound needed after paying the tour.
The right-hand side counts the unexpanded charge of the same record. -/
abbrev Spelling :=
  ∀ {d : ℕ} (_ : Plan d) (_ : Par) (x : Instc d), D11.Probe x.V → D5.Bits

def Priced (sp : Spelling) := OnSources fun {d} {L} {p} {x} s =>
  4096 * ((D11.demands L p x s.v s.recd).map fun z =>
    (sp L p x z.1).length).sum ≤ A2.CX.price s.recd

theorem revised_priced : Priced ByPrice.spelling := by
  intro d m hd Q ε h p x hx s _ _
  exact revised_paid hd Q ε h hx.1 s

theorem excess_of_priced (hp : Priced D11.spelling) (k : ℕ) : PieceExcess k := by
  intro d m hd Q ε h p x hx w hw ρ u T _ hT _ es _ hv _ _ hi σ hσ
  have hsum := altKimi.source_charge_le σ es T hσ.receipt hv hi hT
  have hz : ((es.flatMap σ).map excess).sum = 0 := by
    apply List.sum_eq_zero
    intro i hm
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hm
    have hb := (List.single_le_sum (fun _ _ => Nat.zero_le _) _
      (List.mem_map_of_mem (f := altKimi.Source.charge) hs)).trans hsum
    obtain ⟨a,ha,hs⟩ := List.mem_flatMap.mp hs
    have he : 4096 * bits s.v s.recd ≤ A2.CX.price s.recd :=
      hp hd Q ε h p x hx s (hσ.coded a ha s hs) hb
    unfold excess
    omega
  rw [hz,Nat.mul_zero]
  exact Nat.zero_le _

theorem pieceB1_of_priced (hp : Priced D11.spelling) : B2.PieceB1 :=
  pieceB1_of_schedule (excess_of_priced hp _)

end CritFPTAS.CA1V2J.P22.K.B1.CX
end
