import CritFPTAS.CA1V2_P16K3_ReqLayout
import CritFPTAS.CA1V2_P16K3_ReqSelf
import CritFPTAS.CA1V2_P16K3_Chosen

/-! A front row is supported at its own issuing time. Only the actual record
is needed, so a canonical representative can use a different replay tape. -/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqLayout
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16
open scoped Classical
open altAgy altAgy.W2
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 4096

variable {d m : ℕ}

section Placement
variable {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
  {c : List (Part d x.t)} {I : Part d x.t} {q : D4.Inc d}

private theorem placed_row_site (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (hc : c ∈ D8.placements L p x w) (hi : I ∈ c) (hq : q ∈ D4.rows I.recd) :
    ∃ h : q.1.pos ≤ x.t,
      (⟨q.1.pos,Nat.lt_succ_of_le h⟩ : Fin (x.t+1)) ∈ Fibre.sites L (canonPart L p I).core := by
  have ht := (P7.placement_info L p x w hr hg hc hi hq).2.1
  rw [← P21.Occurrence.placed_map] at hc
  obtain ⟨⟨idx,c'⟩,hpl,he⟩ := List.mem_map.mp hc
  change c' = c at he
  subst c'
  have hp := (inPad_of_placed hr hg hpl hi).pos_sub q.1 (List.of_mem_zip hq).1
  exact ⟨ht,sites_mem_of_supp ht (mem_union_left _ (mem_union_left _ hp))⟩

theorem front_site (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (hc : c ∈ D8.placements L p x w) (hi : I ∈ c) (hq : q ∈ front I) :
    ∃ h : q.1.pos ≤ x.t,
      (⟨q.1.pos,Nat.lt_succ_of_le h⟩ : Fin (x.t+1)) ∈ Fibre.sites L (canonPart L p I).core :=
  placed_row_site hr hg hc hi (List.mem_of_mem_take hq)

end Placement

theorem front_time (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d) (w : Word d x.t) (η : D6.Sample (plan hd Q ε h) p x)
    (hr : 1 ≤ p.R) {γ : CanonComp d x.t} (hγ : ReqSelf.goodSelf hd Q ε h p x w η γ)
    {I : Part d x.t} (hu : canonPart (plan hd Q ε h) p I ∈ γ.image Prod.fst)
    {q : D4.Inc d} (hq : q ∈ front I) :
    ∃ i ∈ Principal.Mixed.Chosen.time (plan hd Q ε h) γ, i.val = q.1.pos := by
  let L := plan hd Q ε h
  have hg : 2 ≤ L.block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  obtain ⟨nd,hnd,he⟩ := mem_image.mp hu
  obtain ⟨r,hr'⟩ := hγ
  unfold mkComp at hr'
  obtain ⟨i,_,hi⟩ := mem_image.mp hr'
  have hnd' := hnd
  rw [← hi] at hnd'
  obtain ⟨j,_,hj⟩ := mem_image.mp hnd'
  let J := r.1.1.2.get j
  have hJ : canonPart L p J = nd.1 := congrArg Prod.fst hj
  have hrec : J.recd = I.recd :=
    congrArg (fun u : CanonPart d x.t => u.core.recd) (hJ.trans he)
  have hc : r.1.1.2 ∈ D8.placements L p x w := by
    rw [← P21.Occurrence.placed_map]
    exact List.mem_map_of_mem r.1.2
  have hq' : q ∈ D4.rows J.recd := by
    rw [hrec]
    exact List.mem_of_mem_take hq
  obtain ⟨ht,hs⟩ := placed_row_site hr hg hc (List.get_mem _ j) hq'
  refine ⟨⟨q.1.pos,Nat.lt_succ_of_le ht⟩,mem_biUnion.mpr ⟨nd,hnd,?_⟩,rfl⟩
  rw [← hJ]
  exact hs

end CritFPTAS.CA1V2J.P16.P16K3.ReqLayout
end
