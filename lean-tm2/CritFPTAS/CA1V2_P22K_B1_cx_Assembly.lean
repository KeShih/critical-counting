import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P22K_B1_cx_Tour
import CritFPTAS.CA1V2_P22K_B1_cx_Branches

/-!
# P22K B1. Pricing the support separately from its test windows
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P22.K.B1.CX.Branches
open Finset AH AH.N ReadoutAsm CA2 SC.Phi SCLevelsN1518
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

variable {d m : ℕ} {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
  {r : D11.Record L p x}

/-- A shared supporting set can use the receiver's vertices to connect
remote marks of a sending part. Only support vertices, row positions
and the declaration vertices are requested at this stage. -/
def Skeleton {L : Plan d} {p : Par} {x : Instc d} (w : Word d x.t) (r : D11.Record L p x) : Prop :=
  ∃ C : Finset x.V, 512 * C.card ≤ L.charge * D8.zGrade r.parts ∧
    ∀ I ∈ r.parts, ∃ B ⊆ C, isConn x.P.GS B ∧ Supports L x w I B

private theorem attach {C : Finset x.V} (hR : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (hw : x.P.live w) (hr : r ∈ D11.records L p x w)
    (hs : ∀ I ∈ r.parts, ∃ B ⊆ C, isConn x.P.GS B ∧ Supports L x w I B)
    (a : List (Part d x.t)) (ha : a ⊆ r.parts) :
    ∃ U : Finset x.V, U.card ≤ (a.map (fee L x)).sum ∧
      A2.CX.LocalCovers x.P.GS (D11.footprints L p x w a ∅) (C ∪ U) := by
  induction a with
  | nil => exact ⟨∅,le_rfl,by simp [A2.CX.LocalCovers,D11.footprints]⟩
  | cons I a ih =>
    have hi : I ∈ r.parts := ha List.mem_cons_self
    obtain ⟨B,hb,hconn,hsup⟩ := hs I hi
    obtain ⟨U,hu,hz⟩ := grow_required hR hg hw hr hi hsup
    obtain ⟨S,hS,hconn',hbs,hrq⟩ := enlarge hconn hz
    obtain ⟨T,ht,hcov⟩ := ih (fun _ hy => ha (List.mem_cons_of_mem _ hy))
    refine ⟨U ∪ T,(card_union_le _ _).trans (Nat.add_le_add hu ht),?_⟩
    intro F hF
    rcases List.mem_append.mp hF with hf|hf
    · rcases List.mem_cons.mp hf with rfl|hf
      · refine ⟨S,hS.trans (union_subset_union hb subset_union_left),hconn',?_⟩
        intro z hmem
        rcases mem_union.mp hmem with hm|hm
        · rcases mem_union.mp hm with hm|hm
          · exact hrq z hm
          · exact hbs (hsup.1 hm)
        obtain ⟨u,hu,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
        obtain ⟨D,hD,hu⟩ := List.mem_flatMap.mp hu
        exact hbs (hsup.2.2 D hD u (mem_toList.mp hu))
      obtain ⟨Y,hy,hy'⟩ := hcov F (List.mem_append_left _ hf)
      exact ⟨Y,hy.trans (union_subset_union (Finset.Subset.refl C) subset_union_right),hy'⟩
    · simp at hf

theorem parts_of_skeleton (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (hR : 1 ≤ p.R) (s : altKimi.Source (plan hd Q ε h) p x) (hs : Skeleton s.v s.recd) :
    PartsCovered s := by
  let L := plan hd Q ε h
  have hg : 2 ≤ L.block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  obtain ⟨C,hc,hb⟩ := hs
  obtain ⟨U,hu,hcov⟩ := attach hR hg s.live s.mem hb s.recd.parts (List.Subset.refl _)
  have hh : 512 * (s.recd.parts.map (fee L x)).sum ≤ L.charge * D8.zGrade s.recd.parts := by
    rw [D8.zGrade,← List.sum_map_mul_left,← List.sum_map_mul_left]
    exact List.sum_le_sum fun I hi => fee_paid hd Q ε h hR s.mem hi
  refine ⟨_,hcov,?_⟩
  change 256 * (C ∪ U).card ≤ L.charge * D8.zGrade s.recd.parts
  change 512 * C.card ≤ L.charge * D8.zGrade s.recd.parts at hc
  change U.card ≤ (s.recd.parts.map (fee L x)).sum at hu
  have := card_union_le C U
  omega

def PieceSkeleton := OnSources (fun s => Skeleton s.v s.recd)

theorem pieceParts_of_skeleton (hs : PieceSkeleton) : PieceParts := by
  intro d m hd Q ε h p x hx s hc hret
  exact parts_of_skeleton hd Q ε h hx.1 s (hs hd Q ε h p x hx s hc hret)

end CritFPTAS.CA1V2J.P22.K.B1.CX.Branches
end
