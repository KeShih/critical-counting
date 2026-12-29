import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P22K_A2_1_cx_Budget

/-!
# Reducing a route estimate to covers of individual footprints

A read is at its issuing row, a sign at its processing site and a
descriptor at its claim anchor. The walk therefore needs precisely the
union of the footprints. The overlap test already connects any local
covers inside one common set of vertices.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P22.K.A2.CX
open Finset AH AH.N ReadoutAsm CA2 SC.Phi SCLevelsN1518
open B1.CX (rowSum windowCost walkCost detailCost)
open private SCLevelsN1518.N.reachable_induce_mono from CritFPTAS.SCLevelsN1518N_n11_piece_tour

set_option maxHeartbeats 900000
set_option maxRecDepth 4096

variable {d : ℕ} {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
  {r : D11.Record L p x}

theorem names_required (hR : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (hw : x.P.live w) (hr : r ∈ D11.records L p x w) :
    ((Dictionary.namesOf L p x w r).map Prod.fst).toFinset ⊆ need w r := by
  classical
  obtain ⟨hrec,hsub,_⟩ := Contour.record_data p x L w r hr
  intro z hz
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hz)
  rcases List.mem_append.mp hv with hv|hv
  · rcases List.mem_append.mp hv with hv|hv
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hv
      have hm := mem_powerset.mp (mem_filter.mp hsub).1 (mem_toList.mp ha)
      obtain ⟨n,_,he⟩ := mem_image.mp (mem_filter.mp hm).2
      let i := procTime (iv L p x n)
      have hz : a.val.1 = D6.vertex x w i.val := by rw [← he]; rfl
      change a.val.1 ∈ need w r
      rw [hz]
      refine Contour.core_mem p x L w _ _ _ (Nat.le_of_lt_succ i.isLt)
        (mem_union_right _ (mem_biUnion.mpr ⟨a,mem_toList.mp ha,?_⟩))
      rw [← he]
      change i.val ∈ D11.pad x w (D9.address L p x w n).val
      rw [address_pad L p x w hw]
      exact rd5_mean_procTime_mem _
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hv
    obtain ⟨I,hI,hb⟩ := List.mem_flatMap.mp hb
    obtain ⟨q,hq,hb⟩ := List.mem_filterMap.mp hb
    split at hb
    · cases hb
      have hi := Dictionary.row_pos L p x w hR hg _ hrec I hI q hq
      change D6.vertex x w q.1.pos ∈ need w r
      refine mem_union_left _ (mem_image_of_mem _ (mem_union_right _ (List.mem_toFinset.mpr
        (List.mem_flatMap.mpr ⟨I,hI,List.mem_flatMap.mpr ⟨_,(List.of_mem_zip hq).1,
          mem_toList.mpr ?_⟩⟩))))
      exact mem_Icc.mpr ⟨Nat.sub_le _ _,le_min hi (Nat.le_add_right _ _)⟩
    · contradiction
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hv
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hb
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (mem_filter.mp (mem_toList.mp ha)).1)
  obtain ⟨hi,he⟩ := Dictionary.claim_anchor L p x w hR hg r hr c hc
  change c.test.center ∈ need w r
  rw [he]
  exact (claim_window hc le_rfl).mem hi (Nat.le_add_right _ _) (Nat.le_add_right _ _)

theorem route_eq_marks (hR : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (hw : x.P.live w) (hr : r ∈ D11.records L p x w) :
    route w r = D11.marks L p x w r := by
  have h : need w r ⊆ D11.marks L p x w r := Dictionary.required_marks L p x w r
  unfold route
  rw [union_eq_right.mpr h,union_eq_left.mpr ((names_required hR hg hw hr).trans h)]

section Glue

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {fs : List (Finset V)} {C : Finset V}

/-- The connecting vertices for different footprints may overlap. -/
def LocalCovers (G : SimpleGraph V) (fs : List (Finset V)) (C : Finset V) : Prop :=
  ∀ F ∈ fs, ∃ S ⊆ C, isConn G S ∧ F ⊆ S

theorem glue (hc : D11.connected fs) (hl : LocalCovers G fs C)
    {z : V} (hz : z ∈ (fs.flatMap Finset.toList).toFinset) :
    ∃ S ⊆ C, isConn G S ∧ (fs.flatMap Finset.toList).toFinset ⊆ S := by
  classical
  let A := fs.toFinset
  let T := compOf G C z
  let B := A.filter (fun F => F ⊆ T)
  obtain ⟨F,hF,hzF⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hz)
  have hz' : z ∈ F := mem_toList.mp hzF
  have hzC : z ∈ C := by
    obtain ⟨S,hSC,_,hf⟩ := hl F hF
    exact hSC (hf hz')
  have close (U : Finset V) (hu : U ∈ A) (u : V) (h : u ∈ U) (ht : u ∈ T) : U ⊆ T := by
    obtain ⟨S,hSC,hS,hU⟩ := hl U (List.mem_toFinset.mp hu)
    intro v hv
    obtain ⟨hu',hzu⟩ := (mem_compOf_iff hzC).mp ht
    refine (mem_compOf_iff hzC).mpr ⟨hSC (hU hv),hzu.trans ?_⟩
    exact SCLevelsN1518.N.reachable_induce_mono hSC (hU h) (hU hv) (hS.2 u (hU h) v (hU hv))
  have hb : B.Nonempty := by
    have hm : F ∈ A := List.mem_toFinset.mpr hF
    exact ⟨F,mem_filter.mpr ⟨hm,close F hm z hz' (mem_compOf_self hzC)⟩⟩
  have he : B = A := by
    by_contra hn
    obtain ⟨u,hm,hm'⟩ := not_disjoint_iff.mp
      (hc.2 B (mem_powerset.mpr (filter_subset _ _)) hb hn)
    obtain ⟨P,hP,hu⟩ := mem_biUnion.mp hm
    obtain ⟨Q,hQ,hu'⟩ := mem_biUnion.mp hm'
    obtain ⟨hQ,hout⟩ := mem_sdiff.mp hQ
    exact hout (mem_filter.mpr ⟨hQ,close Q hQ u hu' ((mem_filter.mp hP).2 hu)⟩)
  refine ⟨T,compOf_subset _ _ _,isConn_compOf hzC,?_⟩
  intro u hu
  obtain ⟨U,hU,hu⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hu)
  have hm : U ∈ B := he.symm ▸ (show U ∈ A from List.mem_toFinset.mpr hU)
  exact (mem_filter.mp hm).2 (mem_toList.mp hu)

end Glue

def LocalCost (w : Word d x.t) (r : D11.Record L p x) (f : IRec2 d → D4.Inc d → ℕ) :=
  ∃ C : Finset x.V, LocalCovers x.P.GS (D11.footprints L p x w r.parts r.neg) C ∧
    let n := 4 * (C.card - 1)
    walkCost w r n (detailCost r n) +
      8 * (windowCost w r + rowSum r (fun I q => 3 * f I q)) ≤ price r

theorem cover_of_local (hR : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (hw : x.P.live w) (hr : r ∈ D11.records L p x w)
    {f : IRec2 d → D4.Inc d → ℕ} (h : LocalCost w r f) : CoverCost w r f := by
  obtain ⟨C,hcov,hpay⟩ := h
  obtain ⟨z,hz⟩ := Contour.record_nonempty p x L w (by omega) hw r hr
  have hm := Dictionary.required_marks L p x w r hz
  obtain ⟨S,hsc,hs,hm'⟩ := glue (Contour.record_data p x L w r hr).2.2 hcov hm
  refine ⟨S,hs,by rw [route_eq_marks hR hg hw hr]; exact hm',?_⟩
  have := card_le_card hsc
  dsimp only [walkCost,detailCost] at hpay ⊢
  omega

def LocalBound (A : RankAllowance) := Needed (fun w r => LocalCost w r (A w r))

theorem coverBound_of_local {A : RankAllowance} (h : LocalBound A) : CoverBound A := by
  intro d m hd Q ε hε p x hx w hw ρ u r hr hk hn
  have hg : 2 ≤ (plan hd Q ε hε).block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  exact cover_of_local hx.1 hg hw hr (h hd Q ε hε p x hx w hw ρ u r hr hk hn)

end CritFPTAS.CA1V2J.P22.K.A2.CX
end
