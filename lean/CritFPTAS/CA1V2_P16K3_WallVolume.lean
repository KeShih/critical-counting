import CritFPTAS.CA1V2_P16K3_WallClock
import CritFPTAS.CA1V2_P16K3_ReqStopFibre
import CritFPTAS.CA1V2_P16K3_ReqRole

/-! A wall has a single role. Its rows are all stops, so its time and dart
support costs no more than the padded interval. The stop prefix and the
terminal decoration share the same interval in the base grade. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqWall
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 altAgy altAgy.W2 ReqRole
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4096

variable {d : ℕ} {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
    {c : List (Part d x.t)} {I : Part d x.t}

private theorem wall_fields {hs : List (Replay d x.t)}
    (hc : c ∈ D4.decorate L p x w hs) (hi : I ∈ c) (hk : I.recd.base.tkind = .wall) :
    I.recd.base.udeg = I.intrinsic ∧
    I.recd.base.dec ≤ I.recd.base.last + 1 - I.recd.base.tmark ∧
    I.recd.base.rows.length = I.recd.base.strPiv.length ∧
    matDartsRow x I = ∅ := by
  obtain ⟨hf,hp,hm,he,_⟩ := ReqLayout.front_spec hc hi
  obtain ⟨hr,_,ht⟩ := ReqScalar.row_parts hc hi
  have hrows : ReqLayout.front I = D4.rows I.recd := by
    have hh : ReqLayout.front I ++ ReqLayout.back I = D4.rows I.recd := List.take_append_drop ..
    rw [(back_empty hc hi).mpr hk,List.append_nil] at hh
    exact hh
  refine ⟨by rw [he]; rfl,?_,?_,?_⟩
  · obtain ⟨j,e,att,ho⟩ := is_obstacle hc hi hk
    have hdec : I.recd.base.dec = D4.added I.hist := by rw [he]; rfl
    rw [hdec,D4.added,IRec.last,ht,hm,ho]
    change (Icc j e \ D4.blockers I.hist).card ≤ e + 1 - j
    exact (card_le_card sdiff_subset).trans (Nat.card_Icc ..).le
  · rw [← P7K.S3w.rows_fst hr,List.length_map,← hrows,hp,ReqLayout.pivots,List.length_map]
    exact hf.length_eq.symm.trans (ReqLayout.links_length _)
  · apply eq_empty_iff_forall_notMem.mpr
    intro y hy
    unfold matDartsRow P7.Matrix.darts at hy
    obtain ⟨r,hr',h⟩ := List.mem_filterMap.mp (List.mem_toFinset.mp hy)
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr'
    rw [← hrows] at hq
    simp [(ReqRole.front_fields hc hi hq).1] at h

private theorem wall_padded (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (hc : c ∈ D8.placements L p x w) (hi : I ∈ c) (hk : I.recd.base.tkind = .wall) :
    let u := canonPart L p I
    (ReqRole.g L (primary u)).card ≤ I.recd.base.last + 1 - I.recd.base.first + L.block.g ∧
    Fibre.sites L I = ReqRole.g L (primary u) := by
  let u := canonPart L p I
  have hdec := (block_of_placed hc hi).1
  have hn : (primary u).row = none := (row_empty hdec hi (primary_mem _)).mpr hk
  constructor
  · have hle : (ReqRole.g L (primary u)).card ≤
        (padIv L.block.g I.recd.base.first I.recd.base.last).card := by
      refine card_le_card_of_injOn Fin.val ?_ (fun _ _ _ _ h => Fin.ext h)
      intro i hi'
      rcases g_mem.mp hi' with h | ⟨q,hq,_⟩
      · exact h
      · rw [hn] at hq
        contradiction
    rw [padIv,ell0,Nat.card_Icc] at hle
    exact hle.trans (by omega)
  · have hat : ReqRole.atoms u = {primary u} := by
      have hb : ReqRole.back u = [] := (back_empty hdec hi).mpr hk
      simp [ReqRole.atoms,hb]
    have hfg : ReqRole.f L (primary u) = ReqRole.g L (primary u) := by
      ext i
      rw [f_mem]
      simp [hn]
    have hsites : (ReqRole.atoms u).biUnion (ReqRole.f L) = Arrow.sites L u := by
      rw [← P21.Occurrence.placed_map] at hc
      obtain ⟨⟨idx,c'⟩,hpl,rfl⟩ := List.mem_map.mp hc
      exact ReqRole.sites_eq hr hg hpl hi
    rw [hat,singleton_biUnion,hfg] at hsites
    exact hsites.symm

/-- A single placement supplies the base grade, primary support and extended
support bounds with coefficient one on the interval length. -/
theorem wall_volume (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (hc : c ∈ D8.placements L p x w) (hi : I ∈ c) (hk : I.recd.base.tkind = .wall) :
    let k := degTotal I.intrinsic
    let n := I.recd.base.last + 1 - I.recd.base.first
    let u := canonPart L p I
    ReqStop.basePart L I ≤ (L.block.g+4)*k + WallRun.time I.hist + n ∧
    (ReqRole.g L (primary u)).card ≤ n + (L.block.g+4)*k ∧
    (sites' L x u.core).card ≤ n + (L.block.g+4)*k := by
  dsimp only
  have hof : OfPart L p x w (primary (canonPart L p I)) I := ⟨⟨c,hc,hi⟩,rfl,hk⟩
  obtain ⟨hpos,_,hstr,_,_,ht⟩ := hof.bounds hd hr hg
  obtain ⟨hu,hdec,hlen,hmat⟩ := wall_fields (block_of_placed hc hi).1 hi hk
  obtain ⟨hpad,hsite⟩ := wall_padded hr hg hc hi hk
  have hmul : L.block.g ≤ L.block.g * degTotal I.intrinsic := Nat.le_mul_of_pos_right _ hpos
  have hsize : (ReqRole.g L (primary (canonPart L p I))).card ≤
      I.recd.base.last + 1 - I.recd.base.first + (L.block.g+4)*degTotal I.intrinsic := by
    rw [Nat.add_mul]
    omega
  refine ⟨?_,hsize,?_⟩
  · obtain ⟨hlo,_,π,_,hp,hπ⟩ := permanent hd hr hg hc hi hk
    have hb : ReqStop.basePart L I = degTotal I.intrinsic + I.recd.base.lCont +
        (I.recd.base.tmark + 1 - I.recd.base.first) + I.recd.base.dec +
        I.recd.base.strPiv.length := by
      simp only [ReqStop.basePart,hu,hk,if_true,ell0,hlen,degTotal]
    rw [hb,Nat.add_mul]
    omega
  · change (sites' L x I).card ≤ _
    rw [sites',hmat,image_empty,union_empty,hsite]
    exact card_image_le.trans hsize

end CritFPTAS.CA1V2J.P16.P16K3.ReqWall
end
