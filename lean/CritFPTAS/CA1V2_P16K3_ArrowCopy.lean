import CritFPTAS.CA1V2_P7K_S1_Frames
import CritFPTAS.CA1V2_P16_alt_agy_OptCount
import CritFPTAS.CA1V2_P7K_S3w_Frame
import CritFPTAS.CA1V2_P21_Occurrence

/-!
# A free one-block witness for an optional record

Keep the same history and stop rows. The dummy forecast at the
terminal slot is a legal choice without any external receiver.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.Arrow
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 altAgy P7K P21
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 4096
variable {d : ℕ} {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}

private theorem dummy_slot (L : Plan d) (x : Instc d) (w : Word d x.t)
    (i : ℕ) (s : Fin d) :
    ∃ q ∈ D4.atSlot L x w i i none s, q.1.ch = .fore := by
  let y := D4.vacant i s .fore
  let r := {y with traj := legsEdgeCount y}
  refine ⟨D4.annotate i none r, List.mem_map.mpr ⟨r,?_,rfl⟩,rfl⟩
  exact List.mem_flatMap.mpr ⟨y,List.mem_flatMap.mpr
    ⟨y,List.mem_cons_self,List.mem_cons_self⟩,List.mem_cons_self⟩

private theorem single_wire {F : D4.Frame d x.t} (hh : F ∈ D4.frames L p x w F.hist)
    (h : ∀ q ∈ D4.rows F.recd, q.1.ch = .stop ∨ q.1.ch = .fore) :
    [D4.emit L x w [] F] ∈ D4.decorate L p x w [F.hist] := by
  have hmat : D4.matrix [F] = [] := by
    simp only [D4.matrix,List.flatMap_cons,List.flatMap_nil,List.append_nil]
    refine List.filter_eq_nil_iff.mpr fun q hq => ?_
    rcases h q hq with he|he <;> simp [he]
  have hw (ds : List (D4.Declaration x.V)) (rs : List (D4.Inc d)) :
      F ∈ D4.wire x w ds rs F := by
    apply S1.mem_wire.mpr
    refine ⟨D4.rows F.recd,S1.mem_product.mpr ?_,?_⟩
    · apply List.forall₂_map_left_iff.mpr
      apply List.forall₂_same.mpr
      intro q hq
      rcases h q hq with he|he <;> simp [D4.arrows,D4.demand,he]
    · obtain ⟨s,_,front,_,back,_,he⟩ := S1.mem_frames.mp hh
      rw [he]
      dsimp only
      rw [S1.rows_project]
      rfl
  exact S1.mem_decorate.mpr ⟨[F],[F],.cons hh .nil,.cons (hw _ _) .nil,
    by rw [hmat]; simp [D4.cyclesOK], by rw [hmat]; rfl⟩

theorem free_copy {c : List (Part d x.t)} {I : Part d x.t}
    (hdec : c ∈ D4.decorate L p x w (c.map Part.hist)) (hI : I ∈ c)
    (hD : I.recd.base.tkind = .D) (B : D4.Block d)
    (idx : P21.Slice.Grouped L p x ∅ [B])
    (he : I.hist = D4.restrictTo L.block.g p.R (P21.Path.replayAt L p x ∅ idx.val) B) :
    ∃ J, FreeIso L p x idx.val J ∧ J.hist = I.hist ∧
      J.recd.base.term = I.recd.base.term ∧ J.recd.base.str = I.recd.base.str ∧
      J.recd.base.strPiv = I.recd.base.strPiv ∧ J.recd.base.tmark = I.recd.base.tmark := by
  obtain ⟨fs,wired,hf,hw,-,ew⟩ := S1.mem_decorate.mp hdec
  rw [ew] at hI
  obtain ⟨G,hG,rfl⟩ := List.mem_map.mp hI
  obtain ⟨F,hF,hwF⟩ := S3w.forall₂_mem hw hG
  obtain ⟨H,_,hfH⟩ := S3w.forall₂_mem hf hF
  obtain ⟨qs,_,rfl⟩ := S1.mem_wire.mp hwF
  obtain ⟨s,hs,front,hfront,back,_,rfl⟩ := S1.mem_frames.mp hfH
  change H = _ at he
  change D4.kind (D4.terminal H) = .D at hD
  obtain ⟨q,hq,hch⟩ : ∃ q : D4.Inc d, [q] ∈ D4.terminalRows L x w H s ∧
      q.1.ch = .fore := by
    cases ht : D4.terminal H with
    | ob => rw [ht] at hD; contradiction
    | wd v =>
      obtain ⟨i,hi⟩ : ∃ i, v.st = .CD i := by
        cases hu : v.st <;> simp [D4.kind,kindOf,ht,hu] at hD ⊢
      obtain ⟨q,hq,hch⟩ := dummy_slot L x w i s
      exact ⟨q,by simp only [D4.terminalRows,ht,hi]; exact List.mem_map_of_mem hq,hch⟩
  let Y : D4.Frame d x.t := ⟨H,D4.project (D4.skeleton p.R H s) (front ++ [q])⟩
  have hy : [D4.emit L x w [] Y] ∈ D4.decorate L p x w [Y.hist] := by
    apply single_wire (S1.mem_frames.mpr ⟨s,hs,front,hfront,[q],hq,rfl⟩)
    change ∀ r ∈ D4.rows (D4.project _ (front ++ [q])), _
    rw [S1.rows_project]
    intro r hr
    rcases List.mem_append.mp hr with hfr|hqr
    · exact .inl (S1.stop_of_front hfront r hfr)
    · rw [List.mem_singleton.mp hqr]
      exact .inr hch
  refine ⟨D4.emit L x w [] Y,⟨idx.property.1,?_,?_⟩,rfl,rfl,rfl,rfl,rfl⟩
  · refine P21.Occurrence.split_of_nonempty (by simp) idx ?_ (by simp)
      (mem_biUnion.mpr ⟨w,mem_univ _,List.mem_toFinset.mpr hy⟩)
    exact congrArg (fun e => [e]) he
  · change D4.kind (D4.terminal H) ≠ .wall
    rw [hD]
    decide

end CritFPTAS.CA1V2J.P16.P16K3.Arrow
end
