import CritFPTAS.CA1V2_P22K_A2_1_cx_Frames

/-! Local validity common to placed records and simultaneous decorations of
one-block histories. No permanent-site or contiguous-replay assumption is
needed for target matching. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.Arrow
open Finset AH AH.N ReadoutAsm CA2 SC.Phi ConcreteD SCLevels Walks ConcreteC
open P7K P7K.S1 P22.K.A2.CX
open scoped Classical
open private P7.rids_of_rows from CritFPTAS.CA1V2_P7_Address
set_option autoImplicit false
set_option maxHeartbeats 950000
variable {d : ℕ} {x : Instc d} {w : Word d x.t} {L : Plan d} {p : Par}
  {c : List (Part d x.t)} {I J : Part d x.t} {q y : D4.Inc d}

structure Context (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)
    (c : List (Part d x.t)) : Prop where
  decorate : c ≠ [] → c ∈ D4.decorate L p x w (c.map Part.hist)
  wf : ∀ I ∈ c, WF4 L.block x.t I.recd
  narrow : c ≠ [] → SelfNarrow (D4.placed c) univ
  valid : c ≠ [] → SC.KID.ValidR2NoL3 L.block (D4.placed c) (D4.filterPair L x w) univ

theorem Context.of_placement (hc : c ∈ D8.placements L p x w) : Context L p x w c where
  decorate h := ((of_decide_eq_true (List.mem_filter.mp hc).2).resolve_left h).1
  wf I hI := ((P7.valid_of_placement L p x w hc (List.ne_nil_of_mem hI)).1 I hI).1
  narrow h := (P7.valid_of_placement L p x w hc h).2.1
  valid h := (P7.valid_of_placement L p x w hc h).2.2

theorem Context.target (hc : Context L p x w c) (hI : I ∈ c) (hq : q ∈ D4.rows I.recd)
    (hs : D4.short q.1 = true) :
    ∃ J ∈ c, q.1.tgt = some J.recd.base.tmark ∧
      (q.2.out = .wall ↔ J.recd.base.tkind = .wall) ∧
      (if q.1.ch = .mat then
        ∃ y ∈ D4.rows J.recd, q.2.rcv = some y.2.rid ∧
          D4.unshifted L.block x w q.1.pos y.1.pos (D4.testLeg q.1) (D4.mainLeg y.1)
       else D4.scalarTest L x w I.recd J.recd q) := by
  classical
  have hV := hc.valid (List.ne_nil_of_mem hI)
  obtain ⟨_,_,ht,ha,hf,_,_,_,_,_,hw,_⟩ := hV
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hI
  have hq' := (List.of_mem_zip hq).1
  have hor : q.1.ch = .phys ∨ q.1.ch = .aux ∨ q.1.ch = .mat := by
    cases he : q.1.ch <;> simp [D4.short,he] at hs ⊢
  obtain ⟨a,he⟩ := Option.isSome_iff_exists.mp (ht i (mem_univ _) _ hq' hor)
  have hm : a ∈ (D4.placed c i).base.tgts :=
    List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨_,hq',he⟩)
  obtain ⟨j,hj,hj'⟩ := ha i (mem_univ _) a hm
  rw [← hj'] at he hm
  exact ⟨c.get j,List.get_mem c j,he,hw i (mem_univ _) q hq j hj he,
    hf i (mem_univ _) j hj (.inr hm) q hq he⟩

theorem Context.distinct_rids (hc : Context L p x w c) :
    ((c.flatMap fun I => (D4.rows I.recd).map (I.recd,·)).map (fun a => a.2.2.rid)).Nodup := by
  by_cases he : c = []
  · simp [he]
  have hv := hc.valid he
  obtain ⟨_,_,_,_,_,hn,hd,_⟩ := hv
  simp only [List.map_flatMap,List.map_map,Function.comp_def]
  apply List.nodup_flatMap.mpr
  constructor
  · intro a ha
    rw [P7.rids_of_rows L x (hc.wf a ha)]
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp ha
    exact hn i (mem_univ _)
  · apply List.pairwise_iff_get.mpr
    intro i j hij
    have hs := hd i (mem_univ _) j (mem_univ _) (ne_of_lt hij)
    intro k hk hk'
    dsimp only at hk hk'
    rw [P7.rids_of_rows L x (hc.wf _ (List.get_mem c i))] at hk
    rw [P7.rids_of_rows L x (hc.wf _ (List.get_mem c j))] at hk'
    exact Finset.disjoint_left.mp hs (List.mem_toFinset.mpr hk) (List.mem_toFinset.mpr hk')

theorem Context.rid_unique (hc : Context L p x w c) (hI : I ∈ c)
    (hq : q ∈ D4.rows I.recd) (hJ : J ∈ c) (hy : y ∈ D4.rows J.recd)
    (he : q.2.rid = y.2.rid) : q = y := by
  have hnd := hc.distinct_rids
  exact congrArg Prod.snd (List.inj_on_of_nodup_map hnd
    (List.mem_flatMap.mpr ⟨I,hI,List.mem_map.mpr ⟨q,hq,rfl⟩⟩)
    (List.mem_flatMap.mpr ⟨J,hJ,List.mem_map.mpr ⟨y,hy,rfl⟩⟩) he)

theorem Context.frame_of (hc : Context L p x w c) (hI : I ∈ c) (hq : q ∈ D4.rows I.recd) :
    ∃ fs : List (D4.Frame d x.t), ∃ F ∈ fs, ∃ q₀ ∈ D4.rows F.recd,
      q ∈ D4.arrows x w (S3w.dsOf L x w fs) (S3w.rsOf fs) q₀ ∧
      (∀ G ∈ fs, ∃ h, G ∈ D4.frames L p x w h) ∧
      (∀ G ∈ fs, ∃ J ∈ c, J.recd.base.tmark = G.recd.base.tmark ∧
        List.Forall₂ S3w.Same (D4.rows G.recd) (D4.rows J.recd)) := by
  classical
  have hdec := hc.decorate (List.ne_nil_of_mem hI)
  obtain ⟨fs,hm,hlen,hpart⟩ := P1b.part_frame hdec
  obtain ⟨a,ha,rfl⟩ := List.getElem_of_mem hI
  have hf : a < fs.length := by omega
  obtain ⟨q₀,hq₀,harr⟩ := S3w.forall₂_mem (hpart a ha hf).2.2 hq
  refine ⟨fs,fs[a],List.getElem_mem hf,q₀,hq₀,harr,?_,?_⟩
  · intro G hG
    obtain ⟨h,_,hh⟩ := S3w.forall₂_mem (S3w.product_map_iff.mp hm) hG
    exact ⟨h,hh⟩
  · intro G hG
    obtain ⟨k,hk,rfl⟩ := List.getElem_of_mem hG
    have hj : k < c.length := by omega
    have hf' := hpart k hj hk
    exact ⟨c[k],List.getElem_mem hj,hf'.1,S3w.forall₂_imp hf'.2.2 (fun _ _ _ _ h => S3w.arrows_same h)⟩

theorem Context.matrix_ports (hc : Context L p x w c) (hI : I ∈ c)
    (hq : q ∈ D4.rows I.recd) (hm : q.1.ch = .mat)
    (hJ : J ∈ c) (hy : y ∈ D4.rows J.recd) (hr : q.2.rcv = some y.2.rid) :
    ∃ a b e, q.1.matIO = some (a,e) ∧ y.1.matIO = some (e,b) := by
  obtain ⟨fs,F,_,q₀,_,ha,_,hpart⟩ := hc.frame_of hI hq
  have hs := S3w.arrows_same ha
  have hm₀ := hs.ch.symm.trans hm
  rcases S3w.arrows_cases ha with ⟨_,y₀,hy₀,a,e,b,h₀,h₁,_,he⟩ | ⟨hd,_⟩ | ⟨hn,_⟩
  · obtain ⟨G,hG,hyG⟩ := List.mem_flatMap.mp hy₀
    obtain ⟨P,hP,_,hsame⟩ := hpart G hG
    obtain ⟨u,hu,hsu⟩ := S3w.forall₂_mem_left hsame hyG
    have heq : y = u := hc.rid_unique hJ hy hP hu (by
      rw [he] at hr
      rw [hsu.rid]
      exact Option.some.inj hr.symm)
    exact ⟨a,b,e,hs.matIO.trans h₀,heq.symm ▸ hsu.matIO.trans h₁⟩
  · simp [D4.demand,hm₀] at hd
  · exact (hn hm₀).elim

theorem Context.row_ports (hc : Context L p x w c) (hI : I ∈ c) (hq : q ∈ D4.rows I.recd) :
    ports x q.1 := by
  obtain ⟨fs,F,hF,q₀,hq₀,ha,hfs,_⟩ := hc.frame_of hI hq
  have hs := S3w.arrows_same ha
  obtain ⟨_,h⟩ := hfs F hF
  rcases Geo.frame_row_shape x w h hq₀ with ⟨_,_,hm,_⟩|⟨wd,name,s,h₀,_⟩
  · intro a e he
    rw [hs.matIO,hm] at he
    contradiction
  obtain ⟨ℓ,hℓ,t,ht,hq₀'⟩ := mem_atSlot h₀
  obtain ⟨v,hv,hu⟩ := List.mem_flatMap.mp ht
  obtain ⟨a,rfl,_⟩ := mem_alternatives hv
  obtain ⟨_,hch,_,_,_,hmio,hlegs,_⟩ := er_fields (er_of_mem_terms hu)
  have hh : ports x ℓ := by
    rcases List.mem_cons.mp hℓ with rfl|hℓ
    · intro a e he; cases he
    exact outputs_ports hℓ
  unfold ports D4.testLeg D4.mainLeg at hh ⊢
  rw [hs.matIO,hs.ch,hs.legs,hq₀']
  simp only [D4.annotate]
  rw [hch,hmio,hlegs]
  exact hh

end CritFPTAS.CA1V2J.P16.P16K3.Arrow
end
