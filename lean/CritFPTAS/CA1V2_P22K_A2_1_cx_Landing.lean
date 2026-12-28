import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P22K_A2_1_cx_Off
import CritFPTAS.CA1V2_P22K_A2_1_cx_Frames
import CritFPTAS.CA1V2_P22K_A1_3t_cx
import CritFPTAS.CA1V2_P7K_S1_1c

/-!
# Scalar landing data and the unshifted faces

Extract the wired frame that supplied the declaration. The accepted
filter at the emitted receiver still uses exactly its terminal faces.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P22.K.A2.CX
open Finset AH AH.N ReadoutAsm CA2 SC.Phi ConcreteD SCLevels Walks ConcreteC
open P7K P7K.S1

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {d : ℕ} {x : Instc d} {w : Word d x.t} {L : Plan d} {p : Par}
  {c : List (Part d x.t)} {I J : Part d x.t} {q y : D4.Inc d}
  {f : D4.Face x.V} {a : Key x.V}

/-- The physical meaning of a tag supplied at a site. -/
def AtSite (x : Instc d) (a : Key x.V) (z : x.V) :=
  a = D4.physical z ∨ ∃ e, a = D4.phase e ∧ e ∈ SC.Cover.incTags x.P.GS z

theorem AtSite.eq {z u : x.V} (h : AtSite x a z) (he : a = D4.physical u) : z = u := by
  rcases h with h|⟨e,h,_⟩
  · exact congrArg Prod.fst (h.symm.trans he)
  · have := congrArg Prod.snd (h.symm.trans he)
    simp [D4.phase,D4.physical] at this

theorem AtSite.near {z u : x.V} (h : AtSite x a z) (h' : AtSite x a u) :
    x.P.GS.edist z u ≤ 1 := by
  rcases h' with he|⟨e,he,hm⟩
  · rw [h.eq he,SimpleGraph.edist_self]; simp
  rcases h with h|⟨b,h,hb⟩
  · have := congrArg Prod.snd (h.symm.trans he)
    simp [D4.phase,D4.physical] at this
  have hbe := G9.phase_inj (x := x) (h.symm.trans he)
  subst b
  exact G9.incTags_edist hb hm

theorem AtSite.ball {z u : x.V} (h : AtSite x a z) {k : ℕ}
    (hm : a ∈ D4.physicalSet (SC.Cover.declBalls x.P.GS k [u])) :
    x.P.GS.edist z u ≤ (k : ℕ∞) := by
  obtain ⟨y,hy,he⟩ := mem_image.mp hm
  rw [h.eq he.symm,SimpleGraph.edist_comm]
  exact P7.altAgy.declBalls_edist_le x hy

theorem last_encode (x : Instc d) (A : List x.V) :
    lastSite x (A.map vEnc) = A.getLast?.getD x.P.root := by
  unfold lastSite
  rw [List.getLast?_map]
  cases A.getLast? <;> simp [vDec_vEnc]

theorem main_last (hc : c ∈ D8.placements L p x w) (hI : I ∈ c)
    (hq : q ∈ D4.rows I.recd) (hs : D4.short q.1 = true) :
    ∃ n, q.1.site = some n ∧ lastSite x (D4.mainLeg q.1) = vDec x.P n := by
  obtain ⟨hsp,s,hl⟩ := label_data hc hI hq hs
  obtain ⟨pin,A,hA,he⟩ := hl.legs _ (main_mem hc hI hq hs)
  obtain ⟨z,rest,_,ha⟩ := D1.arms_start x w hA
  have hne : A ≠ [] := by rw [ha]; simp
  rw [hsp.2.1,he,List.getLast?_map,List.getLast?_eq_some_getLast hne,last_encode]
  exact ⟨_,rfl,by simp [List.getLast?_eq_some_getLast hne,vDec_vEnc]⟩

theorem tagged (hc : c ∈ D8.placements L p x w) (hI : I ∈ c)
    (hq : q ∈ D4.rows I.recd) (hs : D4.short q.1 = true)
    (ht : D4.tagOf x q.1 = some a) :
    AtSite x a (lastSite x (D4.mainLeg q.1)) := by
  obtain ⟨n,hn,hz⟩ := main_last hc hI hq hs
  rw [hz]
  by_cases h : q.1.ch = .aux
  · obtain ⟨e,he,hm⟩ := (label_data hc hI hq hs).1.2.2.1 h
    rw [hn] at hm
    refine .inr ⟨D4.undart x e,?_,hm⟩
    simpa [D4.tagOf,h,he] using ht.symm
  have hp : q.1.ch = .phys := by
    cases he : q.1.ch <;> first | contradiction | rfl | simp [D4.tagOf,he] at ht
  exact .inl (by simpa [D4.tagOf,hp,hn] using ht.symm)

theorem endpoint_value {l : List ℕ} (z : x.V) (h : l ≠ []) :
    (l.getLast?.map (vDec x.P)).getD z = lastSite x l := by
  simp [lastSite,List.getLast?_eq_some_getLast h]

theorem row_hit (hc : c ∈ D8.placements L p x w) (hJ : J ∈ c)
    (hy : y ∈ D4.rows J.recd) {z : x.V} (ha : AtSite x a z)
    (hf : f ∈ D4.rowFaces L x w y) (ht : a ∈ f.tags)
    {t : ℕ} (hm : D4.short y.1 = true → y.1.traj ≤ t) :
    f.base = y.1.pos ∧ FaceLeg x w y.1.pos t f.path ∧
      x.P.GS.edist z (lastSite x f.path) ≤ ((L.block.Dc + 1 : ℕ) : ℕ∞) := by
  have h1 : (1 : ℕ∞) ≤ ((L.block.Dc + 1 : ℕ) : ℕ∞) := by simp
  by_cases hfore : y.1.ch = .fore
  · simp only [D4.rowFaces,hfore,List.mem_singleton] at hf
    subst f
    refine ⟨rfl,.inl rfl,le_trans ?_ h1⟩
    simpa [lastSite] using ha.ball (k := 1)
      (u := (some (vEnc (D6.vertex x w y.1.pos)) |>.map (vDec x.P) |>.getD
        (D6.vertex x w y.1.pos))) ht
  have hs : D4.short y.1 = true := by
    cases he : y.1.ch <;> first | contradiction | solve | simp [D4.short,he] | simp [D4.rowFaces,he] at hf
  have hh : f ∈ (y.1.legs.flatMap fun path =>
        (List.range' 1 path.length).map fun k =>
          ⟨D4.physicalSet (SC.Cover.declBalls x.P.GS (L.block.Dc - 1)
            [((path.take k).getLast?.map (vDec x.P)).getD (D6.vertex x w y.1.pos)]),
           y.1.pos, false, false, some y.2.rid, path.take k⟩) ++
      ((match y.1.ch with
        | .mat => y.1.matIO.map fun io : ℕ × ℕ => D4.phase (D4.undart x io.1)
        | _ => D4.tagOf x y.1).map fun b =>
          (⟨{b},y.1.pos,false,false,some y.2.rid,
            y.1.legs.head?.getD [vEnc (D6.vertex x w y.1.pos)]⟩ : D4.Face x.V)).toList := by
    unfold D4.rowFaces at hf
    cases he : y.1.ch <;> simp only [D4.short,he] at hs
    all_goals first | contradiction | (simp only [he] at hf ⊢; exact hf)
  rcases List.mem_append.mp hh with hp|ho
  · obtain ⟨l,hl,hp⟩ := List.mem_flatMap.mp hp
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hp
    obtain ⟨hk1,hk2⟩ := List.mem_range'_1.mp hk
    have hne : l.take k ≠ [] := by
      intro hn
      have hh := congrArg List.length hn
      rw [List.length_take,List.length_nil] at hh
      omega
    have he := ha.ball (k := L.block.Dc-1)
      (u := ((l.take k).getLast?.map (vDec x.P)).getD (D6.vertex x w y.1.pos)) ht
    rw [endpoint_value _ hne] at he
    refine ⟨rfl,?_,he.trans (ENat.natCast_le_natCast.mpr (by omega))⟩
    obtain ⟨s,hleg⟩ := (label_data hc hJ hy hs).2
    obtain ⟨pin,A,hA,rfl⟩ := hleg.legs l hl
    have hlen := leg_bound hc hJ hy hA hl
    exact .inr ⟨A,s,pin,k,hA,hk1,List.map_take.symm,by have := hm hs; omega⟩
  obtain ⟨b,hb,rfl⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp ho)
  have he : y.1.legs.head?.getD [vEnc (D6.vertex x w y.1.pos)] = D4.mainLeg y.1 := by
    have hl := main_mem hc hJ hy hs
    unfold D4.mainLeg
    cases h : y.1.legs with
    | nil => simp [h] at hl
    | cons => rfl
  have hab : a = b := mem_singleton.mp ht
  subst b
  dsimp only
  rw [he]
  refine ⟨rfl,paid_leg hc hJ hy hs (main_mem hc hJ hy hs) (hm hs),le_trans (ha.near ?_) h1⟩
  by_cases hmat : y.1.ch = .mat
  · rw [hmat] at hb
    obtain ⟨⟨u,v⟩,hu,rfl⟩ := Option.map_eq_some_iff.mp hb
    exact .inr ⟨_,rfl,(row_ports hc hJ hy u v hu).2.1⟩
  refine tagged hc hJ hy hs ?_
  cases e : y.1.ch <;> first | contradiction | (rw [e] at hb; exact hb)


/-- Synchronize the decorated receiver with the declaration actually selected by
the arrow menu. This also works for a self hit on the preceding stretch. -/
theorem land_record (hc : c ∈ D8.placements L p x w)
    (hI : I ∈ c) (hq : q ∈ D4.rows I.recd) (hd : D4.demand q.1 = true) :
    ∃ J ∈ c, ∃ (a : Key x.V) (D : D4.Declaration x.V) (f : D4.Face x.V) (n : ℕ),
      D4.tagOf x q.1 = some a ∧
      D.faces.zipIdx.find? (fun t => decide (a ∈ t.1.tags)) = some (f,n) ∧
      q.1.tgt = some J.recd.base.tmark ∧ q.1.wit = some (Nat.pair (D4.baseAt x w a f) n) ∧
      D.wall = decide (J.recd.base.tkind = .wall) ∧
      q.2.out = (if D.wall then OutK.wall else if D.str then .dstr D.owner else .dset D.owner) ∧
      ((D.str = true ∧ ∃ rcv i, D.faces = D4.stretchFaces L x w rcv i J.recd.base.tmark) ∨
        J.recd.base.tkind = .wall ∨ (D.str = false ∧ D.faces = D4.terminalFaces L x w J.recd)) := by
  classical
  have hdec := ((of_decide_eq_true (List.mem_filter.mp hc).2).resolve_left
    (List.ne_nil_of_mem hI)).1
  obtain ⟨fs,wired,hF,hW,_,he⟩ := mem_decorate.mp hdec
  have hw : List.Forall₂ (fun F W => W ∈ D4.wire x w (S3w.dsOf L x w fs) (S3w.rsOf fs) F)
      fs wired := hW
  rw [he] at hI ⊢
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hI
  have hi : i.val < fs.length := by have := i.isLt; simp at this; rw [hw.length_eq]; exact this
  obtain ⟨q₀,_,ha⟩ := C1c.row_land hw (D4.matrix wired) i hi hq
  have hd₀ : D4.demand q₀.1 = true := by
    unfold D4.demand at hd ⊢
    rwa [(S3w.arrows_same ha).ch] at hd
  rcases S3w.arrows_cases ha with ⟨hm,_⟩|⟨_,a,D,f,n,hta,hD,_,hfind,rfl⟩|⟨_,hn,_⟩
  · simp [D4.demand,hm] at hd₀
  · obtain ⟨G,hG,hDG⟩ := List.mem_flatMap.mp hD
    obtain ⟨_,_,hframe⟩ := S3w.forall₂_mem hF hG
    obtain ⟨W,hW',hw'⟩ := S3w.forall₂_mem_left hw hG
    obtain ⟨qs,hqs,hWq⟩ := S3w.wire_rows hw'
    have hg := S3w.frame_gen hframe
    have hdg := S3w.decl_facts hg hDG
    let J := D4.emit L x w (D4.matrix wired) W
    have hsame : S3w.RecSame J.recd G.recd := by
      change S3w.RecSame (D4.signed (D4.matrix wired) W.recd) _
      rw [hWq]
      exact (S3w.recSame_signed _ _).trans (S3w.recSame_wired hg
        (S3w.forall₂_imp hqs fun _ _ _ _ h => S3w.arrows_same h))
    refine ⟨J,List.mem_map.mpr ⟨W,hW',rfl⟩,a,D,f,n,hta,hfind,
      congrArg some (hdg.owner.trans hsame.tmark.symm),rfl,?_,rfl,?_⟩
    · rw [hsame.tkind,hdg.wall]
    rcases C1c.decl_cases hDG with ⟨hs,k,_,_,h⟩|⟨_,lo,hi,att,ht,_⟩|⟨hs,u,ht,h⟩
    · rw [hsame.tmark]
      exact .inl ⟨hs,_,k,h⟩
    · right; left
      rw [hsame.tkind,hg.kind,ht]
      rfl
    · exact .inr (.inr ⟨hs,h.trans (hsame.terminalFaces L).symm⟩)
  · rw [hn] at hd₀; contradiction

theorem scalar_test (hc : c ∈ D8.placements L p x w)
    (hI : I ∈ c) (hq : q ∈ D4.rows I.recd) (hd : D4.demand q.1 = true)
    (hJ : J ∈ c) (he : q.1.tgt = some J.recd.base.tmark) :
    D4.scalarTest L x w I.recd J.recd q := by
  have hn : q.1.ch ≠ .mat := by intro hm; simp [D4.demand,hm] at hd
  have hV := (P7.valid_of_placement L p x w hc (List.ne_nil_of_mem hI)).2.2
  obtain ⟨_,_,_,_,hf,_⟩ := hV
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hI
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hJ
  have hm : (D4.placed c j).base.tmark ∈ (D4.placed c i).base.tgts :=
    List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨_,(List.of_mem_zip hq).1,he⟩)
  have h := hf i (mem_univ _) j (mem_univ _) (.inr hm) q hq he
  rw [if_neg hn] at h
  exact h

theorem unshifted_row (hf : f ∈ D4.terminalFaces L x w J.recd) (hs : f.shifted = false) :
    ∃ y ∈ D4.rows J.recd, f ∈ D4.rowFaces L x w y := by
  unfold D4.terminalFaces at hf
  dsimp only at hf
  rcases List.mem_append.mp hf with h|h
  · exact List.mem_flatMap.mp h
  split at h
  · rw [(C1c.stars_mem h).2.1] at hs; contradiction
  · rw [(C1c.stars_mem h).2.1] at hs; contradiction
  · contradiction


/-- Remaining landing problem for a longest scalar demand. The target is
the actual recorded receiver and there is no wall in the component. -/
def ScalarLanding : Prop :=
  ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d),
    OK (plan hd Q ε h).K ε p x →
    ∀ (w : Word d x.t) (ρ : Fin x.t → Fin m) (u : Trace.Base (plan hd Q ε h) p x)
      (r : D11.Record (plan hd Q ε h) p x) (I : Part d x.t) (q : D4.Inc d) (i : D6.Index d x.t),
      Occurs Q w ρ u r I q i → D6.short x w (plan hd Q ε h) i (D6.physical x w i) = false →
      Largest r.parts q → D4.demand q.1 = true → q.1.term = .static →
      Contact (plan hd Q ε h).block x w q.1


theorem scalar_landing_proof : ScalarLanding := by
  intro d m hd Q ε h p x hx w ρ u r I q i H _ hmax hdem _
  let L := plan hd Q ε h
  have hg : 2 ≤ L.block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  have hc := A1.P2.placement_of_records L p x H.record
  have hdc : 1 ≤ L.block.Dc := by
    change 1 ≤ D0.disp d (D0.small hd ε)
    unfold D0.disp
    omega
  have hi := (P7.placement_info L p x w hx.1 hg hc H.part H.row).2.1
  obtain ⟨J,hJ,a,D,f,n,hta,hfind,he,hwit,hwall,hout,hcase⟩ :=
    land_record hc H.part H.row hdem
  have hj : J.recd.base.tkind ≠ .wall := mt (wall hx.1 hg H.record hJ) H.clear
  have hnow : D.wall = false := by simp [hwall,hj]
  obtain ⟨k,n',hw,test⟩ := scalar_test hc H.part H.row hdem hJ he
  obtain ⟨rfl,rfl⟩ := Nat.pair_eq_pair.mp (Option.some.inj (hwit.symm.trans hw))
  rw [hout,if_neg (by simp [hnow])] at test
  have hs : D4.short q.1 = true := by
    rcases P7K.S3w.demand_iff.mp hdem with h|h <;> simp [D4.short,h]
  have ha := tagged hc H.part H.row hs hta
  have htag : a ∈ f.tags := by simpa using List.find?_some hfind
  have side (ht : D4.shifted x w q.1.pos (D4.mainLeg q.1) (D4.baseAt x w a f))
      (hz : D4.baseAt x w a f ≤ x.t ∧ a = D4.physical a.1 ∧
        Side x w L.block.Dc (D4.baseAt x w a f) a.1) : Contact L.block x w q.1 := by
    have hn : q.1.ch ≠ .stop := by intro e; simp [D4.short,e] at hs
    obtain ⟨wd,name,s,q₀,hslot,hsame⟩ := row_shape hc H.part H.row hn
    have hdem₀ : D4.demand q₀.1 = true := by
      unfold D4.demand at hdem ⊢
      rwa [hsame.ch] at hdem
    obtain ⟨A,hA,hlegs,_⟩ := P7K.S1.C1c.atSlot_demand hslot hdem₀
    have heq := hsame.legs.trans hlegs
    have hmain : D4.mainLeg q.1 = A.map ConcreteC.vEnc := by simp [D4.mainLeg,heq]
    have hl := leg_bound hc H.part H.row hA (by simp [heq])
    refine side_contact (L := L) H.live hi hz.1 hA hl hmain ?_ ht
    rw [ha.eq hz.2.1]
    exact hz.2.2
  rcases hcase with ⟨hs',rcv,k,hfaces⟩|hj'|⟨hs',hfaces⟩
  · rw [if_pos hs'] at test
    rw [hfaces] at hfind
    exact side test (side_stretch (A1.P2.CX.mark_le hx.1 hg hc hJ) hfind)
  · contradiction
  rw [if_neg (by simp [hs'])] at test
  obtain ⟨b,hb,hb'⟩ := test
  have hfn : D.faces[n]? = some f :=
    List.mem_zipIdx_iff_getElem?.mp (List.mem_of_find?_eq_some hfind)
  rw [hfaces] at hfn
  have hbf := Option.some.inj (hb.symm.trans hfn)
  subst b
  have hmem := List.mem_of_getElem? hfn
  cases hshift : f.shifted with
  | true =>
    rw [if_pos hshift] at hb'
    obtain ⟨_,rcv,hstar⟩ := P7K.S1.C1c.terminalFaces_shifted hmem hshift
    have hlast : J.recd.base.term.e ≤ x.t :=
      ((P7.valid_of_placement L p x w hc (List.ne_nil_of_mem hJ)).1 J hJ).1.last_le (by omega)
    exact side hb' (side_star hlast hdc hstar htag)
  | false =>
    rw [if_neg (by simp [hshift])] at hb'
    obtain ⟨y,hy,hfy⟩ := unshifted_row (J := J) hmem hshift
    obtain ⟨hpos,hleg,hnear⟩ := row_hit hc hJ hy ha hfy htag (hmax J hJ y hy)
    rw [hpos] at hb'
    have hypos := (P7.placement_info L p x w hx.1 hg hc hJ hy).2.1
    exact .inl ⟨_,_,_,hypos,paid_leg hc H.part H.row hs (main_mem hc H.part H.row hs) le_rfl,
      hleg,hb'.1,hnear⟩

end CritFPTAS.CA1V2J.P22.K.A2.CX
end
