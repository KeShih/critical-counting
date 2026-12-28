import CritFPTAS.CA1V2_P16K3_ReqDarkPick
import CritFPTAS.CA1V2_P16K3_ReqRole
import CritFPTAS.CA1V2_P16K3_ReqNodeRows
import CritFPTAS.CA1V2_P16K3_ReqRoleRows
import CritFPTAS.CA1V2_P25_Supply
import CritFPTAS.CA1V2_P16K3_ReqRoleBase
import CritFPTAS.CA1V2_P16K3_ReqPrefixActual
import CritFPTAS.CA1V2_P7K_S5b
import CritFPTAS.CA1V2_P7K_S1_Frames
import CritFPTAS.CA1V2_P7K_S3w_Frame
import CritFPTAS.CA1V2_P16_alt_agy_OptCount

/-! Each actual non-wall record, irrespective of the other records in
its placement, gives a single empty-obstacle history. A forecast on
each terminal side keeps its original slot, including coincident sides.
The isolated copy is used only to read the W3 menus. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqWord
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 altAgy altAgy.W2 P7K P21
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
variable {d m t : ℕ} {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
def stepKeys (a : Replay d t) := a.steps.map fun z => (z.origin,D4.events z)

theorem stepKeys_restrict (L : Plan d) (p : Par) (x : Instc d) (P : Finset ℕ)
    (B : D4.Block d) (i : Path.Index d x.t) :
    stepKeys (D4.restrictTo L.block.g p.R (Path.replayAt L p x P i) B) =
      ((i.2.map Path.stamp).filter (Path.internal B.span.1 B.span.2)).map
        (fun z => (z.1.s,z.2.1.flatMap D3.eventTape)) := by
  simp only [stepKeys,D4.restrictTo,Path.replayAt,Path.perform_steps]
  have h0 : (CA1V2J.start L p x P i.1.src).steps = [] := rfl
  rw [h0,List.nil_append,List.filter_map,List.filter_map,List.map_map,List.map_map]
  apply List.map_congr_left
  intro z _
  simp only [Function.comp_apply,P7.record_events]
  rfl

theorem stepKeys_internal {P : Finset ℕ} {B : D4.Block d} {i j k : Path.Index d x.t}
    (hcut : Slice.Cut L p x P B i j k) :
    stepKeys (D4.restrictTo L.block.g p.R (Path.replayAt L p x P i) B) =
      stepKeys (D4.restrictTo L.block.g p.R (Path.replayAt L p x ∅ k) B) := by
  have hk := hcut.project.internal_eq
  unfold SourceCut.code at hk
  rw [stepKeys_restrict,stepKeys_restrict,← hk,List.filter_filter]
  simp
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

private theorem slot_fore (L : Plan d) (x : Instc d) (w : Word d x.t)
    (wd i : ℕ) (nm : Option (TieName d)) (s : Fin d) :
    ∃ q ∈ D4.atSlot L x w wd i nm s, q.1.ch = .fore ∧ q.1.site = none := by
  let y := D4.vacant i s .fore
  let r := {y with traj := legsEdgeCount y}
  refine ⟨D4.annotate wd nm r,List.mem_map.mpr ⟨r,?_,rfl⟩,rfl,rfl⟩
  exact List.mem_flatMap.mpr ⟨y,List.mem_flatMap.mpr
    ⟨y,List.mem_cons_self,List.mem_cons_self⟩,List.mem_cons_self⟩

private theorem side_fore {H : Replay d x.t} {u : WWord d} {r : Role} {a : Side d}
    {q : D4.Inc d} (hq : q ∈ D4.sideMenu L x w H u r a) :
    ∃ b ∈ D4.sideMenu L x w H u r a, b.1.ch = .fore ∧ b.1.site = none ∧ b.1.slot = q.1.slot := by
  unfold D4.sideMenu at hq ⊢
  split at hq
  · rename_i hp
    rw [dif_pos hp]
    obtain ⟨i,hi,hz⟩ := List.mem_flatMap.mp hq
    obtain ⟨b,hb,hc,hs⟩ := slot_fore L x w u.s a.piv (some ⟨u.hist,u.s,r,false⟩)
      (D2.sideSlot (AH.N.RD8S.slotL (letterAt w ⟨a.piv,hp⟩)) i)
    exact ⟨b,List.mem_flatMap.mpr ⟨i,hi,hb⟩,hc,hs,
      (atSlot_mem L x w hb).2.trans (atSlot_mem L x w hz).2.symm⟩
  · simp at hq

private theorem terminal_fore {H : Replay d x.t} {s : Fin d} {rows : List (D4.Inc d)}
    (hr : rows ∈ D4.terminalRows L x w H s) :
    ∃ bs ∈ D4.terminalRows L x w H s, ∀ b ∈ bs, b.1.ch = .fore := by
  unfold D4.terminalRows at hr ⊢
  cases ht : D4.terminal H with
  | ob => exact ⟨[],List.mem_cons_self,by simp⟩
  | wd u =>
    rw [ht] at hr
    dsimp only
    cases hu : u.st with
    | U1 | U2 | U3 => simp [hu] at hr
    | CD i =>
      obtain ⟨b,hb,hc,_⟩ := slot_fore L x w i i none s
      exact ⟨[b],List.mem_map_of_mem hb,by simpa using hc⟩
    | CP a =>
      simp only [hu] at hr
      obtain ⟨q,hq,_⟩ := List.mem_map.mp hr
      obtain ⟨b,hb,hc,_⟩ := side_fore hq
      exact ⟨[b],List.mem_map_of_mem hb,by simpa using hc⟩
    | CO a b =>
      simp only [hu] at hr
      obtain ⟨r,hr,hs⟩ := List.mem_flatMap.mp hr
      obtain ⟨t,ht,he⟩ := List.mem_filterMap.mp hs
      obtain ⟨r',hr',hcr,hsr,her⟩ := side_fore hr
      obtain ⟨t',ht',hct,_,het⟩ := side_fore ht
      split at he
      · rename_i hp
        have hpa : D4.pairOK x a b r'.1 t'.1 := by
          refine ⟨?_,?_,?_⟩
          · rw [her,het]
            exact hp.1
          · simp [D4.demand,hcr]
          · simp [hsr]
        exact ⟨[r',t'],List.mem_flatMap.mpr
          ⟨r',hr',List.mem_filterMap.mpr ⟨t',ht',if_pos hpa⟩⟩,by simp [hcr,hct]⟩
      · contradiction

/-- Data used by the W3 bound and by the reconstruction of a primary header. -/
structure Copy (L : Plan d) (p : Par) (x : Instc d) (I : Part d x.t)
    (idx : Path.Index d x.t) (J : Part d x.t) : Prop where
  free : FreeIso L p x idx J
  eqv : HistEquiv L p I.hist J.hist
  keys : stepKeys I.hist = stepKeys J.hist
  term : I.recd.base.term = J.recd.base.term
  str : I.recd.base.str = J.recd.base.str
  piv : I.recd.base.strPiv = J.recd.base.strPiv
  mark : I.recd.base.tmark = J.recd.base.tmark
  kind : I.recd.base.tkind = D4.kind (D4.terminal I.hist)
  deg : I.intrinsic = I.hist.src.degree p.R
  jdeg : J.intrinsic = J.hist.src.degree p.R

private theorem dummy {I : Part d x.t} {c : List (Part d x.t)}
    (hdec : c ∈ D4.decorate L p x w (c.map Part.hist)) (hI : I ∈ c)
    (hnw : I.recd.base.tkind ≠ .wall) (B : D4.Block d) (idx : Slice.Grouped L p x ∅ [B])
    (he : HistEquiv L p I.hist (D4.restrictTo L.block.g p.R (Path.replayAt L p x ∅ idx.val) B))
    (hk : stepKeys I.hist = stepKeys (D4.restrictTo L.block.g p.R
      (Path.replayAt L p x ∅ idx.val) B)) :
    ∃ J, Copy L p x I idx.val J := by
  let K := D4.restrictTo L.block.g p.R (Path.replayAt L p x ∅ idx.val) B
  obtain ⟨fs,wired,hf,hw,-,ew⟩ := S1.mem_decorate.mp hdec
  rw [ew] at hI
  obtain ⟨G,hG,rfl⟩ := List.mem_map.mp hI
  obtain ⟨F,hF,hwF⟩ := S3w.forall₂_mem hw hG
  obtain ⟨H,_,hfH⟩ := S3w.forall₂_mem hf hF
  obtain ⟨qs,_,rfl⟩ := S1.mem_wire.mp hwF
  obtain ⟨s,hs,front,hfront,back,hback,rfl⟩ := S1.mem_frames.mp hfH
  change HistEquiv L p H K at he
  change D4.kind (D4.terminal H) ≠ .wall at hnw
  have hterm : D4.terminal H = D4.terminal K := by unfold D4.terminal; rw [he.work]
  have hstr : D4.stretch H = D4.stretch K := by unfold D4.stretch; rw [he.work]
  have hs' : s ∈ D4.slots K := by simpa only [D4.slots,hterm] using hs
  have hf' : front ∈ D4.product (D4.stopMenus L x w (D4.skeleton p.R K s)) := by
    simpa only [D4.stopMenus,D4.skeleton,hterm,hstr] using hfront
  have hb' : back ∈ D4.terminalRows L x w K s := by
    simpa only [D4.terminalRows,D4.sideMenu,hterm,he.src] using hback
  obtain ⟨bs,hbs,hch⟩ := terminal_fore hb'
  let Y : D4.Frame d x.t := ⟨K,D4.project (D4.skeleton p.R K s) (front ++ bs)⟩
  have hy : [D4.emit L x w [] Y] ∈ D4.decorate L p x w [Y.hist] := by
    apply single_wire (S1.mem_frames.mpr ⟨s,hs',front,hf',bs,hbs,rfl⟩)
    change ∀ r ∈ D4.rows (D4.project _ (front ++ bs)), _
    rw [S1.rows_project]
    intro r hr
    exact (List.mem_append.mp hr).imp (S1.stop_of_front hf' r) (hch r)
  refine ⟨D4.emit L x w [] Y,⟨⟨idx.property.1,?_,?_⟩,he,hk,?_,?_,?_,?_,rfl,rfl,rfl⟩⟩
  · exact Occurrence.split_of_nonempty (by simp) idx rfl (by simp)
      (mem_biUnion.mpr ⟨w,mem_univ _,List.mem_toFinset.mpr hy⟩)
  · change D4.kind (D4.terminal K) ≠ .wall
    rwa [← hterm]
  · change D4.termRec p.R H.src (D4.terminal H) = D4.termRec p.R K.src (D4.terminal K)
    rw [he.src,hterm]
  · exact congrArg (List.map WWord.toRec) hstr
  · exact congrArg (List.map (fun u : WWord d => u.st.cdPiv.getD 0)) hstr
  · exact congrArg D4.mark hterm

theorem copy_of_actual (hd : 2 ≤ d) (Q : Quadrature d m) (hr : 1 ≤ p.R)
    (hg : 2 ≤ L.block.g) {c : List (Part d x.t)} (hc : c ∈ D8.placements L p x w)
    {I : Part d x.t} (hI : I ∈ c) (hnw : I.recd.base.tkind ≠ .wall) :
    ∃ idx J, Copy L p x I idx J := by
  rw [← Occurrence.placed_map] at hc
  obtain ⟨⟨i,c'⟩,hpl,rfl⟩ := List.mem_map.mp hc
  obtain ⟨⟨hi,hsp⟩,hco⟩ := (Occurrence.placed_mem L p x w).mp hpl
  obtain ⟨bs,hbs,hlo⟩ := Occurrence.layout_of_split (CA1V2J.P3.perm_bound x w) hi hsp
  let gi : Slice.Grouped L p x (permanents x.P w) bs := ⟨i,hi,hbs⟩
  obtain ⟨hdec,hval⟩ := hco.resolve_left (List.ne_nil_of_mem hI)
  have hm : I.hist ∈ c'.map Part.hist := List.mem_map_of_mem hI
  rw [hlo] at hm
  obtain ⟨B,hB,hist⟩ := List.mem_map.mp hm
  obtain ⟨hf,hl,hk,_,_,_⟩ := P21.Extraction.shape hdec hI hist.symm
  have ⟨hwf,hob⟩ := hval.1 I hI
  have hn : D4.kind B.terminal ≠ .wall := hk ▸ hnw
  have hclear := clear_of_ne_wall hg hf hl hnw hwf hob
  have hpw := (pairwise_of_grouped hd L p x hr hg w gi).1
  obtain ⟨U,V,rfl⟩ := List.append_of_mem hB
  have hu := List.pairwise_append.mp hpw
  have hv := List.pairwise_cons.mp hu.2.1
  have hfits : Gap.Fits L.block.g (permanents x.P w) U B V :=
    ⟨hclear,fun b hb => hu.2.2 b hb B List.mem_cons_self,hv.1⟩
  obtain ⟨e,he⟩ := Gap.factor_fits hd hr hg hn hfits
  refine ⟨(e gi).2.val,dummy hdec hI hnw B (e gi).2 ?_ ?_⟩
  · rw [← hist]
    exact (histEquiv_of_cut_internal hd Q L p x hr hg w (P16K.P3acx.firstOrder Q x.t)
      hn hfits gi (e gi).1 (e gi).2 (he gi)).2
  · rw [← hist]
    exact stepKeys_internal (he gi)

variable {I J : Part d x.t} {idx : Path.Index d x.t}

theorem Copy.grades (c : Copy L p x I idx J) :
    I.recd.base.kDeg = J.recd.base.kDeg ∧ I.recd.base.lCont = J.recd.base.lCont ∧
      I.recd.base.Gst = J.recd.base.Gst := by
  simp only [IRec.kDeg,IRec.lCont,IRec.Gst,c.str,c.term,c.mark,c.piv,and_self]

theorem Copy.fits (c : Copy L p x I idx J) (z : P12.Profile d) :
    P12.FitsProfile I z ↔ P12.FitsProfile J z := by
  simp only [P12.FitsProfile,D4.terminal,D4.stretch,c.eqv.work,c.mark,c.piv]

theorem Copy.hist_eq (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    {I' J' : Part d x.t} (c : Copy L p x I idx J) (c' : Copy L p x I' idx J') :
    J.hist = J'.hist := by
  obtain ⟨B₁,u₁,_,_,ht₁,hh₁,_,_,hw₁,_⟩ := free_one_part hd hr hg c.free
  obtain ⟨B₂,u₂,_,_,ht₂,hh₂,_,_,hw₂,_⟩ := free_one_part hd hr hg c'.free
  have he := hw₁.symm.trans hw₂
  have heq : B₁ = B₂ := by
    cases B₁; cases B₂
    simp only [D4.Block.mk.injEq]
    exact ⟨List.append_inj_left' he rfl,ht₁.trans
      ((congrArg Item.wd (List.cons.inj (List.append_inj_right' he rfl)).1).trans ht₂.symm)⟩
  rw [hh₁,hh₂,heq]

/-- The full primary history can be recovered from the isolated route,
a terminal slot, and the stops. Other terminal data are immaterial. -/
theorem Copy.header_eq (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    {I' J' : Part d x.t} (c : Copy L p x I idx J) (c' : Copy L p x I' idx J')
    (hs : I.recd.base.tslot = I'.recd.base.tslot)
    (hf : ReqLayout.front I = ReqLayout.front I') :
    ReqRole.header (canonPart L p I) = ReqRole.header (canonPart L p I') := by
  have hh := c.hist_eq hd hr hg c'
  have hw : I.hist.work = I'.hist.work := c.eqv.work.trans
    ((congrArg Replay.work hh).trans c'.eqv.work.symm)
  have he : J.recd.base.term = J'.recd.base.term ∧ J.recd.base.str = J'.recd.base.str := by
    obtain ⟨_,v,_,_,_,_,hv,hstr,_,ht,hs,_⟩ := free_one_part hd hr hg c.free
    obtain ⟨_,v',_,_,_,_,hv',hstr',_,ht',hs',_⟩ := free_one_part hd hr hg c'.free
    rw [hh] at hv hstr
    rw [ht,ht',hs,hs',← hstr,← hstr',Item.wd.inj (hv.symm.trans hv')]
    exact ⟨rfl,rfl⟩
  have ht := c.term.trans (he.1.trans c'.term.symm)
  have hu := c.str.trans (he.2.trans c'.str.symm)
  have hk : I.recd.base.tkind = I'.recd.base.tkind := by
    rw [c.kind,c'.kind,D4.terminal,D4.terminal,hw]
  change ReqRole.Header.mk I.hist.src I.hist.work (stepKeys I.hist)
      (ReplayScale.spans L p I.hist) I.recd.base.tslot I.recd.base.first I.recd.base.last
      I.recd.base.tkind (ReqLayout.front I) =
    ReqRole.Header.mk I'.hist.src I'.hist.work (stepKeys I'.hist)
      (ReplayScale.spans L p I'.hist) I'.recd.base.tslot I'.recd.base.first I'.recd.base.last
      I'.recd.base.tkind (ReqLayout.front I')
  rw [c.eqv.src,c'.eqv.src,hw,c.keys,c'.keys,c.eqv.spans,c'.eqv.spans,hh,hs,hk,hf]
  simp only [IRec.first,IRec.last,ht,hu]

end CritFPTAS.CA1V2J.P16.P16K3.ReqWord
end

/-! The W3 layer estimate transfers to every physical spin of the
original record. Its slot test can only decrease the norm. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqWord
open Finset MeasureTheory AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words D4 P21 P12 P12.altCodex P16
open altAgy altAgy.W2 altAgyR2
open private P16.altAgy.local_bound_free from CritFPTAS.CA1V2_P16_alt_agy_OptCount
open private P12.altCodex.slot_le from CritFPTAS.CA1V2_P12_alt_codex_Layer
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
variable {d m : ℕ}
theorem free_evaluate (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d) (hr : 1 ≤ p.R)
    {idx : P21.Path.Index d x.t} {I : Part d x.t} {z : Profile d}
    (hF : FreeIso (plan hd Q ε h) p x idx I) (hfit : P12.FitsProfile I z) :
    let k := I.recd.base.kDeg
    let l := I.recd.base.lCont
    ∀ c, D9.layer (plan hd Q ε h) p I.hist = some c →
      Bounded (D9.evaluate I.hist c) (P12.altCodex.scale d k (2 * (k - (z.1 + 1)) + 1) l) := by
  let L₀ := plan hd Q ε h
  have hg : 2 ≤ L₀.block.g := (show 2 ≤ 6 by decide).trans (le_max_left _ _)
  let a := P21.Path.replayAt L₀ p x ∅ idx
  obtain ⟨B, v, ha, _, htermB, hhist, hv, hstr, hw, hterm₀, hstr₀, _, _, hcd, hcl, hcov, _⟩ :=
    free_one_part hd hr hg hF
  have hin := (P23.sentinel_valid L₀ p x (n := rounds L₀ p x ∅) hr hg ha).1
  obtain ⟨u, hu, hdsc⟩ := hfit.1
  cases Item.wd.inj (hv.symm.trans hu)
  rw [hstr] at hdsc
  have hlen_z : z.1 = B.stretch.length := by
    have := congrArg List.length hdsc
    simp only [List.length_ofFn, List.length_cons, List.length_map] at this
    omega
  have hspan : ∀ u ∈ SC.Phi.words a.work, B.span.1 ≤ u.s ∧ u.e ≤ B.span.2 := by
    have hgap := P3.Barrier.all_gaps hin.gap hin.lohi
    have hgp : ∀ ys : List (Item d), ys.Pairwise (fun x₁ x₂ => x₁.hi + L₀.block.g < x₂.lo) →
        (SC.Phi.words ys).Pairwise (fun u₁ u₂ => u₁.e < u₂.s) := by
      intro ys hp
      induction ys with
      | nil => simp [SC.Phi.words]
      | cons y ys ih =>
        obtain ⟨hf, htl⟩ := List.pairwise_cons.mp hp
        cases y with
        | ob => exact ih htl
        | wd u0 =>
          refine List.pairwise_cons.mpr ⟨fun v' hv' => ?_, ih htl⟩
          obtain ⟨z', hz', hzu⟩ := List.mem_filterMap.mp hv'
          cases z' <;> simp at hzu
          subst hzu
          exact lt_of_le_of_lt (Nat.le_add_right ..) (hf _ hz')
    have hpw := hgp a.work hgap
    have ho : ∀ u ∈ B.stretch ++ [v], u.s ≤ u.e := fun u hu =>
      hin.lohi _ (SC.Phi.N.lemmaN_mem_words.mp (hw.symm ▸ hu))
    have hl : ∀ u ∈ B.stretch ++ [v], B.span.1 ≤ u.s := by
      unfold D4.Block.span; rw [htermB]
      cases hx : B.stretch with
      | nil => simp [Item.lo]
      | cons z0 zs =>
        rw [hw, hx, List.cons_append] at hpw; rw [hx, List.cons_append] at ho
        intro u hu; change z0.s ≤ u.s
        rcases List.mem_cons.mp hu with rfl | hmem
        · exact le_rfl
        · exact (ho z0 List.mem_cons_self).trans ((List.pairwise_cons.mp hpw).1 u hmem).le
    rw [hw] at hpw ⊢
    intro u hu
    refine ⟨hl u hu, ?_⟩
    rw [D4.Block.span, htermB]; change u.e ≤ v.e
    rcases List.mem_append.mp hu with hmem | hmem
    · exact ((List.pairwise_append.mp hpw).2.2 _ hmem _ List.mem_cons_self).le.trans (ho v (by simp))
    · rw [List.mem_singleton.mp hmem]
  have hsite : ∀ i ∈ D2.support p.R a.src, D4.inside B.span i = true := fun i hi => by
    obtain ⟨u0, hu0, hiu⟩ := hcov i hi
    obtain ⟨hl, hr'⟩ := hspan u0 hu0
    exact decide_eq_true ⟨hl.trans (mem_Icc.mp hiu).1, (mem_Icc.mp hiu).2.trans hr'⟩
  have hs := P23.restrict_all (P23.sentinel_reach L₀ p x ha).1 hsite
  obtain ⟨hstep, hfix⟩ := P23.clean_steps hd L₀ p x hr hg ha hcl
  obtain ⟨hbl, layer, hl, hlw, hfr, hval⟩ := P16.altAgy.local_bound_free hd hr hg ha hcl
  have hlayer : D9.layer L₀ p I.hist = some layer := by
    let r := D4.restrictTo L₀.block.g p.R a B
    have hP : insert 0 (insert x.t (D4.blockers r)) =
        insert 0 (insert x.t (D4.blockers { a with fixed := [] })) := by
      change insert 0 (insert x.t (D4.blockers (D4.restrictTo _ _ _ _))) =
        insert 0 (insert x.t (D4.blockers a))
      rw [P7.Shuffle.blockers_restrict, hbl]
      ext i; simp; tauto
    have hstep' : r.steps = a.steps := List.filter_eq_self.mpr fun e he => by
      obtain ⟨u0, hu0, heu⟩ := hstep e he
      obtain ⟨hl0, hr0⟩ := hspan u0 hu0
      exact decide_eq_true ⟨hl0.trans (mem_Icc.mp heu).1, (mem_Icc.mp heu).2.trans hr0⟩
    have hfix' : r.fixed = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro z0 hz0
      obtain ⟨hz0, hz0'⟩ := List.mem_filter.mp hz0
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hz0'
      exact hz0'.2 (hs.symm ▸ hfix _ hz0)
    have hsrc_r : r.src = a.src := hs
    rw [hhist]
    change D9.layer L₀ p r = some layer
    unfold D9.layer D2.beginReplay at hl ⊢
    simp only [hsrc_r, hfix', hstep', hP]
    exact hl
  have hval_words : ∀ u0 ∈ B.stretch ++ [v], 1 ≤ u0.deg ∧ P12.Bounded (layer.free u0) (capWord u0) := by
    intro u0 hu0
    apply hval
    rw [hlw]
    exact SC.Phi.N.lemmaN_mem_words.mp (hw.symm ▸ hu0)
  have heval_list : ∀ us : List (WWord d),
      (∀ u0 ∈ us, P12.Bounded (layer.free u0) (capWord u0)) →
      ∀ σ, P12.UnitSpins σ →
        |(us.map fun u0 => layer.free u0 σ).prod| ≤
          P12.altCodex.scale d (us.map (·.deg)).sum (us.map stages).sum (us.map (·.l)).sum := by
    intro us hus σ hσ
    induction us with
    | nil => simp [P12.altCodex.scale]
    | cons u0 us ih =>
      simp only [List.map_cons, List.prod_cons, abs_mul]
      have hcap_nn : 0 ≤ capWord u0 := by
        unfold capWord
        exact mul_nonneg (mul_nonneg (pow_nonneg (by norm_num) _)
          (pow_nonneg (zero_le_one.trans (stagePrice_one d)) _))
          (pow_nonneg (thetaW_pos hd).le _)
      refine (mul_le_mul (hus _ List.mem_cons_self _ hσ)
        (ih fun v' hv' => hus v' (List.mem_cons_of_mem _ hv')) (abs_nonneg _) hcap_nn).trans ?_
      simp only [List.sum_cons]
      unfold capWord P12.altCodex.scale; simp only [pow_add]; exact le_of_eq (by ring)
  have hstr_st : ∀ us : List (WWord d),
      (∀ u0 ∈ us, u0.st.cdPiv.isSome) → (∀ u0 ∈ us, 1 ≤ u0.deg) →
      (us.map stages).sum + 2 * us.length = 2 * (us.map (·.deg)).sum := by
    intro us hs' hn'
    induction us with
    | nil => simp
    | cons u0 us ih =>
      have h0 := ih (fun v' hv' => hs' _ (List.mem_cons_of_mem _ hv'))
        (fun v' hv' => hn' _ (List.mem_cons_of_mem _ hv'))
      have hc : stages u0 = 2 * (u0.deg - 1) := by simp [stages, hs' _ List.mem_cons_self]
      have h1 := hn' _ List.mem_cons_self
      simp only [List.map_cons, List.sum_cons, List.length_cons, hc]
      omega
  dsimp only
  intro c hc
  cases Option.some.inj (hc.symm.trans hlayer)
  intro σ hσ
  have heq : SC.Phi.words I.hist.work = B.stretch ++ [v] := by
    rw [hhist]
    change SC.Phi.words (B.stretch.map Item.wd ++ [B.terminal]) = _
    simp [htermB, SC.Phi.words, List.filterMap_map]
  rw [D9.evaluate, heq, hfr, List.map_nil, List.prod_nil, mul_one]
  refine (heval_list _ (fun u0 hu0 => (hval_words u0 hu0).2) σ hσ).trans ?_
  have hk_eq : (B.stretch.map (·.deg)).sum + v.deg = I.recd.base.kDeg := by
    rw [IRec.kDeg, hstr₀, hterm₀]; simp [Function.comp_def]
  have hl_eq : (B.stretch.map (·.l)).sum + v.l = I.recd.base.lCont := by
    rw [IRec.lCont, hstr₀, hterm₀]; simp [Function.comp_def]
  simp only [List.map_append, List.map_singleton, List.sum_append, List.sum_singleton, hk_eq, hl_eq]
  have hst := hstr_st B.stretch hcd (fun u0 hu0 => (hval_words u0 (List.mem_append_left _ hu0)).1)
  have hlast : stages v ≤ 2 * (v.deg - 1) + 1 := by unfold stages; split <;> omega
  have hv1 := (hval_words v (by simp)).1
  have hsum_st : (B.stretch.map stages).sum + stages v ≤ 2 * (I.recd.base.kDeg - (z.1 + 1)) + 1 := by
    omega
  unfold P12.altCodex.scale
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (stagePrice_one d) hsum_st) (by positivity))
    (pow_nonneg (thetaW_pos hd).le _)

variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)
local notation "s₀" => (D0.small hd ε)
variable {I J : Part d x.t} {idx : Path.Index d x.t}

theorem Copy.replay_cap (hr : 1 ≤ p.R) (w : Word d x.t) (η : Ω L₀ p x)
    {z : P12.Profile d} (c : Copy L₀ p x I idx J) (hf : P12.FitsProfile I z) :
    let k := I.recd.base.kDeg
    let l := I.recd.base.lCont
    ‖D9.replay L₀ p x w η false I‖ ≤ P12.altCodex.scale d k (2 * (k - (z.1 + 1)) + 1) l := by
  dsimp only
  refine (P12.replay_le L₀ p x w η false I (scale_nn hd _ _ _) ?_).trans
    (mul_le_of_le_one_right (scale_nn hd _ _ _) (P12.altCodex.slot_le x w false I))
  intro l₁ h₁
  have hl := c.eqv.layer
  cases h₂ : D9.layer L₀ p J.hist with
  | none => simp [h₁,h₂] at hl
  | some l₂ =>
    simp only [h₁,h₂] at hl
    have heval : ∀ σ, D9.evaluate I.hist l₁ σ = D9.evaluate J.hist l₂ σ := fun σ => by
      unfold D9.evaluate
      rw [c.eqv.work]
      congr 1
      · congr 1; exact List.map_congr_left fun u _ => congrFun (congrFun hl.1 u) σ
      · congr 1
        have hm₁ : (l₁.frozen.map fun z => z.2 σ) = (l₁.frozen.map Prod.snd).map fun f => f σ := by
          rw [List.map_map]; rfl
        have hm₂ : (l₂.frozen.map fun z => z.2 σ) = (l₂.frozen.map Prod.snd).map fun f => f σ := by
          rw [List.map_map]; rfl
        rw [hm₁,hm₂,hl.2]
    rw [c.grades.1,c.grades.2.1,funext heval]
    exact free_evaluate hd Q ε h p x hr c.free ((c.fits z).mp hf) l₂ h₂

def width (hd : 2 ≤ d) (ε : ℝ) : ℕ :=
  D0.span d (D0.small hd ε) + 2 * D0.gap d (D0.small hd ε) + 4

def padB (hd : 2 ≤ d) (ε : ℝ) (k l G : ℕ) : ℕ :=
  G + width hd ε * k + l + (D0.gap d (D0.small hd ε) + 1)

theorem Copy.profile (hr : 1 ≤ p.R) (c : Copy L₀ p x I idx J) :
    1 ≤ I.recd.base.kDeg ∧
      ∃ z ∈ P12.profiles hd ε h I.recd.base.kDeg I.recd.base.lCont I.recd.base.Gst,
        P12.FitsProfile I z := by
  rw [c.grades.1,c.grades.2.1,c.grades.2.2]
  simp only [c.fits]
  exact free_has_profile hd Q ε h p x hr c.free

theorem Copy.grade (hr : 1 ≤ p.R) (ht : (L₀).block.g + 1 < x.t) (c : Copy L₀ p x I idx J) :
    degTotal I.intrinsic = I.recd.base.kDeg := by
  obtain ⟨_,z,_,hfit⟩ := free_has_profile hd Q ε h p x hr c.free
  rw [c.deg,c.eqv.src,← c.jdeg,c.grades.1]
  exact (free_bounds hd Q ε h p x hr ht c.free hfit rfl c.jdeg).2.2.2.2.2

theorem Copy.pad (hr : 1 ≤ p.R) (c : Copy L₀ p x I idx J) :
    (I.recd.base.pad (L₀).block.toV1).card ≤
      padB hd ε I.recd.base.kDeg I.recd.base.lCont I.recd.base.Gst := by
  rw [c.grades.1,c.grades.2.1,c.grades.2.2]
  have ho : I.recd.base.pad (L₀).block.toV1 = J.recd.base.pad (L₀).block.toV1 := by
    unfold IRec.pad IRec.first IRec.last
    rw [c.str,c.term]
  rw [ho]
  exact free_pad_card_le hd Q ε h p x hr c.free

theorem Copy.span (hr : 1 ≤ p.R) (c : Copy L₀ p x I idx J) :
    1 ≤ I.recd.base.term.span ∧
      I.recd.base.term.span ≤ width hd ε * I.recd.base.kDeg + I.recd.base.lCont := by
  rw [c.grades.1,c.grades.2.1,c.term]
  have hg : 2 ≤ (L₀).block.g := (show 2 ≤ 6 by decide).trans (le_max_left _ _)
  let a := P21.Path.replayAt L₀ p x ∅ idx
  obtain ⟨B,v,ha,_,_,_,_,_,hw,ht,hs,_⟩ := free_one_part hd hr hg c.free
  have hin := (P23.sentinel_valid L₀ p x (n := rounds L₀ p x ∅) hr hg ha).1
  obtain ⟨hm,hreach⟩ := P23.sentinel_reach L₀ p x (n := rounds L₀ p x ∅) ha
  have hP : ∀ i ∈ insert 0 (insert x.t (∅ : Finset ℕ)), i ≤ x.t := by simp
  have hn : (L₀).block.g + 2 ≤ (L₀).block.c1WL := by
    change (L₀).block.g + 2 ≤ 4 * (d + 1) + (L₀).block.g; omega
  have hinit := P21.initial_span hm hr (le_trans (by decide : 1 ≤ 2) hg) hP
    (mem_insert_self ..) (mem_insert_of_mem (mem_insert_self ..)) hn
  obtain ⟨he,_,_,_⟩ := P21.split_segment c.free.2.1 List.mem_cons_self c.free.2.2
  have hmem : v ∈ SC.Phi.words a.work := by rw [hw]; simp
  have hsp := SC.Words.span_free hinit hg (P21.final_of_reach hinit hg hreach he) v hmem
  have hv : v.s ≤ v.e := hin.lohi _ (SC.Phi.N.lemmaN_mem_words.mp hmem)
  rw [IRec.kDeg,IRec.lCont,ht,hs]
  constructor
  · change 1 ≤ v.e + 1 - v.s
    omega
  exact hsp.trans (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))
    (Nat.le_add_left _ _))

end CritFPTAS.CA1V2J.P16.P16K3.ReqWord
end

/-! Finite W3 counting at a prescribed terminal mark.
The index type can retain arbitrary additional data from a component. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqWord
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words SCProb Predict P16 P21
open altAgy altAgy.W2 altAgyR2 ReqStop P12 P12.altCodex
open private P16.altAgy.support_window' from CritFPTAS.CA1V2_P16_alt_agy_OptCount
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 4096

variable {d m : ℕ} {X : Type*}
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
local notation "L₀" => (plan hd Q ε h)
local notation "s₀" => (D0.small hd ε)
local notation "ν₀" => (D0.tube hd ε h)
local notation "Hdr" => (fun I => ReqRole.header (canonPart L₀ p I))

structure Actual (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)
    (j k l G : ℕ) (I : Part d x.t) : Prop where
  placed : ∃ c ∈ D8.placements L p x w, I ∈ c
  free : I.recd.base.tkind ≠ .wall
  mark : I.recd.base.tmark = j
  degree : I.recd.base.kDeg = k
  cont : I.recd.base.lCont = l
  gap : I.recd.base.Gst = G

local notation "A₀" => (Actual L₀ p x w)
variable {j k l G : ℕ} {I : Part d x.t}

theorem Actual.profile (hr : 1 ≤ p.R) (ha : A₀ j k l G I) :
    1 ≤ k ∧ ∃ z ∈ profiles hd ε h k l G, FitsProfile I z := by
  obtain ⟨c,hc,hI⟩ := ha.placed
  obtain ⟨_,_,hu⟩ := copy_of_actual hd Q hr (P16K.P1.g_two hd Q ε h) hc hI ha.free
  have hv := hu.profile hd Q ε h p x hr
  rwa [ha.degree,ha.cont,ha.gap] at hv

theorem Actual.stops (hr : 1 ≤ p.R) (ha : A₀ j k l G I) :
    prefixOK hd Q ε h x w I := by
  obtain ⟨c,hc,hI⟩ := ha.placed
  exact prefixOK_of_placed hd Q ε h p x w hr hc hI

theorem Actual.long (hr : 1 ≤ p.R) (ha : A₀ j k l G I) : (L₀).block.g + 1 < x.t := by
  obtain ⟨c,hc,hI⟩ := ha.placed
  have hg := P16K.P1.g_two hd Q ε h
  obtain ⟨i,J,hJ⟩ := copy_of_actual hd Q hr hg hc hI ha.free
  obtain ⟨B,v,hidx,_,_,_,_,_,hw,_⟩ := free_one_part hd hr hg hJ.free
  have hi := (P23.sentinel_valid L₀ p x (n := rounds L₀ p x ∅) hr hg hidx).1
  have ht := P23.time_bound L₀ p x (n := rounds L₀ p x ∅) hr hg hidx
  have hv : v ∈ SC.Phi.words (P21.Path.replayAt L₀ p x ∅ i).work := by rw [hw]; simp
  have hv' : v.s ≤ v.e := hi.lohi _ (SC.Phi.N.lemmaN_mem_words.mp hv)
  obtain ⟨hl,hr'⟩ := P16.altAgy.support_window' hi ht
    (i := v.s) ⟨v,hv,mem_Icc.mpr ⟨le_rfl,hv'⟩⟩
  omega

theorem Actual.bounds (hr : 1 ≤ p.R) (ht : (L₀).block.g + 1 < x.t) (ha : A₀ j k l G I) :
    degTotal I.intrinsic = k ∧ (I.recd.base.pad (L₀).block.toV1).card ≤ padB hd ε k l G ∧
    1 ≤ I.recd.base.term.span ∧ I.recd.base.term.span ≤ width hd ε * k + l := by
  obtain ⟨c,hc,hI⟩ := ha.placed
  obtain ⟨_,_,hu⟩ := copy_of_actual hd Q hr (P16K.P1.g_two hd Q ε h) hc hI ha.free
  rw [← ha.degree,← ha.cont,← ha.gap]
  exact ⟨hu.grade hd Q ε h p x hr ht,hu.pad hd Q ε h p x hr,hu.span hd Q ε h p x hr⟩

def routeMass (k l : ℕ) (z : Profile d) : ℝ :=
  routeCount hd Q ε h k z * P12.altCodex.scale d k (2 * (k - (z.1 + 1)) + 1) l

theorem routeMass_nn (k l : ℕ) (z : Profile d) : 0 ≤ routeMass hd Q ε h k l z := by
  apply mul_nonneg _ (scale_nn hd _ _ _)
  unfold routeCount recipeBase gapPrice
  positivity

def spin (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t) (Y : Ω L p x) (I : Part d x.t) : ℝ :=
  ‖D9.replay L p x w Y false I‖

theorem spin_nn (Y : Ω (plan hd Q ε h) p x) (I : Part d x.t) : 0 ≤ spin L₀ p x w Y I := norm_nonneg _

variable (Y : Ω (plan hd Q ε h) p x)
local notation "R₀" => (spin L₀ p x w Y)
local notation "M₀" => (routeMass hd Q ε h)

/-- Once all prefix data are held fixed, only the isolated route and
one terminal slot remain to determine the header. -/
theorem header_profile (hr : 1 ≤ p.R) (ht : (L₀).block.g + 1 < x.t)
    (S : Finset X) (f : X → Part d x.t) (W : X → ℝ)
    (hS : ∀ y ∈ S, A₀ j k l G (f y)) (z : Profile d)
    (hf : ∀ y ∈ S, FitsProfile (f y) z) {K : ℝ} (hK : 0 ≤ K)
    (hT : ∀ T ⊆ S,
      (∀ y ∈ T, ∀ v ∈ T, ReqLayout.front (f y) = ReqLayout.front (f v) →
        Hdr (f y) = Hdr (f v)) → ∑ y ∈ T, W y ≤ K) :
    ∑ y ∈ S, W y ≤ routeCount hd Q ε h k z * (d * K) := by
  have hg := P16K.P1.g_two hd Q ε h
  rcases S.eq_empty_or_nonempty with rfl | ⟨a,ha⟩
  · rw [sum_empty]
    unfold routeCount recipeBase gapPrice
    positivity
  have hex (y : X) (hy : y ∈ S) : ∃ i J, Copy L₀ p x (f y) i J := by
    obtain ⟨_,hc,hI⟩ := (hS y hy).placed
    exact copy_of_actual hd Q hr hg hc hI (hS y hy).free
  let idx := fun y => if hy : y ∈ S then (hex y hy).choose else (hex a ha).choose
  have hidx (y : X) (hy : y ∈ S) : ∃ J, Copy L₀ p x (f y) (idx y) J := by
    simp only [idx,dif_pos hy]
    exact (hex y hy).choose_spec
  let A := S.image idx
  have hcount : (A.card : ℝ) ≤ routeCount hd Q ε h k z := by
    apply free_count_routes_tmark hd Q ε h p x hr ht (j := j)
    intro i hi
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hi
    obtain ⟨J,hJ⟩ := hidx y hy
    exact ⟨J,hJ.free,hJ.mark.symm.trans (hS y hy).mark,hJ.grades.1.symm.trans (hS y hy).degree,
      (hJ.fits z).mp (hf y hy)⟩
  let slot y := (f y).recd.base.tslot
  refine le_trans (b := ∑ _ ∈ A, (d:ℝ) * K) ?_ ?_
  · rw [← sum_fiberwise_of_maps_to (s := S) (t := A) (g := idx) (f := W)
      (fun i hi => mem_image_of_mem _ hi)]
    refine sum_le_sum fun i _ => ?_
    rw [← sum_fiberwise_of_maps_to (s := S.filter fun y => idx y = i)
      (t := univ) (g := slot) (f := W) (fun y _ => mem_univ _)]
    refine le_trans (b := ∑ _ : Fin d, K) ?_ (by simp)
    refine sum_le_sum fun s _ => hT _ (fun _ hy => (mem_filter.mp (mem_filter.mp hy).1).1) ?_
    intro y hy v hv he
    obtain ⟨hy,hy'⟩ := mem_filter.mp hy
    obtain ⟨hv,hv'⟩ := mem_filter.mp hv
    obtain ⟨hy,hy''⟩ := mem_filter.mp hy
    obtain ⟨hv,hv''⟩ := mem_filter.mp hv
    obtain ⟨J,hJ⟩ := hidx y hy
    obtain ⟨J',hJ'⟩ := hidx v hv
    rw [hy''] at hJ
    rw [hv''] at hJ'
    exact Copy.header_eq hd hr hg hJ hJ' (hy'.trans hv'.symm) he
  · rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hcount (mul_nonneg (Nat.cast_nonneg _) hK)

theorem profile_replay (hr : 1 ≤ p.R) (ht : (L₀).block.g + 1 < x.t)
    (S : Finset X) (f : X → Part d x.t) (W : X → ℝ) (hW : ∀ y ∈ S, 0 ≤ W y)
    (hS : ∀ y ∈ S, A₀ j k l G (f y)) (z : Profile d)
    (hf : ∀ y ∈ S, FitsProfile (f y) z) {K : ℝ} (hK : 0 ≤ K)
    (hT : ∀ T ⊆ S,
      (∀ y ∈ T, ∀ v ∈ T, ReqLayout.front (f y) = ReqLayout.front (f v) →
        Hdr (f y) = Hdr (f v)) → ∑ y ∈ T, W y ≤ K) :
    ∑ y ∈ S, R₀ (f y) * W y ≤ M₀ k l z * (d * K) := by
  let b := P12.altCodex.scale d k (2 * (k - (z.1 + 1)) + 1) l
  calc
    _ ≤ ∑ y ∈ S, b * W y := by
      refine sum_le_sum fun y hy => mul_le_mul_of_nonneg_right ?_ (hW y hy)
      obtain ⟨_,hc,hI⟩ := (hS y hy).placed
      obtain ⟨_,_,hJ⟩ := copy_of_actual hd Q hr (P16K.P1.g_two hd Q ε h) hc hI (hS y hy).free
      have he := hJ.replay_cap hd Q ε h p x hr w Y (hf y hy)
      dsimp only at he
      rwa [(hS y hy).degree,(hS y hy).cont] at he
    _ ≤ b * (routeCount hd Q ε h k z * (d * K)) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (header_profile hd Q ε h p x w hr ht S f W hS z hf hK hT)
        (scale_nn hd _ _ _)
    _ = _ := by rw [routeMass,mul_comm _ b,mul_assoc]

/-- At a prescribed tuple of stop rows the same estimate only needs a
bound for each actual header. -/
theorem header_cell (hr : 1 ≤ p.R) (ht : (L₀).block.g + 1 < x.t)
    (S : Finset X) (f : X → Part d x.t) (W : X → ℝ)
    (hS : ∀ y ∈ S, A₀ j k l G (f y)) (z : Profile d)
    (hf : ∀ y ∈ S, FitsProfile (f y) z) {K : ℝ} (hK : 0 ≤ K)
    (hs : ∀ y ∈ S, ∀ v ∈ S, ReqLayout.front (f y) = ReqLayout.front (f v))
    (hT : ∀ T ⊆ S, (∀ y ∈ T, ∀ v ∈ T, Hdr (f y) = Hdr (f v)) → ∑ y ∈ T, W y ≤ K) :
    ∑ y ∈ S, W y ≤ routeCount hd Q ε h k z * (d * K) := by
  refine header_profile hd Q ε h p x w hr ht S f W hS z hf hK ?_
  intro T hT' h
  exact hT T hT' fun y hy v hv => h y hy v hv (hs _ (hT' hy) _ (hT' hv))

end CritFPTAS.CA1V2J.P16.P16K3.ReqWord
end

/-! The rate below is independent of the terminal mark and the model input.
We pay for up to k stops outside the summation over word profiles. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqWord
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words SCProb Predict P16 P21
open altAgy altAgy.W2 altAgyR2 ReqStop P12 P12.altCodex
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 4096

variable {d m : ℕ} {X : Type*}
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
local notation "L₀" => (plan hd Q ε h)
local notation "s₀" => (D0.small hd ε)
local notation "ν₀" => (D0.tube hd ε h)
local notation "Hdr" => (fun I => ReqRole.header (canonPart L₀ p I))
local notation "A₀" => (Actual L₀ p x w)
local notation "M₀" => (routeMass hd Q ε h)
variable {j k l G : ℕ} (Y : Ω (plan hd Q ε h) p x)
local notation "R₀" => (spin L₀ p x w Y)

def tilt (k l G : ℕ) : ℝ := Real.exp ((s₀ / 2) * (padB hd ε k l G : ℝ) +
    ν₀ * ((2*k + l + padB hd ε k l G : ℕ) : ℝ))

def cost (B : ℝ) (k l G : ℕ) : ℝ :=
  d * optPref hd ε h * (linkBase hd ε h 1 * B)^k * optLRate hd ε ^ l *
    Real.exp (-3 * s₀ * G)
local notation "T₀" => (tilt hd ε h)
local notation "C₀" => (cost hd ε h)

theorem cost_nn {B : ℝ} (hB : 0 ≤ B) (k l G : ℕ) : 0 ≤ C₀ B k l G := by
  have h₁ := optPref_pos hd ε h
  have h₂ := linkBase_nonneg hd ε h zero_le_one
  have h₃ := optLRate_pos hd ε
  unfold cost
  positivity

theorem total_profile {B : ℝ} (hB : 0 ≤ B) (hk : 1 ≤ k) (l G : ℕ) :
    (∑ z ∈ profiles hd ε h k l G, M₀ k l z * (d * (B^k * Real.exp (-4 * s₀ * G)))) *
      T₀ k l G ≤ C₀ B k l G := by
  have hR : Real.exp (-4*s₀) * Real.exp s₀ ≤ Real.exp (-3*s₀) := by
    rw [← Real.exp_add]; apply le_of_eq; congr 1; ring
  have hp := profile_by_link hd ε h Q zero_le_one (Real.exp_pos _).le hR (k:=k) (l:=l) (G:=G) hk
  dsimp only at hp
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right hp (show 0 ≤ (d:ℝ) * B^k by positivity)).trans_eq ?_)
  · apply le_of_eq
    conv_rhs => rw [mul_right_comm,sum_mul]
    refine congrArg (fun r => r * T₀ k l G) ?_
    refine sum_congr rfl ?_
    intro z hz
    have hg : ∑ i, z.2.2.2.1 i = G := by
      simp only [profiles,mem_sigma,mem_range] at hz
      obtain ⟨_,_,_,_,hdesc⟩ := hz
      split at hdesc
      · rename_i he
        exact he.2.2
      · exact (notMem_empty _ hdesc).elim
    simp only [one_mul,prod_pow_eq_pow_sum,hg,routeMass]
    rw [← Real.exp_nat_mul,mul_comm (G:ℝ)]
    ring
  · unfold cost
    rw [mul_pow,← Real.exp_nat_mul,mul_comm (G:ℝ)]
    ring

/-- The same estimate works with an arbitrary completion cost in
each header fibre. -/
theorem weighted (hr : 1 ≤ p.R) (ht : (L₀).block.g + 1 < x.t)
    (S : Finset X) (f : X → Part d x.t) (W : X → ℝ) (hW : ∀ y ∈ S, 0 ≤ W y)
    (hS : ∀ y ∈ S, A₀ j k l G (f y)) {B K : ℝ} (hB : 0 ≤ B) (hK : 0 ≤ K)
    (hT : ∀ z ∈ profiles hd ε h k l G, ∀ T ⊆ S, (∀ y ∈ T, FitsProfile (f y) z) →
      (∀ y ∈ T, ∀ v ∈ T, ReqLayout.front (f y) = ReqLayout.front (f v) →
        Hdr (f y) = Hdr (f v)) → ∑ y ∈ T, W y ≤ K * (B^k * Real.exp (-4 * s₀ * G))) :
    (∑ y ∈ S, R₀ (f y) * W y) * T₀ k l G ≤ K * C₀ B k l G := by
  rcases S.eq_empty_or_nonempty with rfl|⟨u,hu⟩
  · rw [sum_empty,zero_mul]
    exact mul_nonneg hK (cost_nn hd ε h hB ..)
  have hm (y : X) (hy : y ∈ S) := (hS y hy).profile hd Q ε h p x w hr
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (total_profile hd Q ε h hB (hm u hu).1 l G) hK)
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  rw [mul_sum]
  have hs : (∑ y ∈ S, R₀ (f y) * W y) ≤
      ∑ z ∈ profiles hd ε h k l G, ∑ y ∈ S.filter (fun y => FitsProfile (f y) z),
        R₀ (f y) * W y := by
    simp_rw [sum_filter]
    rw [sum_comm (s := profiles hd ε h k l G)]
    refine sum_le_sum fun y hy => ?_
    obtain ⟨z,hz,hf⟩ := (hm y hy).2
    exact le_trans (le_of_eq (if_pos hf).symm) (single_le_sum
      (f := fun z => if FitsProfile (f y) z then R₀ (f y) * W y else 0)
      (fun _ _ => ite_nonneg (mul_nonneg (spin_nn hd Q ε h p x w Y _) (hW y hy)) le_rfl) hz)
  refine hs.trans (sum_le_sum fun z hz => ?_)
  have hnn : 0 ≤ K * (B^k * Real.exp (-4 * s₀ * G)) := by positivity
  refine (profile_replay hd Q ε h p x w Y hr ht _ f W (fun _ hy => hW _ (mem_filter.mp hy).1)
    (j:=j) (k:=k) (l:=l) (G:=G) (fun _ hy => hS _ (mem_filter.mp hy).1) z
    (fun _ hy => (mem_filter.mp hy).2) hnn ?_).trans_eq (by ring)
  intro A ha
  exact hT z hz A (fun _ hy => (mem_filter.mp (ha hy)).1) (fun _ hy => (mem_filter.mp (ha hy)).2)

variable (η : D6.Sample (plan hd Q ε h) p x) (α : ℝ)
local notation "P₀" => (prefixPrice hd Q ε h p x w η α)
local notation "B₀" => (prefixRate hd ε h α)

theorem header_weighted (hr : 1 ≤ p.R) (ht : (L₀).block.g + 1 < x.t)
    (hα : 0 < α) (hw : (x.P.bareRun w).isSome) (hs : SampleGood hd Q ε h p x η)
    (S : Finset X) (f : X → Part d x.t) (F : X → ℝ) (hF : ∀ y ∈ S, 0 ≤ F y)
    (hS : ∀ y ∈ S, A₀ j k l G (f y)) {K : ℝ} (hK : 0 ≤ K)
    (hf : ∀ r ∈ S.image (fun y => Hdr (f y)),
      ∑ y ∈ S.filter (fun y => Hdr (f y) = r), F y ≤ K) :
    (∑ y ∈ S, R₀ (f y) * (F y * P₀ (f y))) * T₀ k l G ≤ K * C₀ B₀ k l G := by
  refine weighted hd Q ε h p x w Y hr ht S f (fun y => F y * P₀ (f y))
    (fun y hy => mul_nonneg (hF y hy) (prefixPrice_nn ..)) hS
    (zero_le_one.trans (prefixRate_one ..)) hK ?_
  intro z hz T hT hfit he
  refine prefixWeightedProfile hd Q ε h p x w η α hα hw hs T f F
    (fun y hy => hF y (hT hy)) hK j hz ?_ ?_
  · exact fun y hy => ⟨(hS y (hT hy)).stops hd Q ε h p x w hr,(hS y (hT hy)).mark,hfit y hy⟩
  intro t ht
  obtain ⟨a,ha,rfl⟩ := mem_image.mp ht
  refine le_trans ?_ (hf _ (mem_image_of_mem _ (hT ha)))
  apply sum_le_sum_of_subset_of_nonneg
  · intro y hy
    obtain ⟨hy,heq⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨hT hy,he y hy a ha heq⟩
  · exact fun y hy _ => hF y (mem_filter.mp hy).1

theorem header_sum (hr : 1 ≤ p.R) (ht : (L₀).block.g + 1 < x.t)
    (hα : 0 < α) (hw : (x.P.bareRun w).isSome) (hs : SampleGood hd Q ε h p x η)
    (S : Finset X) (f : X → Part d x.t) (hS : ∀ y ∈ S, A₀ j k l G (f y))
    (hi : Set.InjOn (fun y => Hdr (f y)) (S : Set X)) :
    (∑ y ∈ S, R₀ (f y) * P₀ (f y)) * T₀ k l G ≤ C₀ B₀ k l G := by
  have hf : ∀ r ∈ S.image (fun y => Hdr (f y)),
      ∑ _y ∈ S.filter (fun y => Hdr (f y) = r), (1:ℝ) ≤ 1 := by
    intro r hr
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hr
    have he : (S.filter fun y => Hdr (f y) = Hdr (f a)) = {a} := by
      ext y
      exact ⟨fun h => mem_singleton.mpr (hi (mem_filter.mp h).1 ha (mem_filter.mp h).2),
        fun h => (mem_singleton.mp h).symm ▸ mem_filter.mpr ⟨ha,rfl⟩⟩
    rw [he,sum_singleton]
  simpa only [one_mul] using header_weighted hd Q ε h p x w Y η α hr ht hα hw hs S f
    (fun _ => 1) (fun _ _ => zero_le_one) hS zero_le_one hf
end CritFPTAS.CA1V2J.P16.P16K3.ReqWord
end

/-! A non-wall record has at most k-1 stop rows. The terminal
trajectories account for the variable part of its declaration volume. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqWord
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words SCProb Predict P16 P21
open altAgy altAgy.W2 altAgyR2 ReqStop P12 ReqLayout P25.Volume
open private P25.Volume.LeanRow P25.Volume.terminal_legs
  from CritFPTAS.CA1V2_P25_Supply
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 4096

variable {d m t : ℕ}
variable {j k l G : ℕ}
section
variable {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
variable {I : Part d x.t}

def miles (q : D4.Inc d) : ℕ := 2 + q.1.traj
def travel (I : Part d t) : ℕ := ((back I).map miles).sum

theorem Actual.decorate (ha : Actual L p x w j k l G I) :
    ∃ c : List (Part d x.t), c ∈ D4.decorate L p x w (List.map Part.hist c) ∧ I ∈ c := by
  obtain ⟨c,hc,hI⟩ := ha.placed
  rw [← Occurrence.placed_map] at hc
  obtain ⟨⟨i,c'⟩,hpl,rfl⟩ := List.mem_map.mp hc
  obtain ⟨_,hco⟩ := (Occurrence.placed_mem L p x w).mp hpl
  exact ⟨c',(hco.resolve_left (List.ne_nil_of_mem hI)).1,hI⟩

theorem Actual.stop_units (ha : Actual L p x w j k l G I) {q : D4.Inc d}
    (hq : q ∈ front I) : rowUnits q = 2 := by
  obtain ⟨c,hc,hI⟩ := ha.decorate
  obtain ⟨ij,_,hz⟩ := P7K.S3w.forall₂_mem (front_spec hc hI).1 hq
  unfold D4.stopped at hz
  dsimp only at hz
  split at hz
  · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hz
    obtain ⟨t,ρ,k,rfl⟩ := P7K.S1.mem_terms hu
    rfl
  · contradiction

theorem Actual.end_units (ha : Actual L p x w j k l G I) {q : D4.Inc d}
    (hq : q ∈ back I) : rowUnits q ≤ 2 * miles q := by
  obtain ⟨c,hc,hI⟩ := ha.decorate
  obtain ⟨b,hb,hbq⟩ := ReqRole.back_orig hc hI
  have he : ReqRole.core q ∈ b.map ReqRole.core := hbq ▸ List.mem_map_of_mem hq
  obtain ⟨z,hz,he⟩ := List.mem_map.mp he
  have hs : P7K.S3w.Same z q := ⟨congrArg Prod.fst he.symm,congrArg Prod.snd he.symm⟩
  obtain ⟨hl,ht⟩ := P25.Volume.terminal_legs L x w _ _ _ hb z hz
  unfold rowUnits miles
  rw [hs.legs,hs.traj,ht]
  unfold legsEdgeCount
  rw [hs.legs]
  omega

private theorem charge_sum {qs : List (D4.Inc d)} (f : D4.Inc d → ℕ)
    (hv : ∀ q ∈ qs, rowUnits q ≤ 2 * f q) :
    (qs.map rowUnits).sum ≤ 2 * (qs.map f).sum := by
  induction qs with
  | nil => simp
  | cons q qs ih =>
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,Nat.mul_add]
    exact Nat.add_le_add (hv _ List.mem_cons_self)
      (ih fun _ h => hv _ (List.mem_cons_of_mem _ h))

theorem Actual.row_units (ha : Actual L p x w j k l G I) :
    ((D4.rows I.recd).map rowUnits).sum ≤ 2 * (front I).length + 2 * travel I := by
  have he : front I ++ back I = D4.rows I.recd := List.take_append_drop ..
  rw [← he,List.map_append,List.sum_append]
  refine Nat.add_le_add ?_ (charge_sum miles fun q hq => ha.end_units hq)
  have hm : (front I).map rowUnits = (front I).map (fun _ => 2) :=
    List.map_congr_left fun q hq => ha.stop_units hq
  rw [hm]
  clear hm he
  generalize front I = qs
  induction qs with
  | nil => simp
  | cons q qs ih => simp only [List.map_cons,List.sum_cons,List.length_cons]; omega

theorem Actual.rows (ha : Actual L p x w j k l G I) :
    I.recd.base.rows.length = (front I).length + (back I).length ∧
    I.recd.base.udeg = I.intrinsic ∧ I.recd.base.dec = 0 := by
  obtain ⟨c,hc,hI⟩ := ha.decorate
  have he := (front_spec hc hI).2.2.2.1
  have hdec : D4.added I.hist = 0 := by
    have hn := ha.free
    rw [(ReqScalar.row_parts hc hI).2.1] at hn
    unfold D4.added
    cases ht : D4.terminal I.hist with
    | wd => rfl
    | ob => rw [ht] at hn; exact (hn rfl).elim
  rw [← List.length_append,front,back,List.take_append_drop]
  have hr : I.recd.base.rows = (D4.rows I.recd).map Prod.fst :=
    congrArg (fun J : Part d x.t => J.recd.base.rows) he
  exact ⟨by rw [hr,List.length_map], by rw [he]; rfl,
    (congrArg (fun J : Part d x.t => J.recd.base.dec) he).trans hdec⟩

end

variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
local notation "L₀" => (plan hd Q ε h)
local notation "A₀" => (Actual L₀ p x w)
local notation "s₀" => (D0.small hd ε)
local notation "P₀" => (padB hd ε)
variable {I : Part d x.t}

theorem Actual.front_len (hr : 1 ≤ p.R) (ha : A₀ j k l G I) :
    (front I).length + 1 ≤ k := by
  obtain ⟨_,z,hz,⟨u,_,hdsc⟩,_⟩ := ha.profile hd Q ε h p x w hr
  obtain ⟨c,hc,hI⟩ := ha.decorate
  have he := congrArg List.length hdsc
  simp only [List.length_ofFn,List.length_cons,List.length_map] at he
  rw [← (front_spec hc hI).1.length_eq,links_length]
  have hz' := mem_range.mp (mem_sigma.mp hz).1
  omega

theorem Actual.front_volume (ha : A₀ j k l G I) :
    frontUnits I.recd ≤ 2 * (G + 1) := by
  rw [← ha.gap,frontUnits,IRec.Gst]
  cases I.recd.base.strPiv <;> dsimp only <;> omega

theorem Actual.volume (hr : 1 ≤ p.R) (ht : (L₀).block.g + 1 < x.t)
    (ha : A₀ j k l G I) :
    I.recd.base.rows.length ≤ 2*k ∧
    P25.Volume.units I.hist I.recd ≤ 8 * P₀ k l G + 2 * travel I ∧
    basePart L₀ I ≤ 2*k+l+P₀ k l G + (back I).length := by
  have hf := ha.front_len hd Q ε h p x w hr
  obtain ⟨c,hc,hI⟩ := ha.decorate
  have hb := ReqRole.back_len hc hI
  obtain ⟨hrl,hu,hdc⟩ := ha.rows
  obtain ⟨hk,hpad,_,hterm⟩ := ha.bounds hd Q ε h p x w hr ht
  refine ⟨by omega,?_,?_⟩
  · obtain ⟨_,z,_,⟨u,he,_⟩,_⟩ := ha.profile hd Q ε h p x w hr
    rw [P25.Volume.units,he]
    change frontUnits I.recd + (((D4.rows I.recd).map rowUnits).sum +
      I.recd.base.term.span) ≤ _
    have hfr := ha.front_volume hd Q ε h p x w
    have hsum := ha.row_units
    unfold padB
    have hkw : k ≤ width hd ε * k := Nat.le_mul_of_pos_left _ (by unfold width; omega)
    omega
  · unfold basePart
    dsimp only
    rw [if_neg ha.free,hu,ha.cont,hdc,hrl]
    unfold degTotal at hk
    omega

end CritFPTAS.CA1V2J.P16.P16K3.ReqWord
end

/-! Cover costs and the split between the W3 factor and the terminal rows. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqWord
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words SCProb Predict P16 P21
open altAgy altAgy.W2 altAgyR2 ReqStop P12 ReqLayout
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 4096

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
local notation "L₀" => (plan hd Q ε h)
local notation "A₀" => (Actual L₀ p x w)
local notation "s₀" => (D0.small hd ε)
local notation "ν₀" => (D0.tube hd ε h)
local notation "σ₀" => (s₀ / 65536)
local notation "P₀" => (padB hd ε)
local notation "T₀" => (tilt hd ε h)
variable {j k l G : ℕ} {I : Part d x.t}

def coef := SCAn.A20.a20C (s₀ / (2 * D0.tagPrice d s₀))
include h in
theorem coef_one : 1 ≤ coef hd ε := SCAn.A20.one_le_a20C
  (div_pos (D0.small_pos hd h) (mul_pos (by norm_num) (D0.tagPrice_pos hd (D0.small hd ε))))

include h in
theorem exponent {U P D : ℕ} (hu : U ≤ 8*P + 2*D) :
    s₀ / (2 * D0.tagPrice d s₀) * ((U * P25.Volume.cap d (D0.disp d s₀) : ℕ) : ℝ) ≤
    s₀ / 4 * P + s₀ * D := by
  let s := s₀
  let C : ℝ := P25.Volume.cap d (D0.disp d s)
  have hs : 0 < s := D0.small_pos hd h
  have hp := D0.tagPrice_pos hd s
  have hC : 0 ≤ C := Nat.cast_nonneg _
  have hc : 16 * C ≤ D0.tagPrice d s := by
    have he : D0.tagPrice d s = C * (D0.roles d + 1 : ℝ) := by
      unfold C P25.Volume.cap D0.tagPrice
      simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow]
    rw [he,mul_comm]
    have hr : (16 : ℝ) ≤ D0.roles d + (1 : ℝ) := by
      exact_mod_cast (show 16 ≤ D0.roles d + 1 by unfold D0.roles; omega)
    exact mul_le_mul_of_nonneg_left hr hC
  have hv : (U:ℝ) ≤ 8 * (P:ℝ) + 2 * D := by exact_mod_cast hu
  rw [Nat.cast_mul]
  change s / (2 * D0.tagPrice d s) * (U * C) ≤ s / 4 * P + s * D
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hv hC) hs.le).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ) ≤ 2))
    (show 0 ≤ s / 4 * P + s * D by positivity))
  linarith only [show 0 ≤ s * D * C by positivity]

theorem Actual.cover (hr : 1 ≤ p.R) (ht : (L₀).block.g + 1 < x.t)
    (Y : Ω L₀ p x) (ha : A₀ j k l G I) :
    ‖D8.coverFactor L₀ p x w Y I‖ ≤
      coef hd ε ^ (2*k) * Real.exp (s₀ / 4 * P₀ k l G + s₀ * travel I) := by
  obtain ⟨hl,hu,_⟩ := ha.volume hd Q ε h p x w hr ht
  have he : 0 < (D6.Grid L₀ p x).ε0 :=
    div_pos (D0.small_pos hd h) (mul_pos (by norm_num) (D0.tagPrice_pos hd (D0.small hd ε)))
  refine (P25.cover_norm L₀ p x w Y I he).trans
    ((P25.Volume.coverPrice_bound L₀ p x w hd (Nat.succ_pos _) I he).trans ?_)
  exact mul_le_mul (pow_le_pow_right₀ (coef_one hd ε h) hl)
    (Real.exp_le_exp.mpr (exponent hd ε h hu)) (Real.exp_pos _).le
    (pow_nonneg (zero_le_one.trans (coef_one hd ε h)) _)

/-- The terminal part of the charge, before the support and kappa factors. -/
def endFee (q : D4.Inc d) : ℝ :=
  Real.exp (ν₀ + s₀ * miles q)

theorem endFee_prod (qs : List (D4.Inc d)) :
    (qs.map (endFee hd ε h)).prod =
      Real.exp (ν₀ * qs.length + s₀ * (qs.map miles).sum) := by
  induction qs with
  | nil => simp
  | cons q qs ih =>
    rw [List.map_cons,List.prod_cons,ih,endFee,← Real.exp_add,List.map_cons,List.sum_cons,
      List.length_cons]
    push_cast
    congr 1
    ring

def primary (k l G : ℕ) :=
  ν₀ ^ k * coef hd ε ^ (2*k) * T₀ k l G

theorem primary_nn (k l G : ℕ) : 0 ≤ primary hd ε h k l G :=
  mul_nonneg (mul_nonneg (pow_nonneg (D0.tube_pos hd ε h).le _)
    (pow_nonneg (zero_le_one.trans (coef_one hd ε h)) _)) (Real.exp_pos _).le

private theorem combine {P k l n U D : ℕ} (hU : U ≤ 2*k+l+P+n)
    {r b : ℝ} (hr : 0 ≤ r) (hb : b ≤ coef hd ε ^ (2*k) * Real.exp (s₀/4 * P + s₀ * D)) :
    (ν₀ ^ k * Real.exp ν₀ ^ U * (r * b)) * Real.exp (3*σ₀*P) ≤
      (ν₀ ^ k * coef hd ε ^ (2*k) *
        Real.exp ((s₀/2)*P + ν₀*((2*k+l+P:ℕ):ℝ))) * r * Real.exp (ν₀*n + s₀*D) := by
  have hν := D0.tube_pos hd ε h
  have hs := D0.small_pos hd h
  have hC := (zero_le_one.trans (coef_one hd ε h))
  have he : (U:ℝ) ≤ ((2*k+l+P:ℕ):ℝ) + n := by exact_mod_cast hU
  have hx : (U:ℝ)*ν₀ + (s₀/4*P + s₀*D) + 3*σ₀*P ≤
      (s₀/2*P + ν₀*((2*k+l+P:ℕ):ℝ)) + (ν₀*n + s₀*D) := by
    linarith only [mul_le_mul_of_nonneg_left he hν.le,show 0 ≤ s₀ * P by positivity]
  rw [← Real.exp_nat_mul]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hb hr) (by positivity :
      0 ≤ ν₀^k * Real.exp (U*ν₀))) (Real.exp_pos _).le).trans ?_
  have hy := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hx)
    (show 0 ≤ ν₀ ^ k * coef hd ε ^ (2*k) * r by positivity)
  simp only [Real.exp_add] at hy ⊢
  convert hy using 1 <;> ring

variable (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
local notation "Y₀" => (Readers.atTail L₀ p x η a (Prod.snd (Prod.snd (Prod.snd (P8.basePoint L₀ p x)))))

theorem Actual.base_outer (hr : 1 ≤ p.R) (ht : (L₀).block.g + 1 < x.t)
    (ha : A₀ j k l G I) :
    ReqRead.baseOuter hd Q ε h p x w η a I * Real.exp (3 * σ₀ * P₀ k l G) ≤
      primary hd ε h k l G * spin L₀ p x w Y₀ I * ((back I).map (endFee hd ε h)).prod := by
  have hb := (ha.volume hd Q ε h p x w hr ht).2.2
  have he := ha.cover hd Q ε h p x w hr ht Y₀
  rw [ReqRead.baseOuter,(ha.bounds hd Q ε h p x w hr ht).1,norm_mul,endFee_prod]
  exact combine hd ε h hb (norm_nonneg _) he
end CritFPTAS.CA1V2J.P16.P16K3.ReqWord
end

/-! Summing the primary charges at fixed mark, degree, continuation and
gap. Both constants are defined without the final tube radius. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqWord
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words SCProb Predict P16 P21
open altAgy altAgy.W2 altAgyR2 ReqStop P12 ReqLayout
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 4096

variable {d m : ℕ} {X : Type*}
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
local notation "s₀" => (D0.small hd ε)
local notation "ν₀" => (D0.tube hd ε h)
local notation "σ₀" => (s₀ / 65536)
local notation "L₀" => (plan hd Q ε h)
local notation "B₀" => (max 1 (D0.Link.mass hd ε h + ReqRead.Kernel.stopChange hd ε h))
local notation "α₀" => (D0.Link.alpha hd ε h)
local notation "C₀" => (coef hd ε)

def frontBase := max 1 (D0.Link.mass hd ε h + ReqRead.Kernel.stopChange hd ε h)

def pref (u : ℝ) : ℝ :=
  let g := D0.gap d s₀
  d * ((1 - optTilt hd ε)⁻¹ * (4 * (d : ℝ) * (1 + (g : ℝ)) ^ 3) *
    Real.exp ((s₀ / 2 + u) * ((g + 1 : ℕ) : ℝ)))

def degree (u : ℝ) : ℝ :=
  let s := optTilt hd ε
  let A := (2 : ℝ)^d * D0.fibrePrice hd ε ^ 2
  let b := (4 * A * (1 + 1 * s / (1 - s) ^ 2)) *
    Real.exp ((s₀ / 2 + u) * (width hd ε : ℝ) + 2 * u)
  (b * frontBase hd ε h) * C₀ ^ 2

theorem frontBase_one : 1 ≤ frontBase hd ε h := le_max_left _ _

theorem pref_le {u : ℝ} (hu : ν₀ ≤ u) :
    d * optPref hd ε h ≤ pref hd ε u := by
  have hp : 0 < 1 - optTilt hd ε := sub_pos.mpr (optTilt_lt_one hd ε h)
  unfold optPref pref
  dsimp only
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (add_le_add le_rfl hu) (Nat.cast_nonneg _))) ?_) (Nat.cast_nonneg _)
  positivity

theorem degree_le {u : ℝ} (hu : ν₀ ≤ u) :
    (linkBase hd ε h 1 * prefixRate hd ε h α₀) * C₀ ^ 2 ≤ degree hd ε h u := by
  have hp := optTilt_pos hd ε
  have hn := linkBase_nonneg hd ε h zero_le_one
  unfold degree
  dsimp only
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (prefixRate_le hd ε h) hn |>.trans ?_) (sq_nonneg _)
  refine mul_le_mul_of_nonneg_right ?_ (zero_le_one.trans (frontBase_one hd ε h))
  unfold linkBase
  dsimp only
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (add_le_add (mul_le_mul_of_nonneg_right (add_le_add le_rfl hu) (Nat.cast_nonneg _))
      (mul_le_mul_of_nonneg_left hu (by norm_num)))) (by positivity)

variable {j k l G : ℕ} {u : ℝ}

theorem base_cost (hu : ν₀ ≤ u) (k l G : ℕ) :
    (ν₀^k * C₀^(2*k)) * cost hd ε h (prefixRate hd ε h α₀) k l G ≤
      pref hd ε u * (ν₀*degree hd ε h u)^k * optLRate hd ε ^ l * Real.exp (-3*s₀*G) := by
  have ht := D0.tube_pos hd ε h
  have h₀ := optPref_pos hd ε h
  have h₁ := linkBase_nonneg hd ε h zero_le_one
  have h₂ := zero_le_one.trans (prefixRate_one hd ε h α₀)
  have h₃ := optLRate_pos hd ε
  have hn := pref_le hd ε h hu
  have hp := degree_le hd ε h hu
  have hv := pow_le_pow_left₀ (show 0 ≤ ν₀ * ((linkBase hd ε h 1 *
    prefixRate hd ε h α₀) * C₀^2) by positivity) (mul_le_mul_of_nonneg_left hp ht.le) k
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul hn hv (by positivity) (le_trans (by positivity) hn)) (by positivity))
    (Real.exp_pos _).le)
  unfold cost
  rw [pow_mul]
  simp only [mul_pow]
  ring

variable (p : Par) (x : Instc d) (w : Word d x.t)
  (Y : Ω (plan hd Q ε h) p x) (η : D6.Sample (plan hd Q ε h) p x)
local notation "Hdr" => (fun I => ReqRole.header (canonPart L₀ p I))
local notation "A₀" => (Actual L₀ p x w)
local notation "P₀" => (prefixPrice hd Q ε h p x w η α₀)
local notation "R₀" => (spin L₀ p x w Y)

theorem primary_weighted (hr : 1 ≤ p.R) (ht : (L₀).block.g + 1 < x.t)
    (hw : (x.P.bareRun w).isSome) (hs : SampleGood hd Q ε h p x η)
    (hu : ν₀ ≤ u)
    (S : Finset X) (f : X → Part d x.t) (F : X → ℝ) (hF : ∀ y ∈ S, 0 ≤ F y)
    (hS : ∀ y ∈ S, A₀ j k l G (f y)) {K : ℝ} (hK : 0 ≤ K)
    (hf : ∀ r ∈ S.image (fun y => Hdr (f y)),
      ∑ y ∈ S.filter (fun y => Hdr (f y) = r), F y ≤ K) :
    (∑ y ∈ S, primary hd ε h k l G * R₀ (f y) * P₀ (f y) * F y) ≤
      K * (pref hd ε u * (ν₀ * degree hd ε h u)^k * optLRate hd ε ^ l *
        Real.exp (-3*s₀*G)) := by
  have ha := header_weighted hd Q ε h p x w Y η α₀ hr ht
    (LinkSum.alpha_pos hd ε h) hw hs S f F hF hS hK hf
  have hnn : 0 ≤ ν₀^k * C₀^(2*k) := mul_nonneg (pow_nonneg (D0.tube_pos hd ε h).le _)
    (pow_nonneg (zero_le_one.trans (coef_one hd ε h)) _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (base_cost hd ε h hu k l G) hK)
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left ha hnn).trans_eq (by ring))
  rw [sum_mul,mul_sum]
  refine sum_congr rfl ?_
  intro y _
  unfold primary
  ring
end CritFPTAS.CA1V2J.P16.P16K3.ReqWord
end

/-! A primary role is uniquely determined by its header and the
terminal projection. This version allows any choice of a representative
physical record for each role in the sum. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqWord
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words SCProb Predict P16 P21
open altAgy altAgy.W2 altAgyR2 ReqStop P12 ReqLayout
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 4096

variable {d m : ℕ} {X : Type*}

theorem Actual.primary_eq {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
    {I J : Part d x.t} {j k l G : ℕ}
    (hI : Actual L p x w j k l G I) (hJ : Actual L p x w j k l G J)
    (he : ReqRole.header (canonPart L p I) = ReqRole.header (canonPart L p J))
    (hr : (ReqRole.primary (canonPart L p I)).row =
      (ReqRole.primary (canonPart L p J)).row) :
    ReqRole.primary (canonPart L p I) = ReqRole.primary (canonPart L p J) := by
  obtain ⟨c,hc,hi⟩ := hI.decorate
  obtain ⟨c',hc',hj⟩ := hJ.decorate
  have hw : I.hist.work = J.hist.work := congrArg ReqRole.Header.work he
  have hs : I.hist.src = J.hist.src := congrArg ReqRole.Header.src he
  have ht : I.recd.base.term = J.recd.base.term := by
    rw [(ReqScalar.row_parts hc hi).2.2,(ReqScalar.row_parts hc' hj).2.2,hs,D4.terminal,
      D4.terminal,hw]
  change ReqRole.Atom.mk I.recd.base.tmark I.recd.base.term.span
      (ReqRole.primary (canonPart L p I)).row (some (ReqRole.header (canonPart L p I))) =
    ReqRole.Atom.mk J.recd.base.tmark J.recd.base.term.span
      (ReqRole.primary (canonPart L p J)).row (some (ReqRole.header (canonPart L p J)))
  rw [hI.mark,hJ.mark,ht,hr,he]

variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
  (Y : Ω (plan hd Q ε h) p x) (η : D6.Sample (plan hd Q ε h) p x)
local notation "s₀" => (D0.small hd ε)
local notation "ν₀" => (D0.tube hd ε h)
local notation "L₀" => (plan hd Q ε h)
local notation "α₀" => (D0.Link.alpha hd ε h)
local notation "Hdr" => (fun I => ReqRole.header (canonPart L₀ p I))
local notation "A₀" => (Actual L₀ p x w)
local notation "P₀" => (prefixPrice hd Q ε h p x w η α₀)
local notation "R₀" => (spin L₀ p x w Y)
local notation "U₀" => (fun I => ReqRole.primary (canonPart L₀ p I))

theorem primary_sum {j k l G : ℕ} (hr : 1 ≤ p.R) (ht : (L₀).block.g + 1 < x.t)
    (hw : (x.P.bareRun w).isSome) (hs : SampleGood hd Q ε h p x η)
    {u : ℝ} (hu : ν₀ ≤ u)
    (S : Finset X) (f : X → Part d x.t) (hS : ∀ y ∈ S, A₀ j k l G (f y))
    (hi : Set.InjOn (fun y => U₀ (f y)) (S : Set X))
    (he : ∀ y ∈ S, ∀ v ∈ S, Hdr (f y) = Hdr (f v) → (U₀ (f y)).row = (U₀ (f v)).row) :
    (∑ y ∈ S, primary hd ε h k l G * R₀ (f y) * P₀ (f y)) ≤
      pref hd ε u * (ν₀ * degree hd ε h u)^k * optLRate hd ε ^ l *
        Real.exp (-3*s₀*G) := by
  have hf : ∀ r ∈ S.image (fun y => Hdr (f y)),
      ∑ _y ∈ S.filter (fun y => Hdr (f y) = r), (1:ℝ) ≤ 1 := by
    intro r hr'
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hr'
    have heq : (S.filter fun v => Hdr (f v) = Hdr (f y)) = {y} := by
      ext v
      rw [mem_singleton,mem_filter]
      refine ⟨fun ⟨hv,h⟩ => hi hv hy ?_,by rintro rfl; exact ⟨hy,rfl⟩⟩
      exact (hS v hv).primary_eq (hS y hy) h (he v hv y hy h)
    rw [heq,sum_singleton]
  simpa only [one_mul,mul_one] using primary_weighted hd Q ε h p x w Y η hr ht hw hs
    hu S f (fun _ => 1) (fun _ _ => zero_le_one) hS zero_le_one hf

variable (a : D7.Cover (plan hd Q ε h) p x) {j k l G : ℕ}
local notation "Y₀" => (Readers.atTail L₀ p x η a (Prod.snd (Prod.snd (Prod.snd (P8.basePoint L₀ p x)))))
local notation "O₀" => (ReqRead.baseOuter hd Q ε h p x w η a)
local notation "T₀" => (Real.exp (3 * (s₀ / 65536) * padB hd ε k l G))
local notation "E₀" => (fun I => List.prod (List.map (endFee hd ε h) (back I)))

theorem endFee_nn (qs : List (D4.Inc d)) : 0 ≤ (qs.map (endFee hd ε h)).prod := by
  rw [endFee_prod]
  exact (Real.exp_pos _).le

/-- A fixed prefix is charged only once even when several physical records
give the same header. The coefficient includes all terminal fees. -/
theorem outer_cell (hr : 1 ≤ p.R) (ht : (L₀).block.g + 1 < x.t)
    (S : Finset X) (f : X → Part d x.t) (W : X → ℝ) (hW : ∀ y ∈ S, 0 ≤ W y)
    (hS : ∀ y ∈ S, A₀ j k l G (f y)) (z : Profile d)
    (hz : ∀ y ∈ S, FitsProfile (f y) z)
    (hf : ∀ y ∈ S, ∀ v ∈ S, front (f y) = front (f v)) {K : ℝ} (hK : 0 ≤ K)
    (hc : ∀ T ⊆ S, (∀ y ∈ T, ∀ v ∈ T, Hdr (f y) = Hdr (f v)) →
      ∑ y ∈ T, E₀ (f y) * W y ≤ K) :
    ∑ y ∈ S, O₀ (f y) * T₀ * W y ≤ primary hd ε h k l G * (routeMass hd Q ε h k l z * (d * K)) := by
  have hp := profile_replay hd Q ε h p x w Y₀ hr ht S f (fun y => E₀ (f y) * W y)
    (fun y hy => mul_nonneg (endFee_nn hd ε h _) (hW y hy)) hS z hz hK
    (fun T hT he => hc T hT fun y hy v hv => he y hy v hv (hf y (hT hy) v (hT hv)))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hp (primary_nn hd ε h k l G))
  rw [mul_sum]
  refine sum_le_sum fun y hy => ?_
  exact (mul_le_mul_of_nonneg_right ((hS y hy).base_outer hd Q ε h p x w η a hr ht)
    (hW y hy)).trans_eq (by simp only [mul_assoc])

/-- The same bound with all stop rows restored, at fixed grades. -/
theorem outer_weighted (hr : 1 ≤ p.R) (ht : (L₀).block.g + 1 < x.t)
    (hw : (x.P.bareRun w).isSome) (hs : SampleGood hd Q ε h p x η)
    {u : ℝ} (hu : ν₀ ≤ u) (S : Finset X) (f : X → Part d x.t)
    (W : X → ℝ) (hW : ∀ y ∈ S, 0 ≤ W y) (hS : ∀ y ∈ S, A₀ j k l G (f y))
    {K : ℝ} (hK : 0 ≤ K)
    (hc : ∀ r ∈ S.image (fun y => Hdr (f y)),
      ∑ y ∈ S.filter (fun y => Hdr (f y) = r), E₀ (f y) * W y ≤ K) :
    ∑ y ∈ S, O₀ (f y) * T₀ * P₀ (f y) * W y ≤
      K * (pref hd ε u * (ν₀ * degree hd ε h u)^k * optLRate hd ε ^ l *
        Real.exp (-3*s₀*G)) := by
  refine le_trans ?_ (primary_weighted hd Q ε h p x w Y₀ η hr ht hw hs hu S f
    (fun y => E₀ (f y) * W y)
    (fun y hy => mul_nonneg (endFee_nn hd ε h _) (hW y hy)) hS hK hc)
  refine sum_le_sum fun y hy => ?_
  have hh := mul_le_mul_of_nonneg_right
    ((hS y hy).base_outer hd Q ε h p x w η a hr ht)
    (show 0 ≤ P₀ (f y) from prefixPrice_nn ..)
  exact (mul_le_mul_of_nonneg_right hh (hW y hy)).trans_eq (by ring)
end CritFPTAS.CA1V2J.P16.P16K3.ReqWord
end

/-! A local time tilt for a non-wall part. The role time sets use g,
so a nonlocal scalar or matrix target is charged only in the original
support. We count an extra site for each matrix output. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqWord
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SCProb Predict P16 P21 P16K
open altAgy altAgy.W2 altAgyR2 ReqRole
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 4096

variable {d m t j k l G : ℕ}
def win (q : D4.Inc d) := q.1.suppWin.card + 2
def wins (I : Part d t) := ((ReqLayout.back I).map win).sum

private theorem f_card (L : Plan d) (a : ReqRole.Atom d t) :
    (ReqRole.f L a).card ≤ (ReqRole.g L a).card + 1 := by
  unfold ReqRole.f
  refine (card_union_le ..).trans (Nat.add_le_add_left ?_ _)
  refine card_le_one.mpr ?_
  intro i hi j hj
  exact Fin.ext (Option.some.inj ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2))

private theorem g_card (L : Plan d) (a : ReqRole.Atom d t) :
    (ReqRole.g L a).card ≤ ((a.hdr.map (fun k => padIv L.block.g k.first k.last)).getD {a.mark}).card +
      ((a.row.map fun q : D4.Inc d => q.1.suppWin).getD ∅).card := by
  rw [← card_image_of_injective _ Fin.val_injective]
  refine (card_le_card ?_).trans (card_union_le ..)
  intro i hi
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hi
  exact (mem_filter.mp hy).2

theorem role_size (L : Plan d) (u : CanonPart d t) :
    (ReqRole.atoms u).card ≤ 2 ∧
      ∑ a ∈ ReqRole.atoms u, (ReqRole.g L a).card ≤ (u.core.recd.base.pad L.block.toV1).card +
        ((ReqRole.back u).map win).sum := by
  have hp := g_card L (ReqRole.primary u)
  change (ReqRole.g L (ReqRole.primary u)).card ≤ (u.core.recd.base.pad L.block.toV1).card +
    ((((ReqRole.back u).head?.map ReqRole.clip).map fun q : D4.Inc d => q.1.suppWin).getD ∅).card at hp
  refine ⟨ReqRole.card_atoms u,?_⟩
  unfold ReqRole.atoms
  cases hr : ReqRole.back u with
  | nil =>
    rw [hr] at hp
    simp at hp
    simpa using hp
  | cons q qs =>
    rw [hr] at hp
    change (ReqRole.g L (ReqRole.primary u)).card ≤ (u.core.recd.base.pad L.block.toV1).card +
      q.1.suppWin.card at hp
    cases qs with
    | nil =>
      simp [win]
      omega
    | cons r rs =>
      have hs := g_card L (ReqRole.secondary u r)
      change (ReqRole.g L (ReqRole.secondary u r)).card ≤ ({u.core.recd.base.tmark} : Finset ℕ).card +
        r.1.suppWin.card at hs
      rw [card_singleton] at hs
      have hn : ReqRole.primary u ∉ ({ReqRole.secondary u r} : Finset (ReqRole.Atom d t)) := by
        intro he
        have := congrArg ReqRole.Atom.hdr (mem_singleton.mp he)
        change some (ReqRole.header u) = none at this
        contradiction
      simp only [List.getElem?_cons_succ,List.getElem?_cons_zero,Option.toFinset_some,
        image_singleton,sum_insert hn,sum_singleton,
        List.map_cons,List.sum_cons,win]
      omega

section
variable {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
variable {I : Part d x.t}

private theorem Actual.dart_size (ha : Actual L p x w j k l G I) :
    (matDartsRow x I).card ≤ 2 := by
  obtain ⟨c,hc,hi⟩ := ha.decorate
  have he : P7.Matrix.darts x ((ReqLayout.front I).map Prod.fst) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro u hu
    obtain ⟨r,hr,he⟩ := List.mem_filterMap.mp hu
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
    simp [(front_fields hc hi hq).1] at he
  unfold matDartsRow
  rw [ReqScalar.row_split,List.map_append,darts_append,he,List.nil_append]
  apply (List.toFinset_card_le _).trans
  unfold P7.Matrix.darts
  apply (List.length_filterMap_le ..).trans
  rw [List.length_map]
  exact back_len hc hi

theorem Actual.site_size (ha : Actual L p x w j k l G I) (hr : 1 ≤ p.R)
    (hg : 2 ≤ L.block.g) :
    (sites' L x I).card ≤ (∑ z ∈ ReqRole.atoms (canonPart L p I), (ReqRole.g L z).card) + 4 := by
  obtain ⟨c,hc,hi⟩ := ha.placed
  rw [← Occurrence.placed_map] at hc
  obtain ⟨⟨i,c'⟩,hpl,rfl⟩ := List.mem_map.mp hc
  let u := canonPart L p I
  have hs : (Fibre.sites L I).card ≤ (∑ z ∈ ReqRole.atoms u, (ReqRole.g L z).card) + 2 := by
    change (Arrow.sites L u).card ≤ _
    rw [show Arrow.sites L u = (ReqRole.atoms u).biUnion (ReqRole.f L) from (ReqRole.sites_eq hr hg hpl hi).symm]
    refine card_biUnion_le.trans ?_
    refine le_trans (sum_le_sum fun z _ => f_card L z) ?_
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one]
    exact Nat.add_le_add_left (ReqRole.card_atoms u) _
  unfold sites'
  refine (card_union_le ..).trans ((Nat.add_le_add (card_image_le.trans hs)
    (card_image_le.trans ha.dart_size)).trans ?_)
  rw [Nat.add_assoc]

private theorem Actual.win_size (ha : Actual L p x w j k l G I) : 2 ≤ wins I := by
  obtain ⟨c,hc,hi⟩ := ha.decorate
  have hn := mt (back_empty hc hi).mp ha.free
  unfold wins
  cases he : ReqLayout.back I with
  | nil => exact (hn he).elim
  | cons q qs =>
    rw [List.map_cons,List.sum_cons,win]
    omega
end

private theorem win_prod (s : ℝ) (qs : List (D4.Inc d)) :
    (qs.map (fun q => Real.exp (8*s*((q.1.suppWin.card:ℝ)+2)))).prod =
    Real.exp (8*s*((qs.map win).sum:ℝ)) := by
  induction qs with
  | nil => simp
  | cons q qs ih =>
    rw [List.map_cons,List.prod_cons,ih,List.map_cons,List.sum_cons,win,← Real.exp_add]
    push_cast
    rw [mul_add (8*s) ((q.1.suppWin.card:ℝ)+2)]

private theorem combine_tilt {s δ : ℝ} (hs : 0 ≤ s) (hδ : δ ≤ s)
    {N R P M : ℕ} (hn : N ≤ R+4) (hr : R ≤ P+M) (hm : 2 ≤ M) :
    δ * N + 2 * s * R ≤ 3 * s * P + 8 * s * M := by
  have ht : (N:ℝ) + 2 * R ≤ 3 * P + 8 * M := by
    exact_mod_cast (show N + 2*R ≤ 3*P+8*M by omega)
  linarith only [mul_le_mul_of_nonneg_left ht hs,
    mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg (α := ℝ) N)]

variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
local notation "L₀" => (plan hd Q ε h)
local notation "σ₀" => (D0.small hd ε / 65536)
variable {I : Part d x.t}

theorem Actual.sites_le (hr : 1 ≤ p.R) (ht : (L₀).block.g + 1 < x.t)
    (ha : Actual L₀ p x w j k l G I) :
    (sites' L₀ x I).card ≤ padB hd ε k l G + wins I + 4 := by
  have hb : (∑ z ∈ ReqRole.atoms (canonPart L₀ p I), (ReqRole.g L₀ z).card) ≤ padB hd ε k l G + wins I :=
    (role_size L₀ (canonPart L₀ p I)).2.trans
      (Nat.add_le_add_right (ha.bounds hd Q ε h p x w hr ht).2.1 _)
  exact (ha.site_size hr (P16K.P1.g_two hd Q ε h)).trans (Nat.add_le_add_right hb _)

theorem Actual.tilt (hr : 1 ≤ p.R) (ht : (L₀).block.g + 1 < x.t)
    (hδ : δK hd ε h ≤ σ₀) (ha : Actual L₀ p x w j k l G I) :
    ReqDark.tilt hd Q ε h x (canonPart L₀ p I) *
      (∏ z ∈ ReqRole.atoms (canonPart L₀ p I), Real.exp (2*σ₀*(ReqRole.g L₀ z).card)) ≤
    Real.exp (3*σ₀*padB hd ε k l G) *
      ((ReqLayout.back I).map (fun q => Real.exp (8*σ₀*((q.1.suppWin.card:ℝ)+2)))).prod := by
  have hb : (∑ z ∈ ReqRole.atoms (canonPart L₀ p I), (ReqRole.g L₀ z).card) ≤ padB hd ε k l G + wins I :=
    (role_size L₀ (canonPart L₀ p I)).2.trans
      (Nat.add_le_add_right (ha.bounds hd Q ε h p x w hr ht).2.1 _)
  have hs : 0 ≤ σ₀ := div_nonneg (D0.small_pos hd h).le (by norm_num)
  rw [ReqDark.tilt,← Real.exp_sum,← mul_sum,← Nat.cast_sum,win_prod,← Real.exp_add,
    ← Real.exp_add]
  exact Real.exp_le_exp.mpr
    (combine_tilt hs hδ (ha.site_size hr (P16K.P1.g_two hd Q ε h)) hb ha.win_size)

end CritFPTAS.CA1V2J.P16.P16K3.ReqWord
end
