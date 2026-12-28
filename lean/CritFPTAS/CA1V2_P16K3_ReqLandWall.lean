import CritFPTAS.CA1V2_P16K3_ReqLandRole
import CritFPTAS.CA1V2_P16K3_WallAnchor
import CritFPTAS.CA1V2_P16K3_WallFixed
import CritFPTAS.CA1V2_P25_Walls
import CritFPTAS.CA1V2_P7K_S1_1c_Fixed

/-! # Receiving declarations on a wall

A wall role determines its list of declarations, including the fixed spans
reconstructed from the local source. Count the pairs of declaration id and
tag. The clipped sender needs just that id and the wall mark to restore the
arrow data removed by `ReqRole.core`.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqLand
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words P16 altAgy altAgy.W2
open P16K P7K P7K.S1 ReqRole P25.Volume
open scoped Classical
open private P25.Volume.layer_safe P25.Volume.group_bound P25.Volume.Bounded
  P25.Volume.span_total P25.Volume.separate_count
  from CritFPTAS.CA1V2_P25_Walls
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 4096

variable {d m t : ℕ} {x : Instc d} {w : Word d x.t} {L : Plan d} {p : Par}
  {c : List (Part d x.t)} {I J : Part d x.t} {u z : Atom d x.t} {q : D4.Inc d}

/-- The sending row after installing a wall address. -/
def wallRestore (z : Atom d t) (i : ℕ) (q : D4.Inc d) : D4.Inc d :=
  ({q.1 with tgt := some z.mark, decl := some i, wit := none},
   {q.2 with out := .wall, rcv := none})

private def WallRep (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)
    (z : Atom d x.t) (J : Part d x.t) : Prop :=
  (∃ c ∈ D8.placements L p x w, J ∈ c) ∧
    J.recd.base.tkind = .wall ∧ z = primary (canonPart L p J)

private def addressSet {V : Type} [DecidableEq V] (ds : List (D4.Declaration V)) :
    Finset (ℕ × Key V) :=
  ds.toFinset.biUnion fun D => D.whole.image (Prod.mk D.id)

/-- Independent of the sender and of the component where the wall occurs. -/
def wallPorts (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)
    (z : Atom d x.t) : Finset (ℕ × Key x.V) :=
  if h : ∃ J, WallRep L p x w z J then
    addressSet (D4.declarations L x w h.choose.hist h.choose.recd)
  else ∅

private theorem address_card {V : Type} [DecidableEq V] (ds : List (D4.Declaration V)) :
    (addressSet ds).card ≤ (ds.map fun D => D.whole.card).sum := by
  induction ds with
  | nil => simp [addressSet]
  | cons D ds ih =>
    rw [addressSet,List.toFinset_cons,biUnion_insert,List.map_cons,List.sum_cons]
    exact (card_union_le _ _).trans (Nat.add_le_add card_image_le ih)

/-- A wall role identifies the mark, the incoming pivots, and the local fixed
spans. Neither the ambient replay nor the outer decorations are needed. -/
private theorem wall_decls (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (hi : WallRep L p x w z I) (hj : WallRep L p x w z J) :
    D4.declarations L x w I.hist I.recd = D4.declarations L x w J.hist J.recd := by
  obtain ⟨⟨c,hc,hi⟩,hki,hzi⟩ := hi
  obtain ⟨⟨c',hc',hj⟩,hkj,hzj⟩ := hj
  obtain ⟨hdec,r,hr',bs,hbs,B,hB,hi',hf,hl,_⟩ := ReqWall.block_of_placed hc hi
  obtain ⟨hdec',r',hr'',bs',hbs',B',hB',hj',hf',hl',_⟩ := ReqWall.block_of_placed hc' hj
  have he := hzi.symm.trans hzj
  have hm : I.recd.base.tmark = J.recd.base.tmark := congrArg Atom.mark he
  have hh : header (canonPart L p I) = header (canonPart L p J) :=
    Option.some.inj (congrArg Atom.hdr he)
  have hs : I.hist.src = J.hist.src := congrArg Header.src hh
  have hw : I.hist.work = J.hist.work := congrArg Header.work hh
  have hs1 : I.recd.base.first = J.recd.base.first := congrArg Header.first hh
  have hs2 : I.recd.base.last = J.recd.base.last := congrArg Header.last hh
  have hspan : B.span = B'.span :=
    Prod.ext (hf.symm.trans (hs1.trans hf')) (hl.symm.trans (hs2.trans hl'))
  have hfix : I.hist.fixed = J.hist.fixed := by
    rw [hi',hj'] at hs ⊢
    exact ReqWall.fixed_eq hd hr hg hr' hbs hB hr'' hbs' hB' hspan hs
  have hp : I.recd.base.strPiv = J.recd.base.strPiv := by
    rw [(ReqLayout.front_spec hdec hi).2.1,(ReqLayout.front_spec hdec' hj).2.1,
      ReqLayout.pivots,ReqLayout.pivots,D4.stretch,D4.stretch,hw]
  have ht : D4.terminal I.hist = D4.terminal J.hist := by simp only [D4.terminal,hw]
  have hi0 := carrier_head hd hr hg hc hi
  have hj0 := carrier_head hd hr hg hc' hj
  rw [(back_empty hdec hi).mpr hki,hm] at hi0
  rw [(back_empty hdec' hj).mpr hkj] at hj0
  obtain ⟨j,e,att,hterm⟩ := ReqWall.is_obstacle hdec' hj hkj
  simp only [D4.declarations,hki,hkj,hi0,hj0,ht,hterm,hfix,hp,hm]

private theorem wall_ports_eq (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (hj : WallRep L p x w z J) :
    wallPorts L p x w z = addressSet (D4.declarations L x w J.hist J.recd) := by
  unfold wallPorts
  split
  · rename_i h
    rw [wall_decls hd hr hg h.choose_spec hj]
  · exact absurd ⟨J,hj⟩ ‹¬∃ J, WallRep L p x w z J›

/-- The fixed part of the wall-star argument of `C1c.wall_star_spans` uses
only finality, so it applies also to the unfiltered D8 universe. -/
private theorem fixed_enclosed (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) {r : Replay d x.t}
    (hfin : r ∈ finals L p x (permanents x.P w)) {bs : List (D4.Block d)}
    (hbs : bs ∈ D4.group L.block.g r r.work []) {B : D4.Block d} (hB : B ∈ bs)
    {f e : ℕ} {att : List (SC.Phi.Rec d)} (hterm : B.terminal = .ob f e att)
    (s : D4.Span) (hs : s ∈ (D4.restrictTo L.block.g p.R r B).fixed) :
    D4.enclosed (f,e) s = true := by
  change r ∈ CA1V2J.P3.layer L p x w (rounds L p x (permanents x.P w)) at hfin
  have hinv := (CA1V2J.P3.layer_valid p x L w hr hg hfin).1
  have hbd := P7.Stretch.bounds_layer hr hg hfin
  have hheld := CA1V2J.P3.Barrier.layer_fixed_held1c p x L w hr hg hfin
  obtain ⟨_,hwall,_⟩ := P7.altAgy.group_block_origin x hinv hbd (pre := []) (ws := [])
    (by simp) hbs B hB
  obtain ⟨lo,hi,att0,stop,_,_,hfl,hob⟩ := hwall f e att hterm
  change s ∈ r.fixed.filter _ at hs
  obtain ⟨hsr,hsc⟩ := List.mem_filter.mp hs
  simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',decide_eq_false_iff_not,
    D4.enclosed] at hsc
  obtain ⟨⟨hs1,hs2⟩,hnd⟩ := hsc
  have hspan2 : B.span.2 = e := by unfold D4.Block.span; rw [hterm]; rfl
  have hord : s.1 ≤ s.2 := by
    by_contra hlt
    apply hnd
    rw [Icc_eq_empty (by omega)]
    exact disjoint_empty_right _
  obtain ⟨y,hy,hys⟩ := hheld s hsr s.1 (mem_Icc.mpr ⟨le_rfl,hord⟩)
  simp only [D4.enclosed,decide_eq_true_eq]
  refine ⟨?_,hs2.trans_eq hspan2⟩
  cases y with
  | wd _ => exact absurd hys (by simp [CA1V2J.P3.Barrier.Holds])
  | ob y1 y2 yatt =>
    simp only [CA1V2J.P3.Barrier.Holds] at hys
    rcases hob _ hy rfl with h | h
    · simp only [Item.hi] at h
      omega
    · simp only [Item.lo] at h
      by_cases hb : B.stretch = []
      · have : B.span.1 = f := by unfold D4.Block.span; rw [hb,hterm]; rfl
        omega
      · rw [hfl hb]; omega

private theorem wall_units (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (hc : c ∈ D8.placements L p x w) (hj : J ∈ c) (hk : J.recd.base.tkind = .wall) :
    P25.Volume.units J.hist J.recd ≤ 2 * (1 + J.recd.base.term.span + J.recd.base.Gst) := by
  obtain ⟨hdec,r,hr',bs,hbs,B,hB,hj',_⟩ := ReqWall.block_of_placed hc hj
  obtain ⟨j,e,att,ht⟩ := ReqWall.is_obstacle hdec hj hk
  have hterm := (ReqScalar.row_parts hdec hj).2.2
  rw [ht] at hterm
  have ht' := ht
  rw [hj',P7K.S3w.restrict_terminal] at ht'
  have hfront : frontUnits J.recd ≤ 2 * (J.recd.base.Gst + 1) := by
    rw [frontUnits,IRec.Gst]
    cases J.recd.base.strPiv <;> dsimp only <;> omega
  have hfix := fixed_enclosed hr hg hr' hbs hB ht'
  change r ∈ CA1V2J.P3.layer L p x w (rounds L p x (permanents x.P w)) at hr'
  obtain ⟨hs,hp⟩ := P25.Volume.layer_safe L p x w hr hg hr'
  have hb := P25.Volume.group_bound r.work hs [] bs hbs B hB
  rw [ht'] at hb
  change (att.map fun a => spanUnits (a.s,a.e)).sum ≤ spanUnits (j,e) at hb
  have hf : (J.hist.fixed.map spanUnits).sum ≤ spanUnits (j,e) := by
    rw [hj']
    exact P25.Volume.span_total _ id (j,e) hfix (P25.Volume.separate_count _ (hp.filter _))
  rw [P25.Volume.units,ht,hterm]
  change frontUnits J.recd + wallUnits J.hist att ≤
    2 * (1 + spanUnits (j,e) + J.recd.base.Gst)
  unfold wallUnits
  omega

/-- Both the fixed intervals and the attachments fit inside the terminal.
The preceding stretch is charged only for the part after its first pivot. -/
theorem wall_card (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (hdc : 1 ≤ L.block.Dc) (z : Atom d x.t) :
    (wallPorts L p x w z).card ≤
      2 * P25.Volume.cap d L.block.Dc * (1 + z.span + stretchWidth z) := by
  by_cases h : ∃ J, WallRep L p x w z J
  · obtain ⟨J,hj⟩ := h
    rw [wall_ports_eq hd hr hg hj]
    obtain ⟨⟨c,hc,hj⟩,hk,rfl⟩ := hj
    rw [primary_width (ReqWall.block_of_placed hc hj).1 hj]
    refine (address_card _).trans ((declarations_bound L x w hd hdc _ _).trans ?_)
    refine (Nat.mul_le_mul_right _ (wall_units hr hg hc hj hk)).trans ?_
    rw [Nat.mul_right_comm]
    exact le_rfl
  · simp [wallPorts,h]

/-- A receiver on a wall cannot name an incidence. All wall rows are
stopped rows and have strictly smaller word marks. -/
private theorem wall_rcv (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (hc : c ∈ D8.placements L p x w) (hi : I ∈ c) (hj : J ∈ c)
    (hq : q ∈ D4.rows I.recd) (ht : q.1.tgt = some J.recd.base.tmark)
    (hk : J.recd.base.tkind = .wall) : q.2.rcv = none := by
  cases he : q.2.rcv with
  | none => rfl
  | some r =>
    obtain ⟨K,hK,y,hy,ht',hw,_⟩ := rcv_wd hc hi hq he
    have hv := P7.valid_of_placement L p x w hc (List.ne_nil_of_mem hi)
    obtain rfl : K = J := owner_unique hv hK hj (Option.some.inj (ht'.symm.trans ht))
    have hdec := (ReqWall.block_of_placed hc hi).1
    have hs : y.1.ch = .stop := by
      by_contra h
      exact ((fields hdec hK hy).1 h).1 hk
    exact ((stop_lt hd hr hg hc hK hy hs).ne hw).elim

/-- An address consists of the actual declaration id and the
physical key matched by the scalar demand. The same address restores
the clipped incidence for all placements giving the wall role. -/
theorem wall_mem_of_placement (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (hc : c ∈ D8.placements L p x w) (hi : I ∈ c) (hj : J ∈ c)
    (hu : u ∈ ReqRole.atoms (canonPart L p I)) (hz : z ∈ ReqRole.atoms (canonPart L p J))
    (he : sends u z) (hq : u.row = some q) (hdemand : D4.demand q.1 = true)
    (hrow : z.row = none) : ∃ a ∈ wallPorts L p x w z,
      D4.tagOf x q.1 = some a.2 ∧ q = wallRestore z a.1 (ReqRole.core q) := by
  have hdec := (ReqWall.block_of_placed hc hi).1
  have hkind := (row_empty hdec hj hz).mp hrow
  have hmark : z.mark = J.recd.base.tmark := mark_eq hz
  have hrep : WallRep L p x w z J := by
    refine ⟨⟨c,hc,hj⟩,hkind,?_⟩
    rcases mem_atoms.mp hz with hz | ⟨s,_,rfl⟩
    · exact hz
    · contradiction
  obtain ⟨r,hrb,rfl⟩ := row_of_atom hu hq
  obtain ⟨s,hs,ht,_⟩ := he
  rw [hq] at hs
  obtain rfl := Option.some.inj hs
  change r.1.tgt = some z.mark at ht
  change D4.demand r.1 = true at hdemand
  have hrq : r ∈ D4.rows I.recd := List.mem_of_mem_drop hrb
  have hrc := wall_rcv hd hr hg hc hi hj hrq (ht.trans (congrArg some hmark)) hkind
  have hp := ReqScalar.resolved_cases (ReqScalar.resolved_rows hdec I hi r hrq).1
  rcases hp with ⟨hfalse,hsc,_⟩ | ⟨_,a,D,hD,htag,hdecl,hland,f,hf,ha⟩
  · rw [← hsc,hdemand] at hfalse
    contradiction
  obtain ⟨K,hK,hD⟩ := List.mem_flatMap.mp hD
  obtain ⟨_,f',n,_,_,heq⟩ := S2w.land_some hland
  have hown : r.1.tgt = some D.owner := congrArg (fun q : D4.Inc d => q.1.tgt) heq
  have hout : r.2.out = S2w.landOut D := congrArg (fun q : D4.Inc d => q.2.out) heq
  obtain ⟨ho,_,hwall⟩ := (S2w.decls_ids L x w K.hist K.recd).1 D hD
  have he : K.recd.base.tmark = J.recd.base.tmark :=
    ho.symm.trans ((Option.some.inj (hown.symm.trans ht)).trans hmark)
  have hv := P7.valid_of_placement L p x w hc (List.ne_nil_of_mem hi)
  have hKJ := owner_unique hv hK hj he
  subst K
  have ho' : r.2.out = .wall := by simp [hout,S2w.landOut,hwall,hkind]
  have hm : a ∈ D.whole := mem_biUnion.mpr
    ⟨f.tags,List.mem_toFinset.mpr (List.mem_map_of_mem hf),ha⟩
  refine ⟨(D.id,a),?_,?_,?_⟩
  · rw [wall_ports_eq hd hr hg hrep]
    exact mem_biUnion.mpr ⟨D,List.mem_toFinset.mpr hD,mem_image.mpr ⟨a,hm,rfl⟩⟩
  · simp only [ReqLayout.scal,D4.eraseRow,hdemand,if_true,D4.tagOf] at htag
    exact htag
  · simp only [wallRestore,ReqRole.core,S3w.coreRow,S3w.coreX,ReqRole.clip,
      hdemand,if_true,ht,hdecl,ho',hrc]

theorem wall_mem (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (x : Instc d) (w : Word d x.t) (η : D6.Sample (plan hd Q ε h) p x)
    (hx : OK (plan hd Q ε h).K ε p x) (hw : x.P.live w) {γ : CanonComp d x.t}
    (hγ : ReqSelf.goodSelf hd Q ε h p x w η γ) {u z : Atom d x.t}
    (hu : u ∈ encode γ) (hz : z ∈ encode γ)
    (he : sends u z) (hq : u.row = some q) (hdemand : D4.demand q.1 = true)
    (hrow : z.row = none) : ∃ a ∈ wallPorts (plan hd Q ε h) p x w z,
      D4.tagOf x q.1 = some a.2 ∧ q = wallRestore z a.1 (ReqRole.core q) := by
  obtain ⟨j,_,_,hrep⟩ := real_rep hd Q ε h x w η hx hw hγ
  unfold encode at hu hz
  rw [← hrep] at hu hz
  obtain ⟨v,hv,hu⟩ := mem_biUnion.mp hu
  obtain ⟨I,hi,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
  obtain ⟨v,hv,hz⟩ := mem_biUnion.mp hz
  obtain ⟨J,hj,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
  exact wall_mem_of_placement hd hx.1 (P1.g_two hd Q ε h)
    (List.get_mem _ j.1) hi hj hu hz he hq hdemand hrow

end CritFPTAS.CA1V2J.P16.P16K3.ReqLand
end
