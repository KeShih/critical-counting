import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P22K_Rows_cx_Windows
import CritFPTAS.CA1V2_P22K_A2_1_cx_Frames
import CritFPTAS.CA1V2_P22K_B1_cx_Branches
import CritFPTAS.CA1V2_P16_alt_agy_W2Factor
import CritFPTAS.CA1V2_P22K_A2_1_cx_Landing
import CritFPTAS.CA1V2_P22K_B1_cx_Assembly

/-!
# P22K B1. The components of the support neighborhoods

Shared leg segments may appear in several declarations. Take the union
of neighborhoods before connecting an arrow to its receiving part.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P22.K.B1.CX.Branches
open Finset AH AH.N ReadoutAsm CA2 SC.Phi SCLevelsN1518
open P7K P7K.S1 B2.RowsCX
open private B1.CX.sum_bound from CritFPTAS.CA1V2_P22K_B1_cx
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

variable {d m : ℕ} {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
  {r : D11.Record L p x} {I : Part d x.t} {q : D4.Inc d}

theorem row_arms (hr : r ∈ D11.records L p x w) (hi : I ∈ r.parts)
    (hq : q ∈ D4.rows I.recd) :
    q.1.legs.flatten.length ≤ 6 * (1 + q.1.kappa) ∧
    ∀ l ∈ q.1.legs, ∃ (s : Fin d) (pin : Bool) (A : List x.V),
      A ∈ D4.arms x w q.1.pos s pin ∧ l = A.map ConcreteC.vEnc := by
  obtain ⟨_,F,hF,q₀,hq₀,ha,hfs,_⟩ := A2.CX.frame_of
    (A1.P2.placement_of_records L p x hr) hi hq
  have hs := S3w.arrows_same ha
  obtain ⟨_,h⟩ := hfs F hF
  rcases Geo.frame_row_shape x w h hq₀ with ⟨_,h₀,_⟩ | ⟨wd,name,s,hu,_⟩
  · simp [hs.legs,h₀]
  have hg := (P25.altAgy.RowsZ4Bounds.atSlot_good L x w wd _ name s hu).1
  have hk : q.1.kappa = q₀.1.kappa := hs.row RowD.kappa (fun _ => rfl)
  rw [hs.legs,hk,hs.pos]
  constructor
  · rw [List.length_flatten]
    exact (B1.CX.sum_bound q₀.1.legs List.length (q₀.1.kappa + 3) hg.2.2.1).trans
      ((Nat.mul_le_mul_right _ hg.1).trans (by omega))
  intro l hl
  obtain ⟨pin,A,hA,he⟩ := (Geo.atSlot_shape x w hu).1.legs l hl
  exact ⟨s,pin,A,hA,he⟩

theorem part_rows (hr : r ∈ D11.records L p x w) (hi : I ∈ r.parts) :
    (D4.rows I.recd).map Prod.fst = I.recd.base.rows := by
  have hc := A1.P2.placement_of_records L p x hr
  exact S3w.rows_fst ((P7.valid_of_placement L p x w hc (List.ne_nil_of_mem hi)).1 I hi).1.1

def cloud (w : Word d x.t) (r : D11.Record L p x) :=
  (r.parts.flatMap fun I => (D11.support L x w I).toList).toFinset.biUnion
    fun z => x.P.gsBall (L.block.Dc + 2) z

theorem support_ball (hi : I ∈ r.parts) {v : x.V} (hv : v ∈ D11.support L x w I) :
    x.P.gsBall (L.block.Dc + 2) v ⊆ cloud w r := by
  intro u hu
  exact mem_biUnion.mpr ⟨_,List.mem_toFinset.mpr
    (List.mem_flatMap.mpr ⟨I,hi,mem_toList.mpr hv⟩),hu⟩

end CritFPTAS.CA1V2J.P22.K.B1.CX.Branches
end

/-!
# P22K B1. Components containing the padded spans

The piece of a support outside the issuing pad consists of forward
time intervals, legs, and remote times named by a wired row. Only
the last class needs information about a second part.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P22.K.B1.CX.Branches
open Finset AH AH.N ReadoutAsm CA2 SC.Phi SCLevelsN1518
open ConcreteC (vEnc vDec)
open private SCLevelsN1518.N.isConn_toFinset_of_isChain
  SCLevelsN1518.N.reachable_induce_mono from CritFPTAS.SCLevelsN1518N_n11_piece_tour
open private P5.part_shape P5.Shape.depends from CritFPTAS.CA1V2_P5
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {d : ℕ} {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
  {r : D11.Record L p x} {I : Part d x.t} {i j : ℕ} {q : D4.Inc d}

structure Issuer (w : Word d x.t) (r : D11.Record L p x) (I : Part d x.t) : Prop where
  hR : 1 ≤ p.R
  hg : 2 ≤ L.block.g
  live : x.P.live w
  mem : r ∈ D11.records L p x w
  part : I ∈ r.parts

def zone (w : Word d x.t) (r : D11.Record L p x) (I : Part d x.t) :=
  compOf x.P.GS (cloud w r) (D6.vertex x w I.recd.base.first)

namespace Issuer
variable (b : Issuer w r I)
include b

theorem placed : r.parts ∈ D8.placements L p x w :=
  A1.P2.placement_of_records L p x b.mem

theorem pad : P16.altAgy.W2.InPad L I := by
  obtain ⟨z,hz,hzc⟩ := List.mem_map.mp ((P21.Occurrence.placed_map L p x w).symm ▸ b.placed :
    r.parts ∈ (P21.Occurrence.placed L p x w).map Prod.snd)
  exact P16.altAgy.W2.inPad_of_placed b.hR b.hg
    (show (z.1,r.parts) ∈ P21.Occurrence.placed L p x w by rw [← hzc]; exact hz) b.part

theorem raw : D11.raw L x I = D4.depends L.block x.t I.recd := by
  classical
  have hm : I ∈ parts L p x := mem_biUnion.mpr ⟨w,mem_univ _,List.mem_toFinset.mpr
    (List.mem_flatten.mpr ⟨_,(List.mem_filter.mp b.placed).1,b.part⟩)⟩
  obtain ⟨_,_,_,_,_,_,hs⟩ := P5.part_shape p x L b.hR b.hg hm
  have he := P5.Shape.depends hs
  exact (B2.RowsCX.raw_eq b.hR b.hg b.mem b.part he).trans he

theorem raw_pad (hi : i ∈ I.recd.base.pad L.block.toV1) (ht : i ≤ x.t) :
    i ∈ D11.raw L x I :=
  mem_union_right _ (mem_inter.mpr ⟨mem_union_left _ (mem_union_left _
    (mem_union_left _ hi)),mem_range.mpr (by omega)⟩)

theorem first : I.recd.base.first ∈ I.recd.base.pad L.block.toV1 ∧ I.recd.base.first ≤ x.t := by
  have hl := (A1.P2.coverLocalAll L p x w r b.hR b.hg b.mem I b.part).last
  have hh := ((P7.valid_of_placement L p x w b.placed (List.ne_nil_of_mem b.part)).1 I b.part).1.2.2.1
  exact ⟨P16.altAgy.W2.mem_pad_of_Icc (le_trans (by decide : 1 ≤ 2) b.hg) le_rfl hh,hh.trans hl⟩

theorem support {v : x.V} (hv : v ∈ D11.support L x w I) : v ∈ cloud w r :=
  support_ball b.part hv (x.P.mem_gsBall_self _ _)

theorem anchor : D6.vertex x w I.recd.base.first ∈ cloud w r :=
  b.support (mem_union_left _ (mem_image_of_mem _ (b.raw_pad b.first.1 b.first.2)))

theorem connected : isConn x.P.GS (zone w r I) := isConn_compOf b.anchor

theorem absorb {S : Finset x.V} (h : isConn x.P.GS S) (hs : S ⊆ cloud w r)
    {z : x.V} (hz : z ∈ S) (hz' : z ∈ zone w r I) : S ⊆ zone w r I := by
  intro y hy
  have hr := ((mem_compOf_iff b.anchor).mp hz').2
  exact (mem_compOf_iff b.anchor).mpr ⟨hs hy,hr.trans
    (SCLevelsN1518.N.reachable_induce_mono hs hz hy (h.2 z hz y hy))⟩

theorem ball {z : x.V} (hz : z ∈ D11.support L x w I) (hz' : z ∈ zone w r I) :
    x.P.gsBall (L.block.Dc + 2) z ⊆ zone w r I := by
  intro v hv
  have hr := ((mem_compOf_iff b.anchor).mp hz').2
  exact (mem_compOf_iff b.anchor).mpr ⟨support_ball b.part hz hv,hr.trans
    (A2.CX.ball_reach (support_ball b.part hz) hv)⟩

theorem along (hij : i ≤ j) (ht : j ≤ x.t) (hm : ∀ k ∈ Icc i j, k ∈ D11.raw L x I) :
    D6.vertex x w i ∈ zone w r I ↔ D6.vertex x w j ∈ zone w r I := by
  have hc := A2.CX.tube_conn b.live (L.block.Dc + 2) hij ht
  have hs : A2.CX.tube x w i j (L.block.Dc + 2) ⊆ cloud w r := by
    intro y hy
    obtain ⟨k,hk,hv⟩ := mem_biUnion.mp hy
    exact support_ball b.part (mem_union_left _ (mem_image_of_mem _ (hm k hk))) hv
  have hl : D6.vertex x w i ∈ A2.CX.tube x w i j (L.block.Dc + 2) :=
    mem_biUnion.mpr ⟨i,mem_Icc.mpr ⟨le_rfl,hij⟩,x.P.mem_gsBall_self _ _⟩
  have hr : D6.vertex x w j ∈ A2.CX.tube x w i j (L.block.Dc + 2) :=
    mem_biUnion.mpr ⟨j,mem_Icc.mpr ⟨hij,le_rfl⟩,x.P.mem_gsBall_self _ _⟩
  exact ⟨fun h => b.absorb hc hs hl h hr,fun h => b.absorb hc hs hr h hl⟩

theorem at_pad (hi : i ∈ I.recd.base.pad L.block.toV1) (ht : i ≤ x.t) :
    D6.vertex x w i ∈ zone w r I := by
  obtain ⟨ha,hb⟩ := b.first
  have hz : D6.vertex x w I.recd.base.first ∈ zone w r I := mem_compOf_self b.anchor
  have hlo := mem_Icc.mp hi
  have hhi := mem_Icc.mp ha
  rcases le_total I.recd.base.first i with h|h
  · refine (b.along h ht ?_).mp hz
    intro k hk
    obtain ⟨hl,hu⟩ := mem_Icc.mp hk
    exact b.raw_pad (mem_Icc.mpr ⟨hhi.1.trans hl,hu.trans hlo.2⟩) (hu.trans ht)
  refine (b.along h hb ?_).mpr hz
  intro k hk
  obtain ⟨hl,hu⟩ := mem_Icc.mp hk
  exact b.raw_pad (mem_Icc.mpr ⟨hlo.1.trans hl,hu.trans hhi.2⟩) (hu.trans hb)

theorem row_time (hq : q ∈ D4.rows I.recd) : q.1.pos ≤ x.t :=
  Dictionary.row_pos L p x w b.hR b.hg _ (Contour.record_data p x L w r b.mem).1 I b.part q hq

theorem at_row (hq : q ∈ D4.rows I.recd) : D6.vertex x w q.1.pos ∈ zone w r I :=
  b.at_pad (b.pad.pos_sub _ (List.of_mem_zip hq).1) (b.row_time hq)

theorem leg_mem (hq : q ∈ D4.rows I.recd) {l : List ℕ} (hl : l ∈ q.1.legs)
    {u : ℕ} (hu : u ∈ l) :
    vDec x.P u ∈ D11.support L x w I ∧ vDec x.P u ∈ zone w r I := by
  have hm (a : ℕ) (ha : a ∈ l) : vDec x.P a ∈ D11.support L x w I :=
    mem_union_right _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨a,
      List.mem_flatMap.mpr ⟨_,(List.of_mem_zip hq).1,List.mem_flatten.mpr ⟨_,hl,ha⟩⟩,rfl⟩))
  refine ⟨hm _ hu,?_⟩
  obtain ⟨s,pin,A,hA,rfl⟩ := (row_arms b.mem b.part hq).2 l hl
  have ha := A2.CX.leg_of_arm b.live (b.row_time hq) hA
  have hs : A.toFinset ⊆ cloud w r := by
    intro a h
    have ht := hm _ (List.mem_map_of_mem (f := vEnc) (List.mem_toFinset.mp h))
    rw [ConcreteC.vDec_vEnc] at ht
    exact b.support ht
  have hx := List.mem_of_mem_head? ha.head
  have hc := SCLevelsN1518.N.isConn_toFinset_of_isChain _ A (List.ne_nil_of_mem hx) ha.chain
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hu
  rw [ConcreteC.vDec_vEnc]
  exact b.absorb hc hs (List.mem_toFinset.mpr hx) (b.at_row hq) (List.mem_toFinset.mpr hz)

theorem forward {u : RowD} (hu : u ∈ I.recd.base.rows)
    (hij : u.pos < i) (ht : i ≤ x.t) (h : ∀ k, u.pos < k → k ≤ i → k ∈ D11.raw L x I) :
    D6.vertex x w i ∈ zone w r I := by
  rw [← part_rows b.mem b.part] at hu
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hu
  refine (b.along hij.le ht ?_).mp (b.at_row ha)
  intro k hk
  rcases (mem_Icc.mp hk).1.eq_or_lt with rfl|hl
  · exact b.raw_pad (b.pad.pos_sub _ (List.of_mem_zip ha).1) (b.row_time ha)
  exact h k hl (mem_Icc.mp hk).2

theorem at_win (hi : i ∈ I.recd.base.wins) (ht : i ≤ x.t) :
    D6.vertex x w i ∈ zone w r I := by
  have hw (k) : k ∈ I.recd.base.wins ↔ ∃ u ∈ I.recd.base.rows, k ∈ u.suppWin := by
    unfold IRec.wins
    rw [List.foldr_map]
    exact P16.altAgy.W2.mem_foldr_union_iff RowD.suppWin _ _
  obtain ⟨u,hu,hm⟩ := (hw i).mp hi
  unfold RowD.suppWin at hm
  split at hm
  · obtain ⟨hl,hh⟩ := mem_Icc.mp hm
    refine b.forward hu hl ht ?_
    intro k hk hki
    refine mem_union_right _ (mem_inter.mpr ⟨mem_union_left _ (mem_union_left _
      (mem_union_right _ ((hw k).mpr ⟨u,hu,?_⟩))),mem_range.mpr (by omega)⟩)
    rename_i he
    rw [RowD.suppWin,he]
    exact mem_Icc.mpr ⟨hk,hki.trans hh⟩
  simp at hm

theorem at_test {z : D2.Span} (hz : z ∈ (I.recd.base.rows.filterMap D4.testAt).toFinset)
    (hm : i ∈ Ico (z.1+1) (z.1+1+z.2)) (ht : i ≤ x.t) :
    D6.vertex x w i ∈ zone w r I := by
  obtain ⟨u,hu,he⟩ := List.mem_filterMap.mp (List.mem_toFinset.mp hz)
  have he' : z.1 = u.pos := by
    unfold D4.testAt at he
    split at he <;> first | contradiction | (cases he; rfl)
  obtain ⟨hl,hh⟩ := mem_Ico.mp hm
  refine b.forward hu (by omega) ht ?_
  intro k hk hki
  rw [b.raw]
  exact mem_inter.mpr ⟨mem_union_right _ (mem_biUnion.mpr ⟨z,hz,mem_Ico.mpr
    ⟨by omega,by omega⟩⟩), mem_range.mpr (by omega)⟩

end Issuer

/-- Information about arrow endpoints only. A row can charge the
landing time on its receiver as well as the receiver's terminal mark. -/
def Landings (w : Word d x.t) (r : D11.Record L p x) (I : Part d x.t) :=
  (∀ j ∈ I.recd.base.tgts, j ≤ x.t → D6.vertex x w j ∈ zone w r I) ∧
  ∀ a ∈ D4.receipts I.recd, a.2.2.unpair.1 ≤ x.t →
    D6.vertex x w a.2.2.unpair.1 ∈ zone w r I

def Declared (w : Word d x.t) (r : D11.Record L p x) (I : Part d x.t) :=
  ∀ a ∈ D4.declarations L x w I.hist I.recd, ∀ u ∈ a.whole, u.1 ∈ zone w r I

theorem Issuer.supports (b : Issuer w r I) (hl : Landings w r I) (hd : Declared w r I) :
    Supports L x w I (zone w r I) := by
  refine ⟨?_,fun _ h => b.at_row h,hd⟩
  intro v hv
  rcases mem_union.mp hv with h|h
  · obtain ⟨k,hk,rfl⟩ := mem_image.mp h
    rw [b.raw] at hk
    obtain ⟨hm,ht⟩ := mem_inter.mp hk
    have hle := Nat.le_of_lt_succ (mem_range.mp ht)
    rcases mem_union.mp hm with hm|hm
    · rcases mem_union.mp hm with hm|hm
      · rcases mem_union.mp hm with hm|hm
        · rcases mem_union.mp hm with hm|hm
          · exact b.at_pad hm hle
          exact b.at_win hm hle
        exact hl.1 k hm hle
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
      exact hl.2 a ha hle
    obtain ⟨z,hz,hm⟩ := mem_biUnion.mp hm
    exact b.at_test hz hm hle
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
  obtain ⟨y,hy,hu⟩ := List.mem_flatMap.mp hu
  obtain ⟨l,hleg,hu₀⟩ := List.mem_flatten.mp hu
  rw [← part_rows b.mem b.part] at hy
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hy
  exact (b.leg_mem hq hleg hu₀).2

end CritFPTAS.CA1V2J.P22.K.B1.CX.Branches
end

/-!
# P22K B1. Locating the faces of a declaration in the issuing component

Use the physical vertex of each key for the walk. Phase keys are
located at the first endpoint of their dart, one step at most from
either incidence. The same face calculation keeps track of the base
selected by a scalar receipt.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P22.K.B1.CX.Branches
open Finset AH AH.N ReadoutAsm CA2 SC.Phi SCLevelsN1518 ConcreteC
open P7K P7K.S1 A2.CX
set_option maxHeartbeats 1700000
set_option maxRecDepth 4096

variable {d : ℕ} {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
  {r : D11.Record L p x} {I : Part d x.t} {i j : ℕ} {q : D4.Inc d}
  {a : Key x.V} {f : D4.Face x.V} {z u : x.V}

theorem at_site (ha : AtSite x a z) : AtSite x a a.1 := by
  rcases ha with ha|⟨e,he,hm⟩
  · subst a; exact .inl rfl
  subst a
  exact .inr ⟨e,rfl,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hm).2.1,.inl rfl⟩⟩

theorem near_ball {n : ℕ} (he : x.P.GS.edist z u ≤ (n : ℕ∞)) :
    u ∈ x.P.gsBall n z := by
  have hh : x.P.GS.edist z u ≠ ⊤ := ne_of_lt (he.trans_lt (by simp))
  obtain ⟨e,h⟩ := SimpleGraph.exists_walk_of_edist_ne_top hh
  exact (x.P.mem_gsBall_iff _ _ _).mpr ⟨e,ENat.natCast_le_natCast.mp (h.le.trans he)⟩

namespace Issuer
variable (b : Issuer w r I)
include b

theorem mark_time : I.recd.base.tmark ≤ x.t :=
  A1.P2.CX.mark_le b.hR b.hg b.placed b.part

theorem mark : D6.vertex x w I.recd.base.tmark ∈ zone w r I :=
  b.at_pad (b.pad.marks_sub _ (mem_insert_self _ _)) b.mark_time

theorem close {n : ℕ} (hz : z ∈ D11.support L x w I) (hz' : z ∈ zone w r I)
    (hn : n ≤ L.block.Dc + 2) (he : x.P.GS.edist z u ≤ (n : ℕ∞)) :
    u ∈ zone w r I :=
  b.ball hz hz' (x.P.gsBall_mono hn _ (near_ball he))

theorem at_leg {l : List ℕ} (hq : q ∈ D4.rows I.recd) (hl : l ∈ q.1.legs) :
    lastSite x l ∈ D11.support L x w I ∧ lastSite x l ∈ zone w r I := by
  have hne : l ≠ [] := by
    obtain ⟨s,pin,A,hA,rfl⟩ := (row_arms b.mem b.part hq).2 l hl
    obtain ⟨z,rest,_,ha⟩ := D1.arms_start x w hA
    rw [ha]; simp
  rw [lastSite,List.getLast?_eq_some_getLast hne]
  exact b.leg_mem hq hl (List.getLast_mem hne)

theorem leg_tag (hq : q ∈ D4.rows I.recd) {l : List ℕ} (hl : l ∈ q.1.legs)
    (ha : AtSite x a (lastSite x l)) : a.1 ∈ zone w r I := by
  obtain ⟨hs,hz⟩ := b.at_leg hq hl
  exact b.close hs hz (n := 1) (by omega) (ha.near (at_site ha))

theorem at_row_support (hq : q ∈ D4.rows I.recd) :
    D6.vertex x w q.1.pos ∈ D11.support L x w I :=
  mem_union_left _ (mem_image_of_mem _ (b.raw_pad
    (b.pad.pos_sub _ (List.of_mem_zip hq).1) (b.row_time hq)))

theorem physical {n : ℕ} (hz : z ∈ D11.support L x w I) (hz' : z ∈ zone w r I)
    (hn : n ≤ L.block.Dc + 2)
    (ht : a ∈ D4.physicalSet (SC.Cover.declBalls x.P.GS n [z])) :
    a.1 ∈ zone w r I := by
  obtain ⟨u,hu,rfl⟩ := mem_image.mp ht
  exact b.close hz hz' hn (P7.altAgy.declBalls_edist_le x hu)

-- Split the row face as in A2.CX.row_hit, retaining the membership
-- of every prefix in the original list of legs.
theorem row_face {y : D4.Inc d} (hy : y ∈ D4.rows I.recd)
    (hf : f ∈ D4.rowFaces L x w y) (ht : a ∈ f.tags) :
    a.1 ∈ zone w r I ∧ D6.vertex x w (D4.baseAt x w a f) ∈ zone w r I := by
  have hc := b.placed
  have hJ := b.part
  by_cases hfore : y.1.ch = .fore
  · simp only [D4.rowFaces,hfore,List.mem_singleton] at hf
    subst f
    refine ⟨?_,b.at_row hy⟩
    apply b.physical (b.at_row_support hy) (b.at_row hy) (n := 1) (by omega)
    simpa [ConcreteC.vDec_vEnc] using ht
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
    have hp := b.leg_mem hy hl (List.mem_of_mem_take (List.getLast_mem hne))
    refine ⟨?_,b.at_row hy⟩
    apply b.physical hp.1 hp.2 (n := L.block.Dc - 1) (by omega)
    simpa only [List.getLast?_eq_some_getLast hne,Option.map_some,Option.getD_some] using ht
  obtain ⟨e,hb,rfl⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp ho)
  have hab : a = e := mem_singleton.mp ht
  subst e
  refine ⟨b.leg_tag hy (main_mem hc hJ hy hs) ?_,b.at_row hy⟩
  by_cases hmat : y.1.ch = .mat
  · rw [hmat] at hb
    obtain ⟨⟨u,v⟩,hu,rfl⟩ := Option.map_eq_some_iff.mp hb
    exact .inr ⟨_,rfl,(row_ports hc hJ hy u v hu).2.1⟩
  refine tagged hc hJ hy hs ?_
  cases e : y.1.ch <;> first | contradiction | (rw [e] at hb; exact hb)


theorem star_face {ij : D2.Span} {rcv : Option ℕ}
    (hlo : I.recd.base.first ≤ ij.1) (hhi : ij.2 ≤ I.recd.base.last)
    (hf : f ∈ D4.stars x w rcv ij) (ht : a ∈ f.tags) :
    a.1 ∈ zone w r I ∧ D6.vertex x w (D4.baseAt x w a f) ∈ zone w r I := by
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hf
  obtain ⟨hl,hu⟩ := List.mem_range'_1.mp hk
  have hl' := (A1.P2.coverLocalAll L p x w r b.hR b.hg b.mem I b.part).last
  have hm : k ∈ I.recd.base.pad L.block.toV1 :=
    P16.altAgy.W2.mem_pad_of_Icc (le_trans (by decide : 1 ≤ 2) b.hg) (hlo.trans hl) (by omega)
  have hv := b.at_pad hm (by omega)
  have hs : D6.vertex x w k ∈ D11.support L x w I :=
    mem_union_left _ (mem_image_of_mem _ (b.raw_pad hm (by omega)))
  have hp := b.physical hs hv (n := 1) (by omega) ht
  refine ⟨hp,?_⟩
  simp only [D4.baseAt,Bool.not_true,Bool.false_eq_true,if_false]
  split
  · rename_i he
    rw [he.2] at hp
    exact hp
  split
  · rename_i he
    rw [he.2] at hp
    exact hp
  exact hv

theorem stretch_face {rcv : Option ℕ} {rest : List ℕ} (hi : I.recd.base.strPiv = i :: rest)
    (hf : f ∈ D4.stretchFaces L x w rcv i I.recd.base.tmark) (ht : a ∈ f.tags) :
    a.1 ∈ zone w r I ∧ D6.vertex x w (D4.baseAt x w a f) ∈ zone w r I := by
  classical
  have hp := mem_Icc.mp (b.pad.marks_sub i (mem_insert_of_mem (by simp [hi])))
  have hq := mem_Icc.mp (b.pad.marks_sub _ (mem_insert_self _ _))
  have hm (k : ℕ) (hl : i ≤ k) (hu : k ≤ I.recd.base.tmark) :
      D6.vertex x w k ∈ D11.support L x w I ∧ D6.vertex x w k ∈ zone w r I := by
    have hpad : k ∈ I.recd.base.pad L.block.toV1 := mem_Icc.mpr ⟨hp.1.trans hl,hu.trans hq.2⟩
    exact ⟨mem_union_left _ (mem_image_of_mem _ (b.raw_pad hpad (hu.trans b.mark_time))),
      b.at_pad hpad (hu.trans b.mark_time)⟩
  rcases List.mem_append.mp hf with hf|hf
  · obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hf
    obtain ⟨hl,hu⟩ := List.mem_range'_1.mp hk
    obtain ⟨u,hu',rfl⟩ := mem_image.mp ht
    obtain rfl := mem_singleton.mp hu'
    have hy := (hm k hl (by omega)).2
    exact ⟨hy,hy⟩
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hf
  obtain ⟨hl,hu⟩ := List.mem_range'_1.mp hk
  obtain ⟨u,hu',rfl⟩ := mem_image.mp ht
  refine ⟨?_,(hm k hl (by omega)).2⟩
  rcases mem_union.mp hu' with hv|hv
  · obtain ⟨t,ht',rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    obtain ⟨ht₁,ht₂⟩ := List.mem_range'_1.mp ht'
    exact (hm t (by omega) (by omega)).2
  obtain ⟨t,ht,hv⟩ := mem_biUnion.mp hv
  obtain ⟨ht₁,ht₂⟩ := mem_Ico.mp ht
  obtain ⟨_,e,_,he,_⟩ := mem_filter.mp hv
  obtain ⟨hs,hz⟩ := hm t (by omega) (by omega)
  have hlen : e.length ≤ L.block.Dc - 1 := he
  exact b.ball hs hz ((x.P.mem_gsBall_iff _ _ _).mpr
    ⟨e,hlen.trans ((Nat.sub_le _ _).trans (Nat.le_add_right _ _))⟩)

theorem face {D : D4.Declaration x.V} (hD : D ∈ D4.declarations L x w I.hist I.recd)
    (hf : f ∈ D.faces) (ht : a ∈ f.tags) :
    a.1 ∈ zone w r I ∧ D6.vertex x w (D4.baseAt x w a f) ∈ zone w r I := by
  have hc := A1.P2.coverLocalAll L p x w r b.hR b.hg b.mem I b.part
  rcases C1c.decl_cases hD with ⟨_,i,rest,hi,he⟩|⟨_,lo,hi,att,hwall,ij,hij,he⟩|⟨_,u,_,he⟩
  · rw [he] at hf
    exact b.stretch_face hi hf ht
  · rw [he] at hf
    have hb : I.recd.base.first ≤ ij.1 ∧ ij.2 ≤ I.recd.base.last := by
      rcases hij with hz|⟨y,hy,rfl⟩
      · exact hc.fixed ij hz
      exact hc.att lo hi att hwall y hy
    exact b.star_face hb.1 hb.2 hf ht
  rw [he] at hf
  unfold D4.terminalFaces at hf
  dsimp only at hf
  rcases List.mem_append.mp hf with hf|hf
  · obtain ⟨q,hq,hf⟩ := List.mem_flatMap.mp hf
    exact b.row_face hq hf ht
  split at hf
  · exact b.star_face hc.term le_rfl hf ht
  · exact b.star_face hc.term le_rfl hf ht
  · contradiction

theorem declared : Declared w r I := by
  intro D hD a ha
  obtain ⟨s,hs,ha⟩ := mem_biUnion.mp ha
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hs)
  exact (b.face hD hf ha).1

end Issuer
end CritFPTAS.CA1V2J.P22.K.B1.CX.Branches
end

/-!
# P22K B1. Joining remote arrow targets in the shared cover

Matrix ports have a common dart. A scalar landing names an actual face
of an emitted receiver. For both forms the two support components meet
at a physical vertex, hence coincide.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P22.K.B1.CX.Branches
open Finset AH AH.N ReadoutAsm CA2 SC.Phi SCLevelsN1518
open P7K P7K.S1 A2.CX
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

variable {d : ℕ} {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
  {r : D11.Record L p x} {I J : Part d x.t} {q : D4.Inc d}

/-- Retain the face in the receiver, following A2.CX.land_record
through the signed projection. -/
private theorem scalar_target {c : List (Part d x.t)} (hc : c ∈ D8.placements L p x w)
    (hI : I ∈ c) (hq : q ∈ D4.rows I.recd) (hd : D4.demand q.1 = true) :
    ∃ J ∈ c, ∃ (a : Key x.V) (D : D4.Declaration x.V) (f : D4.Face x.V) (n : ℕ),
      D4.tagOf x q.1 = some a ∧ q.1.tgt = some J.recd.base.tmark ∧
      q.1.wit = some (Nat.pair (D4.baseAt x w a f) n) ∧
      D ∈ D4.declarations L x w J.hist J.recd ∧ f ∈ D.faces ∧ a ∈ f.tags := by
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
    refine ⟨J,List.mem_map.mpr ⟨W,hW',rfl⟩,a,D,f,n,hta,
      congrArg some (hdg.owner.trans hsame.tmark.symm),rfl,?_,?_,?_⟩
    · have heq : J.hist = G.hist := by change W.hist = G.hist; rw [hWq]
      rw [S3w.RecSame.declarations L (w := w) hsame J.hist,heq]
      exact hDG
    · have hfn : D.faces[n]? = some f := List.mem_zipIdx_iff_getElem?.mp
        (List.mem_of_find?_eq_some hfind)
      exact List.mem_of_getElem? hfn
    · have hm := List.find?_some hfind
      exact of_decide_eq_true hm
  · rw [hn] at hd₀; contradiction

namespace Issuer
variable (b : Issuer w r I)
include b

theorem meet (c : Issuer w r J) {z : x.V}
    (hi : z ∈ zone w r I) (hj : z ∈ zone w r J) :
    zone w r I = zone w r J :=
  (compOf_eq_of_mem b.anchor hi).symm.trans (compOf_eq_of_mem c.anchor hj)

theorem matrix_target (hq : q ∈ D4.rows I.recd) (hm : q.1.ch = .mat) :
    ∃ t, q.1.tgt = some t ∧ D6.vertex x w t ∈ zone w r I := by
  classical
  have hs : D4.short q.1 = true := by simp [D4.short,hm]
  obtain ⟨J,hJ,hmark,_,h⟩ := A2.CX.target b.placed b.part hq hs
  let c : Issuer w r J := ⟨b.hR,b.hg,b.live,b.mem,hJ⟩
  rw [if_pos hm] at h
  obtain ⟨y,hy,hr,_⟩ := h
  obtain ⟨a,o,e,ha,hb⟩ := matrix_ports b.placed b.part hq hm hJ hy hr
  have he := (row_ports b.placed b.part hq a e ha).2.2
  obtain ⟨hmat,hy',_⟩ := row_ports b.placed hJ hy e o hb
  have ht : D4.short y.1 = true := by simp [D4.short,hmat]
  have hleg : D4.testLeg q.1 ∈ q.1.legs := by
    rcases P1b.testLeg_cases q.1 with ⟨t,_,h,m⟩|⟨_,h⟩
    · exact h.symm ▸ m
    rw [h]; exact main_mem b.placed b.part hq hs
  have hmem : D4.undart x e ∈ SC.Cover.incTags x.P.GS (lastSite x (D4.testLeg q.1)) :=
    mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hy').2.1,he⟩
  let a' := D4.phase (D4.undart x e)
  have hi := b.leg_tag hq hleg (a := a') (.inr ⟨_,rfl,hmem⟩)
  have hj := c.leg_tag hy (main_mem b.placed hJ hy ht) (a := a') (.inr ⟨_,rfl,hy'⟩)
  exact ⟨_,hmark,(b.meet c hi hj).symm ▸ c.mark⟩

theorem wired (hq : q ∈ D4.rows I.recd) :
    (∀ t, q.1.tgt = some t → D6.vertex x w t ∈ zone w r I) ∧
    ∀ k, q.1.wit = some k → D6.vertex x w k.unpair.1 ∈ zone w r I := by
  by_cases hd : D4.demand q.1 = true
  · have hs : D4.short q.1 = true := by
      cases he : q.1.ch <;> simp [D4.demand,D4.short,he] at hd ⊢
    obtain ⟨J,hJ,a,D,f,n,ha,hm,hk,hD,hf,ht⟩ := scalar_target b.placed b.part hq hd
    let c : Issuer w r J := ⟨b.hR,b.hg,b.live,b.mem,hJ⟩
    have hi := b.leg_tag hq (main_mem b.placed b.part hq hs) (tagged b.placed b.part hq hs ha)
    obtain ⟨hj,hb⟩ := c.face hD hf ht
    rw [b.meet c hi hj,hm,hk]
    constructor
    · intro t h
      cases h
      exact c.mark
    · intro k h
      cases h
      rw [Nat.unpair_pair]
      exact hb
  obtain ⟨_,F,hF,q₀,hq₀,ha,hfs,_⟩ := frame_of b.placed b.part hq
  obtain ⟨_,h⟩ := hfs F hF
  have hr := (S3w.frame_gen h).row q₀ hq₀
  have hs := S3w.arrows_same ha
  rcases S3w.arrows_cases ha with ⟨hm,_,_,_,_,_,_,_,_,rfl⟩|⟨hd',_⟩|⟨_,_,rfl⟩
  · obtain ⟨t,ht,hu⟩ := b.matrix_target hq hm
    constructor
    · intro k hk
      rw [← Option.some.inj (ht.symm.trans hk)]
      exact hu
    · intro k hk
      have hbad : none = some k := hr.wit.symm.trans hk
      contradiction
  · exact (hd (by unfold D4.demand; rw [hs.ch]; exact hd')).elim
  · simp [hr.tgt,hr.wit]

theorem landings : Landings w r I := by
  constructor
  · intro j hj _
    obtain ⟨u,hu,h⟩ := List.mem_filterMap.mp (List.mem_toFinset.mp hj)
    rw [← part_rows b.mem b.part] at hu
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hu
    exact (b.wired hq).1 j h
  intro a ha _
  obtain ⟨q,hq,he⟩ := List.mem_filterMap.mp ha
  cases hd : q.1.decl <;> cases hw : q.1.wit <;> simp [hd,hw] at he
  subst a
  exact (b.wired hq).2 _ hw

end Issuer

end CritFPTAS.CA1V2J.P22.K.B1.CX.Branches
end
