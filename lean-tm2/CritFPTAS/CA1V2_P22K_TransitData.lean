import CritFPTAS.CA1V2_P22K_TransitI
import CritFPTAS.CA1V2_P22K_FacRows_cx
import CritFPTAS.CA1V2_P22K_A1_3t_cx

/-! # P22K. Reading a transported record before matching its contour

The structural fields of a row use only relative positions within its own
part. Its two external walks take their data from the required vertices of
the original record. Neither comparison requires the two records to match.
See packets.md:106–123 and CA1V2_D11.lean, `details` and `recordCode`.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P22.K.A1.P2.Transit
open Finset AH AH.N ReadoutAsm CA2 SC.Phi SC.Words SC.Phi.N.lemmaB_inj_aux
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

namespace Data
open RowsCx (core shift)
variable {d t : ℕ} {k : ℕ} {q r : D4.Inc d}

private theorem rows_twin {I J : Part d t} (ht : JetTwin k I J) :
    (D4.rows J.recd).map core = (D4.rows I.recd).map (core ∘ shift k) := by
  change (D4.rows J.recd).map (fun z => (rowCore z.1,rxCore z.2)) = _
  rw [← rows_core,ht.recd,rows_core,rows_shift,List.map_map]
  rfl

private theorem shifted_rows {σ : Equiv.Perm ℕ} {I J : Part d t} (h : Rel σ I J) :
    D4.rows J.recd = (D4.rows I.recd).map (inc σ) := by
  rw [h.recEq]
  simp only [D4.rows,recd,base,List.zip_map]
  rfl

/-- The header comparison uses the structural part alone of the row
comparison in `RowsCx.Pair.header`. -/
structure Shape (I J : Part d t) (k : ℕ) (q r : D4.Inc d) : Prop where
  twin : JetTwin k I J
  eq : core r = core (shift k q)

namespace Shape
variable {I J : Part d t} (M : Shape I J k q r)
include M
private theorem start : J.recd.base.term.s = I.recd.base.term.s + k :=
  congrArg (fun y => y.base.term.s) M.twin.recd
private theorem finish : J.recd.base.term.e = I.recd.base.term.e + k :=
  congrArg (fun y => y.base.term.e) M.twin.recd
private theorem pos : r.1.pos = q.1.pos + k := congrArg (fun y => y.1.pos) M.eq
private theorem slot : r.1.slot = q.1.slot := congrArg (fun y => y.1.slot) M.eq
private theorem ch : r.1.ch = q.1.ch := congrArg (fun y => y.1.ch) M.eq
private theorem alt : r.1.alt = q.1.alt := congrArg (fun y => y.1.alt) M.eq
private theorem rho : r.1.rho = q.1.rho := congrArg (fun y => y.1.rho) M.eq
private theorem legs : r.1.legs = q.1.legs := congrArg (fun y => y.1.legs) M.eq
private theorem phase : r.1.phase = q.1.phase := congrArg (fun y => y.1.phase) M.eq
private theorem matIO : r.1.matIO = q.1.matIO := congrArg (fun y => y.1.matIO) M.eq
private theorem site : r.1.site = q.1.site := congrArg (fun y => y.1.site) M.eq
private theorem nm : r.2.nm = q.2.nm.map (nameShift k) := congrArg (fun y => y.2.nm) M.eq
private theorem role : P7.roleField r = P7.roleField q := by
  simp only [P7.roleField,M.nm,Option.map_map]; rfl
omit M in
private theorem beq_add (u v k : ℕ) : (u + k == v + k) = (u == v) := by
  by_cases h : u = v <;> simp [h]

private theorem gap : D5.stopGap J.recd.base r.1.pos = D5.stopGap I.recd.base q.1.pos := by
  have hs : J.recd.base.strPiv = I.recd.base.strPiv.map (· + k) :=
    congrArg (fun y => y.base.strPiv) M.twin.recd
  have ht : J.recd.base.tmark = I.recd.base.tmark + k :=
    congrArg (fun y => y.base.tmark) M.twin.recd
  have he : J.recd.base.strPiv.tail ++ [J.recd.base.tmark] =
      (I.recd.base.strPiv.tail ++ [I.recd.base.tmark]).map (· + k) := by
    rw [hs,ht,List.map_append]
    cases I.recd.base.strPiv <;> rfl
  unfold D5.stopGap
  rw [he,hs,M.pos,List.zip_map]
  simp only [List.find?_map]
  simp [Function.comp_def,Option.map_map,beq_add,Nat.add_sub_add_right]

private theorem extents : D5.extents J.recd.base r.1 = D5.extents I.recd.base q.1 := by
  have hs : J.recd.base.strPiv = I.recd.base.strPiv.map (· + k) :=
    congrArg (fun y => y.base.strPiv) M.twin.recd
  have ht : J.recd.base.str = I.recd.base.str.map (shR k) :=
    congrArg (fun y => y.base.str) M.twin.recd
  simp only [D5.extents,M.ch,M.alt,M.gap]
  simp only [hs,ht,M.pos,M.start,M.finish,List.zip_map,List.find?_map]
  simp [Function.comp_def,Option.map_map,beq_add,Nat.add_sub_add_right]

private theorem own : D5.own J.recd r = D5.own I.recd q := by
  have hrow := rows_twin M.twin
  let f := fun i (z : D4.Inc d) => match z.2.nm with
    | none => []
    | some n => [D4.roleNo n.role,i-z.1.pos,z.1.pos-i]
  have hh := congrArg (List.flatMap (f r.1.pos)) hrow
  rw [List.flatMap_map,List.flatMap_map] at hh
  have he : (fun z => f r.1.pos ((core ∘ shift k) z)) = f q.1.pos := by
    funext z
    simp only [f,Function.comp_def,core,shift,rowShift,rxShift,rowCore,rxCore,M.pos]
    cases z.2.nm <;> simp [nameShift,Nat.add_sub_add_right]
  change (D4.rows J.recd).flatMap (f r.1.pos) = (D4.rows I.recd).flatMap
    (fun z => f r.1.pos ((core ∘ shift k) z)) at hh
  rw [he] at hh
  simp only [D5.own,M.nm,Option.isSome_map]
  split
  · exact hh
  · rfl

private theorem header (x : Instc d) : D5.header x J.recd r = D5.header x I.recd q := by
  have hh : (r.2.nm.map fun n => D4.roleNo n.role).getD 0 =
      (q.2.nm.map fun n => D4.roleNo n.role).getD 0 := M.role
  simp only [D5.header,M.extents,M.gap,M.own,M.ch,M.slot,M.rho,M.alt,hh,D5.output,
    M.legs,M.matIO,M.site,M.phase]

end Shape

def owner (I : Part d t) : D5.Bits :=
  let u := I.recd.base
  D5.fields [I.cost,u.tmark-u.first,u.last-u.tmark] ++ D5.vector I.roles

private theorem owner_twin {I J : Part d t} (ht : JetTwin k I J) (h : J.roles = I.roles) :
    owner J = owner I := by
  have hf : J.recd.base.first = I.recd.base.first + k := by
    change (recdCore J.recd).base.first = _
    rw [ht.recd]
    change (irecShift k I.recd.base).first = _
    simp only [IRec.first,irecShift]
    cases I.recd.base.str <;> rfl
  have hm : J.recd.base.tmark = I.recd.base.tmark + k :=
    congrArg (fun z => z.base.tmark) ht.recd
  have hl : J.recd.base.last = I.recd.base.last + k :=
    congrArg (fun z => z.base.last) ht.recd
  simp only [owner,h,ht.cost,hf,hm,hl,Nat.add_sub_add_right]

def Twins (I J : Part d t) := (∃ k, JetTwin k I J) ∨ (∃ k, JetTwin k J I)

private theorem owner_eq {I J : Part d t} {σ : Equiv.Perm ℕ} (h : Rel σ I J) (ht : Twins I J) :
    owner J = owner I := by
  rcases ht with ⟨_,h1⟩|⟨_,h1⟩
  · exact owner_twin h1 h.roles
  exact (owner_twin h1 h.roles.symm).symm

private theorem relative (x : Instc d) {I J : Part d t} {σ : Equiv.Perm ℕ}
    (h : Rel σ I J) (ht : Twins I J) (hq : q ∈ D4.rows I.recd) :
    D5.header x J.recd (inc σ q) = D5.header x I.recd q ∧
    D5.extents J.recd.base (inc σ q).1 = D5.extents I.recd.base q.1 := by
  rcases ht with ⟨k,hk⟩|⟨k,hk⟩
  · have he := rows_twin hk
    rw [shifted_rows h,List.map_map,List.map_inj_left] at he
    have M : Shape I J k q (inc σ q) := ⟨hk,he _ hq⟩
    exact ⟨M.header x,M.extents⟩
  have he := rows_twin hk
  rw [shifted_rows h,List.map_map,List.map_inj_left] at he
  have M : Shape J I k (inc σ q) q := ⟨hk,he _ hq⟩
  exact ⟨(M.header x).symm,M.extents.symm⟩


variable {L : Plan d} {p : Par} {x : Instc d} {a b : Word d x.t}
  {I J : Part d x.t} {R : D11.Record L p x} {σ : Equiv.Perm ℕ}

open private RowsCx.str_shape RowsCx.Pair.win from CritFPTAS.CA1V2_P22K_FacRows_cx
open private P16.altAgy.W2.block_bounds_of_group from CritFPTAS.CA1V2_P16_alt_agy_W2Decor
open private P7.backward P7.forward from CritFPTAS.CA1V2_P7_Window

/-- Source-side bounds in `RowsCx.Pair` before any use of matching. -/
structure Field (L : Plan d) (p : Par) (x : Instc d) (a b : Word d x.t)
    (R : D11.Record L p x) (σ : Equiv.Perm ℕ) (I : Part d x.t) (q : D4.Inc d) : Prop where
  hr : 1 ≤ p.R
  hg : 2 ≤ L.block.g
  pass : Pass L p x a b R σ
  hI : I ∈ R.parts
  hq : q ∈ D4.rows I.recd

namespace Field
variable (M : Field L p x a b R σ I q)
include M

private theorem rec_mem : R ∈ D11.records L p x a := M.pass.record
private theorem placed : R.parts ∈ D8.placements L p x a := placement_of_records L p x M.rec_mem
private theorem ht : q.1.pos ≤ x.t := (P7.placement_info L p x a M.hr M.hg M.placed M.hI M.hq).2.1

private theorem loc : CoverLocal L x I := coverLocal_of_placement L p x a M.hr M.hg M.placed M.hI
private theorem g1 : 1 ≤ L.block.g := le_trans (by decide : 1 ≤ 2) M.hg

private theorem bounds : I.recd.base.term.s ≤ I.recd.base.last ∧
    (∀ z ∈ I.recd.base.str, I.recd.base.first ≤ z.s ∧ z.e ≤ I.recd.base.last) ∧
    P16.altAgy.W2.InPad L I := by
  obtain ⟨z,hz,hzc⟩ := List.mem_map.mp ((P21.Occurrence.placed_map L p x a).symm ▸ M.placed :
    R.parts ∈ (P21.Occurrence.placed L p x a).map Prod.snd)
  have hpl : (z.1,R.parts) ∈ P21.Occurrence.placed L p x a := by rw [← hzc]; exact hz
  obtain ⟨⟨hidx,hsp⟩,hcomp⟩ := (P21.Occurrence.placed_mem L p x a).mp hpl
  obtain ⟨hc,_⟩ := hcomp.resolve_left (List.ne_nil_of_mem M.hI)
  let P := permanents x.P a
  let A := P21.Path.replayAt L p x P z.1
  obtain ⟨bs,hbs,hlay⟩ := P21.Occurrence.layout_of_split (P3.perm_bound x a) hidx hsp
  have hh : I.hist ∈ bs.map (D4.restrictTo L.block.g p.R A) := by
    rw [← hlay]; exact List.mem_map_of_mem M.hI
  obtain ⟨B,hB,hBI⟩ := List.mem_map.mp hh
  obtain ⟨hf,hl,_⟩ := P21.Extraction.shape hc M.hI hBI.symm
  have hA : A ∈ P3.layer L p x a (rounds L p x P) := P21.Slice.final_mem hidx
  have hv := (P3.layer_valid p x L a M.hr M.hg hA).1
  obtain ⟨_,hw,ht⟩ := P16.altAgy.W2.block_bounds_of_group A A.work []
    (P3.separated hv.gap hv.lohi) hv.lohi
    (fun u hu => (hv.pos u hu).2) (by simp) (by simp) (by simp) hbs B hB
  obtain ⟨hs,he⟩ := RowsCx.str_shape hc M.hI
  refine ⟨?_,?_,P16.altAgy.W2.inPad_of_placed M.hr M.hg hpl M.hI⟩
  · rw [he,← hBI,hl]
    simpa [D4.terminal,D4.restrictTo,D4.Block.work] using ht.2
  · intro y hy
    rw [hs] at hy
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hy
    obtain ⟨it,hit,h⟩ := List.mem_filterMap.mp hu
    have ht : u ∈ SC.Phi.words I.hist.work :=
      List.mem_filterMap.mpr ⟨it,List.dropLast_subset _ hit,h⟩
    rw [← hBI] at ht
    rw [hf,hl]
    exact (hw u ht).2

private theorem gap_le : q.1.pos + D5.stopGap I.recd.base q.1.pos ≤ I.recd.base.last + L.block.g - 1 := by
  have hu := (M.loc.rows q M.hq).2
  simp only [D5.stopGap]
  all_goals
    cases h : (I.recd.base.strPiv.zip (I.recd.base.strPiv.tail ++ [I.recd.base.tmark])).find?
        (fun y => y.1 == q.1.pos) with
    | none => exact hu
    | some y =>
      have hm : y.2 ∈ I.recd.base.marks := by
        have hh := (List.of_mem_zip (List.mem_of_find?_eq_some h)).2
        rcases List.mem_append.mp hh with hh|hh
        · exact mem_insert_of_mem (List.mem_toFinset.mpr (List.tail_subset _ hh))
        · rw [List.mem_singleton.mp hh]; exact mem_insert_self _ _
      have hy := M.bounds.2.2.marks_sub _ hm
      simp only [IRec.pad,padIv,mem_Icc,ell0] at hy
      have hg : L.block.toV1.g = L.block.g := rfl
      simp only [Option.map_some,Option.getD_some]
      omega

private theorem extents_le :
    (D5.extents I.recd.base q.1).1 ≤ q.1.pos - (I.recd.base.first - 1) ∧
    q.1.pos + (D5.extents I.recd.base q.1).2 ≤
      max (I.recd.base.last + L.block.g - 1) (q.1.pos + (q.1.alt.map Prod.fst).getD 0) := by
  have hp := M.loc.rows q M.hq
  have hg := M.g1
  have hgap := M.gap_le
  simp only [D5.extents]
  split
  · cases h : (I.recd.base.strPiv.zip I.recd.base.str).find? (fun y => y.1 == q.1.pos) with
    | none => simp only [Option.map_none,Option.getD_none]; omega
    | some y =>
      have := M.bounds.2.1 y.2 (List.of_mem_zip (List.mem_of_find?_eq_some h)).2
      simp only [Option.map_some,Option.getD_some]
      omega
  · have he : I.recd.base.term.e = I.recd.base.last := rfl
    have := M.loc.term
    omega

/-- Beyond the pad and the cap band, the alternative supplies the remaining
positions via its support and the band of width one around that support. -/
private theorem cover {n : ℕ} (ht : n ≤ x.t) (hl : min (I.recd.base.first-2) (q.1.pos-D11.reach L I.recd q.1) ≤ n)
    (hu : n ≤ max (I.recd.base.last+L.block.g) (max (q.1.pos+(q.1.alt.map Prod.fst).getD 0+1) (q.1.pos+D11.reach L I.recd q.1))) :
    D6.vertex x a n ∈ D11.required L p x a R.parts R.neg := by
  have hp := M.loc.rows q M.hq
  by_cases hs : I.recd.base.first-2 ≤ n ∧ n ≤ I.recd.base.last+L.block.g
  · exact required_window L p x M.g1 M.rec_mem M.hI (by omega) (le_min ht (by omega))
  by_cases hb : q.1.pos-D11.reach L I.recd q.1 ≤ n ∧ n ≤ q.1.pos+D11.reach L I.recd q.1
  · refine mem_union_left _ (mem_image_of_mem _ (mem_union_right _
      (List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨I,M.hI,List.mem_flatMap.mpr
        ⟨q.1,(List.of_mem_zip M.hq).1,mem_toList.mpr ?_⟩⟩))))
    simp only [D11.rowBand,D11.band,mem_Icc]
    omega
  have hg := M.g1
  have hw : n-1 ∈ q.1.suppWin := by
    unfold RowD.suppWin
    cases h : q.1.alt with
    | none => simp only [h,Option.map_none,Option.getD_none] at hu; omega
    | some y =>
      simp only [h,Option.map_some,Option.getD_some] at hu
      apply mem_Icc.mpr
      omega
  have hc : n-1 ∈ D11.core L p x a R.parts R.neg := by
    refine mem_union_left _ (List.mem_toFinset.mpr (List.mem_flatMap.mpr
      ⟨I,M.hI,mem_toList.mpr (mem_union_right _ (mem_inter.mpr
        ⟨mem_union_left _ (mem_union_left _ (mem_union_right _ ?_)),
          mem_range.mpr (by omega)⟩))⟩))
    exact RowsCx.Pair.win (List.of_mem_zip M.hq).1 hw
  refine mem_union_left _ (mem_image_of_mem _ (mem_union_left _ (mem_union_left _
    (mem_biUnion.mpr ⟨n-1,hc,?_⟩))))
  simp only [D11.band,mem_Icc]; omega

private theorem center :
    (inc σ q).1.pos ≤ x.t ∧ Reports.raw x a q.1.pos = Reports.raw x b (inc σ q).1.pos := by
  have hp := M.loc.rows q M.hq
  exact M.pass.clock _ M.ht (M.cover M.ht (by omega) (by omega))

private theorem vertex : D6.vertex x b (inc σ q).1.pos = D6.vertex x a q.1.pos :=
  (congrArg Prod.fst M.center.2).symm

private theorem window (hz : q.1.term = .z4) (h : Rel σ I J) (htw : Twins I J) :
    D5.window L x b J.recd.base (inc σ q).1 = D5.window L x a I.recd.base q.1 := by
  symm
  let r := inc σ q
  have hrho : r.1.rho = q.1.rho := rfl
  have h_ext : D5.extents J.recd.base r.1 = D5.extents I.recd.base q.1 :=
    (relative x h htw M.hq).2
  let R := 2 * (1 + q.1.rho) + L.block.Bbuf + 2
  let u := max ((D5.extents I.recd.base q.1).1 + 1) R
  let v := max ((D5.extents I.recd.base q.1).2 + 1) R
  have hR : R ≤ D11.reach L I.recd q.1 := by
    unfold D11.reach
    rw [hz]
    exact le_trans (by unfold R; omega : R ≤ 2 * (q.1.rho+1) + L.block.Bbuf + 2) (le_max_left ..)
  have hp := M.loc.rows q M.hq
  have hd := M.extents_le
  have hL : min (I.recd.base.first-2) (q.1.pos-D11.reach L I.recd q.1) ≤ q.1.pos-u := by unfold u; omega
  have hU : q.1.pos+v ≤ max (I.recd.base.last+L.block.g) (max (q.1.pos+(q.1.alt.map Prod.fst).getD 0+1) (q.1.pos+D11.reach L I.recd q.1)) := by unfold v; omega
  clear hp hd hR
  have ht := M.ht
  have ht' : r.1.pos ≤ x.t := M.center.1
  have left (n : ℕ) (hn : n ≤ min q.1.pos u) :
      n ≤ r.1.pos ∧ Reports.raw x a (q.1.pos-n) = Reports.raw x b (r.1.pos-n) :=
    raw_bwd x M.pass.liveV M.pass.liveW M.pass.agree ht ht' M.center.2 n
      (fun _ _ _ => M.cover (by omega) (by omega) (by omega)) n le_rfl (by omega)
  have right (n : ℕ) (hn : n ≤ min (x.t-q.1.pos) v) :
      r.1.pos+n ≤ x.t ∧ Reports.raw x a (q.1.pos+n) = Reports.raw x b (r.1.pos+n) :=
    raw_fwd x M.pass.liveV M.pass.liveW M.pass.agree ht' M.center.2 n
      (fun _ _ h => M.cover h (by omega) (by omega)) n le_rfl (by omega)
  clear hL hU
  have heL := left _ le_rfl
  have he := Dictionary.left_edge x b a heL.2
  have he' := right _ le_rfl
  have ht1 := Dictionary.right_edge x b a he'.2
  have hu : min q.1.pos u = min r.1.pos u := by omega
  have hv : min (x.t-q.1.pos) v = min (x.t-r.1.pos) v := by omega
  have h0 : (q.1.pos-u == 0) = (r.1.pos-u == 0) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq]; omega
  have h1 : (min x.t (q.1.pos+v) == x.t) = (min x.t (r.1.pos+v) == x.t) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq]; omega
  have hl : SCShort.bbSeg (D6.vertex x a) q.1.pos (q.1.pos-u) =
      SCShort.bbSeg (D6.vertex x b) r.1.pos (r.1.pos-u) := by
    rw [P7.backward,P7.backward,← hu,List.map_inj_left]
    exact fun n hn => congrArg Prod.fst (left n (Nat.le_of_lt_succ (List.mem_range.mp hn))).2
  have hr : SCShort.bbSeg (D6.vertex x a) q.1.pos (min x.t (q.1.pos+v)) =
      SCShort.bbSeg (D6.vertex x b) r.1.pos (min x.t (r.1.pos+v)) := by
    rw [P7.forward x _ _ _ ht,P7.forward x _ _ _ ht',← hv,List.map_inj_left]
    exact fun n hn => congrArg Prod.fst (right n (Nat.le_of_lt_succ (List.mem_range.mp hn))).2
  change D5.window L x a I.recd.base q.1 = D5.window L x b J.recd.base r.1
  simp only [D5.window,h_ext,hrho]
  unfold u R at h0 hl
  unfold v R at h1 hr
  unfold D6.vertex at hl hr
  rw [h0,h1,hl,hr]

end Field

/-- Each receipt remembers the anchor of a shift. -/
private theorem emitted {c : D11.Parts x} (hc : c ∈ D8.placements L p x a)
    (hI : I ∈ c) : I.receive = D4.receipts I.recd ∧
      I.depends = D4.depends L.block x.t I.recd := by
  classical
  have hcomp := of_decide_eq_true (List.mem_filter.mp hc).2
  have hd := (hcomp.resolve_left (List.ne_nil_of_mem hI)).1
  obtain ⟨fs,_,h⟩ := List.mem_flatMap.mp hd
  obtain ⟨wired,_,he⟩ := List.mem_filterMap.mp h
  dsimp only at he
  split at he
  · rw [← Option.some.inj he] at hI
    obtain ⟨F,hF,rfl⟩ := List.mem_map.mp hI
    exact ⟨rfl,rfl⟩
  · contradiction

def shiftSite (x : Instc d) (a : Word d x.t) (z : ℕ × ℕ × ℕ) :=
  D6.vertex x a z.2.2.unpair.1

private theorem shift_eq (P : Pass L p x a b R σ) {c : D11.Parts x}
    (hc : c ∈ D8.placements L p x b) (hI : I ∈ R.parts) (hJ : J ∈ c) (h : Rel σ I J) :
    J.receive.map (shiftSite x b) = I.receive.map (shiftSite x a) := by
  have hi := emitted (placement_of_records L p x P.record) hI
  have hj := emitted hc hJ
  rw [hi.1,hj.1,D4.receipts,D4.receipts,shifted_rows h,List.filterMap_map,
    List.map_filterMap,List.map_filterMap]
  apply List.filterMap_congr rfl
  intro q hq
  cases hd : q.1.decl with
  | none => simp [inc,row,hd]
  | some n =>
    cases hw : q.1.wit with
    | none => simp [inc,row,hd,hw]
    | some k =>
      have hv : D6.vertex x b (σ k.unpair.1) = D6.vertex x a k.unpair.1 := by
        by_cases ht : k.unpair.1 ≤ x.t
        · have hrec : (q.2.rid,n,k) ∈ D4.receipts I.recd := by
            exact List.mem_filterMap.mpr ⟨q,hq,by simp [hd,hw]⟩
          have hm : k.unpair.1 ∈ I.depends := by
            rw [hi.2]
            refine mem_inter.mpr ⟨mem_union_left _ (mem_union_right _ ?_),mem_range.mpr (by omega)⟩
            exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,hrec,rfl⟩)
          have hs : D6.vertex x a k.unpair.1 ∈ D11.required L p x a R.parts R.neg := by
            apply Contour.core_mem p x L a R.parts R.neg _ ht
            exact mem_union_left _ (List.mem_toFinset.mpr (List.mem_flatMap.mpr
              ⟨I,hI,mem_toList.mpr (mem_union_left _ hm)⟩))
          exact (congrArg Prod.fst (P.clock _ ht hs).2).symm
        rw [P.outside _ (by omega)]
        simp only [D6.vertex,SCB25.bareVtx,dif_neg ht]
      simp [inc,row,hd,hw,shiftSite,paired,Nat.unpair_pair,hv]

def siteOwners (x : Instc d) (a : Word d x.t) (u : x.V) (I : Part d x.t) :=
  if D6.vertex x a I.recd.base.tmark == u then [owner I] else []

def siteRows (x : Instc d) (a : Word d x.t) (u : x.V) (I : Part d x.t) :=
  (D4.rows I.recd).filterMap fun q =>
    if D6.vertex x a q.1.pos = u then
      some (D5.header x I.recd q ++ D11.termBits q.1.term)
    else none

def siteReads (L : Plan d) (x : Instc d) (a : Word d x.t) (u : x.V) (I : Part d x.t) :=
  (((D4.rows I.recd).filterMap fun q =>
    if q.1.term = .z4 then
      some (D5.address x I.recd q (D5.window L x a I.recd.base q.1) [])
    else none).map (Dictionary.readLabel x a)).filter fun z => z.1 == u

variable (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
variable (P : Pass L p x a b R σ) (u : x.V)
include hr hg P

private theorem siteOwners_eq (hI : I ∈ R.parts) (h : Rel σ I J) (ht : Twins I J) :
    siteOwners x b u J = siteOwners x a u I := by
  have hi := CX.mark_le hr hg (placement_of_records L p x P.record) hI
  have hv : D6.vertex x b J.recd.base.tmark = D6.vertex x a I.recd.base.tmark := by
    rw [h.recEq]
    exact (congrArg Prod.fst (P.clock _ hi (CX.owner_required hr hg P.record hI)).2).symm
  simp only [siteOwners,hv,owner_eq h ht]

private theorem siteRows_eq (hI : I ∈ R.parts) (h : Rel σ I J) (ht : Twins I J) :
    siteRows x b u J = siteRows x a u I := by
  rw [siteRows,siteRows,shifted_rows h,List.filterMap_map]
  apply List.filterMap_congr rfl
  intro q hq
  have M : Field L p x a b R σ I q := ⟨hr,hg,P,hI,hq⟩
  have term : (inc σ q).1.term = q.1.term := rfl
  simp only [Function.comp_apply,M.vertex,(relative x h ht hq).1,term]

private theorem siteReads_eq (hI : I ∈ R.parts) (h : Rel σ I J) (ht : Twins I J) :
    siteReads L x b u J = siteReads L x a u I := by
  unfold siteReads
  congr 1
  rw [shifted_rows h,List.filterMap_map,List.map_filterMap,List.map_filterMap]
  apply List.filterMap_congr rfl
  intro q hq
  have M : Field L p x a b R σ I q := ⟨hr,hg,P,hI,hq⟩
  have term : (inc σ q).1.term = q.1.term := rfl
  by_cases hz : q.1.term = .z4
  · simp only [Function.comp_apply,term,if_pos hz,Option.map_some,Dictionary.readLabel,
      D5.address,M.vertex,(relative x h ht hq).1,M.window hz h ht]
  simp only [Function.comp_apply,term,if_neg hz,Option.map_none]

omit hr hg P

/-- The order of parts is irrelevant at a single vertex. A nonempty
contribution at that vertex pins its source to a unique pad. -/
private theorem perm_eq {α β : Type} {xs ys : List α} (H : List.Perm xs ys)
    (f : α → List β) (W : ∀ i ∈ ys, f i ≠ [] → ∀ j ∈ ys, f j ≠ [] → i = j) :
    xs.flatMap f = ys.flatMap f := by
  induction H with
  | nil => rfl
  | cons i _ ih =>
    rw [List.flatMap_cons,List.flatMap_cons,
      ih (fun j hj hj' k hk => W j (List.mem_cons_of_mem _ hj) hj' k (List.mem_cons_of_mem _ hk))]
  | swap i j zs =>
    by_cases hi : f i = []
    · simp [hi]
    by_cases hj : f j = []
    · simp [hj]
    rw [W i (by simp) hi j (by simp) hj]
  | trans _ H ih1 ih2 =>
    exact (ih1 fun i hi hi' j hj => W i (H.mem_iff.mp hi) hi' j (H.mem_iff.mp hj)).trans (ih2 W)

private theorem flat_eq {α β : Type} {rel : α → α → Prop} {xs ys : List α}
    (H : List.Forall₂ rel xs ys) (f g : α → List β)
    (he : ∀ i ∈ xs, ∀ j ∈ ys, rel i j → g j = f i) : ys.flatMap g = xs.flatMap f := by
  induction H with
  | nil => rfl
  | cons h _ ih =>
    rw [List.flatMap_cons,List.flatMap_cons,he _ List.mem_cons_self _ List.mem_cons_self h,
      ih (fun i hi j hj => he i (List.mem_cons_of_mem _ hi) j (List.mem_cons_of_mem _ hj))]

variable {c : D11.Parts x} (hc : c ∈ D8.placements L p x b)
    (H : Matches σ R.parts c)

def AtPad (L : Plan d) (x : Instc d) (b : Word d x.t) (u : x.V) (J : Part d x.t) :=
  ∃ i ∈ J.recd.base.pad L.block.toV1, i ≤ x.t ∧ D6.vertex x b i = u

include hc in
private theorem unique_pad (hb : x.P.live b) (hi : I ∈ c) (hu : AtPad L x b u I)
    (hj : J ∈ c) (hv : AtPad L x b u J) : I = J := by
  obtain ⟨i,hi',ht,he⟩ := hu
  obtain ⟨j,hj',ht',he'⟩ := hv
  have e := Reports.simple x b hb i j ht ht' (he.trans he'.symm)
  subst j
  have hd := (P7.valid_of_placement L p x b hc (List.ne_nil_of_mem hi)).2.2.1
  obtain ⟨z,rfl⟩ := List.mem_iff_get.mp hi
  obtain ⟨y,rfl⟩ := List.mem_iff_get.mp hj
  by_cases h : z = y
  · rw [h]
  exact (Finset.disjoint_left.mp (hd z (mem_univ _) y (mem_univ _) h) hi' hj').elim

include hc H P in
private theorem atSite_eq {β : Type} (f g : Part d x.t → List β)
    (he : ∀ i ∈ R.parts, ∀ j ∈ c, Rel σ i j → g j = f i)
    (hs : ∀ j ∈ c, g j ≠ [] → AtPad L x b u j) : c.flatMap g = R.parts.flatMap f := by
  obtain ⟨ys,hperm,hfor⟩ := H
  have he' := flat_eq hfor f g (fun i hi j hj => he i hi j (hperm.mem_iff.mp hj))
  have hp := perm_eq hperm g (fun i hi hi' j hj hj' =>
    unique_pad u hc P.liveW hi (hs i hi hi') hj (hs j hj hj'))
  exact hp.symm.trans he'

open private CX.in_pad from CritFPTAS.CA1V2_P22K_A1_3t_cx

include hr hg hc

private theorem siteOwners_pad (hJ : J ∈ c) (hs : siteOwners x b u J ≠ []) : AtPad L x b u J := by
  refine ⟨J.recd.base.tmark,(CX.in_pad hr hg hc hJ).marks_sub _ (mem_insert_self _ _),
    CX.mark_le hr hg hc hJ,?_⟩
  simpa [siteOwners] using hs

private theorem pos_pad (hJ : J ∈ c) (hq : q ∈ D4.rows J.recd)
    (hu : D6.vertex x b q.1.pos = u) : AtPad L x b u J :=
  ⟨q.1.pos,(CX.in_pad hr hg hc hJ).pos_sub _ (List.of_mem_zip hq).1,
    (P7.placement_info L p x b hr hg hc hJ hq).2.1,hu⟩

private theorem siteRows_pad (hJ : J ∈ c) (hs : siteRows x b u J ≠ []) : AtPad L x b u J := by
  obtain ⟨z,hz⟩ := List.exists_mem_of_ne_nil _ hs
  obtain ⟨q,hq,he⟩ := List.mem_filterMap.mp hz
  split at he
  · exact pos_pad hr hg u hc hJ hq (by assumption)
  contradiction

private theorem siteReads_pad (hJ : J ∈ c) (hs : siteReads L x b u J ≠ []) : AtPad L x b u J := by
  obtain ⟨z,hz⟩ := List.exists_mem_of_ne_nil _ hs
  obtain ⟨hz,hu⟩ := List.mem_filter.mp hz
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
  obtain ⟨q,hq,he⟩ := List.mem_filterMap.mp hy
  split at he
  · cases he
    exact pos_pad hr hg u hc hJ hq (eq_of_beq hu)
  contradiction

omit hr hg hc

include hc H P in
private theorem shift_length :
    ((c.flatMap Part.receive).filter fun z => D6.vertex x b z.2.2.unpair.1 == u).length =
      ((R.parts.flatMap Part.receive).filter fun z => D6.vertex x a z.2.2.unpair.1 == u).length := by
  have aux (xs : D11.Parts x) (w : Word d x.t) :
      ((xs.flatMap Part.receive).filter fun z => D6.vertex x w z.2.2.unpair.1 == u).length =
      ((xs.flatMap fun I => I.receive.map (shiftSite x w)).filter fun z => z == u).length := by
    rw [← List.map_flatMap,List.filter_map,List.length_map]
    rfl
  rw [aux c b,aux R.parts a]
  obtain ⟨ys,hperm,hfor⟩ := H
  have he := flat_eq hfor (fun I => I.receive.map (shiftSite x a))
    (fun J => J.receive.map (shiftSite x b)) (fun I hI J hJ =>
      shift_eq P hc hI (hperm.mem_iff.mp hJ))
  rw [← he]
  exact ((hperm.symm.flatMap_right _).filter _).length_eq

private theorem owner_list (c : D11.Parts x) :
    c.flatMap (siteOwners x a u) =
      (c.filter fun I => D6.vertex x a I.recd.base.tmark == u).map owner := by
  induction c with
  | nil => rfl
  | cons i c ih =>
    simp only [List.flatMap_cons,ih,siteOwners,List.filter_cons]
    split <;> simp

private theorem details (xs : D11.Parts x) (w : Word d x.t) :
    D11.details x w xs u =
      D5.fields [(xs.flatMap (siteOwners x w u)).length,(xs.flatMap (siteRows x w u)).length,
        ((xs.flatMap Part.receive).filter fun z => D6.vertex x w z.2.2.unpair.1 == u).length] ++
      (xs.flatMap (siteOwners x w u)).flatten ++
      (xs.flatMap (siteRows x w u)).flatMap fun z => D5.tally z.length ++ z := by
  rw [owner_list,List.length_map]
  rfl

end Data

open _root_.CritFPTAS.CA1V2J.P22.K.A1.P2.Transit.Data in
/-- All per-vertex address data of a transported record agree. In
particular the relative order of reads at each site is preserved. -/
theorem data_proof {d : ℕ} {L : Plan d} {p : Par} {x : Instc d} {v w : Word d x.t}
    {q : D11.Record L p x} {σ : Equiv.Perm ℕ} {c : D11.Parts x}
    (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) (P : Pass L p x v w q σ)
    (hc : c ∈ recorded L p x w) (M : Matches σ q.parts c)
    (jt : ∀ ⦃I⦄, I ∈ q.parts → ∀ ⦃J⦄, J ∈ c → Rel σ I J →
      ((∃ k, JetTwin k I J) ∨ (∃ k, JetTwin k J I))) (u : x.V) :
    D11.details x w c u = D11.details x v q.parts u ∧
    (((D11.baseReads L x w c).map (Dictionary.readLabel x w)).filter fun a => a.1 == u) =
      (((D11.baseReads L x v q.parts).map (Dictionary.readLabel x v)).filter fun a => a.1 == u) := by
  have hpl : c ∈ D8.placements L p x w := (List.mem_filter.mp hc).1
  constructor
  · have os := atSite_eq P u hpl M (siteOwners x v u) (siteOwners x w u)
      (fun I hI J hJ h => siteOwners_eq hr hg P u hI h (jt hI hJ h))
      (fun _ => siteOwners_pad hr hg u hpl)
    have rs := atSite_eq P u hpl M (siteRows x v u) (siteRows x w u)
      (fun I hI J hJ h => siteRows_eq hr hg P u hI h (jt hI hJ h))
      (fun _ => siteRows_pad hr hg u hpl)
    rw [details u c w,details u q.parts v,os,rs,shift_length P u hpl M]
  simp only [D11.baseReads,List.map_flatMap,List.filter_flatMap]
  exact atSite_eq P u hpl M (siteReads L x v u) (siteReads L x w u)
    (fun I hI J hJ h => siteReads_eq hr hg P u hI h (jt hI hJ h))
    (fun _ => siteReads_pad hr hg u hpl)

#print axioms data_proof
end CritFPTAS.CA1V2J.P22.K.A1.P2.Transit
end
