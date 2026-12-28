import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P22K_A1_2_Local
import CritFPTAS.CA1V2_P22_alt_agy
import CritFPTAS.CA1V2_P7_Ordinary
import CritFPTAS.CA1V2_P23_Window

/-!
# CA-1 v2, P22K. Row factors of jet twins

See packets.md:94–100, words.md:142, projection.md:68–75 and shortening.md:143.

The two records match the same report. A pair of incidences at a common list
index therefore has a shifted position and a common physical pivot. Transport
the observed walk from that pivot using the support of the row, then recover
its physical D6 representation. Only the relevant prefix of the slot chain
agrees. The K4 argument below restricts every use of the chain to that prefix.

For ordinary terms the P22 cap lemmas transfer just the comparisons selected by
the term. For a Z4 term the local window determines the candidate vertices and
the dictionary's change claim detects intersection with the entire path.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P22.K.A1.P2.RowsCx
open Finset AH AH.N ReadoutAsm CA2 SC.Phi SC.Words SC.Phi.N.lemmaB_inj_aux
set_option maxHeartbeats 1100000
set_option maxRecDepth 4096
variable {d : ℕ} {L : Plan d} {p : Par} {x : Instc d} {a b : Word d x.t}
  {I J : CA2.Part d x.t} {k : ℕ} {q r : D4.Inc d}

open private P16.altAgy.W2.block_bounds_of_group from CritFPTAS.CA1V2_P16_alt_agy_W2Decor
open private P5.in_product from CritFPTAS.CA1V2_P5
open private P7.named_position P7.success_trace from CritFPTAS.CA1V2_P7_Window

def core (q : D4.Inc d) : D4.Inc d := (rowCore q.1, rxCore q.2)
def shift (k : ℕ) (q : D4.Inc d) : D4.Inc d := (rowShift k q.1, rxShift k q.2)

/-- Data shared by corresponding incidences before checking their D6 indices. -/
structure Pair (L : Plan d) (p : Par) (x : Instc d) (a b : Word d x.t)
    (I J : CA2.Part d x.t) (k : ℕ) (q r : D4.Inc d) where
  hr : 1 ≤ p.R
  hg : 2 ≤ L.block.g
  ha : x.P.live a
  hb : x.P.live b
  recA : D11.Record L p x
  recB : D11.Record L p x
  ctx : D11.Context x
  code : D10.Code d
  hm : recA ∈ D11.matching L p x a ctx code
  hn : recB ∈ D11.matching L p x b ctx code
  hI : I ∈ recA.parts
  hJ : J ∈ recB.parts
  hk : Anchored x a b I k
  twin : JetTwin k I J
  hq : q ∈ D4.rows I.recd
  hrw : r ∈ D4.rows J.recd
  eq : core r = core (shift k q)

theorem rows_twin (ht : JetTwin k I J) :
    (D4.rows J.recd).map core = (D4.rows I.recd).map (core ∘ shift k) := by
  change (D4.rows J.recd).map (fun z => (rowCore z.1,rxCore z.2)) = _
  rw [← rows_core,ht.recd,rows_core,rows_shift,List.map_map]
  rfl

private theorem str_shape {c : List (CA2.Part d x.t)}
    (hc : c ∈ D4.decorate L p x a (c.map CA2.Part.hist)) (hi : I ∈ c) :
    I.recd.base.str = (D4.stretch I.hist).map WWord.toRec ∧
      I.recd.base.term.s = (D4.terminal I.hist).lo := by
  obtain ⟨fs,hfs,hw⟩ := List.mem_flatMap.mp hc
  obtain ⟨wired,hwire,hm⟩ := List.mem_filterMap.mp hw
  dsimp only at hm
  split at hm
  · cases hm
    obtain ⟨G,hG,rfl⟩ := List.mem_map.mp hi
    obtain ⟨F,hF,hG⟩ := P5.in_product hwire hG
    obtain ⟨v,_,hF⟩ := P5.in_product hfs hF
    obtain ⟨qs,_,rfl⟩ := List.mem_map.mp hG
    obtain ⟨slot,_,h⟩ := List.mem_flatMap.mp hF
    obtain ⟨front,_,h⟩ := List.mem_flatMap.mp h
    obtain ⟨back,_,rfl⟩ := List.mem_map.mp h
    refine ⟨rfl,?_⟩
    change (D4.termRec p.R v.src (D4.terminal v)).s = (D4.terminal v).lo
    cases D4.terminal v <;> rfl
  · contradiction

namespace Pair
variable (M : Pair L p x a b I J k q r)
include M

theorem rec_mem : M.recA ∈ D11.records L p x a := records_of_matching L p x M.hm
theorem placed : M.recA.parts ∈ D8.placements L p x a := placement_of_records L p x M.rec_mem
theorem ag : Dictionary.Agrees x b a (D11.required L p x a M.recA.parts M.recA.neg) :=
  agrees_pair L p x M.ha M.hm M.hn
theorem verdict : Dictionary.verdict L p x b a M.recA ≠ 0 := by
  have e := Dictionary.same_of_matching L p x b a M.hb M.ha _ _ _ _ M.hn M.hm
  have h1 : Dictionary.verdict L p x b a M.recA = 1 := Dictionary.Same.resolve L p x b a e
  exact h1.trans_ne one_ne_zero

theorem loc : CoverLocal L x I := coverLocal_of_placement L p x a M.hr M.hg M.placed M.hI
theorem g1 : 1 ≤ L.block.g := le_trans (by decide : 1 ≤ 2) M.hg

theorem bounds : I.recd.base.term.s ≤ I.recd.base.last ∧
    (∀ z ∈ I.recd.base.str, I.recd.base.first ≤ z.s ∧ z.e ≤ I.recd.base.last) ∧
    P16.altAgy.W2.InPad L I := by
  obtain ⟨z,hz,hzc⟩ := List.mem_map.mp ((P21.Occurrence.placed_map L p x a).symm ▸ M.placed :
    M.recA.parts ∈ (P21.Occurrence.placed L p x a).map Prod.snd)
  have hpl : (z.1,M.recA.parts) ∈ P21.Occurrence.placed L p x a := by rw [← hzc]; exact hz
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
  obtain ⟨hs,he⟩ := str_shape hc M.hI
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

theorem start : J.recd.base.term.s = I.recd.base.term.s + k :=
  congrArg (fun y => y.base.term.s) M.twin.recd
theorem finish : J.recd.base.term.e = I.recd.base.term.e + k :=
  congrArg (fun y => y.base.term.e) M.twin.recd
theorem span : J.recd.base.term.span = I.recd.base.term.span := by
  rw [Rec.span,Rec.span,M.start,M.finish]; omega
theorem pos : r.1.pos = q.1.pos + k := congrArg (fun y => y.1.pos) M.eq
theorem slot : r.1.slot = q.1.slot := congrArg (fun y => y.1.slot) M.eq
theorem ch : r.1.ch = q.1.ch := congrArg (fun y => y.1.ch) M.eq
theorem alt : r.1.alt = q.1.alt := congrArg (fun y => y.1.alt) M.eq
theorem term : r.1.term = q.1.term := congrArg (fun y => y.1.term) M.eq
theorem rho : r.1.rho = q.1.rho := congrArg (fun y => y.1.rho) M.eq
theorem traj : r.1.traj = q.1.traj := congrArg (fun y => y.1.traj) M.eq
theorem legs : r.1.legs = q.1.legs := congrArg (fun y => y.1.legs) M.eq
theorem phase : r.1.phase = q.1.phase := congrArg (fun y => y.1.phase) M.eq
theorem matIO : r.1.matIO = q.1.matIO := congrArg (fun y => y.1.matIO) M.eq
theorem site : r.1.site = q.1.site := congrArg (fun y => y.1.site) M.eq
theorem nm : r.2.nm = q.2.nm.map (nameShift k) := congrArg (fun y => y.2.nm) M.eq
theorem role : P7.roleField r = P7.roleField q := by
  simp only [P7.roleField,M.nm,Option.map_map]; rfl
theorem ht : q.1.pos ≤ x.t := (P7.placement_info L p x a M.hr M.hg M.placed M.hI M.hq).2.1

theorem raw {n : ℕ} (hl : I.recd.base.first - 2 ≤ n)
    (hu : n ≤ I.recd.base.last + L.block.g) (ht : n ≤ x.t) :
    n+k ≤ x.t ∧ Reports.raw x a n = Reports.raw x b (n+k) :=
  window_raw L p x M.g1 M.ha M.hb M.hm M.hn M.hI M.hk (by unfold lo; omega)
    (le_min ht (by omega))

theorem center : r.1.pos ≤ x.t ∧ Reports.raw x a q.1.pos = Reports.raw x b r.1.pos := by
  rw [M.pos]
  obtain ⟨h1,h2⟩ := M.loc.rows q M.hq
  exact M.raw (by omega) (by omega) M.ht

theorem vertex : D6.vertex x a q.1.pos = D6.vertex x b r.1.pos :=
  congrArg Prod.fst M.center.2

theorem chron : slotChron a q.1.pos = slotChron b r.1.pos := by
  have h := congrArg (fun y => y.2.2) M.center.2
  have e := Dictionary.right_edge x b a M.center.2
  by_cases hq : q.1.pos < x.t
  · simp only [Reports.raw,dif_pos hq,dif_pos (e.mp hq),Option.some.injEq] at h
    simp only [slotChron,letterAt,dif_pos hq,dif_pos (e.mp hq),h]
  · simp only [slotChron,dif_neg hq,dif_neg (mt e.mpr hq)]

theorem successor : D8.successor x a q.1 = D8.successor x b r.1 := by
  simp only [D8.successor,M.chron,M.slot]

theorem index : (D6.index x I.recd q).isSome = (D6.index x J.recd r).isSome := by
  have hs := M.bounds.1.trans M.loc.last
  have hs' : J.recd.base.term.s ≤ x.t :=
    M.start.le.trans (M.raw (by have := M.loc.term; omega) (by have := M.bounds.1; omega) hs).1
  have hp := M.ht
  have hp' := M.center.1
  have hd : r.1.pos - J.recd.base.term.s = q.1.pos - I.recd.base.term.s := by
    rw [M.pos,M.start]; omega
  unfold D6.index
  simp only [M.slot,M.nm,M.span,hd]
  cases q.1.slot <;> cases q.2.nm <;>
    simp [D6.atFin,show I.recd.base.term.s < x.t+1 by omega,
      show J.recd.base.term.s < x.t+1 by omega,show q.1.pos < x.t+1 by omega,
      show r.1.pos < x.t+1 by omega,nameShift] <;> split_ifs <;> rfl

omit M in
private theorem beq_add (u v k : ℕ) : (u + k == v + k) = (u == v) := by
  by_cases h : u = v <;> simp [h]

theorem gap : D5.stopGap J.recd.base r.1.pos = D5.stopGap I.recd.base q.1.pos := by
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

theorem extents : D5.extents J.recd.base r.1 = D5.extents I.recd.base q.1 := by
  have hs : J.recd.base.strPiv = I.recd.base.strPiv.map (· + k) :=
    congrArg (fun y => y.base.strPiv) M.twin.recd
  have ht : J.recd.base.str = I.recd.base.str.map (shR k) :=
    congrArg (fun y => y.base.str) M.twin.recd
  simp only [D5.extents,M.ch,M.alt,M.gap]
  simp only [hs,ht,M.pos,M.start,M.finish,List.zip_map,List.find?_map]
  simp [Function.comp_def,Option.map_map,beq_add,Nat.add_sub_add_right]

theorem gap_le : q.1.pos + D5.stopGap I.recd.base q.1.pos ≤ I.recd.base.last + L.block.g - 1 := by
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

theorem extents_le :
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

theorem own : D5.own J.recd r = D5.own I.recd q := by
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

theorem header : D5.header x J.recd r = D5.header x I.recd q := by
  have hh : (r.2.nm.map fun n => D4.roleNo n.role).getD 0 =
      (q.2.nm.map fun n => D4.roleNo n.role).getD 0 := M.role
  simp only [D5.header,M.extents,M.gap,M.own,M.ch,M.slot,M.rho,M.alt,hh,D5.output,
    M.legs,M.matIO,M.site,M.phase]

omit M in
private theorem win {ls : List RowD} {u : RowD} (hu : u ∈ ls) :
    u.suppWin ⊆ (ls.map RowD.suppWin).foldr (· ∪ ·) ∅ := by
  induction ls with
  | nil => cases hu
  | cons y ys ih =>
    rcases List.mem_cons.mp hu with rfl|h
    · exact subset_union_left
    · exact (ih h).trans subset_union_right

/-- Beyond the pad and the cap band, the alternative supplies the remaining
positions via its support and the band of width one around that support. -/
private theorem cover {n : ℕ} (ht : n ≤ x.t) (hl : min (I.recd.base.first-2) (q.1.pos-D11.reach L I.recd q.1) ≤ n)
    (hu : n ≤ max (I.recd.base.last+L.block.g) (max (q.1.pos+(q.1.alt.map Prod.fst).getD 0+1) (q.1.pos+D11.reach L I.recd q.1))) :
    D6.vertex x a n ∈ D11.required L p x a M.recA.parts M.recA.neg := by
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
  have hc : n-1 ∈ D11.core L p x a M.recA.parts M.recA.neg := by
    refine mem_union_left _ (List.mem_toFinset.mpr (List.mem_flatMap.mpr
      ⟨I,M.hI,mem_toList.mpr (mem_union_right _ (mem_inter.mpr
        ⟨mem_union_left _ (mem_union_left _ (mem_union_right _ ?_)),
          mem_range.mpr (by omega)⟩))⟩))
    exact win (List.of_mem_zip M.hq).1 hw
  refine mem_union_left _ (mem_image_of_mem _ (mem_union_left _ (mem_union_left _
    (mem_biUnion.mpr ⟨n-1,hc,?_⟩))))
  simp only [D11.band,mem_Icc]; omega

theorem wide {n : ℕ} (ht : n ≤ x.t) (hl : min (I.recd.base.first-2) (q.1.pos-D11.reach L I.recd q.1) ≤ n)
    (hu : n ≤ max (I.recd.base.last+L.block.g) (max (q.1.pos+(q.1.alt.map Prod.fst).getD 0+1) (q.1.pos+D11.reach L I.recd q.1))) :
    n+k ≤ x.t ∧ Reports.raw x a n = Reports.raw x b (n+k) := by
  have hp := M.ht
  have hp' := M.center.1
  have ep := M.pos
  by_cases h : n ≤ q.1.pos
  · have e := raw_bwd x M.ha M.hb M.ag hp hp' M.center.2 (q.1.pos-n)
      (fun m hm ht => M.cover (by omega) (by omega) (by omega)) (q.1.pos-n) le_rfl (by omega)
    rw [show q.1.pos-(q.1.pos-n) = n by omega,show r.1.pos-(q.1.pos-n) = n+k by omega] at e
    exact ⟨by omega,e.2⟩
  · have e := raw_fwd x M.ha M.hb M.ag hp' M.center.2 (n-q.1.pos)
      (fun m hm ht => M.cover ht (by omega) (by omega)) (n-q.1.pos) le_rfl (by omega)
    rwa [show q.1.pos+(n-q.1.pos) = n by omega,show r.1.pos+(n-q.1.pos) = n+k by omega] at e

theorem path {n : ℕ} (hl : I.recd.base.first-2 ≤ n) (hu : n ≤ max (I.recd.base.last+L.block.g) (q.1.pos+(q.1.alt.map Prod.fst).getD 0+1)) :
    D6.vertex x a n = D6.vertex x b (n+k) := by
  by_cases ht : n ≤ x.t
  · exact congrArg Prod.fst (M.wide ht (by omega) (by omega)).2
  · simp only [D6.vertex,SCB25.bareVtx,dif_neg ht,dif_neg (show ¬n+k ≤ x.t by omega)]

theorem bareA : (x.P.bareRun a).isSome := ((SC.KID.bare_path_simple x.P a).1 M.ha)
theorem bareB : (x.P.bareRun b).isSome := ((SC.KID.bare_path_simple x.P b).1 M.hb)

theorem neighbors {n : ℕ} (hl : I.recd.base.first-2 ≤ n) (hu : n ≤ I.recd.base.last+L.block.g-1) (ht : n ≤ x.t) :
    P7.Neighbors x a b n (n+k) := by
  obtain ⟨ht',hr⟩ := M.raw hl (by have := M.g1; omega) ht
  refine ⟨congrArg (fun y => y.2.1) hr,congrArg Prod.fst hr,?_⟩
  have h := Dictionary.right_edge x b a hr
  by_cases hn : n < x.t
  · rw [P7.success_trace x a M.bareA _ hn,P7.success_trace x b M.bareB _ (h.mp hn),
      show (n+k).succ = n.succ+k by omega]
    exact congrArg some (M.path (by omega) (by have := M.g1; omega))
  · simp [trace,show ¬ n+1 ≤ x.t by omega,show ¬ n+k+1 ≤ x.t by omega]

theorem near : P7.Neighbors x a b q.1.pos r.1.pos := by
  rw [M.pos]
  have h := M.loc.rows q M.hq
  exact M.neighbors (by omega) h.2 M.ht

theorem align (i j : D6.Index d x.t)
    (hi : D6.index x I.recd q = some i) (hj : D6.index x J.recd r = some j)
    (hn : q.2.nm.isSome) :
    P7.Aligned x ⟨a,I.recd,q,i⟩ ⟨b,J.recd,r,j⟩ := by
  obtain ⟨h1,h2,_⟩ := P7.named_position L p x M.hr M.hg a M.placed M.hI M.hq hn
  have hf := M.loc.term
  have hg := M.g1
  have he : I.recd.base.term.e = I.recd.base.last := rfl
  have ht := M.loc.last
  have hs := M.start
  have he' := M.finish
  have ep := M.pos
  have hb : J.recd.base.term.e ≤ x.t := (coverLocal_of_placement L p x b M.hr M.hg
    (placement_of_records L p x (records_of_matching L p x M.hn)) M.hJ).last
  have hn' : r.2.nm.isSome := by rw [M.nm,Option.isSome_map]; exact hn
  have hle : J.recd.base.term.s ≤ J.recd.base.term.e := by omega
  refine ⟨?_,M.bareA,M.bareB,P7.fits _ _ hi hn (h1.trans h2),P7.fits _ _ hj hn' hle,?_⟩
  · refine ⟨h1,h2,ht,?_,?_,hb,?_,?_,?_⟩
    all_goals simp only [P7.lo,P7.pivot,P7.lastPos]
    all_goals try omega
    intro n hn
    rw [show J.recd.base.term.s + n = I.recd.base.term.s+n+k by omega]
    exact M.path (by omega) (by omega)
  · simp only [P7.Pins,P7.lo,P7.lastPos,hs,he']
    exact ⟨(M.neighbors (by omega) (by omega) (by omega)).prev,
      (M.neighbors (by omega) (by omega) (by omega)).next⟩

end Pair

/-! ## Clipping the two walks at the ends of the path -/

open private P7.backward P7.forward from CritFPTAS.CA1V2_P7_Window

namespace Pair
variable (M : Pair L p x a b I J k q r)
include M

theorem window (hz : q.1.term = .z4) :
    D5.window L x a I.recd.base q.1 = D5.window L x b J.recd.base r.1 := by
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
  have ht' := M.center.1
  have ep := M.pos
  have left (n : ℕ) (hn : n ≤ min q.1.pos u) :
      Reports.raw x a (q.1.pos-n) = Reports.raw x b (r.1.pos-n) := by
    rw [show r.1.pos-n = q.1.pos-n+k by omega]
    exact (M.wide (by omega) (by omega) (by omega)).2
  have right (n : ℕ) (hn : n ≤ min (x.t-q.1.pos) v) :
      r.1.pos+n ≤ x.t ∧ Reports.raw x a (q.1.pos+n) = Reports.raw x b (r.1.pos+n) := by
    rw [show r.1.pos+n = q.1.pos+n+k by omega]
    exact M.wide (by omega) (by omega) (by omega)
  clear hL hU
  have he := Dictionary.left_edge x b a (left _ le_rfl)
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
    exact fun n hn => congrArg Prod.fst (left n (Nat.le_of_lt_succ (List.mem_range.mp hn)))
  have hr : SCShort.bbSeg (D6.vertex x a) q.1.pos (min x.t (q.1.pos+v)) =
      SCShort.bbSeg (D6.vertex x b) r.1.pos (min x.t (r.1.pos+v)) := by
    rw [P7.forward x _ _ _ ht,P7.forward x _ _ _ ht',← hv,List.map_inj_left]
    exact fun n hn => congrArg Prod.fst (right n (Nat.le_of_lt_succ (List.mem_range.mp hn))).2
  simp only [D5.window,M.extents,M.rho]
  unfold u R at h0 hl
  unfold v R at h1 hr
  unfold D6.vertex at hl hr
  rw [h0,h1,hl,hr]

theorem sameWindow (hz : q.1.term = .z4) (i j : D6.Index d x.t) :
    P7.SameWindow L x ⟨a,I.recd,q,i⟩ ⟨b,J.recd,r,j⟩ := by
  refine ⟨M.vertex,M.header.symm,M.window hz,?_,M.own.symm,M.alt.symm⟩
  simp only [P7.initial,M.role,M.ch,M.slot,M.rho,M.extents,M.gap]

end Pair

/-! ## The shifted D6 index and its physical representation -/

open ConcreteD SCLevels

variable {i j : D6.Index d x.t}

def origin (x : Instc d) (a : Word d x.t) (i : D6.Index d x.t) :=
  ((D6.physical x a i).map Prod.fst).getD i.st

/-- A present index on each side, together with the common physical data.
When the side slot is absent the frame uses the start of the ordinary word. -/
structure Sync (L : Plan d) (p : Par) (x : Instc d) (a b : Word d x.t)
    (I J : CA2.Part d x.t) (k : ℕ) (q r : D4.Inc d) (i j : D6.Index d x.t)
    extends Pair L p x a b I J k q r where
  hi : D6.index x I.recd q = some i
  hj : D6.index x J.recd r = some j
  lab : Option (Fin d)
  left : D6.physical x a i = lab.map (q.1.pos, ·)
  right : D6.physical x b j = lab.map (r.1.pos, ·)
  lower : I.recd.base.first - 2 ≤ origin x a i
  upper : origin x a i ≤ q.1.pos
  moved : origin x b j = origin x a i + k
  cut : D6.cut x a i (D6.physical x a i) = D6.cut x b j (D6.physical x b j)
  weight : D6.weight x a i (D6.physical x a i) = D6.weight x b j (D6.physical x b j)
  short : D6.short x a L i (D6.physical x a i) = D6.short x b L j (D6.physical x b j)
  kind : i.isLeft = j.isLeft
  len : i.isLeft → i.len = I.recd.base.term.span

namespace Pair
variable (M : Pair L p x a b I J k q r)
include M

theorem sync (hi : D6.index x I.recd q = some i) (hj : D6.index x J.recd r = some j) :
    Nonempty (Sync L p x a b I J k q r i j) := by
  let A : D8.Request x := ⟨a,I.recd,q,i⟩
  let B : D8.Request x := ⟨b,J.recd,r,j⟩
  have hp := M.loc.rows q M.hq
  have hroot := P7.Neighbors.same_root x M.near
  by_cases hn : q.2.nm.isSome
  · have hn' : r.2.nm.isSome := by rw [M.nm,Option.isSome_map]; exact hn
    have hal := M.align i j hi hj hn
    obtain ⟨h1,h2,h3⟩ := P7.named_position L p x M.hr M.hg a M.placed M.hI M.hq hn
    have ht := (Dictionary.right_edge x b a M.center.2).mp h3
    have he : P7.sideSlot x A = P7.sideSlot x B := by
      have hs := P7.Neighbors.same_sides x M.near M.bareA M.bareB h3.le ht.le
      simp only [A,B,P7.sideSlot,P7.pivot,M.role,M.slot,hs]
    have ha : D6.physical x a i = (P7.sideSlot x A).map (q.1.pos, ·) :=
      P7.sideSlot_spec x A hi hn h1 h2 h3
    have hb : D6.physical x b j = (P7.sideSlot x A).map (r.1.pos, ·) := by
      rw [he]
      exact P7.sideSlot_spec x B hj hn' hal.leftB hal.rightB ht
    obtain ⟨u,hu,us,ul,_⟩ := P7.ordinary_index x A hi hn
    obtain ⟨v,hv,vs,vl,_⟩ := P7.ordinary_index x B hj hn'
    change i = .inl u at hu
    change j = .inl v at hv
    change u.1.val = I.recd.base.term.s at us
    change v.1.val = J.recd.base.term.s at vs
    change u.2.1.val = I.recd.base.term.span at ul
    change v.2.1.val = J.recd.base.term.span at vl
    have hf := M.loc.term
    have hor : D6.vertex x a I.recd.base.term.s = D6.vertex x b J.recd.base.term.s :=
      hal.inside 0 (h1.trans h2)
    refine ⟨M,hi,hj,P7.sideSlot x A,ha,hb,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · rw [origin,ha,hu,Idx13.st,us]
      cases P7.sideSlot x A <;> simp <;> omega
    · rw [origin,ha,hu,Idx13.st,us]
      cases P7.sideSlot x A <;> simp [h1]
    · rw [origin,origin,ha,hb,hu,hv,Idx13.st,Idx13.st,us,vs,M.pos,M.start]
      cases P7.sideSlot x A <;> rfl
    · rw [ha,hb]
      cases P7.sideSlot x A with
      | none => simp only [Option.map_none,D6.cut,hu,hv,Idx13.st,us,vs,hor]
      | some s =>
        exact P7.same_cut x (a := A) (b := B) (s := s) hu hv M.near (P7.Aligned.comparisons x hal s)
    · rw [ha,hb]
      cases P7.sideSlot x A with
      | none => rfl
      | some s =>
        have ht := P7.side_tree x M.near s
        have hc : ∀ y, D6.comparisons x a i (q.1.pos,s) y = D6.comparisons x b j (r.1.pos,s) y :=
          P7.Aligned.comparisons x hal s
        rw [hu,hv] at hc ⊢
        simp only [Option.map_some,D6.weight,hroot,D6.markSum,ht,hc]
    · rw [ha,hb,hu,hv]
      cases P7.sideSlot x A <;> simp [D6.short,D4.depth,hroot,Idx13.len,ul,vl,M.span]
    · rw [hu,hv]; rfl
    · rw [hu]; exact fun _ => ul
  · have hn0 : q.2.nm = none := by simpa using hn
    have hn1 : r.2.nm = none := by rw [M.nm,hn0]; rfl
    obtain ⟨u,s,hu,us,hs⟩ := P7.directional_index x A hi hn0
    obtain ⟨v,t,hv,vs,ht⟩ := P7.directional_index x B hj hn1
    change i = .inr (u,s) at hu
    change j = .inr (v,t) at hv
    change u.val = q.1.pos at us
    change v.val = r.1.pos at vs
    have hst : s = t := Fin.ext (hs.trans ((congrArg (fun z => z.getD d) M.slot.symm).trans ht.symm))
    subst t
    refine ⟨M,hi,hj,some s,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals simp only [origin,hu,hv,D6.physical,us,vs,Option.map_some,Option.getD_some]
    all_goals first | rfl | exact M.pos | omega | skip
    all_goals
      have hw : D6.weight x a (.inr (u,s)) (some (q.1.pos,s)) =
          D6.weight x b (.inr (v,s)) (some (r.1.pos,s)) := by simp [D6.weight,hroot]
      first | exact hw | simp [D6.cut,hw,D6.tree,M.vertex,hroot]

end Pair

namespace Sync
variable (C : Sync L p x a b I J k q r i j)
include C

theorem org : D6.vertex x a (origin x a i) = D6.vertex x b (origin x b j) := by
  rw [C.moved]
  have := C.toPair.loc.rows q C.hq
  exact C.toPair.path C.lower (by have := C.upper; omega)

theorem pm (s : D6.Status x) :
    D6.promote x a s (D6.physical x a i) = D6.promote x b s (D6.physical x b j) := by
  rw [C.left,C.right]
  cases C.lab <;> simp only [Option.map_none,Option.map_some,D6.promote,C.toPair.near.prev,
    C.toPair.vertex]

theorem R (s : D6.Status x) :
    (D6.actual x a L s).F.R i = (D6.actual x b L s).F.R j :=
  congrArg (SCTransport.rIdx d) C.weight

theorem stat (s : D6.Status x) :
    (D6.actual x a L s).stat i = (D6.actual x b L s).stat j := by
  simp only [D6.actual,D6.represent,C.weight]

theorem sh (s : D6.Status x) :
    (D6.actual x a L s).short i = (D6.actual x b L s).short j := C.short

theorem flat (s : D6.Status x) :
    (D6.actual x a L s).flat i = (D6.actual x b L s).flat j := by
  simp only [RowRep.flat,C.stat,C.sh]

theorem expl (s : D6.Status x) :
    D6.explicitJ x (D6.actual x a L s) i = D6.explicitJ x (D6.actual x b L s) j := by
  have he (w : Word d x.t) (u : D6.Index d x.t) :
      D6.explicitJ x (D6.actual x w L s) u =
        (u.isLeft && (D6.actual x w L s).flat u) := by cases u <;> rfl
  rw [he,he,C.kind,C.flat]

theorem frameV (s : D6.Status x) : D6.vertex x a ((D6.actual x a L s).F.pos i) =
    D6.vertex x b ((D6.actual x b L s).F.pos j) := C.org
theorem frameT (s : D6.Status x) : (D6.actual x a L s).F.T i =
    (D6.actual x b L s).F.T j := C.cut
theorem frameP (s : D6.Status x) : (D6.actual x a L s).F.pm i =
    (D6.actual x b L s).F.pm j := C.pm s
theorem frameY (s : D6.Status x) : (D6.actual x a L s).F.y i =
    (D6.actual x b L s).F.y j := by cases C; rfl

theorem rowS_eq (s : D6.Status x) (n : ℕ) (z : Fin 3) (σ : x.V → Bool) :
    rowS x.P.GS (D6.vertex x a) (D6.actual x a L s).F n (i,z) σ =
    rowS x.P.GS (D6.vertex x b) (D6.actual x b L s).F n (j,z) σ := by
  simp only [rowS,LvRows.apre,C.frameV,C.frameT,C.frameP,C.frameY]

theorem depth (y : D6.Draw x) (n : ℕ) :
    D6.atDepth x a L y i n = D6.atDepth x b L y j n := by
  simp only [D6.atDepth,C.stat,rowT,LvRows.apre,C.frameV,C.frameT,C.frameP,C.frameY,C.left,C.right]
  cases C.lab <;> simp [D6.direct,P7.Neighbors.same_root x C.toPair.near]

theorem ell (s : D6.Status x) (σ : x.V → Bool) :
    ellC (D6.actual x a L s) i σ = ellC (D6.actual x b L s) j σ := by
  have ht (hd : 2 ≤ d) : D6.testAt x a hd (D6.physical x a) s i σ =
      D6.testAt x b hd (D6.physical x b) s j σ := by
    funext n
    have he := C.rowS_eq s n
    change ∀ z σ', rowS x.P.GS (D6.vertex x a) (D6.frame x a (D6.physical x a) s) n (i,z) σ' =
      rowS x.P.GS (D6.vertex x b) (D6.frame x b (D6.physical x b) s) n (j,z) σ' at he
    simp only [D6.testAt,he,C.left,C.right]
    cases C.lab <;> simp [D6.site,C.toPair.vertex,C.toPair.near.prev]
  have hr : (D6.frame x a (D6.physical x a) s).R i =
      (D6.frame x b (D6.physical x b) s).R j := C.R s
  simp only [ellC,D6.actual,D6.represent,D6.first,ht,hr]

theorem first (η : Ω L p x) (g R reach : ℕ) :
    D8.first L p x a η i g R reach = D8.first L p x b η j g R reach := by
  have ht (hd : 2 ≤ d) : D8.retained L p x a η hd i reach =
      D8.retained L p x b η hd j reach := by
    funext n
    simp only [D8.retained,rowS,LvRows.apre,C.frameV,C.frameT,C.frameP,C.left,C.right]
    cases C.lab <;> simp [D6.site,C.toPair.vertex,C.toPair.near.prev]
  simp only [D8.first,ht]

end Sync

/-! ## K4 depends only on chain entries strictly before the gap -/

section Depth
open Probe2Layout SC.Phi.K4 SC.Proj
open private P23.depth_mem from CritFPTAS.CA1V2_P23_Window

theorem k4_agree {n : ℕ} (K : PhiConst2) (hω : 0 ≤ K.omegaK4) (g : ℕ)
    {f f' : ℕ → Fin (n+1)} (h : ∀ k, k+2 ≤ g → f k = f' k) :
    k4a K.Lblk K.Bbuf K.omegaK4 g f = k4a K.Lblk K.Bbuf K.omegaK4 g f' ∧
    ∀ (T : PTree n) (st : Pos n → Prop),
      k4case2 K.Lblk K.bblk K.Bbuf K.omegaK4 g T f st =
      k4case2 K.Lblk K.bblk K.Bbuf K.omegaK4 g T f' st := by
  let a := la K.Lblk (lamK K.omegaK4 g K.Bbuf)
  have hp (i : ℕ) (hi : i ≤ a) : chainPath f i = chainPath f' i := by
    apply List.map_congr_left
    exact fun k hk => h k (P23.depth_mem hω (lt_of_lt_of_le (List.mem_range.mp hk) hi))
  refine ⟨hp a le_rfl,?_⟩
  intro T st
  have hm (k : ℕ) (hk : k ≤ a / K.Lblk) : k*K.Lblk ≤ a :=
    (Nat.mul_le_mul_right K.Lblk hk).trans (Nat.div_mul_le_self _ _)
  have hr : (∃ k ≤ a / K.Lblk, notRegAt K.Lblk K.bblk T f k) ↔
      ∃ k ≤ a / K.Lblk, notRegAt K.Lblk K.bblk T f' k := by
    exact exists_congr fun k => and_congr_right fun hk => by
      simp only [notRegAt,hp _ (hm k hk)]
  have he : (∃ j ≤ a, exitsAt T f j) ↔ ∃ j ≤ a, exitsAt T f' j :=
    exists_congr fun j => and_congr_right fun hj => by simp only [exitsAt,hp j hj]
  have hs : (∃ k ≤ a / K.Lblk, st (chainPath f (k*K.Lblk))) ↔
      ∃ k ≤ a / K.Lblk, st (chainPath f' (k*K.Lblk)) :=
    exists_congr fun k => and_congr_right fun hk => by rw [hp _ (hm k hk)]
  have hor := or_congr hr he
  unfold k4case2
  dsimp only
  by_cases h0 : a = 0
  · rw [if_pos h0,if_pos h0]
  rw [if_neg h0,if_neg h0]
  by_cases h1 : (∃ k ≤ a / K.Lblk, notRegAt K.Lblk K.bblk T f k) ∨ ∃ j ≤ a, exitsAt T f j
  · rw [if_pos h1, if_pos (hor.mp h1)]
  rw [if_neg h1,if_neg (mt hor.mpr h1)]
  by_cases h2 : ∃ k ≤ a / K.Lblk, st (chainPath f (k*K.Lblk))
  · rw [if_pos h2,if_pos (hs.mp h2)]
  rw [if_neg h2,if_neg (mt hs.mpr h2)]

theorem marks_eq (x : Instc d) {D E : D8.SlotD x.V d} (hu : D.u = E.u) (hc : D.c = E.c) :
    D8.marks x D = D8.marks x E := by
  funext pins pm z
  simp only [D8.marks,D8.occEdgeD,D8.zVD,hu,hc]

theorem link_agree (x : Instc d) (K : PhiConst2) (hω : 0 ≤ K.omegaK4)
    (D E : D8.SlotD x.V d) (hu : D.u = E.u) (hc : D.c = E.c)
    (s : D8.Deform d) (pm : D8.Dart x → Bool) (σ : Finset x.V) (g : ℕ)
    (h : ∀ k, k+2 ≤ g → D.J k = E.J k) :
    D8.link x K D s
      (D8.marks x D (D8.terminals x K D s ∪ D8.terminals x K D none) pm) σ g =
    D8.link x K E s
      (D8.marks x E (D8.terminals x K E s ∪ D8.terminals x K E none) pm) σ g := by
  obtain ⟨ha,hcse⟩ := k4_agree K hω g h
  cases s <;> simp only [D8.link,SCShort.z4UOrig,SCShort.z4U,k4U,marks_eq x hu hc,D8.terminals,
    D8.layout,D8.T0D,D8.sigTD,hu,hc,hcse,ha]

theorem heat_agree (x : Instc d) (K : PhiConst2) (hω : 0 ≤ K.omegaK4)
    (D E : D8.SlotD x.V d) (hu : D.u = E.u) (hc : D.c = E.c)
    (s : D8.Deform d) (pins : D8.Mask d) (σ : Finset x.V) (g : Option ℕ) (z : Pos (d-1))
    (h : ∀ t ∈ g, ∀ k, k+2 ≤ t → D.J k = E.J k) :
    D8.heat x K D s pins σ g z = D8.heat x K E s pins σ g z := by
  funext pm
  cases g with
  | none =>
    cases s <;> simp only [D8.heat,SCShort.z4KOrig,SCShort.z4K,marks_eq x hu hc,D8.terminals,
      D8.layout,D8.T0D,D8.sigTD,D8.zVD,hu,hc] <;> rfl
  | some g =>
    obtain ⟨ha,hcse⟩ := k4_agree K hω g (h g rfl)
    cases s <;> simp only [D8.heat,SCShort.z4KOrig,SCShort.z4K,k4C,marks_eq x hu hc,D8.terminals,
      D8.layout,D8.T0D,D8.sigTD,D8.zVD,hu,hc,hcse,ha] <;> rfl

end Depth

/-! ## Transport of the cap comparisons and row values -/

private theorem zero_depth (h : D6.weight x a i (D6.physical x a i) = 1) (s : D6.Status x) :
    (D6.actual x a L s).F.R i = 0 := by
  change SCTransport.rIdx d (D6.weight x a i (D6.physical x a i)) = _
  simp [h, SCTransport.rIdx]

private theorem short_depth (hd : 2 ≤ d) (s : D6.Status x)
    (hs : (D6.actual x a L s).short i)
    (h : D6.weight x a i (D6.physical x a i) ≠ 1) :
    i.isLeft ∧ (D6.actual x a L s).F.R i ≤ D6.shortScale L * (1+i.len) := by
  change D6.short x a L i (D6.physical x a i) = true at hs
  change i.isLeft ∧ SCTransport.rIdx d (D6.weight x a i (D6.physical x a i)) ≤ _
  cases i with
  | inr u => simp [D6.short] at hs
  | inl u =>
    refine ⟨rfl,?_⟩
    cases he : D6.physical x a (.inl u) with
    | none => exact (h (by rw [he]; rfl)).elim
    | some y =>
      rw [he] at h hs
      simp only [D6.short,decide_eq_true_eq] at hs
      apply le_trans _ hs
      cases hr : D4.slotRoot x a y.1 y.2 with
      | none => simp [D6.weight,hr] at h
      | some z =>
        simp only [D6.weight,hr,D4.depth]
        have hp := SCCutsPre.V0c_pos hd x.V x.P.GS x.P.GS_degree_le z
        have hw : SCCutsPre.V0c x.P.GS d z ≤
            min 1 (D6.originalWeight x z + D6.markSum x a (.inl u) y) :=
          le_min (min_le_left _ _) (le_add_of_nonneg_right (D6.markSum_nonneg ..))
        exact Nat.ceil_mono (Real.logb_le_logb_of_le
          (by exact_mod_cast (show 1 < d by omega) : (1:ℝ) < d)
          (one_div_pos.mpr (hp.trans_le hw)) (one_div_le_one_div_of_le hp hw))

namespace Sync
variable (C : Sync L p x a b I J k q r i j)
include C

theorem flat_bound (hd : 2 ≤ d) (s : D6.Status x) (hs : (D6.actual x a L s).flat i) :
    (D6.actual x a L s).F.R i ≤ D6.shortScale L * (1 + I.recd.base.term.span) := by
  by_cases h : D6.weight x a i (D6.physical x a i) = 1
  · rw [zero_depth h s]; exact Nat.zero_le _
  have ht : (D6.actual x a L s).stat i = false := by
    simp only [D6.actual,D6.represent,decide_eq_false h]
  simp only [RowRep.flat,ht,Bool.false_or] at hs
  obtain ⟨hl,he⟩ := short_depth hd s hs h
  rw [C.len hl] at he
  exact he

/-- A missing side slot has weight one, hence zero depth. In that case we can
still evaluate the cap at the row pivot in place of the frame origin. -/
theorem capA (s : D6.Status x) :
    D6.cap x a L (D6.actual x a L s) i =
    Geo3.rhoN4 x.P.GS (D6.vertex x a) ((D6.actual x a L s).F.R i) L.Cm L.Cp x.t q.1.pos := by
  unfold D6.cap
  cases he : C.lab with
  | some z =>
    have hv : (D6.actual x a L s).F.pos i = q.1.pos := by
      change origin x a i = _
      rw [origin,C.left,he]; rfl
    rw [hv]
  | none =>
    have hr := zero_depth (L := L) (i := i) (x := x) (a := a) (by rw [C.left,he]; rfl) s
    rw [hr]
    exact (Nat.eq_zero_of_le_zero (Probe3LEVELS.rhoCap_le ..)).trans
      (Nat.eq_zero_of_le_zero (Probe3LEVELS.rhoCap_le ..)).symm

theorem capB (s : D6.Status x) :
    D6.cap x b L (D6.actual x b L s) j =
    Geo3.rhoN4 x.P.GS (D6.vertex x b) ((D6.actual x b L s).F.R j) L.Cm L.Cp x.t r.1.pos := by
  unfold D6.cap
  cases he : C.lab with
  | some z =>
    have hv : (D6.actual x b L s).F.pos j = r.1.pos := by
      change origin x b j = _
      rw [origin,C.right,he]; rfl
    rw [hv]
  | none =>
    have hr := zero_depth (L := L) (i := j) (x := x) (a := b) (by rw [C.right,he]; rfl) s
    rw [hr]
    exact (Nat.eq_zero_of_le_zero (Probe3LEVELS.rhoCap_le ..)).trans
      (Nat.eq_zero_of_le_zero (Probe3LEVELS.rhoCap_le ..)).symm

theorem cap_flat (hd : 2 ≤ d) (s : D6.Status x) (hf : (D6.actual x a L s).flat i)
    (ht : q.1.term = .shortJ ∨ (D4.short q.1 ∧ q.1.term = .static)) :
    D6.cap x a L (D6.actual x a L s) i = D6.cap x b L (D6.actual x b L s) j := by
  rw [C.capA,C.capB,← C.R]
  apply altAgy.row_cap_eq_of_le_reach L p x b a C.hr C.hg C.hb C.ha C.recA
      C.toPair.rec_mem C.toPair.ag C.toPair.verdict I C.hI q C.hq C.toPair.center.1 C.toPair.vertex
  refine (Probe3LEVELS.rhoCap_le ..).trans ((C.flat_bound hd s hf).trans ?_)
  unfold D11.reach
  rcases ht with h|⟨h1,h2⟩
  · rw [h]; exact le_max_left _ _
  · simp only [h1,h2,decide_true,Bool.and_self,↓reduceIte]
    exact le_max_of_le_right (le_max_right _ _)

theorem positions (s : D6.Status x) (hf : ¬ (D6.actual x a L s).flat i) :
    (D6.actual x a L s).F.pos i = q.1.pos ∧ (D6.actual x b L s).F.pos j = r.1.pos := by
  cases he : C.lab with
  | none =>
    apply False.elim
    apply hf
    simp [RowRep.flat,D6.actual,D6.represent,C.left,he,D6.weight]
  | some z =>
    change origin x a i = _ ∧ origin x b j = _
    rw [origin,origin,C.left,C.right,he]; exact ⟨rfl,rfl⟩

theorem incA (y : D6.Draw x) (n : ℕ) (hn : q.1.term = .n16A n) :
    D6.incrementA x a L y i n = D6.incrementA x b L y j n := by
  simp only [D6.incrementA,← C.flat]
  split
  · rfl
  next hf =>
    obtain ⟨h1,h2⟩ := C.positions y.status hf
    have h := (altAgy.cap_step_iff L p x b a C.hr C.hg C.hb C.ha C.recA
      C.toPair.rec_mem C.toPair.ag C.toPair.verdict I C.hI q C.hq C.toPair.center.1 C.toPair.vertex (n+1) n (.inl hn)).1
    simp only [rowA,Probe3LEVELS.Aval,Probe3LEVELS.Dlev,h1,h2,h,C.R,C.ell,C.rowS_eq]

theorem incE (y : D6.Draw x) (n : ℕ) (hn : q.1.term = .n16E n) :
    D6.incrementE x a L y i n = D6.incrementE x b L y j n := by
  simp only [D6.incrementE,← C.flat]
  split
  · rfl
  next hf =>
    obtain ⟨h1,h2⟩ := C.positions y.status hf
    obtain ⟨hh,hr⟩ := altAgy.cap_step_iff L p x b a C.hr C.hg C.hb C.ha C.recA
      C.toPair.rec_mem C.toPair.ag C.toPair.verdict I C.hI q C.hq C.toPair.center.1 C.toPair.vertex (n+1) n (.inr (.inl hn))
    simp only [Geo3.rhoN4,Probe3LEVELS.rhoCap_le_iff _ _ (Nat.lt_succ_self n)] at hr
    have ht : (Geo3.capFi x.P.GS (D6.vertex x a) L.Cp x.t q.1.pos ≤ (n : ℕ∞) ∧
        (n : ℕ∞) < Geo3.capHi x.P.GS (D6.vertex x a) L.Cm q.1.pos) ↔
        (Geo3.capFi x.P.GS (D6.vertex x b) L.Cp x.t r.1.pos ≤ (n : ℕ∞) ∧
        (n : ℕ∞) < Geo3.capHi x.P.GS (D6.vertex x b) L.Cm r.1.pos) := by
      rw [← not_le,← not_le]
      constructor
      · rintro ⟨h1,h2⟩
        have h3 := mt hh.mpr h2
        exact ⟨(hr.mp (.inr h1)).resolve_left h3,h3⟩
      · rintro ⟨h1,h2⟩
        have h3 := mt hh.mp h2
        exact ⟨(hr.mpr (.inr h1)).resolve_left h3,h3⟩
    simp only [rowE,Probe3LEVELS.Eval,Probe3LEVELS.Dlev,h1,h2,ht,C.R,C.rowS_eq]

theorem chain (c : SCCutsPre.Cut x.V (d-1+1)) {g : ℕ}
    (hg : q.1.pos + g ≤ max (I.recd.base.last + L.block.g)
      (q.1.pos + (q.1.alt.map Prod.fst).getD 0 + 1)) (t : ℕ) (ht : t+1 ≤ g) :
    D8.chain c (D6.vertex x a) (origin x a i) t =
    D8.chain c (D6.vertex x b) (origin x b j) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have he := C.toPair.path (n := origin x a i+2+t) (by have := C.lower; omega)
      (by have := C.upper; omega)
    rw [show origin x a i+2+t+k = origin x b j+2+t by rw [C.moved]; omega] at he
    simp only [D8.chain,he,ih (by omega)]

theorem slotJ (n : ℕ) {g : ℕ}
    (hg : q.1.pos + g ≤ max (I.recd.base.last + L.block.g)
      (q.1.pos + (q.1.alt.map Prod.fst).getD 0 + 1)) (t : ℕ) (ht : t+2 ≤ g) :
    (D8.slot x a i n).J t = (D8.slot x b j n).J t := by
  have he := C.toPair.path (n := origin x a i+2+t) (by have := C.lower; omega)
    (by have := C.upper; omega)
  rw [show origin x a i+2+t+k = origin x b j+2+t by rw [C.moved]; omega] at he
  have h := fun c => C.chain c hg t (by omega)
  unfold origin at he h
  simp only [D8.slot,C.cut,he,h]

theorem slotU (n : ℕ) : (D8.slot x a i n).u = (D8.slot x b j n).u := C.org
theorem slotC (n : ℕ) : (D8.slot x a i n).c = (D8.slot x b j n).c := by
  simp only [D8.slot,C.cut]

theorem sameTree : P7.SameTree x ⟨a,I.recd,q,i⟩ ⟨b,J.recd,r,j⟩ := by
  simp only [P7.SameTree,D8.tree,C.toPair.rho,C.slotU,C.slotC,and_self]

theorem status (η : Ω L p x) : D8.status L p x a η i = D8.status L p x b η j := by
  simp only [D8.status,C.pm]

theorem vacancy (η : Ω L p x) : D8.vacancy L p x a η q.1.pos = D8.vacancy L p x b η r.1.pos := by
  simp only [D8.vacancy,C.toPair.vertex]

open SC.Proj

theorem output (η : Ω L p x) (n : ℕ) (pins : D8.Mask d) (z : Pos (d-1))
    (pm : D8.Dart x → Bool) (f : (D8.Dart x → Bool) → ℂ) :
    D8.output L p x η q.1 (D8.slot x a i n) pins z pm f =
    D8.output L p x η r.1 (D8.slot x b j n) pins z pm f := by
  have hz : D8.zVD (D8.slot x a i n) = D8.zVD (D8.slot x b j n) := by
    funext u
    simp only [D8.zVD,C.slotU,C.slotC]
  simp only [D8.output,D8.occEdgeD,D8.arm,hz,C.slotU,C.slotC,
    C.toPair.ch,C.toPair.legs,C.toPair.phase,C.toPair.matIO]

theorem endpoint (η : Ω L p x) (hω : 0 ≤ (D6.Grid L p x).omegaK4) (n : ℕ)
    (s : D8.Deform d) (pins : D8.Mask d) (z : Pos (d-1)) (pm : D8.Dart x → Bool)
    (σ : Finset x.V) :
    D8.endpoint x a q.1 (fun g => D8.output L p x η q.1 (D8.slot x a i n) pins z pm
      (D8.heat x (D6.Grid L p x) (D8.slot x a i n) s pins σ g z)) =
    D8.endpoint x b r.1 (fun g => D8.output L p x η r.1 (D8.slot x b j n) pins z pm
      (D8.heat x (D6.Grid L p x) (D8.slot x b j n) s pins σ g z)) := by
  have h0 := heat_agree x _ hω _ _ (C.slotU n) (C.slotC n) s pins σ none z
    (by simp)
  simp only [D8.endpoint,C.toPair.alt,C.toPair.successor]
  cases he : q.1.alt with
  | none => rw [C.output,h0]
  | some y =>
    obtain ⟨g,sg⟩ := y
    have h1 := heat_agree x _ hω _ _ (C.slotU n) (C.slotC n) s pins σ (some g) z (by
      intro m hm
      have hm' : g = m := Option.some.inj hm
      subst m
      apply C.slotJ
      simp only [he,Option.map_some,Option.getD_some]; omega)
    simp only [C.output,h0,h1]

theorem atDepth (η : Ω L p x) (hω : 0 ≤ (D6.Grid L p x).omegaK4)
    (n : ℕ) (s : D8.Deform d) :
    D8.atDepth L p x a η I.recd q.1 i n s = D8.atDepth L p x b η J.recd r.1 j n s := by
  let K := D6.Grid L p x
  have hl := link_agree x _ hω _ _ (C.slotU n) (C.slotC n) s (D8.status L p x b η j)
    (D6.observed x L p η.1).spin (D5.stopGap I.recd.base q.1.pos)
    (C.slotJ n (by have := C.toPair.gap_le; have := C.toPair.g1; omega))
  have hL (e : D8.Deform d) : D8.layout x K (D8.slot x a i n) e =
      D8.layout x K (D8.slot x b j n) e := by simp only [D8.layout,D8.T0D,C.slotC]
  have ht (e : D8.Deform d) : D8.terminals x K (D8.slot x a i n) e =
      D8.terminals x K (D8.slot x b j n) e := by simp only [D8.terminals,hL,C.slotC]
  have ha (z : Pos (d-1)) : D8.arm x (D8.slot x a i n) z = D8.arm x (D8.slot x b j n) z := by
    simp only [D8.arm,C.slotU,C.slotC]
  unfold K at hL ht
  simp only [D8.atDepth,C.toPair.ch,C.status,C.toPair.gap]
  cases q.1.ch with
  | stop => exact hl
  | fore =>
    simp only [C.vacancy,C.depth,C.stat,marks_eq x (C.slotU n) (C.slotC n),D8.terminals,D8.layout,D8.T0D,
      D8.sigTD,C.slotC]
  | phys | aux | mat =>
    simp only [hL,ht,ha,D4.mainLeg,C.toPair.legs,C.endpoint η hω]

theorem shortJ (hd : 2 ≤ d) (y : D6.Draw x) (ht : q.1.term = .shortJ) :
    D6.shortJ x a L y i = D6.shortJ x b L y j := by
  simp only [D6.shortJ,← C.expl]
  split
  next hj =>
    have hf : (D6.actual x a L y.status).flat i := by
      revert hj
      generalize i = u
      cases u <;> simp [D6.explicitJ]
    rw [D6.forecast,D6.forecast,C.cap_flat hd y.status hf (.inl ht),C.depth]
  · rfl

theorem before (hd : 2 ≤ d) (η : Ω L p x) (hω : 0 ≤ (D6.Grid L p x).omegaK4) :
    D8.before L p x a η I.recd q.1 i = D8.before L p x b η J.recd r.1 j := by
  have hlow : D4.lowRange L r.1 = D4.lowRange L q.1 := by
    simp only [D4.lowRange,C.toPair.traj,C.toPair.alt]
  simp only [D8.before,C.toPair.ch,C.toPair.term,C.toPair.gap,C.toPair.alt,C.toPair.traj,
    hlow,← C.R,← C.first η,← C.sh,← C.vacancy,← C.atDepth η hω]
  generalize D6.observed x L p η.1 = y
  cases hc : q.1.ch with
  | fore =>
    cases ht : q.1.term with
    | static => simp only [D6.baseline,C.expl,C.ell,C.depth]
    | shortJ => simp only [C.shortJ hd y ht]
    | n16A n => simp only [C.incA y n ht]
    | n16E n => simp only [C.incE y n ht]
    | _ => rfl
  | stop =>
    simp only [C.capA,C.capB,← C.R]
    cases ht : q.1.term with
    | u4E g n =>
      have h := (altAgy.cap_step_iff L p x b a C.hr C.hg C.hb C.ha C.recA
          C.toPair.rec_mem C.toPair.ag C.toPair.verdict I C.hI q C.hq C.toPair.center.1 C.toPair.vertex
        ((D6.actual x a L y.status).F.R i) n (.inr (.inr (.inr ⟨g,ht⟩)))).2
      simp only [SC.KID.RowSplitKind.termVal,h]
    | _ => rfl
  | phys | aux | mat =>
    have hs : D4.short q.1 := by simp [D4.short,hc]
    by_cases ht : (D6.actual x a L y.status).short i
    · have hf : (D6.actual x a L y.status).flat i := by simp [RowRep.flat,ht]
      by_cases hv : q.1.term = .static
      · simp only [if_pos ht,if_pos hv,C.cap_flat hd y.status hf (.inr ⟨hs,hv⟩)]
      · simp only [if_pos ht,if_neg hv]
    · let g := SCStops.gOf 3 (q.1.traj + (q.1.alt.map Prod.fst).getD 0)
      let R := (D6.actual x a L y.status).F.R i
      have he := altAgy.u2_termVal_eq L p x b a C.hr C.hg C.hb C.ha C.recA
          C.toPair.rec_mem C.toPair.ag C.toPair.verdict I C.hI q C.hq C.toPair.center.1 C.toPair.vertex
        hs (fun n => D8.atDepth L p x a η I.recd q.1 i n none)
        (D8.first L p x a η i g R (g+L.block.Dc)) R
      dsimp only [g,R] at he
      simp only [if_neg ht,C.capA,C.capB,← C.R,he]

end Sync

open private P7.witness_distance_GS from CritFPTAS.CA1V2_P7_Phases
open private Dictionary.ball_iff from CritFPTAS.CA1V2_P22_Caps

open Classical in
private def candidates (L : Plan d) (x : Instc d) (A : D8.Request x) (H : ℕ) : Finset x.V :=
  (x.P.gsBall H (D6.vertex x A.path A.inc.1.pos)).filter fun v =>
    ∃ z ∈ SCShort.allPos (D8.T0D (D8.tree x A)), D8.witness L x A z v

/-- The Z4 witness has bounded distance, even when its path occurrence is remote.
This places it in the exact set tested by the change claim. -/
private theorem possible_iff (L : Plan d) (x : Instc d) (A : D8.Request x)
    (hδ : L.block.deltaZ1 ≤ 1) {H : ℕ} (hh : 2*(A.inc.1.rho+2) ≤ H) :
    D8.possible L x A ↔ ¬ Disjoint (candidates L x A H) (D11.path x A.path) := by
  classical
  rw [Finset.not_disjoint_iff]
  unfold D11.path D11.sites candidates
  constructor
  · rintro ⟨z,hz,n,hn,hw⟩
    refine ⟨_,mem_filter.mpr ⟨?_,z,hz,hw⟩,mem_image_of_mem _ hn⟩
    apply (Dictionary.ball_iff x _ _ H).mpr
    exact (P7.witness_distance_GS L x hδ A hz hw).trans (by exact_mod_cast hh)
  · rintro ⟨v,hv,hpath⟩
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hpath
    obtain ⟨_,z,hz,hw⟩ := mem_filter.mp hv
    exact ⟨z,hz,n,hn,hw⟩

private theorem candidates_eq (L : Plan d) (x : Instc d) (hδ : L.block.deltaZ1 ≤ 1)
    {A B : D8.Request x} (h : P7.Nearby L x A B) (h' : P7.Nearby L x B A)
    (hv : D6.vertex x A.path A.inc.1.pos = D6.vertex x B.path B.inc.1.pos)
    (ht : P7.SameTree x A B) (H : ℕ) :
    candidates L x A H = candidates L x B H := by
  classical
  have he : D8.T0D (D8.tree x A) = D8.T0D (D8.tree x B) := congrArg CompT11.layT ht.2
  ext v
  simp only [candidates,mem_filter,hv]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨z,hz,hw⟩
    rw [he] at hz
    exact ⟨z,hz,P7.local_witness L x hδ h' hv.symm ⟨ht.1.symm,ht.2.symm⟩ hz v hw⟩
  · rintro ⟨z,hz,hw⟩
    rw [← he] at hz
    exact ⟨z,hz,P7.local_witness L x hδ h hv ht hz v hw⟩

namespace Sync
variable (C : Sync L p x a b I J k q r i j)
include C

theorem possible (hz : q.1.term = .z4) (hδ : L.block.deltaZ1 ≤ 1)
    (h : P7.Nearby L x ⟨a,I.recd,q,i⟩ ⟨b,J.recd,r,j⟩)
    (h' : P7.Nearby L x ⟨b,J.recd,r,j⟩ ⟨a,I.recd,q,i⟩) :
    D8.possible L x ⟨a,I.recd,q,i⟩ ↔ D8.possible L x ⟨b,J.recd,r,j⟩ := by
  let H := D11.reach L I.recd q.1
  have hh : 2*(q.1.rho+2) ≤ H := by
    unfold H D11.reach
    simp only [hz]
    exact le_trans (by omega) (le_max_left _ _)
  have hh' : 2*(r.1.rho+2) ≤ H := by rw [C.toPair.rho]; exact hh
  rw [possible_iff L x _ hδ hh,possible_iff L x _ hδ hh',
    ← candidates_eq L x hδ h h' C.toPair.vertex C.sameTree H]
  apply not_congr
  apply Dictionary.first_disjoint L p x b a C.recA C.toPair.ag C.toPair.verdict q.1.pos H
  refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨I,C.hI,List.mem_flatMap.mpr
    ⟨q,C.hq,List.mem_append_right _ ?_⟩⟩)
  rw [D11.changeClaims,if_pos hz,C.hi]
  exact List.mem_cons_self

theorem exempt (hz : q.1.term = .z4)
    (h : P7.Nearby L x ⟨a,I.recd,q,i⟩ ⟨b,J.recd,r,j⟩)
    (h' : P7.Nearby L x ⟨b,J.recd,r,j⟩ ⟨a,I.recd,q,i⟩) :
    D8.exempt x ⟨a,I.recd,q,i⟩ = D8.exempt x ⟨b,J.recd,r,j⟩ := by
  by_cases hn : q.2.nm.isSome
  · have hn' : r.2.nm.isSome := by rw [C.toPair.nm,Option.isSome_map]; exact hn
    have hb := placement_of_records L p x (w := b) (records_of_matching L p x C.hn)
    exact P7.same_exempt L p x C.hr C.hg
      ⟨_,C.toPair.placed,I,C.hI,rfl,C.hq,hz⟩ ⟨_,hb,J,C.hJ,rfl,C.hrw,C.toPair.term.trans hz⟩
      hn hn' h h' (C.toPair.sameWindow hz i j)
  · simp only [D8.exempt,C.toPair.nm,Option.isSome_map,if_neg hn]

/-- Transport the test, all changes, and both Fourier contributions. -/
theorem deformation (η : Ω L p x) (hω : 0 ≤ (D6.Grid L p x).omegaK4)
    (hδ : L.block.deltaZ1 ≤ 1) (hz : q.1.term = .z4) :
    D8.deformation L p x η ⟨a,I.recd,q,i⟩ = D8.deformation L p x η ⟨b,J.recd,r,j⟩ := by
  let A : D8.Request x := ⟨a,I.recd,q,i⟩
  let B : D8.Request x := ⟨b,J.recd,r,j⟩
  have he := P7.recover_walks L x (a := A) (b := B) C.toPair.bareA C.toPair.bareB
    C.toPair.ht C.toPair.center.1 (C.toPair.sameWindow hz i j)
  have hn := P7.nearby_of_walks L x (a := A) (b := B) C.toPair.ht C.toPair.center.1 he
  have hn' := P7.nearby_of_walks L x (a := B) (b := A) C.toPair.center.1 C.toPair.ht
    ⟨he.1.symm,he.2.symm⟩
  have hp : D8.possible L x A ↔ D8.possible L x B := C.possible hz hδ hn hn'
  have hm := P7.local_mass L x hδ hn hn' C.toPair.vertex C.sameTree (C.exempt hz hn hn')
  have ha : D8.address L x A = D8.address L x B := by
    funext bits
    have hv : SCB25.bareVtx x.P a q.1.pos = SCB25.bareVtx x.P b r.1.pos := C.toPair.vertex
    simp only [A,B,D8.address,D5.rdEnc,D5.address,C.toPair.header,C.toPair.window hz,hv]
  have hb : D8.lowBits x A = D8.lowBits x B := by
    funext t U F
    simp only [A,B,D8.lowBits,C.toPair.rho]
  have ht : D8.T0D (D8.tree x A) = D8.T0D (D8.tree x B) := congrArg CompT11.layT C.sameTree.2
  have hc : D8.change L p x η A = D8.change L p x η B := by
    have hst : D8.stopped L x A = D8.stopped L x B := by
      funext U
      simp only [D8.stopped,ht]
    funext U y
    simp only [D8.change,hst]
    simp only [A,B,C.toPair.rho,C.atDepth η hω]
  have hlo : D8.low L p x η A = D8.low L p x η B := by
    funext z
    simp only [D8.low,D8.difference,D8.testProduct,hb,ha,hc,D8.roots,ht]
  have hhi : D8.high L p x η A = D8.high L p x η B := by
    funext z
    simp only [D8.high,D8.response,D8.stoppedProb,hm,D8.roots,ht,D8.remainder,hc,ha]
  have hcap (s : D6.Status x) : q.1.rho = D6.cap x a L (D6.actual x a L s) i ↔
      r.1.rho = D6.cap x b L (D6.actual x b L s) j := by
    rw [C.capA,C.capB,← C.R,C.toPair.rho]
    exact eq_comm.trans ((altAgy.cap_eq_z4_iff L p x b a C.hr C.hg C.hb C.ha C.recA
      C.toPair.rec_mem C.toPair.ag C.toPair.verdict I C.hI q C.hq C.toPair.center.1 C.toPair.vertex hz _).trans eq_comm)
  change D8.deformation L p x η A = D8.deformation L p x η B
  funext z
  simp only [D8.deformation,hlo,hhi]
  classical
  exact if_congr (and_congr (hcap (D6.observed x L p η.1).status) hp) rfl rfl

end Sync

theorem Pair.row (M : Pair L p x a b I J k q r) (hd : 2 ≤ d)
    (hω : 0 ≤ (D6.Grid L p x).omegaK4) (hδ : L.block.deltaZ1 ≤ 1) (η : Ω L p x) (v : ℂ) :
    D8.row L p x a η I.recd q v = D8.row L p x b η J.recd r v := by
  have hm : D8.multiplier x a q = D8.multiplier x b r := by
    simp only [D8.multiplier,M.successor,M.nm,Option.isNone_map]
  have hi' := M.index
  unfold D8.row
  cases hi : D6.index x I.recd q <;> cases hj : D6.index x J.recd r <;>
    simp only [hi,hj,Option.isSome_none,Option.isSome_some] at hi'
  · rfl
  · contradiction
  · contradiction
  obtain ⟨C⟩ := M.sync hi hj
  by_cases hz : q.1.term = .z4
  · simp only [hm,M.term,if_pos hz,C.deformation η hω hδ hz]
  · simp only [hm,M.term,if_neg hz,C.before hd η hω]

end CritFPTAS.CA1V2J.P22.K.A1.P2.RowsCx

namespace CritFPTAS.CA1V2J.P22.K.A1.P2
open RowsCx AH AH.N ReadoutAsm CA2 SC.Phi
set_option maxHeartbeats 1100000
set_option maxRecDepth 4096

/-- The rows remain in their original order, including repeated incidences. -/
theorem facRows_proof_cx : FacRows := by
  intro d m hd Q ε h p x u a b I J k H v
  obtain ⟨hx,ha,hb,⟨w,v',n,hn,s,tr,-,-,-,-,-,-,-,-,-,⟨q,hqm,hI⟩,⟨r,hrm,hJ⟩⟩,hk,ht,-⟩ := H
  have hg : 2 ≤ (plan hd Q ε h).block.g := (show 2 ≤ 6 by decide).trans (le_max_left _ _)
  have hrow := (rows_twin ht).symm
  apply congrArg List.prod
  rw [← List.forall₂_eq_eq_eq,List.forall₂_map_left_iff,List.forall₂_map_right_iff,
    List.forall₂_iff_get] at hrow ⊢
  refine ⟨hrow.1,?_⟩
  intro l hl hl'
  have M : Pair (plan hd Q ε h) p x a b I J k
      ((D4.rows I.recd).get ⟨l,hl⟩) ((D4.rows J.recd).get ⟨l,hl'⟩) :=
    ⟨hx.1,hg,ha,hb,q,r,Reports.snap x w n hn s,s,hqm,hrm,hI,hJ,hk,ht,
      List.get_mem ..,List.get_mem ..,(hrow.2 l hl hl').symm⟩
  exact M.row hd (ConcreteCA1.L.omegaT_pos hd (D0.early_pos hd h)).le
    (P7.delta_le hd Q ε h) u.fixed v

end CritFPTAS.CA1V2J.P22.K.A1.P2
end
