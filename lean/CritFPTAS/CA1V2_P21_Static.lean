import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P21_Ranges
import CritFPTAS.CA1V2_P21_Menu

/-!
# P21. Incidences of a single static block
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P21.Extraction
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words D4
open CritFPTAS.CA1V2J.P21.Path Slice
open private P5.terminal_local P5.in_product from CritFPTAS.CA1V2_P5
open private P7.terms_pos P7.slot_info P7.row_project from CritFPTAS.CA1V2_P7_Address
open private P21.land_data P21.static_signed P21.static_data P21.pair_prod from CritFPTAS.CA1V2_P21_Menu
open private SC.KID.implicit_tgts_kid4 SC.KID.implicit_static_kid4 from CritFPTAS.KID4N_valid4_split_rd
open private Gap.single_region from CritFPTAS.CA1V2_P21_Gap
open private Extraction.terminal_range from CritFPTAS.CA1V2_P21_Ranges

set_option maxHeartbeats 400000
set_option maxRecDepth 4096
variable {d t g : ℕ} {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
  {I : Part d x.t} {c : List (Part d x.t)} {n : Name L p x}
  {B : Block d} {a : Replay d x.t} {q : Inc d}

theorem static_frame (hc : [I] ∈ D4.decorate L p x w [I.hist])
    (hi : I.recd.base.implicitShape = true) :
    (⟨I.hist,I.recd⟩ : Frame d x.t) ∈ frames L p x w I.hist := by
  have hm : I ∈ [I] := List.mem_cons_self
  generalize [I] = c at hm hc
  obtain ⟨fs,hfs,hw⟩ := List.mem_flatMap.mp hc
  obtain ⟨wired,hwire,he⟩ := List.mem_filterMap.mp hw
  dsimp only at he
  split at he
  · cases he
    obtain ⟨G,hG,rfl⟩ := List.mem_map.mp hm
    obtain ⟨F,hF,hG⟩ := P5.in_product hwire hG
    obtain ⟨r,_,hF⟩ := P5.in_product hfs hF
    obtain ⟨qs,hqs,rfl⟩ := List.mem_map.mp hG
    change (D4.project F.recd.base qs).base.implicitShape = true at hi
    have hq : qs = D4.rows F.recd := by
      obtain ⟨s,hf,hg,hs⟩ := P21.pair_prod _ hqs
      have ha (z) (hz : z ∈ s) : z.2 = z.1 := by
        have hm : z.2 ∈ D4.rows (D4.project F.recd.base qs) := by
          rw [P7.row_project,← hg]
          exact List.mem_map_of_mem hz
        have ht := (P21.static_data hi hm).1
        have h := hs z hz
        unfold arrows at h
        split at h
        · obtain ⟨y,_,hy⟩ := List.mem_filterMap.mp h
          simp only [matchInput,bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at hy
          obtain ⟨_,_,_,_,_,_,he'⟩ := hy
          rw [← he'] at ht
          contradiction
        split at h
        · split at h
          · obtain ⟨y,_,hy⟩ := List.mem_filterMap.mp h
            rw [(P21.land_data hy).2] at ht
            contradiction
          · contradiction
        exact List.mem_singleton.mp h
      exact hg.symm.trans ((List.map_congr_left ha).trans hf)
    change (⟨F.hist,signed (matrix wired) (D4.project F.recd.base qs)⟩ : Frame d x.t) ∈
      frames L p x w F.hist
    rw [P21.static_signed _ _ hi,hq]
    have hF' := hF
    obtain ⟨s,_,hs⟩ := List.mem_flatMap.mp hF
    obtain ⟨front,hfront,hf⟩ := List.mem_flatMap.mp hs
    obtain ⟨back,hback,rfl⟩ := List.mem_map.mp hf
    simp only [P7.row_project]
    exact hF'
  · contradiction

-- D4.terms assigns the same trajectory charge to every alternative.
-- This is the trajectory projection of P25.Supply.terms_legs.
private theorem traj {s : Fin d} {dir : Bool} {g : ℕ} {r u : RowD}
    (h : u ∈ terms L x w s dir g r) : u.traj = legsEdgeCount u := by
  rcases List.mem_cons.mp h with rfl|h
  · rfl
  rcases List.mem_append.mp h with h|h
  · split at h
    · rcases List.mem_append.mp h with h|h
      · split at h
        · contradiction
        cases List.mem_singleton.mp h
        rfl
      · obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp h
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
        rcases hi with rfl|rfl <;> rfl
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
      rfl
    · rcases List.mem_cons.mp h with rfl|h
      · rfl
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
      rfl
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    rfl

structure Annotated (i : ℕ) (q : Inc d) : Prop where
  wd : q.2.wd = i
  path : q.1.traj = legsEdgeCount q.1
  recv : q.2.rcv = none
  out : q.2.out = .none
  read : q.2.rd.isSome → q.1.term = .z4
  copy : q.2.cp = false
  em : q.2.em.length ≤ 1
  unnamed : q.2.nm = none → q.2.em = []

private theorem annotated (k : ℕ) (a : Option (TieName d)) (r : RowD)
    (h : r.traj = legsEdgeCount r) : Annotated k (annotate k a r) := by
  refine ⟨rfl,h,rfl,rfl,?_,rfl,?_,?_⟩
  · simp [annotate]
  · cases a <;> simp [annotate]
  · simp [annotate]

private theorem slot_row {i j : ℕ} {a : Option (TieName d)} {s : Fin d}
    (h : q ∈ atSlot L x w i j a s) : Annotated i q ∧ q.2.nm = a := by
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
  obtain ⟨u,_,hu⟩ := List.mem_flatMap.mp hr
  exact ⟨annotated i a r (traj hu),rfl⟩

private theorem side_row {u : WWord d} {b : Side d} {r : Role}
    (h : q ∈ sideMenu L x w a u r b) :
    Annotated u.s q ∧ q.2.rid = q.1.pos * (d+5) + roleNo r := by
  unfold sideMenu at h
  split at h
  · obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp h
    refine ⟨(slot_row hi).1,?_⟩
    obtain ⟨hl,hn,_⟩ := P7.slot_info L x w _ _ _ _ _ hi
    rw [hl,P7.roleField,hn]
    rfl
  · contradiction

private theorem back_rows {s : Fin d} {l : List (Inc d)}
    (h : l ∈ terminalRows L x w a s) :
    l.length ≤ 2 ∧ (l.map fun q => q.2.rid).Nodup ∧
    (∀ q ∈ l, Annotated (D4.mark (terminal a)) q) ∧
    (D4.kind (terminal a) = .D → ∀ q ∈ l, q.2.em = []) := by
  unfold terminalRows at h
  split at h
  · simp at h; simp [h]
  · rename_i u hu
    rw [hu]
    split at h
    · rename_i i hi
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
      obtain ⟨ha,hn⟩ := slot_row hr
      simp [D4.mark,hi,WSt.cdPiv,ha,ha.unnamed hn]
    · rename_i b hb
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
      simp [D4.mark,hb,WSt.cdPiv,(side_row hr).1,D4.kind,kindOf]
    · rename_i b b' hb
      obtain ⟨r,hr,hr'⟩ := List.mem_flatMap.mp h
      obtain ⟨q,hq,he⟩ := List.mem_filterMap.mp hr'
      split at he
      · cases he
        obtain ⟨ha,h₁⟩ := side_row hr
        obtain ⟨ha',h₂⟩ := side_row hq
        have hn : r.2.rid ≠ q.2.rid := by
          intro h
          have hh := congrArg (· % (d+5)) h
          rw [h₁,h₂,Nat.mul_comm r.1.pos,Nat.mul_comm q.1.pos,Nat.mul_add_mod,Nat.mul_add_mod] at hh
          simp only [roleNo,Nat.mod_eq_of_lt (by omega : 1 < d+5),
            Nat.mod_eq_of_lt (by omega : 2 < d+5)] at hh
          contradiction
        simp [D4.mark,hb,WSt.cdPiv,ha,ha',hn,D4.kind,kindOf]
      · contradiction
    · contradiction


private theorem stop_row {ij : D4.Span} (h : q ∈ stopped L x w ij) :
    q.1.pos = ij.1 ∧ Annotated q.1.pos q ∧ q.2.em = [] ∧ q.2.rid = ij.1 * (d+5) := by
  simp only [stopped] at h
  split at h
  · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
    have he : r.pos = ij.1 := P7.terms_pos L x w _ _ _ _ _ hr
    refine ⟨he,?_,rfl,?_⟩
    · change Annotated r.pos _
      rw [he]
      exact annotated _ _ _ (traj hr)
    · change r.pos * (d+5) = _
      rw [he]
  · contradiction

private theorem front_rows {J : IRec d} {l : List (Inc d)}
    (h : l ∈ D4.product (stopMenus L x w J)) :
    (l.map fun q => q.2.rid) = J.strPiv.map (· * (d+5)) ∧
    ∀ q ∈ l, q.1.pos ∈ J.strPiv ∧ Annotated q.1.pos q ∧ q.2.em = [] ∧
      q.2.rid / (d+5) = q.1.pos := by
  unfold stopMenus at h
  obtain ⟨s,hf,hg,hs⟩ := P21.pair_prod _ h
  have he : s.map (fun z => z.1.1) = J.strPiv := by
    have hp := congrArg (List.map Prod.fst) hf
    rw [List.map_fst_zip (by simp; omega),List.map_map] at hp
    exact hp
  rw [← hg]
  constructor
  · rw [← he,List.map_map,List.map_map]
    exact List.map_congr_left fun _ hz => (stop_row (hs _ hz)).2.2.2
  intro q hq
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hq
  obtain ⟨hp,ha,hb,hc⟩ := stop_row (hs z hz)
  refine ⟨?_,ha,hb,?_⟩
  · rw [hp,← he]
    exact List.mem_map_of_mem hz
  · rw [hp,hc,Nat.mul_div_cancel _ (by omega)]

private theorem Regular.before (hb : Regular g B) (v) (hv : v ∈ B.stretch) :
    v.e < B.terminal.lo := by
  have h : v.e + g < B.terminal.lo := (List.pairwise_append.mp hb.sep).2.2
    (.wd v) (List.mem_map_of_mem hv) _ List.mem_cons_self
  omega

private theorem Regular.gaps (hb : Regular g B) : B.stretch.Pairwise (fun u v => u.e < v.s) := by
  have hh := List.pairwise_map.mp (List.pairwise_append.mp hb.sep).1
  exact hh.imp fun {u v} (h : u.e + g < v.s) => by omega

private theorem Regular.pivots (hb : Regular g B) :
    (B.stretch.map pivot).Pairwise (· < ·) := by
  apply List.pairwise_map.mpr
  exact hb.gaps.imp_of_mem fun {u v} hu hv h =>
    (hb.piv hu).2.trans_lt (h.trans_le (hb.piv hv).1)

open private P23.find_unique from CritFPTAS.CA1V2_P23_Run

private theorem row_word {J : IRec d} (hb : Regular g B)
    (h₁ : J.str = B.stretch.map WWord.toRec) (h₂ : J.strPiv = B.stretch.map pivot)
    (r : RowD) :
    (r.pos ∈ J.strPiv → J.rowWord r = r.pos) ∧
    (B.terminal.lo ≤ r.pos → J.rowWord r = J.tmark) := by
  unfold IRec.rowWord
  rw [h₁,h₂,List.zip_map']
  constructor
  · intro hp
    obtain ⟨v,hv,he⟩ := List.mem_map.mp hp
    rw [← he]
    rw [P23.find_unique (x := (v.toRec,pivot v))
      (p := fun q => decide (q.1.s ≤ pivot v ∧ pivot v ≤ q.1.e))
      (List.mem_map_of_mem (f := fun a : WWord d => (a.toRec,pivot a)) hv)
      (decide_eq_true (hb.piv hv)) ?_]
    intro y hy h
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hy
    have hu' : u.s ≤ pivot v ∧ pivot v ≤ u.e := of_decide_eq_true h
    have hv' := hb.piv hv
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp hu
    obtain ⟨j,hj⟩ := List.mem_iff_get.mp hv
    rcases lt_trichotomy i j with h|h|h
    · have hh := hb.gaps.rel_get_of_lt h
      rw [hi,hj] at hh
      omega
    · rw [← hi,← hj,h]
    · have hh := hb.gaps.rel_get_of_lt h
      rw [hi,hj] at hh
      omega
  · intro hr
    rw [List.find?_eq_none.mpr ?_]
    intro y hy h
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hy
    exact (not_le_of_gt ((hb.before v hv).trans_le hr)) (of_decide_eq_true h).2


private theorem emits_bound {qs : List (Inc d)}
    (h : ∀ q ∈ qs, q.2.em.length ≤ 1) :
    (qs.flatMap fun q => q.2.em).length ≤ qs.length := by
  induction qs with
  | nil => simp
  | cons q qs ih =>
    obtain ⟨ha,h⟩ := List.forall_mem_cons.mp h
    simp only [List.flatMap_cons,List.length_append,List.length_cons]
    specialize ih h
    omega

private theorem emits_nil {qs : List (Inc d)} (h : ∀ q ∈ qs, q.2.em = []) :
    (qs.flatMap fun q => q.2.em) = [] := by
  exact List.eq_nil_iff_forall_not_mem.mpr fun i hi => by
    obtain ⟨q,hq,he⟩ := List.mem_flatMap.mp hi
    simp [h q hq] at he

structure SoundRows (J : IRec2 d) : Prop where
  length : J.rx.length = J.base.rows.length
  ids : J.rids.Nodup
  emissions : J.emits.card ≤ 2
  no_d : J.base.tkind = .D → J.emits = ∅
  rows : ∀ q ∈ D4.rows J, Annotated (J.base.rowWord q.1) q

private theorem sound_rows {F : Frame d x.t}
    (hb : Regular L.block.g B)
    (hF : F ∈ frames L p x w (restrictTo L.block.g p.R a B)) : SoundRows F.recd := by
  obtain ⟨s,_,hs⟩ := List.mem_flatMap.mp hF
  obtain ⟨front,hfront,hf⟩ := List.mem_flatMap.mp hs
  obtain ⟨back,hback,rfl⟩ := List.mem_map.mp hf
  let h := restrictTo L.block.g p.R a B
  let J := skeleton p.R h s
  let S := D4.project J (front ++ back)
  have hp : J.strPiv = B.stretch.map pivot := by simp only [J,h,skeleton,stretch_eq]; rfl
  have h₁ : S.base.str = B.stretch.map WWord.toRec := by
    change (stretch h).map _ = _
    rw [stretch_eq]
  obtain ⟨hfr,hfro⟩ := front_rows hfront
  obtain ⟨hbl,hbn,hbo,hbe⟩ := back_rows hback
  have hdecode (q) (hq : q ∈ back) : B.terminal.lo ≤ q.1.pos ∧ q.2.rid / (d+5) = q.1.pos := by
    obtain ⟨hl,ha,_⟩ := Extraction.terminal_range (fun v hv => hb.word v (by
      rw [P5.terminal_local] at hv
      simp [Block.work,hv])) hback hq
    rw [P5.terminal_local] at ha
    exact ⟨ha,rid_pos hl⟩
  have hem : S.emits = (back.flatMap fun q => q.2.em).toFinset := by
    change (((front ++ back).map Prod.snd).flatMap RowX.em).toFinset = _
    rw [List.flatMap_map,List.flatMap_append,emits_nil (fun q hq => (hfro q hq).2.2.1),
      List.nil_append]
  change SoundRows S
  refine ⟨?_,?_,?_,?_,?_⟩
  · change ((front ++ back).map Prod.snd).length = ((front ++ back).map Prod.fst).length
    simp
  · change (((front ++ back).map Prod.snd).map RowX.rid).Nodup
    rw [List.map_map,List.map_append,List.nodup_append]
    refine ⟨?_,hbn,?_⟩
    · change (front.map fun q => q.2.rid).Nodup
      rw [hfr,hp]
      exact hb.pivots.nodup.map (fun i k h => Nat.eq_of_mul_eq_mul_right (by omega : 0 < d+5) h)
    · intro i hi j hj hij
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hi
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hj
      obtain ⟨hu',_,_,he⟩ := hfro u hu
      rw [hp] at hu'
      obtain ⟨v,hv,hv'⟩ := List.mem_map.mp hu'
      obtain ⟨hq',he'⟩ := hdecode _ hq
      change u.2.rid = q.2.rid at hij
      rw [hij,he'] at he
      have := (hb.piv hv).2.trans_lt (hb.before v hv)
      omega
  · rw [hem]
    exact (List.toFinset_card_le _).trans ((emits_bound fun q hq => (hbo _ hq).em).trans hbl)
  · intro hd
    rw [hem,emits_nil (hbe hd)]
    rfl
  · intro q hq
    change q ∈ D4.rows (D4.project _ _) at hq
    rw [P7.row_project] at hq
    obtain ⟨h₁,h₂⟩ := row_word hb h₁ (show S.base.strPiv = _ from hp) q.1
    rcases List.mem_append.mp hq with hq|hq
    · rw [h₁ (hfro _ hq).1]
      exact (hfro _ hq).2.1
    · rw [h₂ (hdecode _ hq).1]
      exact hbo _ hq

private theorem wins {J : IRec2 d} (h : J.base.implicitShape = true) : J.base.wins = ∅ := by
  have he : ∀ r ∈ J.base.rows, r.alt = none := fun r hr =>
    Option.isNone_iff_eq_none.mp ((SC.KID.implicit_static_kid4 h).2 r hr).2.1
  unfold IRec.wins
  generalize J.base.rows = rs at he ⊢
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨h,he⟩ := List.forall_mem_cons.mp he
    simp [RowD.suppWin,h,ih he]

theorem SoundRows.well_formed {J : IRec2 d} {K : PhiConst2} (hs : SoundRows J)
    (hi : J.base.implicitShape = true) (hf : 1 ≤ J.base.first) (hl : J.base.first ≤ J.base.last)
    (he : J.base.last + K.g < t) :
    WF4 K t J ∧ J.rids.Nodup ∧ ∀ y ∈ J.rx, y.rcv = none := by
  have hr (y) (hy : y ∈ J.rx) : y.cp = false ∧ y.rcv = none := by
    obtain ⟨r,_,hq⟩ := SC.Phi.N2.ArrView.exists_row_of_rx hs.length hy
    exact ⟨(hs.rows (r,y) hq).copy,(hs.rows (r,y) hq).recv⟩
  refine ⟨⟨hs.length,Or.inl hf,hl,?_,?_,fun q hq => (hs.rows _ hq).read,
    fun _ => ⟨hs.emissions,hs.no_d⟩,?_,?_,fun x hx y hy => (hr _ hx).1.trans (hr _ hy).1.symm⟩,
    hs.ids,fun y hy => (hr _ hy).2⟩
  · intro r h
    rw [← List.map_fst_zip hs.length.symm.le] at h
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
    exact (hs.rows q hq).path
  · simp only [IRec.implicitShape,Bool.and_eq_true,decide_eq_true_eq] at hi
    exact hi.2.le.trans (Nat.zero_le _)
  · rw [suppOK4_iff_of_ne_wall (ne_wall_of_implicitShape hi),IRec.supp,wins hi,
      SC.KID.implicit_tgts_kid4 hi,union_empty,union_empty]
    intro i h
    change i ∈ padIv K.g _ _ at h
    simp only [padIv,ell0,mem_Icc] at h
    exact mem_range.mpr (by omega)
  · intro q hq
    have ha := hs.rows q hq
    obtain ⟨_,_,ht,hc⟩ := (SC.KID.implicit_static_kid4 hi).2 q.1 (List.of_mem_zip hq).1
    have ht' := Option.isNone_iff_eq_none.mp ht
    rcases hc with h|h <;> simp [RowCouple,ha.out,ht',h,ha.wd]


open private Extraction.cross from CritFPTAS.CA1V2_P21_Union

theorem single_sound (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    {k : Path.Index d x.t} (hi : (k,I) ∈ Occurrence.localPositions L p x n)
    (hs : [I] ∈ D4.decorate L p x w [I.hist]) :
    Localized L.block I.recd ∧ WF4 L.block x.t I.recd ∧
    I.recd.rids.Nodup ∧ ∀ y ∈ I.recd.rx, y.rcv = none := by
  obtain ⟨⟨hk,hk'⟩,hI⟩ := (Occurrence.local_mem L p x n).mp hi
  obtain ⟨zs,hzs,hm⟩ := Occurrence.layout_of_split (by simp) hk hk'
  change [I.hist] = zs.map _ at hm
  rcases zs with _|⟨B,_|⟨_,_⟩⟩
  · contradiction
  case cons.cons => simp at hm
  have he := (List.cons.inj hm).1
  let v : Grouped L p x ∅ [B] := ⟨k,hk,hzs⟩
  obtain ⟨hf,hl,hkind,_⟩ := shape (c := [I]) hs List.mem_cons_self he
  have hn : D4.kind B.terminal ≠ .wall := hkind ▸ ne_wall_of_implicitShape hI.1
  have hb := single_regular hd hr hg hn v
  have hz := (Gap.single_region hd hr hg hn v).zone
  have hw := hz.west
  have ht := hz.middle
  have ha := hz.east
  have ha' := hz.bound
  have hframe := static_frame hs hI.1
  rw [he] at hframe
  refine ⟨localized hg hb (c := [I]) hs List.mem_cons_self he,?_⟩
  have hrows : SoundRows I.recd := sound_rows hb hframe
  exact hrows.well_formed hI.1 (by rw [hf]; omega) (by rw [hf,hl]; exact ht) (by rw [hl]; omega)

theorem placement_sound (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    {i : Path.Index d x.t} (hi : (i,c) ∈ Occurrence.placed L p x w) :
    D4.valid L x w c ∧ ∀ J ∈ c, Localized L.block J.recd := by
  obtain ⟨⟨hi,hi'⟩,hc⟩ := (Occurrence.placed_mem L p x w).mp hi
  change compatible L p x w c at hc
  rcases hc with rfl | ⟨hc,hv⟩
  · exact ⟨empty_valid L x w,by simp⟩
  obtain ⟨bs,hbs,hl⟩ := Occurrence.layout_of_split (P3.perm_bound x w) hi hi'
  let j : Grouped L p x (permanents x.P w) bs := ⟨i,hi,hbs⟩
  refine ⟨hv,?_⟩
  intro J hJ
  have hm := List.mem_map_of_mem (f := Part.hist) hJ
  change c.map Part.hist = bs.map _ at hl
  rw [hl] at hm
  obtain ⟨B,hB,hist⟩ := List.mem_map.mp hm
  exact localized hg (placed_regular hd hr hg j _ hB) hc hJ hist.symm

/-- Every admissible pair whose singleton menu is realized on the actual
word has a preimage. There is no remaining merged validity premise. -/
theorem insert_of_decorate (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (u : Admissible L p x w n)
    (hs : [u.val.2.2] ∈ D4.decorate L p x w [u.val.2.2.hist]) :
    ∃ o : Output L p x w, erase o = u.val := by
  apply insert_of_valid hd hr hg u hs
  obtain ⟨hc,hl⟩ := placement_sound hd hr hg u.property.1
  have hmem := u.property.2.1
  obtain ⟨hl',hw,hnd,hno⟩ := single_sound hd hr hg hmem hs
  have hi := ((Occurrence.local_mem L p x n).mp hmem).2
  have hb := u.property.2.2.1
  refine valid_insert hc hi hb ⟨hw,hnd,hno,?_⟩
  intro J hJ
  exact (hl J hJ).apart hl' (hc.1 J hJ).1 hw ((Extraction.cross hi hb hw).2 J hJ).2.2.1

end CritFPTAS.CA1V2J.P21.Extraction
end
