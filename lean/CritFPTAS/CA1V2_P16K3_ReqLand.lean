import CritFPTAS.CA1V2_P22K_A2_1_cx_Landing
import CritFPTAS.CA1V2_P16K3_ReqLayout
import CritFPTAS.d6phi2N_arr2_view

/-! # The receiving row of an actual incidence

The row conventions allow a hit on the issuing word's preceding stretch.
All such hits land at a single carrier, so distinct rows cannot hit each other.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqLand
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words P7K P7K.S1 P22.K.A2.CX
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 4096
variable {d : ℕ} {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
    {c : List (Part d x.t)} {I J : Part d x.t} {q y : D4.Inc d}

theorem fields {hs : List (Replay d x.t)} (hc : c ∈ D4.decorate L p x w hs)
    (hi : I ∈ c) (hq : q ∈ D4.rows I.recd) :
    (q.1.ch ≠ .stop → I.recd.base.tkind ≠ .wall ∧ q.2.wd = I.recd.base.tmark) ∧
    (q.1.ch = .stop → q.2.wd ∈ I.recd.base.strPiv) := by
  obtain ⟨fs,ws,hfs,hws,_,rfl⟩ := mem_decorate.mp hc
  obtain ⟨W,hW,rfl⟩ := List.mem_map.mp hi
  obtain ⟨F,hF,hfw⟩ := S3w.forall₂_mem hws hW
  obtain ⟨r,_,hfr⟩ := S3w.forall₂_mem hfs hF
  obtain ⟨qs,hqs,rfl⟩ := mem_wire.mp hfw
  change q ∈ D4.rows (D4.project F.recd.base qs) at hq
  rw [rows_project] at hq
  obtain ⟨q₀,hq₀,ha⟩ := S3w.forall₂_mem (S3w.product_map_iff.mp hqs) hq
  have hs := S3w.arrows_same ha
  have hg := S3w.frame_gen hfr
  rw [hs.ch,hs.wd]
  refine ⟨fun hn => ⟨fun hw => hn (hg.wallStop hw q₀ hq₀),hg.termWd q₀ hq₀ hn⟩,?_⟩
  intro hst
  change q₀.2.wd ∈ F.recd.base.strPiv
  obtain ⟨_,s,_,fr,hfr',b,hb,he⟩ := S3w.frame_shape hfr
  rw [he,rows_project] at hq₀
  have hm := (List.mem_append.mp hq₀).resolve_right fun h => ((S3w.back_facts hb).row _ h).1 hst
  obtain ⟨i,hmem,hiw,_⟩ := S3w.forall₂_mem (S3w.front_facts hfr') hm
  rw [he,hiw]
  exact hmem

theorem stop_lt (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (hc : c ∈ D8.placements L p x w) (hi : I ∈ c) (hq : q ∈ D4.rows I.recd)
    (hst : q.1.ch = .stop) : q.2.wd < I.recd.base.tmark := by
  obtain ⟨a,ha,hs⟩ := List.mem_flatMap.mp (List.mem_filter.mp hc).1
  unfold split at hs
  split at hs
  · contradiction
  split at hs
  · simp at hs
    exact (List.ne_nil_of_mem hi hs).elim
  obtain ⟨bs,hbs,hm⟩ := List.mem_flatMap.mp hs
  obtain ⟨v,_,hv⟩ := mem_biUnion.mp (mem_toList.mp (List.mem_filter.mp hm).1)
  have hv' := List.mem_toFinset.mp hv
  have hp := (fields hv' hi hq).2 hst
  obtain ⟨fs,ws,hfs,hws,_,rfl⟩ := mem_decorate.mp hv'
  obtain ⟨W,hW,rfl⟩ := List.mem_map.mp hi
  obtain ⟨F,hF,hfw⟩ := S3w.forall₂_mem hws hW
  obtain ⟨r,hb0,hfr⟩ := S3w.forall₂_mem hfs hF
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hb0
  obtain ⟨qs,_,rfl⟩ := mem_wire.mp hfw
  change q.2.wd ∈ F.recd.base.strPiv at hp
  change q.2.wd < F.recd.base.tmark
  obtain ⟨hpiv,_,_,_,ht⟩ := C1c.frame_base hfr
  rw [hpiv,S3w.restrict_stretch] at hp
  rw [ht,S3w.restrict_terminal]
  exact (S4c.strPiv_sorted ((ReqLayout.final_blocks hd hr hg (w := w) ha hbs).1 b hb)).2.1 _ hp

theorem coupled (hv : D4.valid L x w c) (hi : I ∈ c) (hq : q ∈ D4.rows I.recd) :
    RowCouple I.recd.base q.1 q.2 :=
  (hv.1 _ hi).1.2.2.2.2.2.2.2.2.1 q hq

theorem short_of_target (hv : D4.valid L x w c) (hi : I ∈ c) (hq : q ∈ D4.rows I.recd)
    {k : ℕ} (ht : q.1.tgt = some k) : D4.short q.1 = true := by
  obtain ⟨hn,hm,hd,_⟩ := coupled hv hi hq
  have hne : q.2.out ≠ .none := fun he => by rw [hn.mp he] at ht; contradiction
  have hd' (h : (∃ s, q.2.out = .dset s) ∨ (∃ w, q.2.out = .dstr w) ∨ q.2.out = .wall) :
      D4.short q.1 = true := by
    rcases hd.mp h with h|h <;> simp [D4.short,h]
  cases he : q.2.out with
  | none => contradiction
  | mat => simp [D4.short,hm.mp he]
  | wall => exact hd' (.inr (.inr he))
  | dstr w => exact hd' (.inr (.inl ⟨w,he⟩))
  | dset s => exact hd' (.inl ⟨s,he⟩)

theorem rcv_target (hv : D4.valid L x w c) (hi : I ∈ c) (hq : q ∈ D4.rows I.recd)
    (hj : J ∈ c) (hy : y ∈ D4.rows J.recd) (hr : q.2.rcv = some y.2.rid) :
    q.1.tgt = some J.recd.base.tmark ∧ (q.2.out = .wall ↔ J.recd.base.tkind = .wall) := by
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hi
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hj
  obtain ⟨_,_,_,_,_,_,hsep,_,_,hrc,hw,_⟩ := hv.2.2
  obtain ⟨j',hj',hb,hj⟩ := hrc i (mem_univ _) q hq _ hr
  have he : j' = j := by
    by_contra hne
    exact disjoint_left.mp (hsep j' hj' j (mem_univ _) hne)
      (List.mem_toFinset.mpr hb) (List.mem_toFinset.mpr
        (List.mem_map.mpr ⟨y.2,(List.of_mem_zip hy).2,rfl⟩))
  subst j'
  exact ⟨hj,hw i (mem_univ _) q hq j (mem_univ _) hj⟩

theorem row_mem (hi : I ∈ c) (hq : q ∈ D4.rows I.recd) :
    q.2 ∈ rowsOf (D4.placed c) univ := by
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hi
  exact N2.ArrView.mem_rowsOf (mem_univ i) (List.of_mem_zip hq).2

theorem view_edge (hv : D4.valid L x w c) (hi : I ∈ c) (hq : q ∈ D4.rows I.recd)
    (hj : J ∈ c) (hy : y ∈ D4.rows J.recd) (hn : J.recd.base.tkind ≠ .wall)
    (hr : q.2.rcv = some y.2.rid) :
    (arrowView (rowsOf (D4.placed c) univ)).edge (.inl q.2.rid) (.inl y.2.rid) := by
  obtain ⟨ht,hw⟩ := rcv_target hv hi hq hj hy hr
  have hne : q.2.out ≠ .none := fun he => by rw [(coupled hv hi hq).1.mp he] at ht; contradiction
  obtain ⟨_,_,_,_,_,hids,hsep,_⟩ := hv.2.2
  unfold Probe2A2.ArrowData.edge
  have he : (arrowView (rowsOf (D4.placed c) univ)).out (.inl q.2.rid) = outOf q.2 := by
    simp [arrowView,lookupR_of_mem (rowsOf_nodup hids hsep) (row_mem hi hq)]
  rw [he]
  exact N2.ArrView.edge_of_rcv hne (mt hw.mp hn) hr

theorem matrix_diff (hv : D4.valid L x w c) (hi : I ∈ c) (hq : q ∈ D4.rows I.recd)
    (hj : J ∈ c) (hy : y ∈ D4.rows J.recd)
    (hm : q.1.ch = .mat) (hr : q.2.rcv = some y.2.rid) : q.2.wd ≠ y.2.wd := by
  obtain ⟨_,_,_,_,_,hids,hsep,_,_,_,_,hconv⟩ := hv.2.2
  have hd := rowsOf_nodup hids hsep
  have hq' := lookupR_of_mem hd (row_mem hi hq)
  have hy' := lookupR_of_mem hd (row_mem hj hy)
  have he : (arrowView (rowsOf (D4.placed c) univ)).out (.inl q.2.rid) = .matrix (.inl y.2.rid) := by
    simp [arrowView,hq',outOf,(coupled hv hi hq).2.1.mpr hm,hr]
  have h := hconv.2.2.2.1 _ _ he
  intro hw
  exact h (by simp [arrowView,viewWord,hq',hy',hw])

theorem no_two_cycle (hc : c ∈ D8.placements L p x w) (hi : I ∈ c) (hq : q ∈ D4.rows I.recd)
    (hj : J ∈ c) (hy : y ∈ D4.rows J.recd) (hw : q.2.wd = y.2.wd) (hne : q.2.rid ≠ y.2.rid) :
    ¬ (q.2.rcv = some y.2.rid ∧ y.2.rcv = some q.2.rid) := by
  have hv := P7.valid_of_placement L p x w hc (List.ne_nil_of_mem hi)
  have hdec := ((of_decide_eq_true (List.mem_filter.mp hc).2).resolve_left (List.ne_nil_of_mem hi)).1
  rintro ⟨ha,hb⟩
  have hs := short_of_target hv hi hq (rcv_target hv hi hq hj hy ha).1
  have ht := short_of_target hv hj hy (rcv_target hv hj hy hi hq hb).1
  have hni := ((fields hdec hi hq).1 (by intro h; simp [D4.short,h] at hs)).1
  have hnj := ((fields hdec hj hy).1 (by intro h; simp [D4.short,h] at ht)).1
  obtain ⟨_,_,_,_,_,hids,hsep,_,_,_,_,hconv⟩ := hv.2.2
  have hd := rowsOf_nodup hids hsep
  refine no_two_cycle2 hd hconv ?_ ?_ ⟨view_edge hv hi hq hj hy hnj ha,view_edge hv hj hy hi hq hni hb⟩
  · simp [arrowView,viewWord,lookupR_of_mem hd (row_mem hi hq),lookupR_of_mem hd (row_mem hj hy),hw]
  · simpa using hne

theorem rcv_wd (hc : c ∈ D8.placements L p x w) (hi : I ∈ c) (hq : q ∈ D4.rows I.recd)
    {r : ℕ} (he : q.2.rcv = some r) :
    ∃ J ∈ c, ∃ y ∈ D4.rows J.recd, q.1.tgt = some J.recd.base.tmark ∧
      y.2.wd = J.recd.base.tmark ∧ y.2.rid = r := by
  obtain ⟨fs,F,hF,q₀,hq₀,ha,hfs,hpart⟩ := frame_of hc hi hq
  rcases S3w.arrows_cases ha with ⟨_,y,hy,a,e,b,_,hio,_,rfl⟩|
      ⟨_,a,D,f,n,_,hD,_,hfind,rfl⟩|⟨_,_,rfl⟩
  · obtain ⟨G,hG,hyG⟩ := List.mem_flatMap.mp hy
    obtain ⟨_,hgen⟩ := hfs G hG
    have hg := S3w.frame_gen hgen
    have hn : y.1.ch ≠ .stop := fun hs => by rw [(hg.stop y hyG hs).2] at hio; contradiction
    obtain ⟨J,hJ,ht,hsm⟩ := hpart G hG
    obtain ⟨u,hu,hsu⟩ := S3w.forall₂_mem_left hsm hyG
    have hw := (hg.termWd y hyG hn).trans ht.symm
    exact ⟨J,hJ,u,hu,congrArg some hw,hsu.wd.trans hw,hsu.rid.trans (Option.some.inj he)⟩
  · obtain ⟨G,hG,hdg⟩ := List.mem_flatMap.mp hD
    obtain ⟨_,hgen⟩ := hfs G hG
    have hg := S3w.frame_gen hgen
    have ho := S3w.decl_facts hg hdg
    obtain ⟨z,hz,hrid,hwd⟩ := ho.carrier f (S3w.face_of_find hfind) r he
    rw [← S3w.rows_snd hg.len] at hz
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
    obtain ⟨J,hJ,ht,hsm⟩ := hpart G hG
    obtain ⟨u,hu,hsu⟩ := S3w.forall₂_mem_left hsm hy
    exact ⟨J,hJ,u,hu,congrArg some (ho.owner.trans ht.symm),
      hsu.wd.trans (hwd.trans ht.symm),hsu.rid.trans hrid⟩
  · obtain ⟨_,hg⟩ := hfs F hF
    rw [((S3w.frame_gen hg).row _ hq₀).rcv] at he
    contradiction

theorem owner_unique (hv : D4.valid L x w c) (hi : I ∈ c) (hj : J ∈ c)
    (he : I.recd.base.tmark = J.recd.base.tmark) : I = J := by
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hi
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hj
  obtain ⟨_,_,_,_,_,_,_,_,htmark,_⟩ := hv.2.2
  exact congrArg (fun k => c.get k) (htmark i (mem_univ _) j (mem_univ _) he)

theorem receiver (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (hc : c ∈ D8.placements L p x w) (hi : I ∈ c) (hq : q ∈ D4.rows I.recd)
    {k : ℕ} (ht : q.1.tgt = some k) :
    ∃ J ∈ c, J.recd.base.tmark = k ∧ (J.recd.base.tkind ≠ .wall →
      ∃ y ∈ D4.rows J.recd, y.1.ch ≠ .stop ∧ q.2.rcv = some y.2.rid) := by
  have hv := P7.valid_of_placement L p x w hc (List.ne_nil_of_mem hi)
  have hco := coupled hv hi hq
  obtain ⟨_,_,_,ha,_,_,_,_,_,_,hw,_⟩ := hv.2.2
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hi
  have hi := c.get_mem i
  have hm : k ∈ (D4.placed c i).base.tgts :=
    List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨_,(List.of_mem_zip hq).1,ht⟩)
  obtain ⟨j,hj,hjk⟩ := ha i (mem_univ _) k hm
  refine ⟨c.get j,c.get_mem j,hjk,fun hn => ?_⟩
  have hw' : q.2.out ≠ .wall := mt (hw i (mem_univ _) q hq j hj
    (ht.trans (congrArg some hjk.symm))).mp hn
  have hn' : q.2.out ≠ .none := fun he => by rw [hco.1.mp he] at ht; contradiction
  obtain ⟨r,he⟩ := Option.isSome_iff_exists.mp (hco.2.2.2.2.2.1 hn' hw')
  obtain ⟨J,hJ,y,hy,ht',hw'',rfl⟩ := rcv_wd hc hi hq he
  obtain rfl : J = c.get j := owner_unique hv hJ (c.get_mem j)
    ((Option.some.inj (ht'.symm.trans ht)).trans hjk.symm)
  exact ⟨y,hy,fun h => (stop_lt hd hr hg hc hJ hy h).ne hw'',he⟩
end CritFPTAS.CA1V2J.P16.P16K3.ReqLand
