import CritFPTAS.CA1V2_P7K_S2w_Count
import CritFPTAS.CA1V2_P7_Blockers

/-!
# P7K Step 2: the fibre count on the unfiltered list (cover.md:41)

`step2_proof : Step2 hd Q ε h p x`. For a residual history `r` on a live path and a grouping
`bs`, every scalar-arrow class `e` of the unfiltered placements `placedNF` occurs exactly
`P7.choices x (e.flatMap (tags L₀ x w))` times.

Proof. A class `e` is the stripped image of one placement `c₀`, built from frames `fs₀` and row
choices `qss₀`. A placement has the class `e` exactly when it is built from the same frames and
row choices with the same erasure (`frames_of_strip`, `strip_build`); every such choice is a valid
placement (`vp_transfer`, claim (ii) of reports/P7K-plan.md §3), and different choices give
different placements (`build_inj`, claim (i)). The choices are counted row by row
(`card_all`): a demand row at tag `a` has `m_a + n_a − 1` landings (claim (iii)) and there are
`m_a` such rows (claim (iv)), which is `P7.choices` (`prod_eq_choices`).
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P7K
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words
open S2w

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {d m : ℕ}

namespace S2w

/-! ## The unfiltered placements -/

open Classical in
theorem mem_placedNF {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
    {hs : List (Replay d x.t)} {c : List (Part d x.t)} :
    c ∈ placedNF L p x w hs ↔ c ∈ D4.decorate L p x w hs ∧ c ≠ [] ∧ validNF L x w c := by
  simp only [placedNF, List.mem_filter, Finset.mem_toList, Bool.not_eq_true',
    List.isEmpty_eq_false_iff, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨hm, hn⟩, hd, hv⟩
    rw [P7.Stretch.menu_hist L p x hm] at hd
    exact ⟨hd, hn, hv⟩
  · rintro ⟨hd, hn, hv⟩
    have hm : c ∈ D4.menus L p x hs :=
      Finset.mem_biUnion.mpr ⟨w, Finset.mem_univ _, List.mem_toFinset.mpr hd⟩
    exact ⟨⟨hm, hn⟩, by rw [P7.Stretch.menu_hist L p x hm]; exact hd, hv⟩

open Classical in
theorem placedNF_nodup (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)
    (hs : List (Replay d x.t)) : (placedNF L p x w hs).Nodup :=
  ((Finset.nodup_toList _).filter _).filter _

/-! ## The terminals of a residual grouping -/

theorem terminal_restrictTo (g R : ℕ) {t : ℕ} (a : Replay d t) (b : D4.Block d) :
    D4.terminal (D4.restrictTo g R a b) = b.terminal := by
  unfold D4.terminal D4.restrictTo D4.Block.work
  simp

theorem wallBlocks_terminal {g : ℕ} {t : ℕ} {a : Replay d t} {lo hi : ℕ} {att : List (Rec d)}
    {ws : List (WWord d)} {b : D4.Block d} (hb : b ∈ D4.wallBlocks g a lo hi att ws) :
    ∃ lo' hi' att', b.terminal = .ob lo' hi' att' := by
  unfold D4.wallBlocks at hb
  split at hb
  · simp at hb
  · rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨_, _, _, rfl⟩
    · obtain ⟨u, _, rfl⟩ := List.mem_map.mp hb
      exact ⟨_, _, _, rfl⟩

theorem group_terminal {g : ℕ} {t : ℕ} {a : Replay d t} (work : List (Item d)) :
    ∀ (ws : List (WWord d)) (bs : List (D4.Block d)), bs ∈ D4.group g a work ws →
      ∀ b ∈ bs, ∀ u, b.terminal = .wd u → Item.wd u ∈ work := by
  induction work with
  | nil =>
    intro ws bs hbs b hb u hu
    unfold D4.group at hbs
    split at hbs
    · rcases List.mem_singleton.mp hbs with rfl
      simp at hb
    · simp at hbs
  | cons it rest ih =>
    intro ws bs hbs b hb u hu
    cases it with
    | ob lo hi att =>
      unfold D4.group at hbs
      obtain ⟨bs', hbs', rfl⟩ := List.mem_map.mp hbs
      rcases List.mem_append.mp hb with hb | hb
      · obtain ⟨lo', hi', att', ht⟩ := wallBlocks_terminal hb
        rw [ht] at hu
        cases hu
      · exact List.mem_cons_of_mem _ (ih [] bs' hbs' b hb u hu)
    | wd v =>
      unfold D4.group at hbs
      split at hbs
      · simp at hbs
      · have hclose : bs ∈ (D4.group g a rest []).map (⟨ws, .wd v⟩ :: ·) →
            Item.wd u ∈ Item.wd v :: rest := by
          intro hbs'
          obtain ⟨bs', hbs'', rfl⟩ := List.mem_map.mp hbs'
          rcases List.mem_cons.mp hb with rfl | hb
          · cases hu; exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (ih [] bs' hbs'' b hb u hu)
        split at hbs
        · rcases List.mem_append.mp hbs with h | h
          · exact hclose h
          · exact List.mem_cons_of_mem _ (ih _ bs h b hb u hu)
        · exact hclose hbs

/-- On a residual history the marks of the work list are path positions. -/
theorem residual_marks {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
    (hR : 1 ≤ p.R) (hg : 2 ≤ L.block.g) {r : Replay d x.t} (hr : r ∈ P7.residual L p x w) :
    ∀ y ∈ r.work, D4.mark y ≤ x.t := by
  have ha : r ∈ P3.layer L p x w (rounds L p x (permanents x.P w)) := (List.mem_filter.mp hr).1
  have hi := (P3.layer_valid p x L w hR hg ha).1
  intro y hy
  exact (P7.Stretch.mark_bounds hi hy).2.trans (P7.Stretch.bounds_layer hR hg ha y hy)

/-! ## The relanded family of a decoration -/

section Family
variable (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)

/-- The signed records of a wiring, indexed by the frames. -/
def recs (ms : List (D4.Inc d)) (fs : List (D4.Frame d x.t)) (qss : List (List (D4.Inc d))) :
    Fin fs.length → IRec2 d :=
  fun i => D4.signed ms (wfr fs[i.val] (qss[i.val]?.getD [])).recd

theorem build_getElem (ms : List (D4.Inc d)) {fs : List (D4.Frame d x.t)}
    {qss : List (List (D4.Inc d))} (hl : qss.length = fs.length) (i : ℕ) (hi : i < fs.length) :
    (build L x w ms fs qss)[i]'(by rw [build_length L x w ms hl]; exact hi) =
      D4.emit L x w ms (wfr fs[i] (qss[i]?.getD [])) := by
  have hi' : i < qss.length := hl ▸ hi
  rw [List.getElem?_eq_getElem hi']
  simp only [build, List.getElem_map, List.getElem_zipWith, Option.getD_some]

theorem validNF_iff_recs (ms : List (D4.Inc d)) {fs : List (D4.Frame d x.t)}
    {qss : List (List (D4.Inc d))} (hl : qss.length = fs.length) :
    validNF L x w (build L x w ms fs qss) ↔
      VP L.block x.t (permanents x.P w) (recs x ms fs qss) := by
  have hlen := build_length L x w ms hl
  have hv : validNF L x w (build L x w ms fs qss) ↔
      VP L.block x.t (permanents x.P w) (D4.placed (build L x w ms fs qss)) := by
    unfold validNF VP
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨fun i => h1 _ (List.get_mem _ i), h2, h3⟩
    · rintro ⟨h1, h2, h3⟩
      refine ⟨fun P hP => ?_, h2, h3⟩
      obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hP
      exact h1 i
  rw [hv, vp_cast hlen.symm]
  have he : (fun i : Fin fs.length => D4.placed (build L x w ms fs qss) (Fin.cast hlen.symm i)) =
      recs x ms fs qss := by
    funext i
    unfold D4.placed recs
    rw [List.get_eq_getElem]
    exact congrArg Part.recd (build_getElem L x w ms hl i.val i.isLt)
  rw [he]

theorem recs_reland (ms : List (D4.Inc d)) {fs : List (D4.Frame d x.t)}
    {qss qss₀ : List (List (D4.Inc d))}
    (he : List.Forall₂ (fun qs qs₀ => qs.map er = qs₀.map er) qss qss₀) :
    recs x ms fs qss = relandF (recs x ms fs qss₀) (fun i => qss[i.val]?.getD []) := by
  funext i
  unfold recs relandF
  apply signed_reland x ms
  apply unw_of_er
  by_cases hi : i.val < qss.length
  · have hi₀ : i.val < qss₀.length := by rw [← he.length_eq]; exact hi
    rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi₀]
    exact (List.forall₂_iff_get.mp he).2 i.val hi hi₀
  · have hi₀ : ¬ i.val < qss₀.length := by rw [← he.length_eq]; exact hi
    rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

end Family

/-! ## The hypotheses of the transfer, from the frames -/

section Frames
variable (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)

theorem frames_ok {hs : List (Replay d x.t)} {fs : List (D4.Frame d x.t)}
    (hfs : List.Forall₂ (fun F h => F ∈ D4.frames L p x w h) fs hs) : ∀ F ∈ fs, FrameOK x F := by
  intro F hF
  obtain ⟨h, _, hFh⟩ := exists_of_forall₂ hfs F hF
  exact frame_ok hFh

theorem rows_recs (ms : List (D4.Inc d)) (fs : List (D4.Frame d x.t)) (qss : List (List (D4.Inc d)))
    (i : Fin fs.length) : D4.rows (recs x ms fs qss i) = qss[i.val]?.getD [] :=
  rows_project (fs[i.val]).recd.base (qss[i.val]?.getD [])

theorem choice_at {ds : List (D4.Declaration x.V)} {rs : List (D4.Inc d)} {fs : List (D4.Frame d x.t)}
    {qss : List (List (D4.Inc d))} (hq : List.Forall₂ (fun qs F => qs ∈ AQ x w ds rs F) qss fs)
    (i : Fin fs.length) : qss[i.val]?.getD [] ∈ AQ x w ds rs fs[i.val] := by
  have hi : i.val < qss.length := by rw [hq.length_eq]; exact i.isLt
  rw [List.getElem?_eq_getElem hi, Option.getD_some]
  exact (List.forall₂_iff_get.mp hq).2 i.val hi i.isLt

theorem rx_recs_map {ds : List (D4.Declaration x.V)} {rs : List (D4.Inc d)} (ms : List (D4.Inc d))
    {fs : List (D4.Frame d x.t)} (hfr : ∀ F ∈ fs, FrameOK x F) {qss : List (List (D4.Inc d))}
    (hq : List.Forall₂ (fun qs F => qs ∈ AQ x w ds rs F) qss fs) (i : Fin fs.length) {β : Type}
    (g : RowX d → β) (hg : ∀ q : D4.Inc d, g (unw q).2 = g q.2) :
    (recs x ms fs qss i).rx.map g = fs[i.val].recd.rx.map g := by
  have hF := hfr _ (List.getElem_mem i.isLt)
  have hb := bare_qs (fun q hq => (hF.row q hq).bare) (choice_at x w hq i)
  change ((qss[i.val]?.getD []).map Prod.snd).map g = _
  rw [← rows_snd hF.len, ← hb, List.map_map, List.map_map, List.map_map]
  exact List.map_congr_left (fun q _ => (hg q).symm)

theorem global_of_frames {hs : List (Replay d x.t)} {fs : List (D4.Frame d x.t)}
    (hfs : List.Forall₂ (fun F h => F ∈ D4.frames L p x w h) fs hs)
    {qss₀ qss : List (List (D4.Inc d))}
    (hq₀ : List.Forall₂ (fun qs F => qs ∈ AQ x w (dsOf x w L fs) (rsOf fs) F) qss₀ fs)
    (hq : List.Forall₂ (fun qs F => qs ∈ AQ x w (dsOf x w L fs) (rsOf fs) F) qss fs)
    (he : List.Forall₂ (fun qs qs₀ => qs.map er = qs₀.map er) qss qss₀)
    (ms : List (D4.Inc d)) (hbound : ∀ F ∈ fs, F.recd.base.tmark ≤ x.t) :
    Global x w (recs x ms fs qss₀) (fun i => qss[i.val]?.getD []) (dsOf x w L fs) x.t := by
  have hfr := frames_ok L p x w hfs
  refine ⟨fun i => ?_, fun i => ?_, ?_, fun i => ?_, fun j => hbound fs[j.val] (List.getElem_mem j.isLt),
    fun i => ?_⟩
  · change ((qss₀[i.val]?.getD []).map Prod.snd).length = ((qss₀[i.val]?.getD []).map Prod.fst).length
    simp
  · rw [rows_recs]
    have hF := hfr _ (List.getElem_mem i.isLt)
    apply relRows (fun q hq => (hF.row q hq).bare) (choice_at x w hq i) (choice_at x w hq₀ i)
    have hi : i.val < qss.length := by rw [hq.length_eq]; exact i.isLt
    have hi₀ : i.val < qss₀.length := by rw [hq₀.length_eq]; exact i.isLt
    rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi₀]
    exact (List.forall₂_iff_get.mp he).2 i.val hi hi₀
  · intro D hD
    obtain ⟨F, hF, hDF⟩ := List.mem_flatMap.mp hD
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hF
    let jj : Fin fs.length := ⟨j, hj⟩
    have hFo := hfr _ hF
    have hown := (decls_ids L x w fs[j].hist fs[j].recd).1 D hDF
    have hwd : ∀ q ∈ D4.rows fs[j].recd, q.1.ch ≠ .stop → q.2.wd = fs[j].recd.base.tmark := hFo.wd
    have hmap := rx_recs_map x w ms hfr hq₀ jj (fun y => (y.wd, y.rid)) (fun _ => rfl)
    refine ⟨jj, hown.1, hown.2.2, ?_, ?_, ?_⟩
    · intro f hf r' hr'
      obtain ⟨y, hy, hyr, hyw⟩ := decls_carrier L x w hwd hDF hf hr'
      have hmem : (y.wd, y.rid) ∈ (recs x ms fs qss₀ jj).rx.map (fun y => (y.wd, y.rid)) := by
        rw [hmap]; exact List.mem_map_of_mem hy
      obtain ⟨y', hy', hyy⟩ := List.mem_map.mp hmem
      simp only [Prod.mk.injEq] at hyy
      exact ⟨y', hy', hyy.2.trans hyr, hyy.1.trans hyw⟩
    · intro hk f hf
      have hk' : D4.kind (D4.terminal fs[j].hist) ≠ .wall := by rw [← hFo.tkind]; exact hk
      cases ht : D4.terminal fs[j].hist with
      | ob lo hi att => rw [ht] at hk'; exact absurd rfl hk'
      | wd u =>
        obtain ⟨q, hq', hqc⟩ := hFo.free hk
        exact decls_carrier_some L x w ht ⟨q.2, rows_mem_rx hq', hFo.wd q hq' hqc⟩ hDF hf
    · intro hs
      have hfront : D ∈ frontD L x w fs[j].recd := by
        rw [decls_eq] at hDF
        rcases List.mem_append.mp hDF with h | h
        · exact h
        · exfalso
          cases ht : D4.terminal fs[j].hist with
          | ob lo hi att => rw [(backD_ob L x w ht h).str] at hs; cases hs
          | wd u =>
            rw [backD_wd L x w ht] at h
            rcases List.mem_singleton.mp h with rfl
            cases hs
      have hff := front_facts L x w hfront
      refine ⟨fun he' => hff.ne (hFo.str.mpr he'), ?_⟩
      intro f hf
      obtain ⟨i0, hfa⟩ := hff.faces
      rw [hfa] at hf
      rw [stretchFaces_carrier L x w hf]
      exact (firstOfWord_rel hmap _).symm
  · intro q hq' hd
    rw [rows_recs] at hq'
    have hF := hfr _ (List.getElem_mem i.isLt)
    obtain ⟨f, hf, hqf⟩ := exists_of_forall₂ (forall₂_arrows (choice_at x w hq₀ i)) q hq'
    have hu : unw q = f := by rw [unw_arrow hqf, (hF.row f hf).bare]
    have hdf : D4.demand f.1 = true := by rw [← hu]; exact hd
    have hch : f.1.ch ≠ .stop := by intro h; simp [D4.demand, h] at hdf
    have hw : q.2.wd = f.2.wd := by
      have := congrArg (fun z : D4.Inc d => z.2.wd) hu; exact this
    exact ⟨hw.trans (hF.wd f hf hch), hF.dem f hf hch⟩
  · intro y hy
    have hF := hfr _ (List.getElem_mem i.isLt)
    obtain ⟨q, hq', rfl⟩ := List.mem_map.mp hy
    obtain ⟨f, hf, hqf⟩ := exists_of_forall₂ (forall₂_arrows (choice_at x w hq₀ i)) q hq'
    have hu : unw q = f := by rw [unw_arrow hqf, (hF.row f hf).bare]
    have hc : q.2.cp = f.2.cp := by
      have := congrArg (fun z : D4.Inc d => z.2.cp) hu; exact this
    exact hc.trans (hF.row f hf).cp

/-- Different frames or erased choices are seen by the strip. -/
theorem strip_inv {hs : List (Replay d x.t)} {fs fs' : List (D4.Frame d x.t)}
    (hfs : List.Forall₂ (fun F h => F ∈ D4.frames L p x w h) fs hs)
    (hfs' : List.Forall₂ (fun F h => F ∈ D4.frames L p x w h) fs' hs)
    {ds ds' : List (D4.Declaration x.V)} {rs rs' : List (D4.Inc d)}
    {qss qss' : List (List (D4.Inc d))}
    (hq : List.Forall₂ (fun qs F => qs ∈ AQ x w ds rs F) qss fs)
    (hq' : List.Forall₂ (fun qs F => qs ∈ AQ x w ds' rs' F) qss' fs') {ms ms' : List (D4.Inc d)}
    (he : P7.stripped L x (build L x w ms fs qss) = P7.stripped L x (build L x w ms' fs' qss')) :
    fs = fs' ∧ List.Forall₂ (fun qs qs' => qs.map er = qs'.map er) qss qss' := by
  induction hfs generalizing fs' qss qss' with
  | nil =>
    cases hfs'
    cases hq
    cases hq'
    exact ⟨rfl, List.Forall₂.nil⟩
  | @cons F h fs hs hF _ ih =>
    cases hfs' with
    | @cons F' _ fs' _ hF' hfsT =>
      cases hq with
      | @cons qs _ qss _ hqs hqT =>
        cases hq' with
        | @cons qs' _ qss' _ hqs' hqT' =>
          unfold build P7.stripped at he
          simp only [List.zipWith_cons_cons, List.map_cons, List.cons.injEq] at he
          obtain ⟨h1, h2⟩ := frames_of_strip L p x w hF hF' hqs hqs' he.1
          obtain ⟨h3, h4⟩ := ih hfsT hqT hqT' he.2
          exact ⟨by rw [h1, h3], List.Forall₂.cons h2 h4⟩

theorem rel_all {ds : List (D4.Declaration x.V)} {rs : List (D4.Inc d)}
    {fs : List (D4.Frame d x.t)} (hfr : ∀ F ∈ fs, FrameOK x F) {qss qss₀ : List (List (D4.Inc d))}
    (hq : List.Forall₂ (fun qs F => qs ∈ AQ x w ds rs F) qss fs)
    (hq₀ : List.Forall₂ (fun qs F => qs ∈ AQ x w ds rs F) qss₀ fs)
    (he : List.Forall₂ (fun qs qs₀ => qs.map er = qs₀.map er) qss qss₀) :
    List.Forall₂ (List.Forall₂ (RelRow x w ds)) qss qss₀ := by
  induction hq generalizing qss₀ with
  | nil => cases he; exact List.Forall₂.nil
  | @cons qs F qss fs hqs _ ih =>
    cases hq₀ with
    | @cons qs₀ _ qss₀ _ hqs₀ hq₀' =>
      cases he with
      | cons he1 he2 =>
        have hF := hfr F List.mem_cons_self
        exact List.Forall₂.cons (relRows (fun q hq => (hF.row q hq).bare) hqs hqs₀ he1)
          (ih (fun F' hF' => hfr F' (List.mem_cons_of_mem _ hF')) hq₀' he2)

theorem forall₂_of_map_eq {α β : Type} (f : α → β) :
    ∀ {l l' : List α}, l.map f = l'.map f → List.Forall₂ (fun a b => f a = f b) l l'
  | [], [], _ => List.Forall₂.nil
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | a :: l, b :: l', h => by
    simp only [List.map_cons, List.cons.injEq] at h
    exact List.Forall₂.cons h.1 (forall₂_of_map_eq f h.2)

theorem tags_build {fs : List (D4.Frame d x.t)} (hfr : ∀ F ∈ fs, FrameOK x F)
    {ds : List (D4.Declaration x.V)} {rs : List (D4.Inc d)} (ms : List (D4.Inc d))
    {qss : List (List (D4.Inc d))} (hq : List.Forall₂ (fun qs F => qs ∈ AQ x w ds rs F) qss fs) :
    (build L x w ms fs qss).flatMap (tags L x w) = (dsOf x w L fs).map D4.Declaration.tags := by
  unfold build dsOf
  induction hq with
  | nil => rfl
  | @cons qs F qss fs hqs _ ih =>
    have hF := hfr F List.mem_cons_self
    simp only [List.zipWith_cons_cons, List.map_cons, List.flatMap_cons, List.map_append]
    rw [ih (fun F' hF' => hfr F' (List.mem_cons_of_mem _ hF'))]
    congr 1
    change (D4.declarations L x w F.hist (D4.signed ms (wfr F qs).recd)).map D4.Declaration.tags = _
    have hb := bare_qs (fun q hq => (hF.row q hq).bare) hqs
    have hu : (D4.rows (D4.signed ms (wfr F qs).recd)).map unw = (D4.rows F.recd).map unw := by
      rw [rows_signed, show D4.rows (wfr F qs).recd = qs from rows_project _ _, hb]
      exact ((List.map_congr_left (fun q hq => (hF.row q hq).bare)).trans (List.map_id _)).symm
    rw [decls_congr L x w (h := F.hist) (I := D4.signed ms (wfr F qs).recd) (J := F.recd)
      (by change (qs.map Prod.snd).length = (qs.map Prod.fst).length; simp) hF.len rfl rfl rfl rfl hu]

end Frames

theorem map_eq_of_forall₂ {α β : Type} (f : α → β) {l l' : List α}
    (h : List.Forall₂ (fun a b => f a = f b) l l') : l.map f = l'.map f := by
  induction h with
  | nil => rfl
  | cons hab _ ih => rw [List.map_cons, List.map_cons, hab, ih]

/-! ## The count -/

section Count
variable (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)

open Classical in
theorem fibre_count (hR : 1 ≤ p.R) (hg : 2 ≤ L.block.g) {r : Replay d x.t}
    (hr : r ∈ P7.residual L p x w) {bs : List (D4.Block d)}
    (hbs : bs ∈ D4.group L.block.g r r.work []) :
    letI : BEq (List (Part d x.t)) := instBEqOfDecidableEq
    let cs := (placedNF L p x w (bs.map (D4.restrictTo L.block.g p.R r))).map (P7.stripped L x)
    ∀ e ∈ cs, cs.count e = P7.choices x (e.flatMap (tags L x w)) := by
  letI : BEq (List (Part d x.t)) := instBEqOfDecidableEq
  intro cs e he
  obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp he
  obtain ⟨hdec₀, hne₀, hv₀⟩ := mem_placedNF.mp hc₀
  obtain ⟨fs, hfs, qss₀, hq₀, hcyc₀, rfl⟩ := (mem_decorate x w).mp hdec₀
  have hfs' : List.Forall₂ (fun F h => F ∈ D4.frames L p x w h) fs
      (bs.map (D4.restrictTo L.block.g p.R r)) :=
    List.forall₂_map_right_iff.mp (mem_product.mp hfs)
  have hfr := frames_ok L p x w hfs'
  have hb : ∀ F ∈ fs, ∀ q ∈ D4.rows F.recd, unw q = q := fun F hF q hq => ((hfr F hF).row q hq).bare
  have hl₀ : qss₀.length = fs.length := hq₀.length_eq
  have hc₀def : (List.zipWith wfr fs qss₀).map (D4.emit L x w (D4.matrix (List.zipWith wfr fs qss₀))) =
      build L x w (D4.matrix (List.zipWith wfr fs qss₀)) fs qss₀ := rfl
  rw [hc₀def] at hv₀ hne₀ he hc₀ ⊢
  have hV₀ := (validNF_iff_recs L x w _ hl₀).mp hv₀
  obtain ⟨-, -, -, -, -, -, -, -, v9, -, -, -⟩ := hV₀.2.2
  have hnd : (fs.map fun F => F.recd.base.tmark).Nodup := by
    rw [List.nodup_iff_injective_get]
    intro i j hij
    simp only [List.get_eq_getElem, List.getElem_map] at hij
    have := v9 (Fin.cast (List.length_map _) i) (mem_univ _) (Fin.cast (List.length_map _) j)
      (mem_univ _) hij
    exact Fin.ext (by simpa using congrArg Fin.val this)
  have hids : ((dsOf x w L fs).map D4.Declaration.id).Nodup := by
    rw [dsOf, List.map_flatMap, List.nodup_flatMap]
    refine ⟨fun F _ => (decls_ids L x w F.hist F.recd).2, ?_⟩
    have hp : fs.Pairwise (fun F F' => F.recd.base.tmark ≠ F'.recd.base.tmark) :=
      List.pairwise_map.mp hnd
    refine hp.imp (fun {F F'} hne => ?_)
    simp only [Function.onFun]
    intro k hk hk'
    obtain ⟨D, hD, rfl⟩ := List.mem_map.mp hk
    obtain ⟨D', hD', hDD⟩ := List.mem_map.mp hk'
    apply hne
    rw [← ((decls_ids L x w F.hist F.recd).1 D hD).2.1,
      ← ((decls_ids L x w F'.hist F'.recd).1 D' hD').2.1, hDD]
  have hbound : ∀ F ∈ fs, F.recd.base.tmark ≤ x.t := by
    intro F hF
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hF
    obtain ⟨h', hh', hFh⟩ := exists_of_forall₂ hfs' _ hF
    have hFo := hfr _ hF
    have hhist : fs[j].hist = h' := (frame_mem hFh).1
    rw [hFo.tmark, hhist]
    obtain ⟨b, hb', rfl⟩ := List.mem_map.mp hh'
    rw [terminal_restrictTo]
    cases hbt : b.terminal with
    | wd u =>
      exact residual_marks hR hg hr _ (group_terminal r.work [] bs hbs b hb' u hbt)
    | ob lo hi att =>
      have hob := (hV₀.1 ⟨j, hj⟩).2
      have htk : (recs x (D4.matrix (List.zipWith wfr fs qss₀)) fs qss₀ ⟨j, hj⟩).base.tkind =
          OKind.wall := by
        change fs[j].recd.base.tkind = _
        rw [hFo.tkind, hhist, terminal_restrictTo, hbt]
        rfl
      unfold D4.obstacles at hob
      rw [if_pos htk] at hob
      obtain ⟨-, ⟨o, ho, hso, -⟩, -⟩ := hob.2
      have hts : (recs x (D4.matrix (List.zipWith wfr fs qss₀)) fs qss₀ ⟨j, hj⟩).base.term.s = lo := by
        change fs[j].recd.base.term.s = lo
        obtain ⟨-, s, -, front, -, back, -, hrec⟩ := frame_mem hFh
        rw [hrec]
        change (D4.termRec p.R (D4.restrictTo L.block.g p.R r b).src
          (D4.terminal (D4.restrictTo L.block.g p.R r b))).s = lo
        rw [terminal_restrictTo, hbt]
        rfl
      have hpo := P3.perm_bound x w o ho
      change lo ≤ x.t
      omega
  set ms₀ := D4.matrix (List.zipWith wfr fs qss₀) with hms₀
  set A := (D4.product (fs.map (AQ x w (dsOf x w L fs) (rsOf fs)))).filter
    fun qss => decide (qss.map (·.map er) = qss₀.map (·.map er)) with hA
  have hset : ((placedNF L p x w (bs.map (D4.restrictTo L.block.g p.R r))).filter fun c =>
      decide (P7.stripped L x c = P7.stripped L x (build L x w ms₀ fs qss₀))).toFinset =
      A.toFinset.image (build L x w ms₀ fs) := by
    ext c
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, Finset.mem_image]
    constructor
    · rintro ⟨hc, hst⟩
      obtain ⟨hdec, -, -⟩ := mem_placedNF.mp hc
      obtain ⟨fs', hfs1, qss, hq, -, rfl⟩ := (mem_decorate x w).mp hdec
      have hfs1' := List.forall₂_map_right_iff.mp (mem_product.mp hfs1)
      have hst' : P7.stripped L x (build L x w (D4.matrix (List.zipWith wfr fs' qss)) fs' qss) =
          P7.stripped L x (build L x w ms₀ fs qss₀) := hst
      obtain ⟨rfl, hER⟩ := strip_inv L p x w hfs1' hfs' hq hq₀ hst'
      have hrel := rel_all x w hfr hq hq₀ hER
      have hmat : D4.matrix (List.zipWith wfr fs' qss) = ms₀ := matrix_rel hq.length_eq hl₀ hrel
      refine ⟨qss, List.mem_filter.mpr ⟨mem_product.mpr (List.forall₂_map_right_iff.mpr hq), ?_⟩, ?_⟩
      · exact decide_eq_true (map_eq_of_forall₂ _ hER)
      · change build L x w ms₀ fs' qss =
          (List.zipWith wfr fs' qss).map (D4.emit L x w (D4.matrix (List.zipWith wfr fs' qss)))
        rw [hmat]
        rfl
    · rintro ⟨qss, hqA, rfl⟩
      obtain ⟨hqP, hqE⟩ := List.mem_filter.mp hqA
      have hq := List.forall₂_map_right_iff.mp (mem_product.mp hqP)
      have hER : List.Forall₂ (fun qs qs₀ => qs.map er = qs₀.map er) qss qss₀ :=
        forall₂_of_map_eq _ (of_decide_eq_true hqE)
      have hrel := rel_all x w hfr hq hq₀ hER
      have hmat : D4.matrix (List.zipWith wfr fs qss) = ms₀ := matrix_rel hq.length_eq hl₀ hrel
      refine ⟨mem_placedNF.mpr ⟨?_, ?_, ?_⟩, strip_build L x w ms₀ hER hl₀⟩
      · refine (mem_decorate x w).mpr ⟨fs, hfs, qss, hq, by rw [hmat]; exact hcyc₀, ?_⟩
        change build L x w ms₀ fs qss = _
        rw [hmat]
        rfl
      · intro hnil
        have h1 := congrArg List.length hnil
        rw [build_length L x w ms₀ hq.length_eq] at h1
        apply hne₀
        apply List.length_eq_zero_iff.mp
        rw [build_length L x w ms₀ hl₀]
        simpa using h1
      · rw [validNF_iff_recs L x w ms₀ hq.length_eq, recs_reland x ms₀ hER]
        exact vp_transfer hV₀ (global_of_frames L p x w hfs' hq₀ hq hER ms₀ hbound)
  have hcount : ((placedNF L p x w (bs.map (D4.restrictTo L.block.g p.R r))).map
      (P7.stripped L x)).count (P7.stripped L x (build L x w ms₀ fs qss₀)) =
      ((placedNF L p x w (bs.map (D4.restrictTo L.block.g p.R r))).filter fun c =>
        decide (P7.stripped L x c = P7.stripped L x (build L x w ms₀ fs qss₀))).toFinset.card := by
    rw [List.count_eq_countP, List.countP_map, List.countP_eq_length_filter,
      card_toFinset_nodup ((placedNF_nodup L p x w _).filter _)]
    rfl
  have hinj : Set.InjOn (build L x w ms₀ fs) A.toFinset := by
    intro qss hqss qss' hqss' he'
    have h1 := (List.mem_filter.mp (List.mem_toFinset.mp hqss)).1
    have h2 := (List.mem_filter.mp (List.mem_toFinset.mp hqss')).1
    exact build_inj L x w ms₀ (List.forall₂_map_right_iff.mp (mem_product.mp h1)).length_eq
      (List.forall₂_map_right_iff.mp (mem_product.mp h2)).length_eq he'
  change ((placedNF L p x w (bs.map (D4.restrictTo L.block.g p.R r))).map
      (P7.stripped L x)).count (P7.stripped L x (build L x w ms₀ fs qss₀)) = _
  rw [hcount, hset, Finset.card_image_of_injOn hinj, hA, card_all hb hq₀,
    prod_eq_choices L x w hfr hnd hids (rsOf fs), P7.tags_many L x w,
    tags_build L x w hfr ms₀ hq₀]

end Count

end S2w

private theorem gap_two' (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) :
    2 ≤ (plan hd Q ε h).block.g :=
  le_trans (by decide : 2 ≤ 6) (le_max_left _ _)

/-- **Step 2 (fibre count, cover.md:41).** -/
theorem step2_proof (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par)
    (x : Instc d) : Step2 hd Q ε h p x := by
  intro hx w _ r hr bs hbs
  exact S2w.fibre_count (plan hd Q ε h) p x w hx.1 (gap_two' hd Q ε h) hr hbs

end CritFPTAS.CA1V2J.P7K
