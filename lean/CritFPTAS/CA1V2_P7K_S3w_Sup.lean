import CritFPTAS.CA1V2_P7K_S3w_Assemble
import CritFPTAS.CA1V2_P7K_S3w_Sub

/-!
# CA-1 v2, P7K, Step 3 (reverse inclusion). Every covered pre-placement is a class

Given a covered valid pre-placement, land every demand on one of its admissible declared sets
(`pick`, cover.md:32). The result is a wiring of `D4.decorate` with the same matrix rows
(`matrix_pick`); stripping it returns the pre-placement (`strip_emit`, `erase_pick`), and on
frames satisfying `Ctx` it passes `validNF` (`valid_wired`), so it lies in `placedNF`
(`classes_sup`).
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P7K.S3w
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {d m : ℕ}

open Classical in
/-- One admissible landing for each covered demand, the identity elsewhere. -/
def pick (x : Instc d) (w : Word d x.t) (DS : List (D4.Declaration x.V)) (q : D4.Inc d) :
    D4.Inc d :=
  if h : D4.demand q.1 = true ∧
      ∃ q', ∃ a, D4.tagOf x q.1 = some a ∧ ∃ D ∈ DS, D4.land x w q a D = some q'
  then Classical.choose h.2 else q

variable {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}

theorem pick_spec {DS : List (D4.Declaration x.V)} {q : D4.Inc d} (hd : D4.demand q.1 = true)
    (hc : ∃ a, D4.tagOf x q.1 = some a ∧ ∃ D ∈ DS, (D4.land x w q a D).isSome) :
    ∃ a, D4.tagOf x q.1 = some a ∧ ∃ D ∈ DS, D4.land x w q a D = some (pick x w DS q) := by
  classical
  have hex : ∃ q', ∃ a, D4.tagOf x q.1 = some a ∧ ∃ D ∈ DS, D4.land x w q a D = some q' := by
    obtain ⟨a, ha, D, hD, hl⟩ := hc
    obtain ⟨q', hq'⟩ := Option.isSome_iff_exists.mp hl
    exact ⟨q', a, ha, D, hD, hq'⟩
  have hh : D4.demand q.1 = true ∧
      ∃ q', ∃ a, D4.tagOf x q.1 = some a ∧ ∃ D ∈ DS, D4.land x w q a D = some q' := ⟨hd, hex⟩
  unfold pick
  rw [dif_pos hh]
  exact Classical.choose_spec hh.2

theorem pick_nd {DS : List (D4.Declaration x.V)} {q : D4.Inc d} (hd : D4.demand q.1 = false) :
    pick x w DS q = q := by
  classical
  unfold pick
  rw [dif_neg]
  rintro ⟨h, _⟩
  rw [hd] at h
  cases h

theorem pick_same (DS : List (D4.Declaration x.V)) (q : D4.Inc d) : Same q (pick x w DS q) := by
  classical
  unfold pick
  split
  · rename_i h
    obtain ⟨a, _, D, _, hl⟩ := Classical.choose_spec h.2
    exact land_same hl
  · exact Same.refl q

theorem pick_mat (DS : List (D4.Declaration x.V)) {q : D4.Inc d} (hc : q.1.ch = .mat) :
    pick x w DS q = q :=
  pick_nd (by simp [D4.demand, hc])

/-- A pre-wired row, landed by `pick`, is a wired row that strips back. -/
theorem pick_arrows {ds : List (D4.Declaration x.V)} {rs : List (D4.Inc d)} {q0 q : D4.Inc d}
    (h0 : FrameRow x q0) (hq : q ∈ arrowsPre rs q0)
    (hcov : D4.demand q.1 = true → ∃ a, D4.tagOf x q.1 = some a ∧ ∃ D ∈ ds,
      (D4.land x w q a D).isSome) :
    pick x w ds q ∈ D4.arrows x w ds rs q0 ∧ P7.reducedInc (pick x w ds q) = q := by
  unfold arrowsPre at hq
  split at hq
  · rename_i hc
    obtain ⟨y, hy, hm⟩ := List.mem_filterMap.mp hq
    have hqc : q.1.ch = .mat := by rw [(matchInput_same hm).ch]; exact hc
    rw [pick_mat ds hqc]
    refine ⟨?_, matched_reduced hc hm⟩
    unfold D4.arrows
    rw [if_pos hc]
    exact List.mem_filterMap.mpr ⟨y, hy, hm⟩
  · rename_i hc
    have hqq := List.mem_singleton.mp hq
    rw [hqq] at hcov ⊢
    cases hd : D4.demand q0.1 with
    | false =>
      rw [pick_nd hd]
      refine ⟨?_, frameRow_unwired h0⟩
      unfold D4.arrows
      rw [if_neg hc, if_neg (by simp [hd])]
      exact List.mem_singleton_self _
    | true =>
      obtain ⟨a, ha, D, hD, hl⟩ := pick_spec (DS := ds) hd (hcov hd)
      refine ⟨?_, ?_⟩
      · unfold D4.arrows
        rw [if_neg hc, if_pos hd, ha]
        exact List.mem_filterMap.mpr ⟨D, hD, hl⟩
      · obtain ⟨_, f, n, _, he⟩ := land_eq hl
        rw [he]
        exact reduced_landInc hd h0

/-- Re-land the rows of a frame. -/
def reland {t : ℕ} (f : D4.Inc d → D4.Inc d) (G : D4.Frame d t) : D4.Frame d t :=
  {G with recd := D4.project G.recd.base ((D4.rows G.recd).map f)}

theorem matrix_pick (DS : List (D4.Declaration x.V)) (Gs : List (D4.Frame d x.t)) :
    D4.matrix (Gs.map (reland (pick x w DS))) = D4.matrix Gs := by
  unfold D4.matrix
  have hr : (Gs.map (reland (pick x w DS))).flatMap (fun F => D4.rows F.recd) =
      (Gs.flatMap fun F => D4.rows F.recd).map (pick x w DS) := by
    rw [List.flatMap_map, List.map_flatMap]
    exact List.flatMap_congr fun G _ => rows_project _ _
  rw [hr, List.filter_map]
  have hc : ((fun q : D4.Inc d => q.1.ch == RowCh.mat) ∘ pick x w DS) =
      fun q => q.1.ch == RowCh.mat := by
    funext q
    simp only [Function.comp, (pick_same DS q).ch]
  rw [hc]
  conv_rhs => rw [← List.map_id (List.filter _ _)]
  refine List.map_congr_left fun q hq => ?_
  obtain ⟨_, hb⟩ := List.mem_filter.mp hq
  exact pick_mat DS (by simpa using hb)

theorem reland_project {t : ℕ} (f : D4.Inc d → D4.Inc d) (F : D4.Frame d t) (qs : List (D4.Inc d)) :
    reland f {F with recd := D4.project F.recd.base qs} =
      {F with recd := D4.project F.recd.base (qs.map f)} := by
  unfold reland
  rw [rows_project]
  rfl

variable (L p x w) in
open Classical in
/-- **Covered pre-placements are classes** (cover.md:30–32). -/
theorem classes_sup (hCaux : 1 ≤ L.block.Caux) {hs : List (Replay d x.t)} {e : List (Part d x.t)}
    (hctx : ∀ fs ∈ D4.product (hs.map (D4.frames L p x w)), Ctx L x fs)
    (he : e ∈ pre L p x w hs) (hcov : covered L x w e) :
    ∃ c ∈ placedNF L p x w hs, P7.stripped L x c = e := by
  simp only [pre, List.mem_dedup, List.mem_filter, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    decide_eq_true_eq] at he
  obtain ⟨⟨hdec, hne⟩, hvp⟩ := he
  unfold decoratePre at hdec
  obtain ⟨fs, hfs, hdec⟩ := List.mem_flatMap.mp hdec
  obtain ⟨wp, hwp, he⟩ := List.mem_filterMap.mp hdec
  dsimp only at he
  split at he
  swap
  · contradiction
  rename_i hcyc
  cases he
  have hc := hctx fs hfs
  have hP2 := product_map_iff.mp hwp
  have hDS : (wp.map (D4.emit L x w (D4.matrix wp))).flatMap
      (fun J => D4.declarations L x w J.hist J.recd) = dsOf L x w fs := by
    apply decls_forall₂
    rw [forall₂_map_right]
    refine forall₂_imp hP2 fun F hF G _ hG => ?_
    obtain ⟨qs, hqs, rfl⟩ := List.mem_map.mp hG
    refine ⟨rfl, ?_⟩
    change RecSame (D4.signed _ (D4.project F.recd.base qs)) F.recd
    have hsame : List.Forall₂ Same (D4.rows F.recd) qs :=
      forall₂_imp (product_map_iff.mp hqs) fun q0 _ q _ h => arrowsPre_same h
    exact (recSame_signed _ _).trans (recSame_wired (hc.gen F hF) hsame)
  -- the demands of a pre-wired frame are covered
  have hcovG : ∀ G ∈ wp, ∀ q ∈ D4.rows G.recd, D4.demand q.1 = true →
      ∃ a, D4.tagOf x q.1 = some a ∧ ∃ D ∈ dsOf L x w fs, (D4.land x w q a D).isSome := by
    intro G hG q hq hd
    have := hcov _ (List.mem_map.mpr ⟨G, hG, rfl⟩) q hq hd
    rw [hDS] at this
    exact this
  -- the re-landed frames
  have hpair : ∀ F ∈ fs, ∀ G ∈ wp, G ∈ wirePre x (fs.flatMap fun F => D4.rows F.recd) F →
      reland (pick x w (dsOf L x w fs)) G ∈ D4.wire x w (dsOf L x w fs) (rsOf fs) F ∧
        eraseF (reland (pick x w (dsOf L x w fs)) G) = G := by
    intro F hF G hG hFG
    obtain ⟨qs, hqs, rfl⟩ := List.mem_map.mp hFG
    have hqs2 := product_map_iff.mp hqs
    have hrow : ∀ q0 ∈ D4.rows F.recd, ∀ q ∈ qs, q ∈ arrowsPre (fs.flatMap fun F => D4.rows F.recd) q0 →
        pick x w (dsOf L x w fs) q ∈ D4.arrows x w (dsOf L x w fs) (rsOf fs) q0 ∧
          P7.reducedInc (pick x w (dsOf L x w fs) q) = q := by
      intro q0 hq0 q hq hqq
      refine pick_arrows ((hc.gen F hF).row q0 hq0) hqq ?_
      intro hd
      exact hcovG _ hG q (by change q ∈ D4.rows (D4.project F.recd.base qs); rw [rows_project]; exact hq) hd
    rw [reland_project]
    refine ⟨?_, ?_⟩
    · unfold D4.wire
      refine List.mem_map.mpr ⟨qs.map (pick x w (dsOf L x w fs)), ?_, rfl⟩
      rw [product_map_iff, forall₂_map_right]
      exact forall₂_imp hqs2 fun q0 hq0 q hq hqq => (hrow q0 hq0 q hq hqq).1
    · unfold eraseF
      change ({F with recd := eraseRec (D4.project F.recd.base (qs.map (pick x w (dsOf L x w fs))))} :
        D4.Frame d x.t) = _
      rw [eraseRec_project, List.map_map]
      have hid : qs.map (P7.reducedInc ∘ pick x w (dsOf L x w fs)) = qs := by
        conv_rhs => rw [← List.map_id qs]
        refine List.map_congr_left fun q hq => ?_
        obtain ⟨q0, hq0, hqq⟩ := forall₂_mem hqs2 hq
        exact (hrow q0 hq0 q hq hqq).2
      rw [hid]
  let wired := wp.map (reland (pick x w (dsOf L x w fs)))
  have hW : List.Forall₂ (fun F G => G ∈ D4.wire x w (dsOf L x w fs) (rsOf fs) F) fs wired := by
    rw [forall₂_map_right]
    exact forall₂_imp hP2 fun F hF G hG hFG => (hpair F hF G hG hFG).1
  have hmat : D4.matrix wired = D4.matrix wp := matrix_pick _ wp
  have hera : wired.map eraseF = wp := by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id wp]
    refine List.map_congr_left fun G hG => ?_
    obtain ⟨F, hF, hFG⟩ := forall₂_mem hP2 hG
    exact (hpair F hF G hG hFG).2
  let c := wired.map (D4.emit L x w (D4.matrix wired))
  have hcdec : c ∈ D4.decorate L p x w hs := by
    unfold D4.decorate
    refine List.mem_flatMap.mpr ⟨fs, hfs, List.mem_filterMap.mpr ⟨wired, ?_, ?_⟩⟩
    · rw [product_map_iff]
      exact hW
    · dsimp only
      rw [if_pos (by rw [hmat]; exact hcyc)]
  have hstrip : P7.stripped L x c = wp.map (D4.emit L x w (D4.matrix wp)) := by
    unfold P7.stripped
    change (wired.map (D4.emit L x w (D4.matrix wired))).map (D4.strip L) = _
    rw [hmat, List.map_map]
    have h1 : wired.map (D4.strip L ∘ D4.emit L x w (D4.matrix wp)) =
        wired.map (D4.emit L x w (D4.matrix wp) ∘ eraseF) :=
      List.map_congr_left fun G _ => strip_emit L (D4.matrix wp) G
    rw [h1, ← List.map_map, hera]
  have hmenu : c ∈ D4.menus L p x hs := by
    unfold D4.menus
    exact Finset.mem_biUnion.mpr ⟨w, Finset.mem_univ _, List.mem_toFinset.mpr hcdec⟩
  refine ⟨c, ?_, hstrip⟩
  simp only [placedNF, List.mem_filter, Finset.mem_toList, Bool.not_eq_true',
    List.isEmpty_eq_false_iff, decide_eq_true_eq]
  have hvp' : validPre L x w (c.map (D4.strip L)) := by
    change validPre L x w (P7.stripped L x c)
    rw [hstrip]
    exact hvp
  refine ⟨⟨hmenu, ?_⟩, ?_, ?_⟩
  · intro h0
    apply hne
    rw [← hstrip, h0]
    rfl
  · rw [P7.Stretch.menu_hist L p x hmenu]
    exact hcdec
  · apply valid_wired hCaux hc hW
    · intro P hP
      have hsP : D4.strip L P ∈ c.map (D4.strip L) := List.mem_map.mpr ⟨P, hP, rfl⟩
      exact ((recSame_erase P.recd).obstacles L.block _).mp (hvp'.1 _ hsP)
    · intro i j
      have h := hvp'.2 (Fin.cast (List.length_map _).symm i) (Fin.cast (List.length_map _).symm j)
      rw [placed_map, placed_map] at h
      change Disjoint (eraseRec _).base.marks (eraseRec _).base.forb at h
      rw [(recSame_erase _).marks, (recSame_erase _).forb] at h
      exact h

end CritFPTAS.CA1V2J.P7K.S3w
