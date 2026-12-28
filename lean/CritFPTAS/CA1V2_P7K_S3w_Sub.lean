import CritFPTAS.CA1V2_P7K_S3w_Frame

/-!
# CA-1 v2, P7K, Step 3 (inclusion). A stripped placement is a covered pre-placement

For an unfiltered placement `c ∈ placedNF hs`, the stripped list `P7.stripped c` is the
list emitted from the erased wiring, which is a pre-wiring with the same matrix rows
(`wire_erase`, `matrix_erase`, `strip_emit`). Its window clauses are those of `c`, and each
of its demands is covered by the declaration on which `c` landed it (cover.md:32).
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P7K.S3w
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {d m : ℕ}
variable (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)

theorem placed_map {t : ℕ} (f : Part d t → Part d t) (c : List (Part d t))
    (j : Fin (c.map f).length) :
    D4.placed (c.map f) j = (f (c.get (j.cast (List.length_map _)))).recd := by
  simp [D4.placed]

theorem decls_forall₂ {fs : List (D4.Frame d x.t)} {e : List (Part d x.t)}
    (h : List.Forall₂ (fun F J => J.hist = F.hist ∧ RecSame J.recd F.recd) fs e) :
    e.flatMap (fun J => D4.declarations L x w J.hist J.recd) =
      fs.flatMap (fun F => D4.declarations L x w F.hist F.recd) := by
  have hm := forall₂_map_eq (u := fun F : D4.Frame d x.t => D4.declarations L x w F.hist F.recd)
    (v := fun J : Part d x.t => D4.declarations L x w J.hist J.recd)
    (fun F J hFJ => by rw [hFJ.1]; exact RecSame.declarations L hFJ.2 F.hist) h
  rw [List.flatMap_def, List.flatMap_def, hm]

theorem validPre_strip {c : List (Part d x.t)} (hv : validNF L x w c) :
    validPre L x w (c.map (D4.strip L)) := by
  refine ⟨?_, ?_⟩
  · intro P hP
    obtain ⟨P0, hP0, rfl⟩ := List.mem_map.mp hP
    exact ((recSame_erase P0.recd).obstacles L.block _).mpr (hv.1 P0 hP0).2
  · intro i j
    rw [placed_map, placed_map]
    change Disjoint (eraseRec _).base.marks (eraseRec _).base.forb
    rw [(recSame_erase _).marks, (recSame_erase _).forb]
    exact hv.2.2.2.1 _ (Finset.mem_univ _) _ (Finset.mem_univ _)

theorem demand_ne_mat {r : RowD} (h : D4.demand r = true) : r.ch ≠ .mat := by
  intro hc
  simp [D4.demand, hc] at h

open Classical in
/-- **Stripped classes are covered pre-placements** (cover.md:30–32). -/
theorem classes_sub {hs : List (Replay d x.t)} {c : List (Part d x.t)}
    (hc : c ∈ placedNF L p x w hs) :
    P7.stripped L x c ∈ pre L p x w hs ∧ covered L x w (P7.stripped L x c) := by
  simp only [placedNF, List.mem_filter, Finset.mem_toList, Bool.not_eq_true',
    List.isEmpty_eq_false_iff, decide_eq_true_eq] at hc
  obtain ⟨⟨hm, hne⟩, hdec, hv⟩ := hc
  have hvp := validPre_strip L x w hv
  rw [P7.Stretch.menu_hist L p x hm] at hdec
  unfold D4.decorate at hdec
  obtain ⟨fs, hfs, hdec⟩ := List.mem_flatMap.mp hdec
  obtain ⟨wired, hwired, he⟩ := List.mem_filterMap.mp hdec
  dsimp only at he
  split at he
  swap
  · contradiction
  rename_i hcyc
  cases he
  have hF2 := product_map_iff.mp hfs
  have hW2 := product_map_iff.mp hwired
  have hframe : ∀ F ∈ fs, ∃ h ∈ hs, F ∈ D4.frames L p x w h := fun F hF => forall₂_mem hF2 hF
  have hE : List.Forall₂ (fun F G => eraseF G ∈ wirePre x (fs.flatMap fun F => D4.rows F.recd) F ∧
      RecSame G.recd F.recd ∧ G.hist = F.hist ∧
      (∀ q ∈ D4.rows G.recd, q.1.ch = .mat → P7.reducedInc q = q)) fs wired :=
    forall₂_imp hW2 fun F hF G _ hG => by
      obtain ⟨h, _, hFh⟩ := hframe F hF
      exact wire_erase hFh hG
  have hmat : D4.matrix (wired.map eraseF) = D4.matrix wired := matrix_erase wired (by
    intro G hG
    obtain ⟨F, _, hFG⟩ := forall₂_mem hE hG
    exact hFG.2.2.2)
  have hstrip : P7.stripped L x (wired.map (D4.emit L x w (D4.matrix wired))) =
      (wired.map eraseF).map (D4.emit L x w (D4.matrix wired)) := by
    unfold P7.stripped
    rw [List.map_map, List.map_map]
    exact List.map_congr_left fun G _ => strip_emit L (D4.matrix wired) G
  have hpre : (wired.map eraseF).map (D4.emit L x w (D4.matrix wired)) ∈ decoratePre L p x w hs := by
    unfold decoratePre
    refine List.mem_flatMap.mpr ⟨fs, hfs, List.mem_filterMap.mpr ⟨wired.map eraseF, ?_, ?_⟩⟩
    · rw [product_map_iff, forall₂_map_right]
      exact forall₂_imp hE fun F _ G _ h => h.1
    · dsimp only
      rw [hmat, if_pos hcyc]
  refine ⟨?_, ?_⟩
  · simp only [pre, List.mem_dedup, List.mem_filter, Bool.not_eq_true', List.isEmpty_eq_false_iff,
      decide_eq_true_eq]
    refine ⟨⟨?_, ?_⟩, hvp⟩
    · rw [hstrip]
      exact hpre
    · intro h0
      apply hne
      simpa [P7.stripped] using h0
  · rw [hstrip]
    have hdecl : ((wired.map eraseF).map (D4.emit L x w (D4.matrix wired))).flatMap
        (fun J => D4.declarations L x w J.hist J.recd) =
          fs.flatMap (fun F => D4.declarations L x w F.hist F.recd) := by
      apply decls_forall₂
      rw [List.map_map, forall₂_map_right]
      refine forall₂_imp hE fun F _ G _ h => ⟨h.2.2.1, ?_⟩
      change RecSame (D4.signed _ (eraseRec G.recd)) F.recd
      exact (recSame_signed _ _).trans ((recSame_erase _).trans h.2.1)
    intro I hI q hq hd
    rw [hdecl]
    obtain ⟨G', hG', rfl⟩ := List.mem_map.mp hI
    obtain ⟨G, hG, rfl⟩ := List.mem_map.mp hG'
    obtain ⟨F, hF, hFG⟩ := forall₂_mem hW2 hG
    obtain ⟨h, _, hFh⟩ := hframe F hF
    change q ∈ D4.rows (eraseRec G.recd) at hq
    rw [rows_erase] at hq
    obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hq
    obtain ⟨qs, hqs, rfl⟩ := List.mem_map.mp hFG
    change q' ∈ D4.rows (D4.project F.recd.base qs) at hq'
    rw [rows_project] at hq'
    obtain ⟨q0, hq0, harr⟩ := forall₂_mem (product_map_iff.mp hqs) hq'
    have hrow := frame_row hFh hq0
    have hs0 : Same q0 (P7.reducedInc q') := (arrows_same harr).trans (same_reduced q')
    have hd0 : D4.demand q0.1 = true := by
      rw [← hd]
      exact (hs0.row D4.demand (fun _ => rfl)).symm
    unfold D4.arrows at harr
    rw [if_neg (demand_ne_mat hd0), if_pos hd0] at harr
    cases ht : D4.tagOf x q0.1 with
    | none => simp [ht] at harr
    | some a =>
      rw [ht] at harr
      obtain ⟨D, hD, hl⟩ := List.mem_filterMap.mp harr
      obtain ⟨_, f, n, _, rfl⟩ := land_eq hl
      rw [reduced_landInc hd0 hrow]
      exact ⟨a, ht, D, hD, by rw [hl]; rfl⟩

end CritFPTAS.CA1V2J.P7K.S3w
