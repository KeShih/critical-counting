import CritFPTAS.CA1V2_P7K_S6_b_Menu

/-!
# CA-1 v2, P7K, Step 6, piece 6b (frames). Frames are label frames times variants

A frame of `D4.frames` has as label (`labF`: every row replaced by its label) a frame of the
label-level `framesL`, and each of its rows is a variant of its label (`frames_lab`);
conversely any choice of one variant per row of a label frame is a frame (`frames_lift`).
The terminal menus are handled by `terminalRows_lab` and `terminalRows_lift`, the stop links by
`stopped_eq` (the gap of the link is recovered when the pivots are distinct).
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P7K.S6
open Finset MeasureTheory AH ReadoutAsm CA2 SC.Phi SC.Words
open AH.N.RD8S (slotL)

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {d m : ℕ}

namespace MP

/-! ## Lists -/

theorem forall₂_flatMap_lab {α β : Type} {xs : List α} {M : α → List β} {V : β → List β}
    {f : β → β} {ys : List β} (h : List.Forall₂ (fun a y => y ∈ (M a).flatMap V) xs ys)
    (hf : ∀ a ∈ xs, ∀ z ∈ M a, ∀ y ∈ V z, f y = z) :
    List.Forall₂ (fun a z => z ∈ M a) xs (ys.map f) ∧ ∀ y ∈ ys, y ∈ V (f y) := by
  induction h with
  | nil => exact ⟨.nil, by simp⟩
  | @cons a y xs' ys' hab _ ih =>
    obtain ⟨z, hz, hy⟩ := List.mem_flatMap.mp hab
    have hfy := hf a List.mem_cons_self z hz y hy
    obtain ⟨h1, h2⟩ := ih fun a' ha' => hf a' (List.mem_cons_of_mem _ ha')
    refine ⟨?_, ?_⟩
    · rw [List.map_cons, hfy]
      exact .cons hz h1
    · intro y' hy'
      rcases List.mem_cons.mp hy' with rfl | hy'
      · rw [hfy]
        exact hy
      · exact h2 y' hy'

theorem forall₂_flatMap_lift {α β : Type} {xs : List α} {M : α → List β} {V : β → List β}
    {zs ys : List β} (hz : List.Forall₂ (fun a z => z ∈ M a) xs zs)
    (hy : List.Forall₂ (fun z y => y ∈ V z) zs ys) :
    List.Forall₂ (fun a y => y ∈ (M a).flatMap V) xs ys := by
  induction hz generalizing ys with
  | nil =>
    cases hy
    exact .nil
  | cons ha _ ih =>
    cases hy with
    | cons hzy hrest => exact .cons (List.mem_flatMap.mpr ⟨_, ha, hzy⟩) (ih hrest)

theorem forall₂_append_split {α β : Type} {R : α → β → Prop} {l₁ l₂ : List α} {ys : List β}
    (h : List.Forall₂ R (l₁ ++ l₂) ys) :
    ∃ ys₁ ys₂, ys = ys₁ ++ ys₂ ∧ List.Forall₂ R l₁ ys₁ ∧ List.Forall₂ R l₂ ys₂ := by
  induction l₁ generalizing ys with
  | nil => exact ⟨[], ys, rfl, .nil, h⟩
  | cons a l ih =>
    cases h with
    | cons hab hrest =>
      obtain ⟨ys₁, ys₂, rfl, h1, h2⟩ := ih hrest
      exact ⟨_ :: ys₁, ys₂, rfl, .cons hab h1, h2⟩

theorem mem_product_map {α β : Type} {xs : List α} {M : α → List β} {ys : List β} :
    ys ∈ D4.product (xs.map M) ↔ List.Forall₂ (fun a y => y ∈ M a) xs ys := by
  rw [P7K.S1.mem_product, List.forall₂_map_left_iff]

/-! ## Terminal rows -/

section Terminal
variable (L : Plan d) (x : Instc d) (w : Word d x.t)

theorem terminalRowsL_props {h : Replay d x.t} {s : Fin d} {back : List (D4.Inc d)}
    (hb : back ∈ terminalRowsL x w h s) : ∀ z ∈ back, Lab z ∧ Unw z := by
  intro z hz
  cases ht : D4.terminal h with
  | ob lo hi att =>
    simp only [terminalRowsL, ht, List.mem_singleton] at hb
    subst hb
    simp at hz
  | wd u =>
    cases hu : u.st with
    | CD i =>
      simp only [terminalRowsL, ht, hu, List.mem_map] at hb
      obtain ⟨r, hr, rfl⟩ := hb
      rw [List.mem_singleton.mp hz]
      exact atSlotL_props x w hr
    | CP a =>
      simp only [terminalRowsL, ht, hu, List.mem_map] at hb
      obtain ⟨r, hr, rfl⟩ := hb
      rw [List.mem_singleton.mp hz]
      exact sideMenuL_props x w hr
    | CO a b =>
      simp only [terminalRowsL, ht, hu] at hb
      obtain ⟨r, hr, hb⟩ := List.mem_flatMap.mp hb
      obtain ⟨y, hy, hb⟩ := List.mem_filterMap.mp hb
      split at hb
      · cases hb
        rcases List.mem_cons.mp hz with rfl | hz
        · exact sideMenuL_props x w hr
        · rw [List.mem_singleton.mp hz]
          exact sideMenuL_props x w hy
      · simp at hb
    | _ => simp [terminalRowsL, ht, hu] at hb

theorem terminalRows_lab (I : IRec2 d) {h : Replay d x.t} {s : Fin d} {back : List (D4.Inc d)}
    (hb : back ∈ D4.terminalRows L x w h s) :
    back.map labInc ∈ terminalRowsL x w h s ∧ ∀ y ∈ back, y ∈ variants L x w I (labInc y) := by
  cases ht : D4.terminal h with
  | ob lo hi att =>
    simp only [D4.terminalRows, ht, List.mem_singleton] at hb
    subst hb
    simp [terminalRowsL, ht]
  | wd u =>
    cases hu : u.st with
    | CD i =>
      simp only [D4.terminalRows, ht, hu, List.mem_map] at hb
      obtain ⟨r, hr, rfl⟩ := hb
      rw [atSlot_eq L x w I] at hr
      obtain ⟨z, hz, hrz⟩ := List.mem_flatMap.mp hr
      have hl := labInc_variant L x w (atSlotL_props x w hz).1 hrz
      refine ⟨?_, ?_⟩
      · simp only [terminalRowsL, ht, hu, List.map_cons, List.map_nil, List.mem_map]
        exact ⟨z, hz, by rw [hl]⟩
      · intro y hy
        rw [List.mem_singleton.mp hy, hl]
        exact hrz
    | CP a =>
      simp only [D4.terminalRows, ht, hu, List.mem_map] at hb
      obtain ⟨r, hr, rfl⟩ := hb
      rw [sideMenu_eq L x w I] at hr
      obtain ⟨z, hz, hrz⟩ := List.mem_flatMap.mp hr
      have hl := labInc_variant L x w (sideMenuL_props x w hz).1 hrz
      refine ⟨?_, ?_⟩
      · simp only [terminalRowsL, ht, hu, List.map_cons, List.map_nil, List.mem_map]
        exact ⟨z, hz, by rw [hl]⟩
      · intro y hy
        rw [List.mem_singleton.mp hy, hl]
        exact hrz
    | CO a b =>
      simp only [D4.terminalRows, ht, hu] at hb
      obtain ⟨r, hr, hb⟩ := List.mem_flatMap.mp hb
      obtain ⟨q, hq, hb⟩ := List.mem_filterMap.mp hb
      split at hb
      · rename_i hpair
        cases hb
        rw [sideMenu_eq L x w I] at hr hq
        obtain ⟨zr, hzr, hrz⟩ := List.mem_flatMap.mp hr
        obtain ⟨zq, hzq, hqz⟩ := List.mem_flatMap.mp hq
        have hlr := labInc_variant L x w (sideMenuL_props x w hzr).1 hrz
        have hlq := labInc_variant L x w (sideMenuL_props x w hzq).1 hqz
        refine ⟨?_, ?_⟩
        · simp only [terminalRowsL, ht, hu, List.map_cons, List.map_nil]
          refine List.mem_flatMap.mpr ⟨zr, hzr, List.mem_filterMap.mpr ⟨zq, hzq, ?_⟩⟩
          have hp : D4.pairOK x a b zr.1 zq.1 := by
            rw [← hlr, ← hlq]
            exact hpair
          rw [if_pos hp, hlr, hlq]
        · intro y hy
          rcases List.mem_cons.mp hy with rfl | hy
          · rw [hlr]; exact hrz
          · rw [List.mem_singleton.mp hy, hlq]; exact hqz
      · simp at hb
    | _ => simp [D4.terminalRows, ht, hu] at hb

theorem terminalRows_lift (I : IRec2 d) {h : Replay d x.t} {s : Fin d}
    {backL back : List (D4.Inc d)} (hb : backL ∈ terminalRowsL x w h s)
    (hv : List.Forall₂ (fun z y => y ∈ variants L x w I z) backL back) :
    back ∈ D4.terminalRows L x w h s := by
  cases ht : D4.terminal h with
  | ob lo hi att =>
    simp only [terminalRowsL, ht, List.mem_singleton] at hb
    subst hb
    cases hv
    simp [D4.terminalRows, ht]
  | wd u =>
    cases hu : u.st with
    | CD i =>
      simp only [terminalRowsL, ht, hu, List.mem_map] at hb
      obtain ⟨z, hz, rfl⟩ := hb
      obtain ⟨y, hy, rfl⟩ : ∃ y, y ∈ variants L x w I z ∧ back = [y] := by
        cases hv with
        | cons h1 h2 => cases h2; exact ⟨_, h1, rfl⟩
      simp only [D4.terminalRows, ht, hu, List.mem_map]
      refine ⟨y, ?_, rfl⟩
      rw [atSlot_eq L x w I]
      exact List.mem_flatMap.mpr ⟨z, hz, hy⟩
    | CP a =>
      simp only [terminalRowsL, ht, hu, List.mem_map] at hb
      obtain ⟨z, hz, rfl⟩ := hb
      obtain ⟨y, hy, rfl⟩ : ∃ y, y ∈ variants L x w I z ∧ back = [y] := by
        cases hv with
        | cons h1 h2 => cases h2; exact ⟨_, h1, rfl⟩
      simp only [D4.terminalRows, ht, hu, List.mem_map]
      refine ⟨y, ?_, rfl⟩
      rw [sideMenu_eq L x w I]
      exact List.mem_flatMap.mpr ⟨z, hz, hy⟩
    | CO a b =>
      simp only [terminalRowsL, ht, hu] at hb
      obtain ⟨zr, hzr, hb⟩ := List.mem_flatMap.mp hb
      obtain ⟨zq, hzq, hb⟩ := List.mem_filterMap.mp hb
      split at hb
      · rename_i hpair
        cases hb
        obtain ⟨r, q, hr, hq, rfl⟩ : ∃ r q, r ∈ variants L x w I zr ∧
            q ∈ variants L x w I zq ∧ back = [r, q] := by
          cases hv with
          | cons h1 h2 =>
            cases h2 with
            | cons h3 h4 => cases h4; exact ⟨_, _, h1, h3, rfl⟩
        have hlr := labInc_variant L x w (sideMenuL_props x w hzr).1 hr
        have hlq := labInc_variant L x w (sideMenuL_props x w hzq).1 hq
        simp only [D4.terminalRows, ht, hu]
        refine List.mem_flatMap.mpr ⟨r, ?_, List.mem_filterMap.mpr ⟨q, ?_, ?_⟩⟩
        · rw [sideMenu_eq L x w I]
          exact List.mem_flatMap.mpr ⟨zr, hzr, hr⟩
        · rw [sideMenu_eq L x w I]
          exact List.mem_flatMap.mpr ⟨zq, hzq, hq⟩
        · have hp : D4.pairOK x a b r.1 q.1 := by
            rw [← hlr, ← hlq] at hpair
            exact hpair
          rw [if_pos hp]
      · simp at hb
    | _ => simp [terminalRowsL, ht, hu] at hb

end Terminal

/-! ## Frames -/

/-- The label frame of a frame: every row replaced by its label. -/
def labF {t : ℕ} (F : D4.Frame d t) : D4.Frame d t :=
  ⟨F.hist, D4.project F.recd.base ((D4.rows F.recd).map labInc)⟩

theorem rows_labF {t : ℕ} (F : D4.Frame d t) : D4.rows (labF F).recd = (D4.rows F.recd).map labInc :=
  rows_project _ _

section Frames
variable (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)

theorem mem_framesL {h : Replay d x.t} {F : D4.Frame d x.t} :
    F ∈ framesL p x w h ↔ ∃ s ∈ D4.slots h,
      ∃ front ∈ D4.product (stopMenusL x w (D4.skeleton p.R h s)),
        ∃ back ∈ terminalRowsL x w h s,
          F = ⟨h, D4.project (D4.skeleton p.R h s) (front ++ back)⟩ := by
  unfold framesL
  simp only [List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨s, hs, front, hf, back, hb, rfl⟩
    exact ⟨s, hs, front, hf, back, hb, rfl⟩
  · rintro ⟨s, hs, front, hf, back, hb, rfl⟩
    exact ⟨s, hs, front, hf, back, hb, rfl⟩

theorem stopMenus_eq {h : Replay d x.t} {s : Fin d} (hnd : (D4.skeleton p.R h s).strPiv.Nodup)
    (J : IRec2 d) (hJ : D5.stopGap J.base = D5.stopGap (D4.skeleton p.R h s)) :
    D4.stopMenus L x w (D4.skeleton p.R h s) =
      ((D4.skeleton p.R h s).strPiv.zip ((D4.skeleton p.R h s).strPiv.tail ++
        [(D4.skeleton p.R h s).tmark])).map
        (fun ij => (stoppedL x w ij).flatMap (variants L x w J)) := by
  unfold D4.stopMenus
  refine List.map_congr_left fun ij hij => stopped_eq L x w J ij ?_
  rw [hJ]
  exact stopGap_link hnd hij

theorem framesL_props {h : Replay d x.t} {F : D4.Frame d x.t} (hF : F ∈ framesL p x w h) :
    F.hist = h ∧ F.recd.base.sgn = h.src.sign ∧ ∀ z ∈ D4.rows F.recd, Lab z ∧ Unw z := by
  obtain ⟨s, hs, front, hfront, back, hback, rfl⟩ := (mem_framesL p x w).mp hF
  refine ⟨rfl, rfl, fun z hz => ?_⟩
  change z ∈ D4.rows (D4.project _ (front ++ back)) at hz
  rw [rows_project] at hz
  rcases List.mem_append.mp hz with hz | hz
  · have hf := (mem_product_map (M := stoppedL x w)).mp hfront
    obtain ⟨ij, -, hij⟩ := forall₂_mem_right hf hz
    exact stoppedL_props x w hij
  · exact terminalRowsL_props x w hback z hz

theorem frames_props {h : Replay d x.t} {F : D4.Frame d x.t} (hF : F ∈ D4.frames L p x w h) :
    F.hist = h ∧ F.recd.base.sgn = h.src.sign ∧
      F.recd = D4.project F.recd.base (D4.rows F.recd) := by
  obtain ⟨s, hs, front, hfront, back, hback, rfl⟩ := P7K.S1.mem_frames.mp hF
  exact ⟨rfl, rfl, (project_rows _ _).symm⟩

/-- **The label of a frame is a label frame, and every row is a variant of its label.** -/
theorem frames_lab {h : Replay d x.t} (hnd : ∀ s, (D4.skeleton p.R h s).strPiv.Nodup)
    {F : D4.Frame d x.t} (hF : F ∈ D4.frames L p x w h) :
    labF F ∈ framesL p x w h ∧
      ∀ y ∈ D4.rows F.recd, y ∈ variants L x w F.recd (labInc y) ∧ Lab (labInc y) ∧ Unw y := by
  obtain ⟨s, hs, front, hfront, back, hback, rfl⟩ := P7K.S1.mem_frames.mp hF
  set I := D4.skeleton p.R h s with hI
  set J := D4.project I (front ++ back) with hJ
  have hf2 : List.Forall₂ (fun ij y => y ∈ (stoppedL x w ij).flatMap (variants L x w J))
      (I.strPiv.zip (I.strPiv.tail ++ [I.tmark])) front := by
    have := P7K.S1.mem_product.mp hfront
    rw [stopMenus_eq L p x w (hnd s) J rfl] at this
    exact List.forall₂_map_left_iff.mp this
  obtain ⟨hfL, hfv⟩ := forall₂_flatMap_lab (f := labInc) hf2 fun ij _ z hz y hy =>
    labInc_variant L x w (stoppedL_props x w hz).1 hy
  obtain ⟨hbL, hbv⟩ := terminalRows_lab L x w J hback
  have hrows : D4.rows J = front ++ back := rows_project _ _
  refine ⟨?_, ?_⟩
  · refine (mem_framesL p x w).mpr ⟨s, hs, front.map labInc, ?_, back.map labInc, hbL, ?_⟩
    · exact mem_product_map.mpr hfL
    · show (⟨h, D4.project J.base ((D4.rows J).map labInc)⟩ : D4.Frame d x.t) = _
      rw [hrows, List.map_append]
      rfl
  · intro y hy
    change y ∈ D4.rows J at hy
    rw [hrows] at hy
    rcases List.mem_append.mp hy with hy | hy
    · have hv := hfv y hy
      have hm : labInc y ∈ front.map labInc := List.mem_map_of_mem hy
      obtain ⟨ij, -, hij⟩ := forall₂_mem_right hfL hm
      obtain ⟨hl, hu⟩ := stoppedL_props x w hij
      exact ⟨hv, hl, unw_variant L x w J hu hv⟩
    · have hv := hbv y hy
      have hm : labInc y ∈ back.map labInc := List.mem_map_of_mem hy
      obtain ⟨hl, hu⟩ := terminalRowsL_props x w hbL _ hm
      exact ⟨hv, hl, unw_variant L x w J hu hv⟩

/-- **Any choice of variants of the rows of a label frame is a frame.** -/
theorem frames_lift {h : Replay d x.t} (hnd : ∀ s, (D4.skeleton p.R h s).strPiv.Nodup)
    {FL : D4.Frame d x.t} (hFL : FL ∈ framesL p x w h) {ys : List (D4.Inc d)}
    (hys : List.Forall₂ (fun z y => y ∈ variants L x w FL.recd z) (D4.rows FL.recd) ys) :
    (⟨FL.hist, D4.project FL.recd.base ys⟩ : D4.Frame d x.t) ∈ D4.frames L p x w h := by
  obtain ⟨s, hs, front, hfront, back, hback, rfl⟩ := (mem_framesL p x w).mp hFL
  set I := D4.skeleton p.R h s with hI
  set J := D4.project I (front ++ back) with hJ
  have hrows : D4.rows J = front ++ back := rows_project _ _
  change List.Forall₂ (fun z y => y ∈ variants L x w J z) (D4.rows J) ys at hys
  rw [hrows] at hys
  obtain ⟨ys₁, ys₂, rfl, h1, h2⟩ := forall₂_append_split hys
  refine P7K.S1.mem_frames.mpr ⟨s, hs, ys₁, ?_, ys₂, terminalRows_lift L x w J hback h2, rfl⟩
  rw [stopMenus_eq L p x w (hnd s) J rfl]
  exact mem_product_map.mpr (forall₂_flatMap_lift (mem_product_map.mp hfront) h1)

end Frames

end MP

end CritFPTAS.CA1V2J.P7K.S6
end
