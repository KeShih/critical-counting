import CritFPTAS.CA1V2_P7K_S6_I

/-!
# CA-1 v2, P7K, Step 6, piece 6a. The matrix tail (`MatrixTail`)

Every valid pre-placement of a residual history has at most `D7.occurrences` rows: replacing
each terminal row by the forecast of its slot gives a placement of `split` with the same frames
(`fore_placement`), whose syntax count bounds its rows (`pre_rows_le`). Then
`P7.matrix_integral` (P7.lean:675) integrates the matrix tail inside `condValue`
(`matrixTail_proof`).
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P7K.S6
open Finset MeasureTheory AH ReadoutAsm CA2 SC.Phi SC.Words
open AH.N.RD8S (slotL)

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {d m : ℕ}

section Lists

theorem forall₂_of_product {α β : Type} {xs : List α} {f : α → List β} {ys : List β}
    (hm : ys ∈ D4.product (xs.map f)) : List.Forall₂ (fun a b => b ∈ f a) xs ys := by
  induction xs generalizing ys with
  | nil =>
    simp only [List.map_nil, D4.product, List.mem_singleton] at hm
    subst hm
    exact .nil
  | cons a l ih =>
    rw [List.map_cons, D4.product] at hm
    obtain ⟨b, hb, hs⟩ := List.mem_flatMap.mp hm
    obtain ⟨bs, hbs, rfl⟩ := List.mem_map.mp hs
    exact .cons hb (ih hbs)

theorem mem_product_of_forall₂ {α β : Type} {xs : List α} {f : α → List β} {ys : List β}
    (h : List.Forall₂ (fun a b => b ∈ f a) xs ys) : ys ∈ D4.product (xs.map f) := by
  induction h with
  | nil => simp [D4.product]
  | cons hab _ ih =>
    rw [List.map_cons, D4.product]
    exact List.mem_flatMap.mpr ⟨_, hab, List.mem_map.mpr ⟨_, ih, rfl⟩⟩

theorem product_singletons {α : Type} (l : List α) :
    D4.product (l.map fun q => [q]) = [l] := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [D4.product, ih]

theorem forall₂_map_eq {α β γ : Type} {R : α → β → Prop} {u : α → γ} {v : β → γ}
    (h : ∀ a b, R a b → v b = u a) {xs : List α} {ys : List β} (hf : List.Forall₂ R xs ys) :
    ys.map v = xs.map u := by
  induction hf with
  | nil => rfl
  | cons hab _ ih => rw [List.map_cons, List.map_cons, h _ _ hab, ih]

end Lists

section Rows
variable (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)

theorem rows_project (I : IRec d) (qs : List (D4.Inc d)) : D4.rows (D4.project I qs) = qs := by
  unfold D4.rows D4.project
  simp only
  induction qs with
  | nil => rfl
  | cons q qs ih => simp [ih]

theorem rows_emit (ms : List (D4.Inc d)) (F : D4.Frame d x.t) :
    D4.rows (D4.emit L x w ms F).recd = D4.rows F.recd := rfl

theorem project_rows (I : IRec d) (qs : List (D4.Inc d)) :
    D4.project (D4.project I qs).base (D4.rows (D4.project I qs)) = D4.project I qs := by
  rw [rows_project]
  rfl

theorem wirePre_length {rs : List (D4.Inc d)} {F F' : D4.Frame d x.t}
    (h : F' ∈ wirePre x rs F) : (D4.rows F'.recd).length = (D4.rows F.recd).length := by
  obtain ⟨qs, hqs, rfl⟩ := List.mem_map.mp h
  rw [rows_project]
  exact (forall₂_of_product hqs).length_eq.symm

/-- Every term of a row is the row with its term data replaced (CA1V2_D4.lean:316). -/
theorem terms_form (s : Fin d) (dir : Bool) (gap : ℕ) (raw : RowD) :
    ∀ t ∈ D4.terms L x w s dir gap raw, ∃ c n j,
      t = {raw with traj := legsEdgeCount raw, term := c, rho := n, qry := j} := by
  intro t ht
  unfold D4.terms at ht
  simp only [List.mem_cons, List.mem_append, List.mem_map] at ht
  rcases ht with rfl | ht | ⟨k, _, rfl⟩
  · exact ⟨raw.term, raw.rho, raw.qry, rfl⟩
  · split at ht
    · simp only [List.mem_append, List.mem_flatMap, List.mem_cons, List.mem_range,
        List.not_mem_nil, or_false] at ht
      rcases ht with ht | ⟨j, _, rfl | rfl⟩
      · split at ht
        · simp at ht
        · rw [List.mem_singleton] at ht; subst ht; exact ⟨_, _, _, rfl⟩
      · exact ⟨_, _, _, rfl⟩
      · exact ⟨_, _, _, rfl⟩
    · obtain ⟨j, _, rfl⟩ := List.mem_map.mp ht
      exact ⟨_, _, _, rfl⟩
    · simp only [List.mem_cons, List.mem_map] at ht
      rcases ht with rfl | ⟨j, _, rfl⟩
      · exact ⟨_, _, _, rfl⟩
      · exact ⟨_, _, _, rfl⟩
  · split at * <;> exact ⟨_, _, _, rfl⟩

theorem terms_head (s : Fin d) (dir : Bool) (gap : ℕ) (raw : RowD) :
    {raw with traj := legsEdgeCount raw} ∈ D4.terms L x w s dir gap raw := by
  unfold D4.terms
  exact List.mem_cons_self

theorem outputs_slot (i : ℕ) (s : Fin d) :
    ∀ r ∈ D4.outputs x w i s, r.slot = some s.val := by
  intro r hr
  unfold D4.outputs at hr
  obtain ⟨path, _, hr⟩ := List.mem_flatMap.mp hr
  simp only [List.mem_cons, List.mem_flatMap, List.mem_filterMap] at hr
  rcases hr with rfl | ⟨q, _, rfl | ⟨⟨e, test⟩, _, he⟩⟩
  · rfl
  · rfl
  · split at he
    · simp at he
    · cases he; rfl

theorem alternatives_form (N : ℕ) (dir : Bool) (r : RowD) :
    ∀ q ∈ D4.alternatives N dir r, ∃ a, q = {r with alt := a} := by
  intro q hq
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨q.alt, rfl⟩
  split at hq
  · obtain ⟨h, _, hq⟩ := List.mem_flatMap.mp hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact ⟨_, rfl⟩
    · exact ⟨_, List.mem_singleton.mp hq⟩
  · simp at hq

/-- All rows of one slot menu carry that slot. -/
theorem atSlot_slot (wd i : ℕ) (name : Option (TieName d)) (s : Fin d) :
    ∀ q ∈ D4.atSlot L x w wd i name s, q.1.slot = some s.val := by
  intro q hq
  unfold D4.atSlot at hq
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hq
  obtain ⟨a, ha, ht⟩ := List.mem_flatMap.mp ht
  obtain ⟨lab, hlab, ha⟩ := List.mem_flatMap.mp ha
  obtain ⟨c, n, j, rfl⟩ := terms_form L x w _ _ _ _ t ht
  obtain ⟨al, rfl⟩ := alternatives_form _ _ _ a ha
  change lab.slot = some s.val
  rcases List.mem_cons.mp hlab with rfl | hlab
  · rfl
  · exact outputs_slot x w i s lab hlab

/-- The forecast row of a slot menu. -/
def foreInc (wd i : ℕ) (name : Option (TieName d)) (s : Fin d) : D4.Inc d :=
  D4.annotate wd name {D4.vacant i s .fore with traj := legsEdgeCount (D4.vacant i s .fore)}

theorem foreInc_mem (wd i : ℕ) (name : Option (TieName d)) (s : Fin d) :
    foreInc wd i name s ∈ D4.atSlot L x w wd i name s := by
  unfold D4.atSlot foreInc
  refine List.mem_map.mpr ⟨_, List.mem_flatMap.mpr ⟨D4.vacant i s .fore,
    List.mem_flatMap.mpr ⟨D4.vacant i s .fore, List.mem_cons_self, List.mem_cons_self⟩,
    terms_head L x w _ _ _ _⟩, rfl⟩

theorem foreInc_fields (wd i : ℕ) (name : Option (TieName d)) (s : Fin d) :
    (foreInc wd i name s).1.ch = .fore ∧ (foreInc wd i name s).1.slot = some s.val ∧
      (foreInc wd i name s).1.site = none :=
  ⟨rfl, rfl, rfl⟩

/-- A plain row: neither a matrix input nor a scalar demand. -/
def Plain (q : D4.Inc d) : Prop := q.1.ch ≠ .mat ∧ D4.demand q.1 = false

theorem plain_of_fore {q : D4.Inc d} (h : q.1.ch = .fore) : Plain q := by
  unfold Plain D4.demand
  rw [h]
  exact ⟨by decide, by decide⟩

theorem plain_of_stop {q : D4.Inc d} (h : q.1.ch = .stop) : Plain q := by
  unfold Plain D4.demand
  rw [h]
  exact ⟨by decide, by decide⟩

theorem sideMenu_fore {h : Replay d x.t} {u : WWord d} {role : Role} {a : Side d}
    {r : D4.Inc d} (hr : r ∈ D4.sideMenu L x w h u role a) :
    ∃ r' ∈ D4.sideMenu L x w h u role a, r'.1.ch = .fore ∧ r'.1.slot = r.1.slot ∧
      r'.1.site = none := by
  unfold D4.sideMenu at hr ⊢
  split at hr
  · rename_i hi
    rw [dif_pos hi]
    obtain ⟨l, hl, hr⟩ := List.mem_flatMap.mp hr
    refine ⟨foreInc u.s a.piv _ (D2.sideSlot (slotL (letterAt w ⟨a.piv, hi⟩)) l),
      List.mem_flatMap.mpr ⟨l, hl, foreInc_mem L x w _ _ _ _⟩, rfl, ?_, rfl⟩
    rw [atSlot_slot L x w _ _ _ _ r hr]
    rfl
  · simp at hr

theorem stopped_stop (ij : D4.Span) : ∀ q ∈ D4.stopped L x w ij, q.1.ch = .stop := by
  intro q hq
  unfold D4.stopped at hq
  dsimp only at hq
  split at hq
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hq
    obtain ⟨c, n, j, rfl⟩ := terms_form L x w _ _ _ _ t ht
    rfl
  · simp at hq

/-- A terminal menu entry with the forecast of each of its slots. -/
theorem terminal_fore (h : Replay d x.t) (s : Fin d) {back : List (D4.Inc d)}
    (hb : back ∈ D4.terminalRows L x w h s) :
    ∃ back' ∈ D4.terminalRows L x w h s, back'.length = back.length ∧ ∀ q ∈ back', Plain q := by
  cases ht : D4.terminal h with
  | ob lo hi att =>
    simp only [D4.terminalRows, ht, List.mem_singleton] at hb ⊢
    subst hb
    exact ⟨[], rfl, rfl, by simp⟩
  | wd u =>
    cases hu : u.st with
    | CD i =>
      simp only [D4.terminalRows, ht, hu, List.mem_map] at hb ⊢
      obtain ⟨r, _, rfl⟩ := hb
      refine ⟨[foreInc i i none s], ⟨_, foreInc_mem L x w _ _ _ _, rfl⟩, rfl, ?_⟩
      intro q hq
      rw [List.mem_singleton.mp hq]
      exact plain_of_fore rfl
    | CP a =>
      simp only [D4.terminalRows, ht, hu, List.mem_map] at hb ⊢
      obtain ⟨r, hr, rfl⟩ := hb
      obtain ⟨r', hr', hf, -, -⟩ := sideMenu_fore L x w hr
      refine ⟨[r'], ⟨_, hr', rfl⟩, rfl, ?_⟩
      intro q hq
      rw [List.mem_singleton.mp hq]
      exact plain_of_fore hf
    | CO a b =>
      simp only [D4.terminalRows, ht, hu] at hb ⊢
      obtain ⟨r, hr, hb⟩ := List.mem_flatMap.mp hb
      obtain ⟨q, hq, hb⟩ := List.mem_filterMap.mp hb
      split at hb
      · rename_i hpair
        cases hb
        obtain ⟨r', hr', hfr, hsr, hir⟩ := sideMenu_fore L x w hr
        obtain ⟨q', hq', hfq, hsq, hiq⟩ := sideMenu_fore L x w hq
        have hpair' : D4.pairOK x a b r'.1 q'.1 := by
          refine ⟨?_, ?_, ?_⟩
          · rw [hsr, hsq]; exact hpair.1
          · intro hd
            unfold D4.demand at hd
            rw [hfr] at hd
            exact absurd hd (by decide)
          · intro i hi
            rw [hir] at hi
            exact absurd hi (by simp)
        refine ⟨[r', q'], List.mem_flatMap.mpr ⟨r', hr', List.mem_filterMap.mpr
          ⟨q', hq', by rw [if_pos hpair']⟩⟩, rfl, ?_⟩
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact plain_of_fore hfr
        · rw [List.mem_singleton.mp hy]; exact plain_of_fore hfq
      · simp at hb
    | _ => simp [D4.terminalRows, ht, hu] at hb

end Rows

section Frames
variable (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)

theorem forall₂_mem_right {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : List.Forall₂ R xs ys) {b : β} (hb : b ∈ ys) : ∃ a ∈ xs, R a b := by
  induction h with
  | nil => simp at hb
  | cons hab _ ih =>
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨a, ha, h⟩ := ih hb
      exact ⟨a, List.mem_cons_of_mem _ ha, h⟩

/-- The same frame with the forecast of each terminal slot. -/
theorem frames_fore {h : Replay d x.t} {F : D4.Frame d x.t} (hF : F ∈ D4.frames L p x w h) :
    ∃ F' ∈ D4.frames L p x w h, (D4.rows F'.recd).length = (D4.rows F.recd).length ∧
      (∀ q ∈ D4.rows F'.recd, Plain q) ∧ ∃ I qs, F'.recd = D4.project I qs := by
  unfold D4.frames at hF ⊢
  obtain ⟨s, hs, hF⟩ := List.mem_flatMap.mp hF
  obtain ⟨front, hfront, hF⟩ := List.mem_flatMap.mp hF
  obtain ⟨back, hback, rfl⟩ := List.mem_map.mp hF
  obtain ⟨back', hb', hlen, hplain⟩ := terminal_fore L x w h s hback
  refine ⟨⟨h, D4.project (D4.skeleton p.R h s) (front ++ back')⟩,
    List.mem_flatMap.mpr ⟨s, hs, List.mem_flatMap.mpr ⟨front, hfront,
      List.mem_map.mpr ⟨back', hb', rfl⟩⟩⟩, ?_, ?_, _, _, rfl⟩
  · simp only [rows_project, List.length_append, hlen]
  · intro q hq
    rw [rows_project] at hq
    rcases List.mem_append.mp hq with hq | hq
    · have hf := forall₂_of_product (f := id) (xs := D4.stopMenus L x w (D4.skeleton p.R h s))
        (by rw [List.map_id]; exact hfront)
      obtain ⟨menu, hmenu, hqm⟩ := forall₂_mem_right hf hq
      obtain ⟨ij, _, rfl⟩ := List.mem_map.mp hmenu
      exact plain_of_stop (stopped_stop L x w ij q hqm)
    · exact hplain q hq

theorem frames_fore_list {hs : List (Replay d x.t)} {fs : List (D4.Frame d x.t)}
    (hf : List.Forall₂ (fun h F => F ∈ D4.frames L p x w h) hs fs) :
    ∃ fs', List.Forall₂ (fun h F => F ∈ D4.frames L p x w h) hs fs' ∧
      (fs'.map fun F => (D4.rows F.recd).length) = (fs.map fun F => (D4.rows F.recd).length) ∧
      ∀ F ∈ fs', (∀ q ∈ D4.rows F.recd, Plain q) ∧ ∃ I qs, F.recd = D4.project I qs := by
  induction hf with
  | nil => exact ⟨[], .nil, rfl, by simp⟩
  | cons hF _ ih =>
    obtain ⟨fs', h1, h2, h3⟩ := ih
    obtain ⟨F', hF', hl, hp, hr⟩ := frames_fore L p x w hF
    refine ⟨F' :: fs', .cons hF' h1, ?_, ?_⟩
    · simp only [List.map_cons, hl, h2]
    · intro G hG
      rcases List.mem_cons.mp hG with rfl | hG
      · exact ⟨hp, hr⟩
      · exact h3 G hG

theorem wire_plain (ds : List (D4.Declaration x.V)) (rs : List (D4.Inc d)) (F : D4.Frame d x.t)
    (hp : ∀ q ∈ D4.rows F.recd, Plain q) (hr : ∃ I qs, F.recd = D4.project I qs) :
    D4.wire x w ds rs F = [F] := by
  obtain ⟨I, qs, he⟩ := hr
  unfold D4.wire
  have hm : (D4.rows F.recd).map (D4.arrows x w ds rs) = (D4.rows F.recd).map fun q => [q] := by
    refine List.map_congr_left fun q hq => ?_
    unfold D4.arrows
    rw [if_neg (hp q hq).1, if_neg (by rw [(hp q hq).2]; decide)]
  rw [hm, product_singletons, List.map_singleton]
  congr 1
  cases F with
  | mk hist recd =>
    simp only at he ⊢
    subst he
    rw [project_rows]

theorem matrix_plain (fs : List (D4.Frame d x.t))
    (hp : ∀ F ∈ fs, ∀ q ∈ D4.rows F.recd, Plain q) : D4.matrix fs = [] := by
  unfold D4.matrix
  refine List.filter_eq_nil_iff.mpr fun q hq => ?_
  obtain ⟨F, hF, hq⟩ := List.mem_flatMap.mp hq
  have h := (hp F hF q hq).1
  simpa using h

theorem cyclesOK_nil : D4.cyclesOK ([] : List (D4.Inc d)) := by
  refine ⟨List.nodup_nil, List.nodup_nil, fun q hq => ?_⟩
  simp at hq

/-- The forecast placement of a frame tuple is a placement of `D4.decorate`. -/
theorem fore_decorate {hs : List (Replay d x.t)} {fs : List (D4.Frame d x.t)}
    (hf : List.Forall₂ (fun h F => F ∈ D4.frames L p x w h) hs fs)
    (hp : ∀ F ∈ fs, (∀ q ∈ D4.rows F.recd, Plain q) ∧ ∃ I qs, F.recd = D4.project I qs) :
    fs.map (D4.emit L x w []) ∈ D4.decorate L p x w hs := by
  unfold D4.decorate
  refine List.mem_flatMap.mpr ⟨fs, mem_product_of_forall₂ hf, ?_⟩
  dsimp only
  have hw : fs.map (D4.wire x w (fs.flatMap fun F => D4.declarations L x w F.hist F.recd)
      (fs.flatMap fun F => D4.rows F.recd)) = fs.map fun F => [F] :=
    List.map_congr_left fun F hF => wire_plain x w _ _ F (hp F hF).1 (hp F hF).2
  rw [hw, product_singletons]
  have hm := matrix_plain x fs fun F hF => (hp F hF).1
  refine List.mem_filterMap.mpr ⟨fs, List.mem_singleton_self _, ?_⟩
  rw [hm, if_pos cyclesOK_nil]

end Frames

section Bound
variable (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)

theorem rows_wired {rs : List (D4.Inc d)} {fs wired : List (D4.Frame d x.t)}
    (hw : wired ∈ D4.product (fs.map (wirePre x rs))) :
    (wired.map fun F => (D4.rows F.recd).length) = fs.map fun F => (D4.rows F.recd).length :=
  forall₂_map_eq (fun _ _ hF => wirePre_length x hF) (forall₂_of_product hw)

open Classical in
/-- **Row bound.** Every valid pre-placement of a residual history has at most
`D7.occurrences` rows. -/
theorem pre_rows_le {r : Replay d x.t} (hr : r ∈ P7.residual L p x w)
    {bs : List (D4.Block d)} (hbs : bs ∈ D4.group L.block.g r r.work [])
    {e : List (Part d x.t)} (he : e ∈ pre L p x w (bs.map (D4.restrictTo L.block.g p.R r))) :
    (P7.matrixRows x e).length ≤ D7.occurrences L p x := by
  set hs := bs.map (D4.restrictTo L.block.g p.R r)
  obtain ⟨⟨hd, hne⟩, -⟩ := List.mem_filter.mp (List.mem_dedup.mp he) |>.imp_left List.mem_filter.mp
  unfold decoratePre at hd
  obtain ⟨fs, hfs, hd⟩ := List.mem_flatMap.mp hd
  obtain ⟨wired, hwired, hd⟩ := List.mem_filterMap.mp hd
  dsimp only at hd
  split at hd
  · cases hd
    have hlen : (P7.matrixRows x (wired.map (D4.emit L x w (D4.matrix wired)))).length =
        (fs.map fun F => (D4.rows F.recd).length).sum := by
      rw [P7.matrix_length, List.flatMap_map, List.length_flatMap, ← rows_wired x hwired]
      rfl
    have hf2 := forall₂_of_product hfs
    obtain ⟨fs', hf', hl', hp'⟩ := frames_fore_list L p x w hf2
    have hc := fore_decorate L p x w hf' hp'
    set c := fs'.map (D4.emit L x w [])
    have hcn : c ≠ [] := by
      intro h0
      have h1 : fs' = [] := List.map_eq_nil_iff.mp h0
      have h2 : hs = [] := by
        rw [h1] at hf'
        exact List.forall₂_nil_right_iff.mp hf'
      have h3 : fs = [] := by
        rw [h2] at hf2
        exact List.forall₂_nil_left_iff.mp hf2
      have h4 : wired = [] := by
        rw [h3] at hwired
        simpa [D4.product] using hwired
      simp [h4] at hne
    obtain ⟨hfin, hf⟩ := List.mem_filter.mp hr
    have hocc : r.src.occurrence ≠ [0] := by
      intro h0
      simp [h0] at hf
    have hsplit : c ∈ split L p x r := by
      rw [split, if_neg (by simp [D3.finished L p x _ _ hfin]), if_neg hocc]
      refine List.mem_flatMap.mpr ⟨bs, hbs, List.mem_filter.mpr ⟨?_, ?_⟩⟩
      · exact Finset.mem_toList.mpr (Finset.mem_biUnion.mpr ⟨w, Finset.mem_univ _,
          List.mem_toFinset.mpr hc⟩)
      · simpa using hcn
    have hb := D5.le_preGridMax L p x (fun _ => D7.syntaxCount L p x) w hfin hsplit
    have hrows : (c.flatMap fun I => D4.rows I.recd).length =
        (fs.map fun F => (D4.rows F.recd).length).sum := by
      rw [List.flatMap_map, List.length_flatMap, ← hl']
      rfl
    rw [hlen, ← hrows]
    exact le_trans (Nat.le_add_left ..) (hb.trans (le_max_left ..))
  · contradiction

end Bound

section Proof
variable (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)

theorem condE_const_mul (σ : Finset x.V) (c : ℂ) (φ : D6.Sample L p x → ℂ) :
    condE σ (fun z => c * φ z) = c * condE σ φ := by
  unfold condE
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ' _ => Finset.sum_congr rfl fun s _ =>
    Finset.sum_congr rfl fun ω _ => ?_
  rw [integral_const_mul]
  ring

/-- The matrix tail of a valid pre-placement integrates to `Matrix.factor`. -/
theorem condValue_eq_condMat {r : Replay d x.t} (hr : r ∈ P7.residual L p x w)
    {bs : List (D4.Block d)} (hbs : bs ∈ D4.group L.block.g r r.work [])
    {e : List (Part d x.t)} (he : e ∈ pre L p x w (bs.map (D4.restrictTo L.block.g p.R r)))
    (σ : Finset x.V) : condValue L p x w σ e = condMat L p x w σ e := by
  have hc := pre_rows_le L p x w hr hbs he
  unfold condValue condMat
  have hi : (fun z => ∫ t, P7.meanProduct L p x w e (P7.embed L p x z t) ∂P7.tailLaw L p x) =
      fun z => P7.Matrix.factor L p x (P7.matrixRows x e) *
        P7.meanProduct L p x w e (embed0 L p x z) :=
    funext fun z => P7.matrix_integral L p x w z e hc
  rw [hi, condE_const_mul, mul_assoc]

variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)

/-- **Piece 6a.** -/
theorem matrixTail_proof : MatrixTail hd Q ε h p x := by
  intro _ w _ r hr bs hbs e he σ
  exact condValue_eq_condMat _ p x w hr hbs he σ

end Proof

end CritFPTAS.CA1V2J.P7K.S6
end
