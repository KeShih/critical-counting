import CritFPTAS.CA1V2_P7K_S5a

/-!
# CA-1 v2, P7K, Step 5 (part b). Pre-placement structure and table factorisation

Every pre-placement of a grouping has one part per block, with the block's restricted
history and as many resolved slots as its terminal has kept sides (`decoratePre_hist`,
`decoratePre_resolved`). The block tables then multiply to the joint table of the history
(`joint_factor`, words.md:61,134), by the allocation of CA1V2_P7_Shuffle.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P7K
open Finset MeasureTheory AH ReadoutAsm CA2 SC.Phi SC.Words D3
open P7.Shuffle (Allocation allocate piece window Tables)
open private leaves_restrict Stopped group_stopped from CritFPTAS.CA1V2_P7_Slots

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {d m : ℕ}

section Lists

theorem product_forall₂ {α β : Type} {xs : List α} {f : α → List β} {ys : List β}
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

theorem forall₂_map {α β γ : Type} {R : α → β → Prop} {u : α → γ} {v : β → γ}
    (h : ∀ a b, R a b → v b = u a) {xs : List α} {ys : List β} (hf : List.Forall₂ R xs ys) :
    ys.map v = xs.map u := by
  induction hf with
  | nil => rfl
  | cons hab _ ih => rw [List.map_cons, List.map_cons, h _ _ hab, ih]

theorem flatten_eq_iff {α : Type} {as bs : List (List α)}
    (h : List.Forall₂ (fun a b => a.length = b.length) as bs) :
    as.flatten = bs.flatten ↔ as = bs := by
  induction h with
  | nil => simp
  | cons hab _ ih =>
    simp only [List.flatten_cons, List.cons.injEq]
    constructor
    · intro he
      obtain ⟨h1, h2⟩ := List.append_inj he hab
      exact ⟨h1, ih.mp h2⟩
    · rintro ⟨rfl, rfl⟩
      rfl

theorem prod_ite_list {α : Type} (l : List α) (P : α → Prop) [DecidablePred P] (f : α → ℂ) :
    (l.map fun a => if P a then f a else 0).prod = if ∀ a ∈ l, P a then (l.map f).prod else 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons, ih, List.forall_mem_cons]
    by_cases ha : P a <;> by_cases hl : ∀ b ∈ l, P b <;> simp [ha, hl]

theorem zip_rewrite {α β γ δ : Type} (e : List α) (bs : List β) (hist : α → γ) (R : β → γ)
    (h : e.map hist = bs.map R) (F : γ → δ → ℂ) (G : α → δ) :
    (e.map fun I => F (hist I) (G I)) = (bs.zip (e.map G)).map fun z => F (R z.1) z.2 := by
  induction e generalizing bs with
  | nil =>
    cases bs with
    | nil => rfl
    | cons _ _ => simp at h
  | cons a e ih =>
    cases bs with
    | nil => simp at h
    | cons b bs =>
      simp only [List.map_cons, List.cons.injEq] at h
      simp only [List.map_cons, List.zip_cons_cons, List.cons.injEq]
      exact ⟨by rw [h.1], ih bs h.2⟩

end Lists

section Rows
variable (L : Plan d) (x : Instc d) (w : Word d x.t)

theorem terms_slot {s : Fin d} {dir : Bool} {gap : ℕ} {raw r : RowD}
    (hr : r ∈ D4.terms L x w s dir gap raw) : r.slot = raw.slot := by
  unfold D4.terms at hr
  dsimp only at hr
  rcases List.mem_cons.mp hr with rfl | hr
  · rfl
  rcases List.mem_append.mp hr with hr | hr
  · cases hc : raw.ch <;> simp only [hc] at hr
    · rcases List.mem_append.mp hr with hr | hr
      · split at hr
        · simp at hr
        · rcases List.mem_singleton.mp hr with rfl
          rfl
      · obtain ⟨j, _, hr⟩ := List.mem_flatMap.mp hr
        rcases List.mem_cons.mp hr with rfl | hr
        · rfl
        · rcases List.mem_singleton.mp hr with rfl
          rfl
    · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hr
      rfl
    all_goals
      rcases List.mem_cons.mp hr with rfl | hr
      · rfl
      · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hr
        rfl
  · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hr
    rfl

theorem alternatives_slot {N : ℕ} {dir : Bool} {r q : RowD}
    (hq : q ∈ D4.alternatives N dir r) : q.slot = r.slot := by
  unfold D4.alternatives at hq
  rcases List.mem_cons.mp hq with rfl | hq
  · rfl
  split at hq
  · obtain ⟨h, _, hq⟩ := List.mem_flatMap.mp hq
    rcases List.mem_cons.mp hq with rfl | hq
    · rfl
    rcases List.mem_singleton.mp hq with rfl
    rfl
  · simp at hq

theorem outputs_slot {i : ℕ} {s : Fin d} {r : RowD} (hr : r ∈ D4.outputs x w i s) :
    r.slot = some s.val := by
  unfold D4.outputs at hr
  obtain ⟨path, _, hr⟩ := List.mem_flatMap.mp hr
  rcases List.mem_cons.mp hr with rfl | hr
  · rfl
  obtain ⟨q, _, hr⟩ := List.mem_flatMap.mp hr
  rcases List.mem_cons.mp hr with rfl | hr
  · rfl
  obtain ⟨⟨e, test⟩, _, hr⟩ := List.mem_filterMap.mp hr
  dsimp only at hr
  split at hr
  · cases hr
  · cases hr
    rfl

theorem atSlot_mem {wd i : ℕ} {name : Option (TieName d)} {s : Fin d} {q : D4.Inc d}
    (hq : q ∈ D4.atSlot L x w wd i name s) : q.2.nm = name ∧ q.1.slot = some s.val := by
  unfold D4.atSlot at hq
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
  refine ⟨rfl, ?_⟩
  obtain ⟨r1, hr1, hr⟩ := List.mem_flatMap.mp hr
  obtain ⟨r2, hr2, hr1⟩ := List.mem_flatMap.mp hr1
  change r.slot = _
  rw [terms_slot L x w hr, alternatives_slot hr1]
  rcases List.mem_cons.mp hr2 with rfl | hr2
  · rfl
  · exact outputs_slot x w hr2

theorem sideMenu_mem (h : Replay d x.t) (u : WWord d) (role : Role) (a : Side d)
    {q : D4.Inc d} (hq : q ∈ D4.sideMenu L x w h u role a) :
    q.2.nm.isSome ∧ q.1.slot.isSome := by
  unfold D4.sideMenu at hq
  split at hq
  · obtain ⟨_, _, hq⟩ := List.mem_flatMap.mp hq
    obtain ⟨h1, h2⟩ := atSlot_mem L x w hq
    simp [h1, h2]
  · simp at hq

theorem stopped_nm {ij : D2.Span} {q : D4.Inc d} (hq : q ∈ D4.stopped L x w ij) :
    q.2.nm = none := by
  unfold D4.stopped at hq
  dsimp only at hq
  split at hq
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hq
    rfl
  · simp at hq

end Rows

section Pre
variable (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)

private def resolvedOf (q : D4.Inc d) : Option ℕ := if q.2.nm.isSome then q.1.slot else none

theorem decoratePre_mem {hs : List (Replay d x.t)} {e : List (Part d x.t)}
    (he : e ∈ decoratePre L p x w hs) :
    ∃ fs ∈ D4.product (hs.map (D4.frames L p x w)),
      ∃ wired ∈ D4.product (fs.map (wirePre x (fs.flatMap fun F => D4.rows F.recd))),
        e = wired.map (D4.emit L x w (D4.matrix wired)) := by
  classical
  unfold decoratePre at he
  obtain ⟨fs, hfs, he⟩ := List.mem_flatMap.mp he
  obtain ⟨wired, hw, he⟩ := List.mem_filterMap.mp he
  dsimp only at he
  split at he
  · cases he
    exact ⟨fs, hfs, wired, hw, rfl⟩
  · cases he

theorem frames_hist {h : Replay d x.t} {F : D4.Frame d x.t} (hF : F ∈ D4.frames L p x w h) :
    F.hist = h := by
  unfold D4.frames at hF
  obtain ⟨_, _, hF⟩ := List.mem_flatMap.mp hF
  obtain ⟨_, _, hF⟩ := List.mem_flatMap.mp hF
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hF
  rfl

theorem wirePre_hist {rs : List (D4.Inc d)} {F G : D4.Frame d x.t} (hG : G ∈ wirePre x rs F) :
    G.hist = F.hist := by
  unfold wirePre at hG
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hG
  rfl

theorem decoratePre_hist {hs : List (Replay d x.t)} {e : List (Part d x.t)}
    (he : e ∈ decoratePre L p x w hs) : e.map Part.hist = hs := by
  obtain ⟨fs, hfs, wired, hw, rfl⟩ := decoratePre_mem L p x w he
  have h1 := forall₂_map (u := id) (v := D4.Frame.hist)
    (fun h F hF => frames_hist L p x w hF) (product_forall₂ hfs)
  have h2 := forall₂_map (u := D4.Frame.hist) (v := D4.Frame.hist)
    (fun F G hG => wirePre_hist x hG) (product_forall₂ hw)
  rw [List.map_id] at h1
  rw [List.map_map]
  exact h2.trans h1

private theorem matchInput_data {q y q' : D4.Inc d} (h : D4.matchInput q y = some q') :
    q'.2.nm = q.2.nm ∧ q'.1.slot = q.1.slot := by
  unfold D4.matchInput at h
  cases hq : q.1.matIO with
  | none => simp [hq] at h
  | some qe =>
    cases hy : y.1.matIO with
    | none => simp [hq, hy] at h
    | some ya =>
      simp only [hq, hy] at h
      by_cases hg : q.2.wd ≠ y.2.wd ∧ qe.2 = ya.1
      · simp [hg] at h
        rw [← h]
        exact ⟨rfl, rfl⟩
      · simp [hg] at h

private theorem arrowsPre_resolved {rs : List (D4.Inc d)} {q q' : D4.Inc d}
    (hq : q' ∈ arrowsPre rs q) : resolvedOf q' = resolvedOf q := by
  unfold arrowsPre at hq
  split at hq
  · obtain ⟨y, _, hy⟩ := List.mem_filterMap.mp hq
    obtain ⟨h1, h2⟩ := matchInput_data hy
    simp only [resolvedOf, h1, h2]
  · rcases List.mem_singleton.mp hq with rfl
    rfl

private theorem rows_project (I : IRec d) (qs : List (D4.Inc d)) :
    D4.rows (D4.project I qs) = qs := by
  change (qs.map Prod.fst).zip (qs.map Prod.snd) = qs
  induction qs with
  | nil => rfl
  | cons q qs ih => rw [List.map_cons, List.map_cons, List.zip_cons_cons, ih]

theorem decoratePre_resolved {hs : List (Replay d x.t)} {e : List (Part d x.t)}
    (he : e ∈ decoratePre L p x w hs) :
    ∀ I ∈ e, (D8.resolved I).length = (D8.sides I.hist).length := by
  classical
  obtain ⟨fs, hfs, wired, hw, rfl⟩ := decoratePre_mem L p x w he
  intro I hI
  obtain ⟨G, hG, rfl⟩ := List.mem_map.mp hI
  obtain ⟨F, hF, hGF⟩ := P7.component_mem hw hG
  obtain ⟨h, _, hFh⟩ := P7.component_mem hfs hF
  have hhist : (D4.emit L x w (D4.matrix wired) G).hist = h :=
    (wirePre_hist x hGF).trans (frames_hist L p x w hFh)
  have hres : D8.resolved (D4.emit L x w (D4.matrix wired) G) =
      (D4.rows F.recd).filterMap resolvedOf := by
    unfold wirePre at hGF
    obtain ⟨qs, hqs, rfl⟩ := List.mem_map.mp hGF
    have hm := forall₂_map (u := resolvedOf) (v := resolvedOf)
      (fun q q' hq => arrowsPre_resolved hq) (product_forall₂ hqs)
    change (D4.rows (D4.project F.recd.base qs)).filterMap resolvedOf = _
    rw [rows_project]
    calc qs.filterMap resolvedOf = (qs.map resolvedOf).filterMap id := by
          rw [List.filterMap_map]; rfl
      _ = ((D4.rows F.recd).map resolvedOf).filterMap id := by rw [hm]
      _ = (D4.rows F.recd).filterMap resolvedOf := by rw [List.filterMap_map]; rfl
  rw [hres, hhist]
  unfold D4.frames at hFh
  obtain ⟨s, _, hFh⟩ := List.mem_flatMap.mp hFh
  dsimp only at hFh
  obtain ⟨front, hfront, hFh⟩ := List.mem_flatMap.mp hFh
  obtain ⟨back, hback, rfl⟩ := List.mem_map.mp hFh
  change ((D4.rows (D4.project _ (front ++ back))).filterMap resolvedOf).length = _
  rw [rows_project, List.filterMap_append]
  have hf : front.filterMap resolvedOf = [] := by
    refine List.filterMap_eq_nil_iff.mpr fun q hq => ?_
    unfold D4.stopMenus at hfront
    obtain ⟨ij, _, hq'⟩ := P7.component_mem hfront hq
    simp [resolvedOf, stopped_nm L x w hq']
  rw [hf, List.nil_append]
  unfold D4.terminalRows at hback
  unfold D8.sides
  cases ht : D4.terminal h with
  | ob a b att =>
    simp only [ht, List.mem_singleton] at hback
    subst hback
    rfl
  | wd u =>
    simp only [ht] at hback
    cases hst : u.st with
    | CD i =>
      simp only [hst, List.mem_map] at hback
      obtain ⟨r, hr, rfl⟩ := hback
      simp [resolvedOf, (atSlot_mem L x w hr).1, D3.keptSides, ht, hst]
    | CP a =>
      simp only [hst, List.mem_map] at hback
      obtain ⟨r, hr, rfl⟩ := hback
      obtain ⟨h1, h2⟩ := sideMenu_mem L x w h u .p a hr
      obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp h2
      simp [resolvedOf, h1, hk, D3.keptSides, ht, hst]
    | CO a b =>
      simp only [hst] at hback
      obtain ⟨r, hr, hback⟩ := List.mem_flatMap.mp hback
      obtain ⟨q, hq, hif⟩ := List.mem_filterMap.mp hback
      split at hif
      · cases hif
        obtain ⟨h1, h2⟩ := sideMenu_mem L x w h u .oA a hr
        obtain ⟨h3, h4⟩ := sideMenu_mem L x w h u .oB b hq
        obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp h2
        obtain ⟨k', hk'⟩ := Option.isSome_iff_exists.mp h4
        simp [resolvedOf, h1, hk, h3, hk', D3.keptSides, ht, hst]
      · cases hif
    | U1 _ => simp [hst] at hback
    | U2 _ _ => simp [hst] at hback
    | U3 _ _ => simp [hst] at hback

end Pre

end CritFPTAS.CA1V2J.P7K
end
