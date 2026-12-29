import CritFPTAS.CA1V2_P7K_S1_Swap

/-!
# CA-1 v2, P7K, Step 1. The structure of `D4.decorate`

Membership in `D4.decorate` unfolds to frames (`D4.frames`), wirings (`D4.wire`) and the
cycle test; frame rows are stop rows followed by terminal rows from `D4.atSlot`, and a
terminal row can be replaced by any entry of its menu (`terminalRows_swap`). The cycle test
and the determinant signs read the matrix rows only through ids, receivers and output darts
(`cyclesOK_congr`, `parity_congr`).
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P7K.S1
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {d : ℕ}

/-! ## Lists -/

theorem mem_product {α : Type} {ls : List (List α)} {ys : List α} :
    ys ∈ D4.product ls ↔ List.Forall₂ (fun l y => y ∈ l) ls ys := by
  induction ls generalizing ys with
  | nil =>
    simp only [D4.product, List.mem_singleton]
    constructor
    · rintro rfl; exact .nil
    · intro h; cases h; rfl
  | cons l ls ih =>
    simp only [D4.product, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨u, hu, zs, hzs, rfl⟩
      exact .cons hu (ih.mp hzs)
    · intro h
      cases h with
      | cons hu hzs => exact ⟨_, hu, _, ih.mpr hzs, rfl⟩

theorem forall₂_getElem {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : List.Forall₂ R xs ys) {i : ℕ} (hi : i < xs.length) :
    R xs[i] (ys[i]'(h.length_eq ▸ hi)) := by
  have := (List.forall₂_iff_get.mp h).2 i hi (h.length_eq ▸ hi)
  simpa using this

theorem forall₂_set {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : List.Forall₂ R xs ys) (i : ℕ) {x' : α} {y' : β} (hr : R x' y') :
    List.Forall₂ R (xs.set i x') (ys.set i y') := by
  induction h generalizing i with
  | nil => simp
  | cons hab _ ih =>
    cases i with
    | zero => exact .cons hr (by assumption)
    | succ i => exact .cons hab (ih i)

theorem rows_project (I : IRec d) (l : List (D4.Inc d)) : D4.rows (D4.project I l) = l := by
  unfold D4.rows D4.project
  simp only
  induction l with
  | nil => rfl
  | cons y l ih => simp only [List.map_cons, List.zip_cons_cons, ih]

theorem rows_signed (ms : List (D4.Inc d)) (I : IRec2 d) : D4.rows (D4.signed ms I) = D4.rows I :=
  rfl

/-! ## Frames -/

section Frames
variable {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}

theorem mem_frames {h : Replay d x.t} {F : D4.Frame d x.t} :
    F ∈ D4.frames L p x w h ↔ ∃ s ∈ D4.slots h,
      ∃ front ∈ D4.product (D4.stopMenus L x w (D4.skeleton p.R h s)),
        ∃ back ∈ D4.terminalRows L x w h s,
          F = ⟨h, D4.project (D4.skeleton p.R h s) (front ++ back)⟩ := by
  unfold D4.frames
  simp only [List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨s, hs, front, hf, back, hb, rfl⟩
    exact ⟨s, hs, front, hf, back, hb, rfl⟩
  · rintro ⟨s, hs, front, hf, back, hb, rfl⟩
    exact ⟨s, hs, front, hf, back, hb, rfl⟩

theorem stop_of_front {I : IRec d} {front : List (D4.Inc d)}
    (h : front ∈ D4.product (D4.stopMenus L x w I)) : ∀ u ∈ front, u.1.ch = .stop := by
  have h2 := mem_product.mp h
  intro u hu
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
  have hl := h2.length_eq
  have hr := forall₂_getElem h2 (hl ▸ hi)
  simp only [D4.stopMenus, List.getElem_map] at hr
  unfold D4.stopped at hr
  dsimp only at hr
  split at hr
  · obtain ⟨t, ht, he⟩ := List.mem_map.mp hr
    rw [← he]
    exact ch_of_mem_terms ht
  · simp at hr

theorem mem_wire {ds : List (D4.Declaration x.V)} {rs : List (D4.Inc d)} {F W : D4.Frame d x.t} :
    W ∈ D4.wire x w ds rs F ↔ ∃ qs ∈ D4.product ((D4.rows F.recd).map (D4.arrows x w ds rs)),
      W = { F with recd := D4.project F.recd.base qs } := by
  unfold D4.wire
  simp only [List.mem_map]
  constructor
  · rintro ⟨qs, hq, rfl⟩; exact ⟨qs, hq, rfl⟩
  · rintro ⟨qs, hq, rfl⟩; exact ⟨qs, hq, rfl⟩

theorem mem_decorate {hs : List (Replay d x.t)} {c : List (Part d x.t)} :
    c ∈ D4.decorate L p x w hs ↔ ∃ fs wired,
      List.Forall₂ (fun h F => F ∈ D4.frames L p x w h) hs fs ∧
      List.Forall₂ (fun F W => W ∈ D4.wire x w (fs.flatMap fun F => D4.declarations L x w F.hist F.recd)
        (fs.flatMap fun F => D4.rows F.recd) F) fs wired ∧
      D4.cyclesOK (D4.matrix wired) ∧ c = wired.map (D4.emit L x w (D4.matrix wired)) := by
  unfold D4.decorate
  simp only [List.mem_flatMap, List.mem_filterMap]
  constructor
  · rintro ⟨fs, hfs, wired, hw, he⟩
    split at he
    · rename_i hc
      exact ⟨fs, wired, List.forall₂_map_left_iff.mp (mem_product.mp hfs),
        List.forall₂_map_left_iff.mp (mem_product.mp hw), hc, (Option.some.inj he).symm⟩
    · simp at he
  · rintro ⟨fs, wired, hfs, hw, hc, rfl⟩
    refine ⟨fs, mem_product.mpr (List.forall₂_map_left_iff.mpr hfs), wired,
      mem_product.mpr (List.forall₂_map_left_iff.mpr hw), ?_⟩
    rw [if_pos hc]

end Frames

/-! ## Terminal rows -/

section Terminal
variable {L : Plan d} {x : Instc d} {w : Word d x.t}

theorem pairOK_of_er {a b : Side d} {r r' s : RowD} (h : er r' = er r) :
    D4.pairOK x a b r' s ↔ D4.pairOK x a b r s := by
  obtain ⟨-, hc, hsl, hsi, -, -, -, htg, -⟩ := er_fields h
  unfold D4.pairOK D4.demand
  rw [hc, hsl, hsi, htg]

theorem pairOK_of_er' {a b : Side d} {r s s' : RowD} (h : er s' = er s) :
    D4.pairOK x a b r s' ↔ D4.pairOK x a b r s := by
  obtain ⟨-, hc, hsl, hsi, -, -, -, htg, -⟩ := er_fields h
  unfold D4.pairOK D4.demand
  rw [hc, hsl, hsi, htg]

theorem sideMenu_swap {h : Replay d x.t} {u : WWord d} {role : Role} {a : Side d} {v : D4.Inc d}
    (hv : v ∈ D4.sideMenu L x w h u role a) {s : Fin d} (hs : v.1.slot = some s.val) {t : RowD}
    (ht : t ∈ rowMenu L x w s v.2.nm.isNone v.1) : swapInc v t ∈ D4.sideMenu L x w h u role a := by
  unfold D4.sideMenu at hv ⊢
  split at hv
  · rename_i hi
    rw [dif_pos hi]
    obtain ⟨l, hl, hv⟩ := List.mem_flatMap.mp hv
    have hr := atSlot_row hv
    have hss : s = D2.sideSlot (AH.N.RD8S.slotL (letterAt w ⟨a.piv, hi⟩)) l := by
      apply Fin.ext
      have := hs.symm.trans hr.1
      exact Option.some.inj this
    subst hss
    rw [hr.2.2.1] at ht
    exact List.mem_flatMap.mpr ⟨l, hl, atSlot_swap hv ht⟩
  · simp at hv

/-- Every terminal row of a frame comes from `D4.atSlot`. -/
theorem atSlot_of_terminal {h : Replay d x.t} {s : Fin d} {back : List (D4.Inc d)}
    (hb : back ∈ D4.terminalRows L x w h s) :
    ∀ u ∈ back, ∃ wd i name s', u ∈ D4.atSlot L x w wd i name s' := by
  have side : ∀ (u : WWord d) (role : Role) (a : Side d) (v : D4.Inc d),
      v ∈ D4.sideMenu L x w h u role a → ∃ wd i name s', v ∈ D4.atSlot L x w wd i name s' := by
    intro u role a v hv
    unfold D4.sideMenu at hv
    split at hv
    · obtain ⟨l, -, hv⟩ := List.mem_flatMap.mp hv
      exact ⟨_, _, _, _, hv⟩
    · simp at hv
  unfold D4.terminalRows at hb
  split at hb
  · simp at hb; subst hb; simp
  · rename_i u _
    split at hb
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hb
      intro v hv; rcases List.mem_singleton.mp hv with rfl; exact ⟨_, _, _, _, hr⟩
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hb
      intro v hv; rcases List.mem_singleton.mp hv with rfl; exact side _ _ _ _ hr
    · obtain ⟨r, hr, hb⟩ := List.mem_flatMap.mp hb
      obtain ⟨q, hq, hb⟩ := List.mem_filterMap.mp hb
      split at hb
      · cases hb
        intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl
        · exact side _ _ _ _ hr
        · exact side _ _ _ _ hq
      · simp at hb
    · simp at hb

/-- **A terminal row can be replaced by any entry of its menu.** -/
theorem terminalRows_swap {h : Replay d x.t} {s : Fin d} {back : List (D4.Inc d)}
    (hb : back ∈ D4.terminalRows L x w h s) {j : ℕ} (hj : j < back.length) {s' : Fin d}
    (hs : back[j].1.slot = some s'.val) {t : RowD}
    (ht : t ∈ rowMenu L x w s' back[j].2.nm.isNone back[j].1) :
    back.set j (swapInc back[j] t) ∈ D4.terminalRows L x w h s := by
  have he : er t = er back[j].1 := er_of_mem ht
  unfold D4.terminalRows at hb ⊢
  split at hb
  · simp at hb; subst hb; simp at hj
  · rename_i u hu
    split at hb
    · rename_i i _
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hb
      have hj0 : j = 0 := by simpa using hj
      subst hj0
      have hrow := atSlot_row hr
      have hss : s' = s := Fin.ext (Option.some.inj (hs.symm.trans hrow.1))
      subst hss
      simp only [List.getElem_cons_zero, List.set_cons_zero] at ht ⊢
      rw [hrow.2.2.1] at ht
      exact List.mem_map.mpr ⟨_, atSlot_swap hr ht, rfl⟩
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hb
      have hj0 : j = 0 := by simpa using hj
      subst hj0
      simp only [List.getElem_cons_zero, List.set_cons_zero] at hs ht ⊢
      exact List.mem_map.mpr ⟨_, sideMenu_swap hr hs ht, rfl⟩
    · rename_i a b _
      obtain ⟨r, hr, hb⟩ := List.mem_flatMap.mp hb
      obtain ⟨q, hq, hb⟩ := List.mem_filterMap.mp hb
      split at hb
      · rename_i hpair
        cases hb
        have hj2 : j = 0 ∨ j = 1 := by simp at hj; omega
        rcases hj2 with rfl | rfl
        · simp only [List.getElem_cons_zero, List.set_cons_zero] at hs ht he ⊢
          refine List.mem_flatMap.mpr ⟨_, sideMenu_swap hr hs ht, List.mem_filterMap.mpr ⟨q, hq, ?_⟩⟩
          exact if_pos ((pairOK_of_er he).mpr hpair)
        · simp only [List.getElem_cons_succ, List.getElem_cons_zero, List.set_cons_succ,
            List.set_cons_zero] at hs ht he ⊢
          refine List.mem_flatMap.mpr ⟨r, hr, List.mem_filterMap.mpr ⟨_, sideMenu_swap hq hs ht, ?_⟩⟩
          exact if_pos ((pairOK_of_er' he).mpr hpair)
      · simp at hb
    · simp at hb

end Terminal

/-! ## Matrix cycles and signs -/

/-- The data of a matrix row read by `D4.tour`, `D4.cyclesOK` and `D4.parity`. -/
def mdat (y : D4.Inc d) : ℕ × Option ℕ × Option (ℕ × ℕ) × RowCh := (y.2.rid, y.2.rcv, y.1.matIO, y.1.ch)

theorem find?_congr {rs rs' : List (D4.Inc d)} (h : rs'.map mdat = rs.map mdat) (i : ℕ) :
    (rs'.find? fun u => u.2.rid == i).map mdat = (rs.find? fun u => u.2.rid == i).map mdat := by
  induction rs generalizing rs' with
  | nil => cases rs' <;> simp_all
  | cons y rs ih =>
    cases rs' with
    | nil => simp at h
    | cons y' rs' =>
      simp only [List.map_cons, List.cons.injEq] at h
      have hr : y'.2.rid = y.2.rid := congrArg Prod.fst h.1
      rw [List.find?_cons, List.find?_cons, hr]
      split
      · simp [h.1]
      · exact ih h.2

theorem tour_succ (rs : List (D4.Inc d)) (st n i : ℕ) :
    D4.tour rs st (n+1) i = (rs.find? fun u => u.2.rid == i).bind fun q =>
      q.2.rcv.bind fun j => if j = st then some [q] else (D4.tour rs st n j).bind fun l => some (q :: l) := by
  simp only [D4.tour]
  rfl

theorem tour_congr {rs rs' : List (D4.Inc d)} (h : rs'.map mdat = rs.map mdat) (st : ℕ) :
    ∀ n i, (D4.tour rs' st n i).map (List.map mdat) = (D4.tour rs st n i).map (List.map mdat) := by
  intro n
  induction n with
  | zero => intro i; rfl
  | succ n ih =>
    intro i
    have hf := find?_congr h i
    rw [tour_succ, tour_succ]
    revert hf
    cases rs.find? (fun u => u.2.rid == i) with
    | none =>
      cases rs'.find? (fun u => u.2.rid == i) with
      | none => intro _; rfl
      | some y' => intro hf; simp at hf
    | some y =>
      cases rs'.find? (fun u => u.2.rid == i) with
      | none => intro hf; simp at hf
      | some y' =>
        intro hf
        simp only [Option.map_some, Option.some.injEq] at hf
        have hrcv : y'.2.rcv = y.2.rcv := congrArg (fun z => z.2.1) hf
        simp only [Option.bind_some]
        rw [hrcv]
        cases y.2.rcv with
        | none => rfl
        | some j =>
          simp only [Option.bind_some]
          by_cases hj : j = st
          · simp [hj, hf]
          · simp only [if_neg hj]
            have := ih j
            revert this
            cases D4.tour rs st n j with
            | none =>
              cases D4.tour rs' st n j with
              | none => intro _; rfl
              | some l' => intro this; simp at this
            | some l =>
              cases D4.tour rs' st n j with
              | none => intro this; simp at this
              | some l' =>
                intro this
                simp only [Option.map_some, Option.some.injEq] at this
                simp only [Option.bind_some, Option.map_some, List.map_cons, hf, this]

theorem cyclesOK_congr {rs rs' : List (D4.Inc d)} (h : rs'.map mdat = rs.map mdat) :
    D4.cyclesOK rs' ↔ D4.cyclesOK rs := by
  have hl : rs'.length = rs.length := by simpa using congrArg List.length h
  have hrid : rs'.map (fun q => q.2.rid) = rs.map (fun q => q.2.rid) := by
    have := congrArg (List.map Prod.fst) h
    simpa [List.map_map, mdat, Function.comp_def] using this
  have hrcv : rs'.map (fun q => q.2.rcv) = rs.map (fun q => q.2.rcv) := by
    have := congrArg (List.map fun z => z.2.1) h
    simpa [List.map_map, mdat, Function.comp_def] using this
  have hcyc : ∀ (l l' : List (D4.Inc d)), l'.map mdat = l.map mdat →
      (2 ≤ l'.length ∧ (l'.map fun u => u.1.matIO.map Prod.fst).Nodup ↔
        2 ≤ l.length ∧ (l.map fun u => u.1.matIO.map Prod.fst).Nodup) := by
    intro l l' hll
    have h1 : l'.length = l.length := by simpa using congrArg List.length hll
    have h2 : (l'.map fun u => u.1.matIO.map Prod.fst) = l.map fun u => u.1.matIO.map Prod.fst := by
      have := congrArg (List.map fun z => z.2.2.1.map Prod.fst) hll
      simpa [List.map_map, mdat, Function.comp_def] using this
    rw [h1, h2]
  have side : ∀ {A B : List (D4.Inc d)}, B.map mdat = A.map mdat → B.length = A.length →
      (∀ q ∈ A, ∃ cycle, D4.tour A q.2.rid A.length q.2.rid = some cycle ∧ 2 ≤ cycle.length ∧
        (cycle.map fun u => u.1.matIO.map Prod.fst).Nodup) →
      ∀ q ∈ B, ∃ cycle, D4.tour B q.2.rid B.length q.2.rid = some cycle ∧ 2 ≤ cycle.length ∧
        (cycle.map fun u => u.1.matIO.map Prod.fst).Nodup := by
    intro A B hAB hlen hA q hq
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hq
    have hi' : i < A.length := hlen ▸ hi
    have hm : mdat B[i] = mdat A[i] := by
      have := congrArg (fun l => l[i]?) hAB
      simpa [List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi'] using this
    have hrid : B[i].2.rid = A[i].2.rid := congrArg Prod.fst hm
    obtain ⟨cyc, hc, h2, h3⟩ := hA A[i] (List.getElem_mem hi')
    have ht := tour_congr hAB A[i].2.rid A.length A[i].2.rid
    rw [hc] at ht
    rw [hrid, hlen]
    cases hb : D4.tour B A[i].2.rid A.length A[i].2.rid with
    | none => rw [hb] at ht; simp at ht
    | some cyc' =>
      rw [hb] at ht
      simp only [Option.map_some, Option.some.injEq] at ht
      exact ⟨cyc', rfl, (hcyc cyc cyc' ht).mpr ⟨h2, h3⟩⟩
  unfold D4.cyclesOK
  rw [hrid, hrcv]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, side h.symm hl.symm h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, side h hl h3⟩

/-- `D4.leastFirst` reads a cycle only through ids and output darts. -/
theorem leastFirst_congr {l l' : List (D4.Inc d)} (h : l'.map mdat = l.map mdat) :
    D4.leastFirst l' = D4.leastFirst l := by
  have e : ∀ (a : D4.Inc d) (m : List (D4.Inc d)), D4.leastFirst (a :: m) =
      ((a :: m).map mdat).all fun z =>
        decide ((((mdat a).2.2.1.map fun io => io.1 + 1).getD 0) <
            ((z.2.2.1.map fun io => io.1 + 1).getD 0) ∨
          ((((mdat a).2.2.1.map fun io => io.1 + 1).getD 0) =
            ((z.2.2.1.map fun io => io.1 + 1).getD 0) ∧ (mdat a).1 ≤ z.1)) := by
    intro a m
    rw [List.all_map]
    rfl
  cases l with
  | nil =>
    cases l' with
    | nil => rfl
    | cons _ _ => simp at h
  | cons c cs =>
    cases l' with
    | nil => simp at h
    | cons c' cs' =>
      have hc : mdat c' = mdat c := by
        simp only [List.map_cons, List.cons.injEq] at h
        exact h.1
      rw [e, e, h, hc]

theorem parity_congr {rs rs' : List (D4.Inc d)} (h : rs'.map mdat = rs.map mdat) {q q' : D4.Inc d}
    (hq : q'.1.ch = q.1.ch) (hr : q'.2.rid = q.2.rid) : D4.parity rs' q' = D4.parity rs q := by
  have hl : rs'.length = rs.length := by simpa using congrArg List.length h
  unfold D4.parity
  rw [hq, hr, hl]
  split
  · have ht := tour_congr h q.2.rid rs.length q.2.rid
    cases h1 : D4.tour rs q.2.rid rs.length q.2.rid with
    | none =>
      rw [h1] at ht
      cases h2 : D4.tour rs' q.2.rid rs.length q.2.rid with
      | none => rfl
      | some l => rw [h2] at ht; simp at ht
    | some l =>
      rw [h1] at ht
      cases h2 : D4.tour rs' q.2.rid rs.length q.2.rid with
      | none => rw [h2] at ht; simp at ht
      | some l' =>
        rw [h2] at ht
        simp only [Option.map_some, Option.some.injEq] at ht
        have h1' : l'.length = l.length := by simpa using congrArg List.length ht
        dsimp only
        rw [h1', leastFirst_congr ht]
  · rfl

end CritFPTAS.CA1V2J.P7K.S1
end
