import CritFPTAS.CA1V2_P7K_S4_shape
import CritFPTAS.CA1V2_P7K_S3w
import CritFPTAS.CA1V2_P7K_S2w
import CritFPTAS.CA1V2_P7K_S5

/-!
# CA-1 v2, P7K, Step 4 (piece 4c, structure). The rows of a pre-placement

Structural facts for `LocalityRows` (CA1V2_P7K_S4_I.lean), on a valid pre-placement `e` of a
grouping of a residual history (`PreOf`):

* `part_frame`: every part of `e` is the emission of a wiring of a D4 frame of its history
  (CA1V2_D4.lean:420, CA1V2_P7K_I.lean:63).
* `tmark_inj`: distinct parts have distinct terminal marks (`S3w.residual_ctx`).
* `rows_split`: the rows of a part are the wirings of `front ++ back` (stop rows, then the
  terminal rows of `D4.terminalRows`); a wiring keeps the row data (`S3w.arrowsPre_same`).
* `back_cases`, `OutData`: the terminal rows are none, one, or an `O` pair passing `D4.pairOK`;
  output rows carry their heat-bath site, phase dart and matrix output (CA1V2_D4.lean:283).
* `entry_count`: a demand entry occurs at most once in `P7.ordered x e` (projection.md:176:
  "If such an input is unique").
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P7K.S4c
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words
open ConcreteC (vEnc vDec)

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {d m : ℕ}

/-! ## Lists -/

theorem two_le_count {α : Type} [BEq α] [LawfulBEq α] {a : α} :
    ∀ {l : List α} (i j : Fin l.length), i.val < j.val → l.get i = a → l.get j = a →
      2 ≤ l.count a := by
  intro l
  induction l with
  | nil => intro i; exact i.elim0
  | cons b l ih =>
    intro i j hij hi hj
    obtain ⟨i, hi1⟩ := i
    obtain ⟨j, hj1⟩ := j
    cases j with
    | zero => exact absurd hij (Nat.not_lt_zero _)
    | succ j =>
      cases i with
      | zero =>
        have hb : b = a := hi
        have hj' : l.get ⟨j, by simpa using hj1⟩ = a := hj
        have hmem : a ∈ l := by rw [← hj']; exact List.get_mem _ _
        have := List.count_pos_iff.mpr hmem
        rw [List.count_cons, hb]
        simp only [beq_self_eq_true, ↓reduceIte]
        omega
      | succ i =>
        have := ih ⟨i, by simpa using hi1⟩ ⟨j, by simpa using hj1⟩ (by simp at hij ⊢; omega) hi hj
        rw [List.count_cons]
        split <;> omega

/-- An entry counted at most once has at most one index. -/
theorem get_eq_of_count_le_one {α : Type} [BEq α] [LawfulBEq α] {l : List α} {a : α}
    (h : l.count a ≤ 1) {i j : Fin l.length} (hi : l.get i = a) (hj : l.get j = a) : i = j := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne (fun h' => hne (Fin.ext h')) with hlt | hlt
  · have := two_le_count i j hlt hi hj
    omega
  · have := two_le_count j i hlt hj hi
    omega

/-- A sum over a duplicate-free list of terms vanishing off one element. -/
theorem sum_le_one_of_nodup {α : Type} [DecidableEq α] (g : α → ℕ) (I : α) :
    ∀ {l : List α}, l.Nodup → (∀ J ∈ l, J ≠ I → g J = 0) → g I ≤ 1 → (l.map g).sum ≤ 1 := by
  intro l
  induction l with
  | nil => intros; simp
  | cons J l ih =>
    intro hnd h0 h1
    rw [List.map_cons, List.sum_cons]
    obtain ⟨hJ, hnd'⟩ := List.nodup_cons.mp hnd
    by_cases hJI : J = I
    · subst hJI
      have hz : (l.map g).sum = 0 := by
        refine List.sum_eq_zero fun k hk => ?_
        obtain ⟨J', hJ', rfl⟩ := List.mem_map.mp hk
        exact h0 J' (List.mem_cons_of_mem _ hJ') (fun h => hJ (h ▸ hJ'))
      omega
    · rw [h0 J List.mem_cons_self hJI, zero_add]
      exact ih hnd' (fun J' hJ' => h0 J' (List.mem_cons_of_mem _ hJ')) h1

/-! ## Parts of a pre-placement -/

section Parts
variable (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)

/-- **A part of a pre-placement** is the emission of a wiring of a frame of its history. -/
theorem part_frame {hs : List (Replay d x.t)} {e : List (Part d x.t)}
    (he : e ∈ decoratePre L p x w hs) {J : Part d x.t} (hJ : J ∈ e) :
    ∃ h ∈ hs, ∃ F ∈ D4.frames L p x w h, ∃ (rs ms qs : List (D4.Inc d)),
      qs ∈ D4.product ((D4.rows F.recd).map (arrowsPre rs)) ∧
      J = D4.emit L x w ms { F with recd := D4.project F.recd.base qs } := by
  classical
  obtain ⟨fs, hfs, wired, hw, rfl⟩ := decoratePre_mem L p x w he
  obtain ⟨G, hG, rfl⟩ := List.mem_map.mp hJ
  obtain ⟨F, hF, hGF⟩ := P7.component_mem hw hG
  obtain ⟨h0, hh, hFh⟩ := P7.component_mem hfs hF
  unfold wirePre at hGF
  obtain ⟨qs, hqs, rfl⟩ := List.mem_map.mp hGF
  exact ⟨h0, hh, F, hFh, _, _, qs, hqs, rfl⟩

theorem rows_emit_project (ms qs : List (D4.Inc d)) (F : D4.Frame d x.t) :
    D4.rows (D4.emit L x w ms { F with recd := D4.project F.recd.base qs }).recd = qs :=
  S4.rows_project F.recd.base qs

/-- **Distinct parts have distinct terminal marks** on a residual grouping. -/
theorem tmark_inj (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) {r : Replay d x.t}
    (hres : r ∈ P7.residual L p x w) {bs : List (D4.Block d)}
    (hbs : bs ∈ D4.group L.block.g r r.work [])
    {e : List (Part d x.t)} (he : e ∈ decoratePre L p x w (bs.map (D4.restrictTo L.block.g p.R r))) :
    (e.map fun J => J.recd.base.tmark).Nodup := by
  classical
  obtain ⟨fs, hfs, wired, hw, rfl⟩ := decoratePre_mem L p x w he
  have hc := S3w.residual_ctx hd hr hg hres hbs hfs
  have hmap : (wired.map (D4.emit L x w (D4.matrix wired))).map (fun J => J.recd.base.tmark) =
      fs.map (fun F => F.recd.base.tmark) := by
    rw [List.map_map]
    exact forall₂_map (u := fun F : D4.Frame d x.t => F.recd.base.tmark)
      (v := fun G => (D4.emit L x w (D4.matrix wired) G).recd.base.tmark)
      (fun F G hG => by
        unfold wirePre at hG
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hG
        rfl) (product_forall₂ hw)
  rw [hmap]
  refine List.nodup_iff_injective_get.mpr fun i j hij => ?_
  have hi : (fs.get (Fin.cast (List.length_map _) i)).recd.base.tmark =
      (fs.get (Fin.cast (List.length_map _) j)).recd.base.tmark := by
    simpa using hij
  have := S3w.Ctx.tmarkIdx hc hi
  exact Fin.ext (by simpa using congrArg Fin.val this)

theorem part_eq_of_tmark {e : List (Part d x.t)} (hnd : (e.map fun J => J.recd.base.tmark).Nodup)
    {J I : Part d x.t} (hJ : J ∈ e) (hI : I ∈ e) (h : J.recd.base.tmark = I.recd.base.tmark) :
    J = I :=
  List.inj_on_of_nodup_map hnd hJ hI h

end Parts

/-! ## Rows of a frame -/

section Rows
variable {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}

/-- The data that a wiring keeps. -/
theorem wired_same {rs : List (D4.Inc d)} {q0 q : D4.Inc d} (h : q ∈ arrowsPre rs q0) :
    S3w.Same q0 q :=
  S3w.arrowsPre_same h

/-- A wiring changes only matrix rows. -/
theorem wired_eq_of_ne_mat {rs : List (D4.Inc d)} {q0 q : D4.Inc d} (h : q ∈ arrowsPre rs q0)
    (hc : q0.1.ch ≠ .mat) : q = q0 := by
  unfold arrowsPre at h
  rw [if_neg hc] at h
  exact List.mem_singleton.mp h

/-- The count of a demand row is unchanged by a wiring. -/
theorem count_wired {rs : List (D4.Inc d)} {q : D4.Inc d} (hq : D4.demand q.1 = true) :
    ∀ {l qs : List (D4.Inc d)}, List.Forall₂ (fun q0 q' => q' ∈ arrowsPre rs q0) l qs →
      qs.count q = l.count q := by
  intro l qs h
  induction h with
  | nil => rfl
  | @cons q0 q' l qs hq' _ ih =>
    rw [List.count_cons, List.count_cons, ih]
    congr 1
    by_cases hm : q0.1.ch = .mat
    · have hc : q'.1.ch = .mat := (wired_same hq').ch.trans hm
      have h1 : (q' == q) = false := by
        rw [beq_eq_false_iff_ne]
        rintro rfl
        simp [D4.demand, hc] at hq
      have h2 : (q0 == q) = false := by
        rw [beq_eq_false_iff_ne]
        rintro rfl
        simp [D4.demand, hm] at hq
      rw [h1, h2]
    · rw [wired_eq_of_ne_mat hq' hm]

/-- The output data of a row of `D4.outputs` (CA1V2_D4.lean:283), kept by menus and wirings. -/
structure OutData (x : Instc d) (r : RowD) : Prop where
  phys : r.ch = .phys → ∃ z : x.V, r.site = some (vEnc z) ∧ r.tag = some (Nat.pair 0 (vEnc z))
  aux : r.ch = .aux → ∃ (z : x.V) (e : D4.Dart x.V), e ∈ SC.Cover.incTags x.P.GS z ∧
    r.site = some (vEnc z) ∧ r.phase = some (D4.dart e) ∧ r.tag = some (Nat.pair 1 (D4.dart e))
  mat : r.ch = .mat → ∃ (z : x.V) (e e' : D4.Dart x.V), e ∈ SC.Cover.incTags x.P.GS z ∧
    r.site = some (vEnc z) ∧ r.matIO = some (D4.dart e, D4.dart e')

theorem outData_same {r r' : RowD} (hc : r'.ch = r.ch) (hs : r'.site = r.site)
    (hp : r'.phase = r.phase) (hm : r'.matIO = r.matIO) (ht : r'.tag = r.tag) (h : OutData x r) :
    OutData x r' := by
  refine ⟨fun h1 => ?_, fun h1 => ?_, fun h1 => ?_⟩
  · obtain ⟨z, h2, h3⟩ := h.phys (hc ▸ h1)
    exact ⟨z, hs ▸ h2, ht ▸ h3⟩
  · obtain ⟨z, e, h2, h3, h4, h5⟩ := h.aux (hc ▸ h1)
    exact ⟨z, e, h2, hs ▸ h3, hp ▸ h4, ht ▸ h5⟩
  · obtain ⟨z, e, e', h2, h3, h4⟩ := h.mat (hc ▸ h1)
    exact ⟨z, e, e', h2, hs ▸ h3, hm ▸ h4⟩

theorem outData_of_same {q0 q : D4.Inc d} (h : S3w.Same q0 q) (h0 : OutData x q0.1) :
    OutData x q.1 :=
  outData_same h.ch h.site h.phase h.matIO h.tag h0

theorem outputs_out {i : ℕ} {s : Fin d} {r : RowD} (h : r ∈ D4.outputs x w i s) : OutData x r := by
  obtain ⟨path, _, ha⟩ := List.mem_flatMap.mp h
  rcases List.mem_cons.mp ha with rfl | ha
  · exact ⟨fun _ => ⟨_, rfl, rfl⟩, (fun hc => by cases hc), (fun hc => by cases hc)⟩
  obtain ⟨u, hu, hu'⟩ := List.mem_flatMap.mp ha
  have huz := Finset.mem_toList.mp hu
  rcases List.mem_cons.mp hu' with rfl | hu'
  · exact ⟨(fun hc => by cases hc), fun _ => ⟨_, u, huz, rfl, rfl, rfl⟩, (fun hc => by cases hc)⟩
  obtain ⟨⟨e, t⟩, _, he⟩ := List.mem_filterMap.mp hu'
  dsimp only at he
  split at he
  · contradiction
  cases he
  exact ⟨(fun hc => by cases hc), (fun hc => by cases hc), fun _ => ⟨_, u, e, huz, rfl, rfl⟩⟩

theorem atSlot_out {wd i : ℕ} {name : Option (TieName d)} {s : Fin d} {q : D4.Inc d}
    (h : q ∈ D4.atSlot L x w wd i name s) : OutData x q.1 := by
  unfold D4.atSlot at h
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp h
  obtain ⟨a, ha, ht⟩ := List.mem_flatMap.mp ht
  obtain ⟨l, hl, ha⟩ := List.mem_flatMap.mp ha
  obtain ⟨tm, rh, qr, rfl⟩ := S3w.terms_form ht
  have hl' : OutData x l := by
    rcases List.mem_cons.mp hl with rfl | hl
    · exact ⟨(fun hc => by cases hc), (fun hc => by cases hc), (fun hc => by cases hc)⟩
    · exact outputs_out hl
  have ha' : OutData x a := by
    rcases S3w.alternatives_form ha with rfl | ⟨k, b, -, rfl⟩
    · exact hl'
    · exact outData_same (r := l) rfl rfl rfl rfl rfl hl'
  exact outData_same (r := a) rfl rfl rfl rfl rfl ha'

theorem sideMenu_out {h : Replay d x.t} {u : WWord d} {role : Role} {a : Side d}
    {q : D4.Inc d} (hq : q ∈ D4.sideMenu L x w h u role a) : OutData x q.1 := by
  unfold D4.sideMenu at hq
  split at hq
  · obtain ⟨l, -, hl⟩ := List.mem_flatMap.mp hq
    exact atSlot_out hl
  · simp at hq

/-- **The terminal rows of a frame**: none, one row, or an `O` pair passing `D4.pairOK`. -/
theorem back_cases {h : Replay d x.t} {s : Fin d} {back : List (D4.Inc d)}
    (hb : back ∈ D4.terminalRows L x w h s) :
    back = [] ∨ (∃ r, back = [r]) ∨
      ∃ (u : WWord d) (a b : Side d) (r1 r2 : D4.Inc d), D4.terminal h = .wd u ∧
        u.st = .CO a b ∧ back = [r1, r2] ∧ D4.pairOK x a b r1.1 r2.1 ∧
        r1 ∈ D4.sideMenu L x w h u .oA a ∧ r2 ∈ D4.sideMenu L x w h u .oB b := by
  classical
  unfold D4.terminalRows at hb
  split at hb
  · exact .inl (List.mem_singleton.mp hb)
  · rename_i u ht
    split at hb
    · obtain ⟨r, -, rfl⟩ := List.mem_map.mp hb
      exact .inr (.inl ⟨r, rfl⟩)
    · obtain ⟨r, -, rfl⟩ := List.mem_map.mp hb
      exact .inr (.inl ⟨r, rfl⟩)
    · rename_i a b hst
      obtain ⟨r, hr, hm⟩ := List.mem_flatMap.mp hb
      obtain ⟨q', hq', he⟩ := List.mem_filterMap.mp hm
      split at he
      · rename_i hpair
        cases he
        exact .inr (.inr ⟨u, a, b, r, q', ht, hst, rfl, hpair, hr, hq'⟩)
      · contradiction
    · simp at hb

theorem back_out {h : Replay d x.t} {s : Fin d} {back : List (D4.Inc d)}
    (hb : back ∈ D4.terminalRows L x w h s) {q : D4.Inc d} (hq : q ∈ back) : OutData x q.1 := by
  unfold D4.terminalRows at hb
  split at hb
  · rcases List.mem_singleton.mp hb with rfl
    simp at hq
  · split at hb
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hb
      rcases List.mem_singleton.mp hq with rfl
      exact atSlot_out hr
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hb
      rcases List.mem_singleton.mp hq with rfl
      exact sideMenu_out hr
    · obtain ⟨r, hr, hm⟩ := List.mem_flatMap.mp hb
      obtain ⟨q', hq', he⟩ := List.mem_filterMap.mp hm
      split at he
      · cases he
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl
        · exact sideMenu_out hr
        · exact sideMenu_out hq'
      · contradiction
    · simp at hb

theorem back_nodup {h : Replay d x.t} {s : Fin d} {back : List (D4.Inc d)}
    (hb : back ∈ D4.terminalRows L x w h s) : back.Nodup :=
  List.Nodup.of_map _ (S3w.back_facts hb).key

/-- The rows of a frame: the stop rows of its stretch, then its terminal rows. -/
theorem frame_rows {h : Replay d x.t} {F : D4.Frame d x.t} (hF : F ∈ D4.frames L p x w h) :
    ∃ s : Fin d, ∃ front ∈ D4.product (D4.stopMenus L x w (D4.skeleton p.R h s)),
      ∃ back ∈ D4.terminalRows L x w h s,
        D4.rows F.recd = front ++ back ∧ F.hist = h ∧
        F.recd = D4.project (D4.skeleton p.R h s) (front ++ back) := by
  obtain ⟨hh, s, -, front, hfront, back, hback, he⟩ := S2w.frame_mem hF
  exact ⟨s, front, hfront, back, hback, by rw [he, S4.rows_project], hh, he⟩

theorem front_stop {I : IRec d} {front : List (D4.Inc d)}
    (hf : front ∈ D4.product (D4.stopMenus L x w I)) {q : D4.Inc d} (hq : q ∈ front) :
    q.1.ch = .stop :=
  (S2w.front_ok hf q hq).2

theorem back_not_stop {h : Replay d x.t} {s : Fin d} {back : List (D4.Inc d)}
    (hb : back ∈ D4.terminalRows L x w h s) {q : D4.Inc d} (hq : q ∈ back) : q.1.ch ≠ .stop :=
  ((S2w.back_ok hb).row q hq).2.1

theorem back_wd {h : Replay d x.t} {s : Fin d} {back : List (D4.Inc d)}
    (hb : back ∈ D4.terminalRows L x w h s) {q : D4.Inc d} (hq : q ∈ back) :
    q.2.wd = D4.mark (D4.terminal h) :=
  ((S2w.back_ok hb).row q hq).2.2

theorem back_terminal {h : Replay d x.t} {s : Fin d} {back : List (D4.Inc d)}
    (hb : back ∈ D4.terminalRows L x w h s) {q : D4.Inc d} (hq : q ∈ back) :
    ∃ u, D4.terminal h = .wd u :=
  (S2w.back_ok hb).term (List.ne_nil_of_mem hq)

/-- A demand row occurs at most once among the rows of a part. -/
theorem demand_count_rows {hs : List (Replay d x.t)} {e : List (Part d x.t)}
    (he : e ∈ decoratePre L p x w hs) {J : Part d x.t} (hJ : J ∈ e) {q : D4.Inc d}
    (hd : D4.demand q.1 = true) : (D4.rows J.recd).count q ≤ 1 := by
  obtain ⟨h, -, F, hF, rs, ms, qs, hqs, rfl⟩ := part_frame L p x w he hJ
  rw [rows_emit_project]
  obtain ⟨s, front, hfront, back, hback, hrows, -, -⟩ := frame_rows hF
  rw [count_wired hd (product_forall₂ hqs), hrows, List.count_append]
  have h0 : front.count q = 0 := by
    refine List.count_eq_zero.mpr fun hq => ?_
    have := front_stop hfront hq
    simp [D4.demand, this] at hd
  rw [h0, zero_add]
  exact List.nodup_iff_count_le_one.mp (back_nodup hback) q

end Rows

/-! ## A demand entry occurs once -/

section Entry
variable (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)

theorem mem_ordered {e : List (Part d x.t)} {a : P7.Entry d} (ha : a ∈ P7.ordered x e) :
    ∃ J ∈ e, ∃ q ∈ D4.rows J.recd, a = (J.recd, q) := by
  obtain ⟨J, hJ, h⟩ := List.mem_flatMap.mp ha
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
  exact ⟨J, hJ, q, hq, rfl⟩

/-- **The demand entry occurs at most once** in the row list of a pre-placement whose parts have
distinct terminal marks. -/
theorem entry_count {hs : List (Replay d x.t)} {e : List (Part d x.t)}
    (he : e ∈ decoratePre L p x w hs) (hnd : (e.map fun J => J.recd.base.tmark).Nodup)
    {I : Part d x.t} (hI : I ∈ e) {q : D4.Inc d} (hd : D4.demand q.1 = true) :
    (P7.ordered x e).count (I.recd, q) ≤ 1 := by
  classical
  unfold P7.ordered
  rw [List.count_flatMap]
  have hnde : e.Nodup := List.Nodup.of_map _ hnd
  refine sum_le_one_of_nodup _ I hnde (fun J hJ hJI => ?_) ?_
  · refine List.count_eq_zero.mpr fun hm => ?_
    obtain ⟨q', -, hq'⟩ := List.mem_map.mp hm
    have hrec : J.recd = I.recd := (Prod.mk.inj hq').1
    exact hJI (part_eq_of_tmark x hnd hJ hI (by rw [hrec]))
  · change ((D4.rows I.recd).map (I.recd, ·)).count (I.recd, q) ≤ 1
    rw [List.count_map_of_injective _ _ (fun a b h => (Prod.mk.inj h).2)]
    exact demand_count_rows he hI hd

/-- **The index of the demand entry.** -/
theorem demand_index {hs : List (Replay d x.t)} {e : List (Part d x.t)}
    (he : e ∈ decoratePre L p x w hs) (hnd : (e.map fun J => J.recd.base.tmark).Nodup)
    {I : Part d x.t} (hI : I ∈ e) {q : D4.Inc d} (hq : q ∈ D4.rows I.recd)
    (hd : D4.demand q.1 = true) :
    ∃ j₀ : P7.Occ x e, (P7.ordered x e).get j₀ = (I.recd, q) ∧
      ∀ j : P7.Occ x e, j ≠ j₀ → ∃ J ∈ e, ∃ q' ∈ D4.rows J.recd,
        (P7.ordered x e).get j = (J.recd, q') ∧ (J.recd, q') ≠ (I.recd, q) := by
  classical
  obtain ⟨j₀, hj₀⟩ := S4.exists_occ x hI hq
  refine ⟨j₀, hj₀, fun j hj => ?_⟩
  obtain ⟨J, hJ, q', hq', he'⟩ := mem_ordered x (List.get_mem (P7.ordered x e) j)
  refine ⟨J, hJ, q', hq', he', fun heq => hj ?_⟩
  exact get_eq_of_count_le_one (entry_count L p x w he hnd hI hd) (he'.trans heq) hj₀

end Entry

end CritFPTAS.CA1V2J.P7K.S4c
end
