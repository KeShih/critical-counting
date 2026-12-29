import CritFPTAS.CA1V2_P16_Fibre
import CritFPTAS.CA1V2_P21_Occurrence
import CritFPTAS.CA1V2_P21_Extraction

/-!
# CA-1 v2, P16 (`altAgy`). `(W2)` Pad Geometry and `D4.decorate` Factorization

Establishes Sections 1–2 of the `(W2)` structural splitting/recombination across any partition
`c = (c.filter P) ⋈ (c.filter (!P ·))` whose footprints `Fibre.footprint` are disjoint — without
assuming `implicitShape = true` (so `.phys`/`.aux`/`.mat` arrows and `.mat` cycles internal to
either half are preserved verbatim):

1. **`InPad` & `sites`-disjointness geometry** (`inPad_of_decorate`, `inPad_of_placed`):
   Every part in `Occurrence.placed L p x w` satisfies `InPad`: marks, row positions,
   `rid / (d + 5)`, and words all lie inside `I.recd.base.pad`. Combined with `WF4`,
   `Disjoint (Fibre.sites L I) (Fibre.sites L J)` implies disjoint `pad`, `Disjoint J.marks I.forb`,
   distinct `tmark`, `J.tmark ∉ I.tgts`, disjoint `rids`, and disjoint `words`.
2. **`tour_filter_len_iff`, `cyclesOK_split_iff`, `parity_filter_eq`, `decorate_split_left`,
   `decorate_merge_two`**:
   Exact `D4.tour` / `D4.cyclesOK` / `D4.parity` / `D4.decorate` splitting and recombination.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.altAgy.W2

open Finset AH ReadoutAsm CA2 SC.Phi SC.Words D4 P16 P21

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

/-! ## 1. `InPad` invariants and `Fibre.sites`-disjointness consequences -/

section InPadGeom
variable {d t : ℕ}

/-- Pad-containment invariants satisfied by every part produced by `D4.decorate` from a valid
`D4.group` block. -/
structure InPad (L : Plan d) (I : Part d t) : Prop where
  marks_sub : ∀ m ∈ I.recd.base.marks, m ∈ I.recd.base.pad L.block.toV1
  pos_sub : ∀ r ∈ I.recd.base.rows, r.pos ∈ I.recd.base.pad L.block.toV1
  rid_div : ∀ q ∈ D4.rows I.recd, q.2.rid / (d + 5) = q.1.pos
  words_sub : ∀ u ∈ I.recd.words, u ∈ I.recd.base.pad L.block.toV1

lemma mem_pad_of_Icc {g f l m : ℕ} (hg : 1 ≤ g) (hf : f ≤ m) (hl : m ≤ l) :
    m ∈ padIv g f l := by
  unfold padIv ell0
  exact mem_Icc.mpr ⟨by omega, by omega⟩

lemma sites_mem_of_supp {L : Plan d} {I : Part d t} {m : ℕ} (hm : m ≤ t)
    (hsupp : m ∈ I.recd.base.supp L.block.toV1) :
    (⟨m, Nat.lt_succ_of_le hm⟩ : Fin (t + 1)) ∈ Fibre.sites L I :=
  mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _, hsupp⟩)

lemma pad_disjoint_of_sites {L : Plan d} (hg : 1 ≤ L.block.g) {I J : Part d t}
    (hI : WF4 L.block t I.recd) (hJ : WF4 L.block t J.recd)
    (hdj : Disjoint (Fibre.sites L I) (Fibre.sites L J)) :
    Disjoint (I.recd.base.pad L.block.toV1) (J.recd.base.pad L.block.toV1) := by
  refine disjoint_left.mpr fun m hmI hmJ => ?_
  by_cases hmt : m ≤ t
  · exact disjoint_left.mp hdj
      (sites_mem_of_supp hmt (mem_union_left _ (mem_union_left _ hmI)))
      (sites_mem_of_supp hmt (mem_union_left _ (mem_union_left _ hmJ)))
  · have hIt : t ∈ I.recd.base.pad L.block.toV1 := by
      have h1 := hI.2.2.1
      have h2 := hI.last_le hg
      unfold IRec.pad padIv ell0 at hmI ⊢
      have := mem_Icc.mp hmI
      exact mem_Icc.mpr ⟨by omega, by omega⟩
    have hJt : t ∈ J.recd.base.pad L.block.toV1 := by
      have h1 := hJ.2.2.1
      have h2 := hJ.last_le hg
      unfold IRec.pad padIv ell0 at hmJ ⊢
      have := mem_Icc.mp hmJ
      exact mem_Icc.mpr ⟨by omega, by omega⟩
    exact disjoint_left.mp hdj
      (sites_mem_of_supp le_rfl (mem_union_left _ (mem_union_left _ hIt)))
      (sites_mem_of_supp le_rfl (mem_union_left _ (mem_union_left _ hJt)))

lemma forbWin_subset_suppWin (r : RowD) : r.forbWin ⊆ r.suppWin := by
  intro m hm
  unfold RowD.forbWin at hm
  unfold RowD.suppWin
  cases h : r.alt with
  | none => simp [h] at hm
  | some p =>
    rcases p with ⟨k, b⟩
    cases b <;> simp only [h, mem_Icc] at hm ⊢ <;> omega

lemma forb_subset_wins (I : IRec d) : I.forb ⊆ I.wins := by
  unfold IRec.forb IRec.wins
  induction I.rows with
  | nil => exact Finset.Subset.rfl
  | cons r rs ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact union_subset_union (forbWin_subset_suppWin r) ih

lemma wins_subset_range {L : Plan d} {I : Part d t} (hI : WF4 L.block t I.recd) :
    I.recd.base.wins ⊆ range (t + 1) := by
  have hs := hI.2.2.2.2.2.2.2.1
  unfold SuppOK4 at hs
  split_ifs at hs
  · exact subset_union_left.trans hs.2
  · exact (subset_union_right.trans subset_union_left).trans hs

lemma tgts_subset_range {L : Plan d} {I : Part d t} (hI : WF4 L.block t I.recd) :
    I.recd.base.tgts ⊆ range (t + 1) := by
  have hs := hI.2.2.2.2.2.2.2.1
  unfold SuppOK4 at hs
  split_ifs at hs
  · exact subset_union_right.trans hs.2
  · exact subset_union_right.trans hs

lemma marks_disjoint_forb_of_sites {L : Plan d} {I J : Part d t}
    (hI : WF4 L.block t I.recd) (hJp : InPad L J)
    (hdj : Disjoint (Fibre.sites L I) (Fibre.sites L J)) :
    Disjoint J.recd.base.marks I.recd.base.forb := by
  refine disjoint_left.mpr fun m hmJ hmI => ?_
  have hwI : m ∈ I.recd.base.wins := forb_subset_wins I.recd.base hmI
  have hmt : m ≤ t := Nat.lt_succ_iff.mp (mem_range.mp (wins_subset_range hI hwI))
  have hpJ : m ∈ J.recd.base.pad L.block.toV1 := hJp.marks_sub m hmJ
  exact disjoint_left.mp hdj
    (sites_mem_of_supp hmt (mem_union_left _ (mem_union_right _ hwI)))
    (sites_mem_of_supp hmt (mem_union_left _ (mem_union_left _ hpJ)))

lemma tmark_ne_of_sites {L : Plan d} (hg : 1 ≤ L.block.g) {I J : Part d t}
    (hI : WF4 L.block t I.recd) (hJ : WF4 L.block t J.recd)
    (hIp : InPad L I) (hJp : InPad L J)
    (hdj : Disjoint (Fibre.sites L I) (Fibre.sites L J)) :
    I.recd.base.tmark ≠ J.recd.base.tmark := by
  intro heq
  have hp := pad_disjoint_of_sites hg hI hJ hdj
  exact disjoint_left.mp hp
    (hIp.marks_sub _ (mem_insert_self _ _))
    (heq ▸ hJp.marks_sub _ (mem_insert_self _ _))

lemma tmark_notMem_tgts_of_sites {L : Plan d} {I J : Part d t}
    (hI : WF4 L.block t I.recd) (hJp : InPad L J)
    (hdj : Disjoint (Fibre.sites L I) (Fibre.sites L J)) :
    J.recd.base.tmark ∉ I.recd.base.tgts := by
  intro hmem
  have hmt : J.recd.base.tmark ≤ t :=
    Nat.lt_succ_iff.mp (mem_range.mp (tgts_subset_range hI hmem))
  have hpJ : J.recd.base.tmark ∈ J.recd.base.pad L.block.toV1 :=
    hJp.marks_sub _ (mem_insert_self _ _)
  exact disjoint_left.mp hdj
    (sites_mem_of_supp hmt (mem_union_right _ hmem))
    (sites_mem_of_supp hmt (mem_union_left _ (mem_union_left _ hpJ)))

lemma rids_disjoint_of_sites {L : Plan d} (hg : 1 ≤ L.block.g) {I J : Part d t}
    (hI : WF4 L.block t I.recd) (hJ : WF4 L.block t J.recd)
    (hIp : InPad L I) (hJp : InPad L J)
    (hdj : Disjoint (Fibre.sites L I) (Fibre.sites L J)) :
    Disjoint I.recd.rids.toFinset J.recd.rids.toFinset := by
  have hp := pad_disjoint_of_sites hg hI hJ hdj
  refine disjoint_left.mpr fun r hrI hrJ => ?_
  obtain ⟨xI, hxI, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hrI)
  obtain ⟨xJ, hxJ, hEq⟩ := List.mem_map.mp (List.mem_toFinset.mp hrJ)
  obtain ⟨iI, hiI, rfl⟩ := List.getElem_of_mem hxI
  obtain ⟨iJ, hiJ, rfl⟩ := List.getElem_of_mem hxJ
  have hiI' : iI < I.recd.base.rows.length := hI.1 ▸ hiI
  have hiJ' : iJ < J.recd.base.rows.length := hJ.1 ▸ hiJ
  have hqI : (I.recd.base.rows[iI], I.recd.rx[iI]) ∈ D4.rows I.recd := by
    have := List.getElem_mem (l := D4.rows I.recd) (n := iI) (by simp [D4.rows, hiI, hiI'])
    simpa [D4.rows] using this
  have hqJ : (J.recd.base.rows[iJ], J.recd.rx[iJ]) ∈ D4.rows J.recd := by
    have := List.getElem_mem (l := D4.rows J.recd) (n := iJ) (by simp [D4.rows, hiJ, hiJ'])
    simpa [D4.rows] using this
  have hposI := hIp.pos_sub _ (List.getElem_mem hiI')
  have hposJ := hJp.pos_sub _ (List.getElem_mem hiJ')
  have hdivI := hIp.rid_div _ hqI
  have hdivJ := hJp.rid_div _ hqJ
  have hposEq : J.recd.base.rows[iJ].pos = I.recd.base.rows[iI].pos := by
    rw [← hdivI, ← hdivJ, hEq]
  exact disjoint_left.mp hp hposI (hposEq ▸ hposJ)

lemma words_disjoint_of_sites {L : Plan d} (hg : 1 ≤ L.block.g) {I J : Part d t}
    (hI : WF4 L.block t I.recd) (hJ : WF4 L.block t J.recd)
    (hIp : InPad L I) (hJp : InPad L J)
    (hdj : Disjoint (Fibre.sites L I) (Fibre.sites L J)) :
    Disjoint I.recd.words J.recd.words :=
  (pad_disjoint_of_sites hg hI hJ hdj).mono hIp.words_sub hJp.words_sub

lemma footprint_subset_of_mem {L : Plan d} {c : List (Part d t)} {I : Part d t} (hI : I ∈ c) :
    Fibre.sites L I ⊆ Fibre.footprint L c := by
  induction c with
  | nil => simp at hI
  | cons J c ih =>
    simp only [Fibre.footprint, List.map_cons, List.foldr_cons]
    rcases List.mem_cons.mp hI with rfl | hI'
    · exact subset_union_left
    · exact (ih hI').trans subset_union_right

lemma sites_disjoint_of_footprint {L : Plan d} {c₁ c₂ : List (Part d t)}
    (hdj : Disjoint (Fibre.footprint L c₁) (Fibre.footprint L c₂))
    {I J : Part d t} (hI : I ∈ c₁) (hJ : J ∈ c₂) :
    Disjoint (Fibre.sites L I) (Fibre.sites L J) :=
  hdj.mono (footprint_subset_of_mem hI) (footprint_subset_of_mem hJ)

/-! ### Proving `InPad` from `D4.decorate` and `Occurrence.placed` -/

private lemma annotate_rid_div (wd : ℕ) (nm : Option (TieName d)) (r : RowD) :
    (D4.annotate wd nm r).2.rid / (d + 5) = (D4.annotate wd nm r).1.pos := by
  unfold D4.annotate
  dsimp only
  have hlt : (nm.map fun n => D4.roleNo n.role).getD 0 < d + 5 := by
    cases nm with
    | none => simp
    | some n =>
      rcases n with ⟨_, _, ro, _⟩
      cases ro <;> simp [D4.roleNo]
  rw [mul_comm r.pos (d + 5), Nat.mul_add_div (by omega : 0 < d + 5), Nat.div_eq_of_lt hlt,
    add_zero]

private lemma atSlot_pos_rid (L : Plan d) (x : Instc d) (w : Word d x.t) (wd i : ℕ)
    (nm : Option (TieName d)) (s : Fin d) {q : Inc d} (hq : q ∈ D4.atSlot L x w wd i nm s) :
    q.1.pos = i ∧ q.2.rid / (d + 5) = q.1.pos := by
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
  refine ⟨?_, annotate_rid_div wd nm r⟩
  obtain ⟨r₁, hr₁, hr⟩ := List.mem_flatMap.mp hr
  obtain ⟨r₀, hr₀, hr₁⟩ := List.mem_flatMap.mp hr₁
  have hr_pos : r.pos = r₁.pos := by
    unfold D4.terms at hr
    rcases List.mem_cons.mp hr with rfl | hr
    · rfl
    · rcases List.mem_append.mp hr with hcor | hchg
      · cases hch : r₁.ch <;> simp only [hch] at hcor
        · rcases List.mem_append.mp hcor with hsj | hn16
          · split_ifs at hsj
            · simp at hsj
            · rw [List.mem_singleton.mp hsj]
          · obtain ⟨_, _, h2⟩ := List.mem_flatMap.mp hn16
            rcases List.mem_cons.mp h2 with rfl | h2
            · rfl
            · rw [List.mem_singleton.mp h2]
        · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hcor; rfl
        · rcases List.mem_cons.mp hcor with rfl | h2
          · rfl
          · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h2; rfl
        · rcases List.mem_cons.mp hcor with rfl | h2
          · rfl
          · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h2; rfl
        · rcases List.mem_cons.mp hcor with rfl | h2
          · rfl
          · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h2; rfl
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hchg; rfl
  have hr₁_pos : r₁.pos = r₀.pos := by
    unfold D4.alternatives at hr₁
    rcases List.mem_cons.mp hr₁ with rfl | hr₁
    · rfl
    · split_ifs at hr₁
      · obtain ⟨_, _, h2⟩ := List.mem_flatMap.mp hr₁
        rcases List.mem_cons.mp h2 with rfl | h2
        · rfl
        · rw [List.mem_singleton.mp h2]
      · simp at hr₁
  have hr₀_pos : r₀.pos = i := by
    rcases List.mem_cons.mp hr₀ with rfl | hr₀
    · rfl
    · unfold D4.outputs at hr₀
      obtain ⟨_, _, h1⟩ := List.mem_flatMap.mp hr₀
      rcases List.mem_cons.mp h1 with rfl | h1
      · rfl
      · obtain ⟨_, _, h2⟩ := List.mem_flatMap.mp h1
        rcases List.mem_cons.mp h2 with rfl | h2
        · rfl
        · obtain ⟨⟨_, _⟩, _, h3⟩ := List.mem_filterMap.mp h2
          dsimp only at h3
          split_ifs at h3
          simp only [Option.some.injEq] at h3
          rw [← h3]; rfl
  exact hr_pos.trans (hr₁_pos.trans hr₀_pos)

private lemma sideMenu_pos_rid (L : Plan d) (x : Instc d) (w : Word d x.t) (h : Replay d x.t)
    (u : WWord d) (role : Role) (a : Side d) {q : Inc d}
    (hq : q ∈ D4.sideMenu L x w h u role a) :
    q.1.pos = a.piv ∧ q.2.rid / (d + 5) = q.1.pos := by
  unfold D4.sideMenu at hq
  split_ifs at hq with hi
  · obtain ⟨l, _, hl⟩ := List.mem_flatMap.mp hq
    exact atSlot_pos_rid L x w u.s a.piv _ _ hl
  · simp at hq

private lemma stopped_pos_rid (L : Plan d) (x : Instc d) (w : Word d x.t) (ij : D4.Span)
    {q : Inc d} (hq : q ∈ D4.stopped L x w ij) :
    q.1.pos = ij.1 ∧ q.2.rid / (d + 5) = q.1.pos := by
  unfold D4.stopped at hq
  dsimp only at hq
  split_ifs at hq with hi
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
    refine ⟨?_, annotate_rid_div ij.1 none r⟩
    unfold D4.terms at hr
    rcases List.mem_cons.mp hr with rfl | hr
    · rfl
    · rcases List.mem_append.mp hr with hcor | hchg
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hcor; rfl
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hchg; rfl
  · simp at hq

private lemma arrows_pos_rid (x : Instc d) (w : Word d x.t) (ds : List (Declaration x.V))
    (rs : List (Inc d)) {q q' : Inc d} (hq : q' ∈ D4.arrows x w ds rs q) :
    q'.1.pos = q.1.pos ∧ q'.2.rid = q.2.rid := by
  unfold D4.arrows at hq
  split at hq
  · obtain ⟨y, _, hy⟩ := List.mem_filterMap.mp hq
    simp only [D4.matchInput, bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hy
    obtain ⟨_, _, _, _, _, _, rfl⟩ := hy
    exact ⟨rfl, rfl⟩
  · split at hq
    · split at hq
      · obtain ⟨D, _, hD⟩ := List.mem_filterMap.mp hq
        simp only [D4.land, bind, Option.bind_eq_some_iff, Option.pure_def,
          Option.some.injEq] at hD
        obtain ⟨_, _, _, _, rfl⟩ := hD
        exact ⟨rfl, rfl⟩
      · simp at hq
    · rw [List.mem_singleton.mp hq]; exact ⟨rfl, rfl⟩

private lemma mem_product_forall {α β : Type} {f : α → List β} {xs : List α} {ys : List β}
    (h : ys ∈ D4.product (xs.map f)) :
    ∀ y ∈ ys, ∃ a ∈ xs, y ∈ f a := by
  induction xs generalizing ys with
  | nil => simp [D4.product] at h; subst h; simp
  | cons a xs ih =>
    rw [List.map_cons, D4.product] at h
    obtain ⟨b, hb, h⟩ := List.mem_flatMap.mp h
    obtain ⟨vs, hvs, rfl⟩ := List.mem_map.mp h
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact ⟨a, List.mem_cons_self, hb⟩
    · obtain ⟨a', ha', hy''⟩ := ih hvs y hy'
      exact ⟨a', List.mem_cons_of_mem _ ha', hy''⟩

private lemma project_rows_eq (I : IRec d) (qs : List (Inc d)) :
    D4.rows (D4.project I qs) = qs := by
  change (qs.map Prod.fst).zip (qs.map Prod.snd) = qs
  induction qs with
  | nil => rfl
  | cons q qs ih => rw [List.map_cons, List.map_cons, List.zip_cons_cons, ih]

private lemma rowWord_mem_marks (I : IRec d) (r : RowD) :
    I.rowWord r ∈ I.marks := by
  unfold IRec.rowWord IRec.marks
  cases hf : (I.str.zip I.strPiv).find? (fun q => decide (q.1.s ≤ r.pos ∧ r.pos ≤ q.1.e)) with
  | none => exact mem_insert_self _ _
  | some q =>
    have hq := List.mem_of_find?_eq_some hf
    exact mem_insert_of_mem (List.mem_toFinset.mpr (List.of_mem_zip hq).2)

/-- Every part `I` in a valid decoration `c ∈ D4.decorate` whose `I.hist` satisfies stretch-CD and
word-span bounds satisfies `InPad L I`. -/
theorem inPad_of_decorate {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
    (hg : 1 ≤ L.block.g) {hs : List (Replay d x.t)} {c : List (Part d x.t)}
    (hc : c ∈ D4.decorate L p x w hs) (hv : D4.valid L x w c)
    {I : Part d x.t} (hI : I ∈ c)
    (hstrCD : ∀ u ∈ D4.stretch I.hist, u.st.cdPiv.isSome = true)
    (hwork : ∀ u ∈ SC.Phi.words I.hist.work,
      u.StPos ∧ I.recd.base.first ≤ u.s ∧ u.e ≤ I.recd.base.last)
    (hterm_lo : I.recd.base.first ≤ I.recd.base.term.s)
    (hterm_hi : I.recd.base.term.s ≤ I.recd.base.last) :
    InPad L I := by
  have hwf : WF4 L.block x.t I.recd := (hv.1 I hI).1
  obtain ⟨fs, hfs, h1⟩ := List.mem_flatMap.mp hc
  obtain ⟨wired, hwire, h2⟩ := List.mem_filterMap.mp h1
  dsimp only at h2
  split at h2
  · cases h2
    obtain ⟨G, hG, rfl⟩ := List.mem_map.mp hI
    obtain ⟨F, hF, hGF⟩ := mem_product_forall hwire G hG
    obtain ⟨h, _, hFh⟩ := mem_product_forall hfs F hF
    obtain ⟨qs, hqs, hGeq⟩ := List.mem_map.mp hGF
    obtain ⟨slot, _, hF1⟩ := List.mem_flatMap.mp hFh
    obtain ⟨front, hfront, hF2⟩ := List.mem_flatMap.mp hF1
    obtain ⟨back, hback, hFeq⟩ := List.mem_map.mp hF2
    set P := D4.emit L x w (D4.matrix wired) G
    have hhist : P.hist = h := by
      show G.hist = h; rw [← hGeq, ← hFeq]
    have hskel_strPiv : P.recd.base.strPiv =
        (D4.stretch h).map fun u => u.st.cdPiv.getD 0 := by
      show G.recd.base.strPiv = _; rw [← hGeq, ← hFeq]; rfl
    have hskel_tmark : P.recd.base.tmark = D4.mark (D4.terminal h) := by
      show G.recd.base.tmark = _; rw [← hGeq, ← hFeq]; rfl
    have hskel_rows : D4.rows P.recd = qs := by
      change D4.rows (D4.signed (D4.matrix wired) G.recd) = qs
      rw [← hGeq]
      change D4.rows (D4.signed (D4.matrix wired) (D4.project F.recd.base qs)) = qs
      exact project_rows_eq F.recd.base qs
    have hF_rows : D4.rows F.recd = front ++ back := by
      rw [← hFeq]
      exact project_rows_eq (D4.skeleton p.R h slot) (front ++ back)
    have hstretch_mem : ∀ u ∈ D4.stretch h, u ∈ SC.Phi.words h.work := by
      intro u hu
      unfold D4.stretch at hu
      unfold SC.Phi.words at hu ⊢
      obtain ⟨it, hit, hsome⟩ := List.mem_filterMap.mp hu
      exact List.mem_filterMap.mpr ⟨it, List.dropLast_subset _ hit, hsome⟩
    have hmarks : ∀ m ∈ P.recd.base.marks, m ∈ P.recd.base.pad L.block.toV1 := by
      intro m hm
      unfold IRec.marks at hm
      rcases mem_insert.mp hm with rfl | hm'
      · rw [hskel_tmark]
        cases ht : D4.terminal h with
        | ob lo hi att =>
          have hts : P.recd.base.term.s = lo := by
            show G.recd.base.term.s = lo
            rw [← hGeq, ← hFeq]
            simp [D4.project, D4.skeleton, ht, D4.termRec, D4.wallRec]
          exact mem_pad_of_Icc hg (hts ▸ hterm_lo) (hts ▸ hterm_hi)
        | wd u =>
          have hu_mem : u ∈ SC.Phi.words h.work := by
            unfold D4.terminal at ht
            cases hgl : h.work.getLast? with
            | none => simp [hgl] at ht
            | some it =>
              simp only [hgl, Option.getD_some] at ht
              subst ht
              exact SC.Phi.mem_words (List.mem_of_getLast? hgl)
          have hu := hwork u (hhist.symm ▸ hu_mem)
          cases hst : u.st with
          | CD piv =>
            have hpiv : u.s ≤ piv ∧ piv ≤ u.e := by
              have hsp := hu.1; rw [WWord.StPos, hst] at hsp; exact hsp
            simpa [IRec.pad, PhiConst2.toV1, D4.mark, WSt.cdPiv, hst] using
              mem_pad_of_Icc hg (hu.2.1.trans hpiv.1) (hpiv.2.trans hu.2.2)
          | CO _ _ | CP _ | U1 _ | U2 _ _ | U3 _ _ =>
            have hle : u.s ≤ u.e := by
              have hsp := hu.1; rw [WWord.StPos, hst] at hsp; omega
            simpa [IRec.pad, PhiConst2.toV1, D4.mark, WSt.cdPiv, hst] using
              mem_pad_of_Icc hg hu.2.1 (hle.trans hu.2.2)
      · rw [hskel_strPiv] at hm'
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm')
        have hu' := hwork u (hhist.symm ▸ hstretch_mem u hu)
        have hcd := hstrCD u (hhist.symm ▸ hu)
        cases hst : u.st with
        | CD piv =>
          have hpiv : u.s ≤ piv ∧ piv ≤ u.e := by
            have hsp := hu'.1; rw [WWord.StPos, hst] at hsp; exact hsp
          simpa [IRec.pad, PhiConst2.toV1, WSt.cdPiv, hst] using
            mem_pad_of_Icc hg (hu'.2.1.trans hpiv.1) (hpiv.2.trans hu'.2.2)
        | CO _ _ | CP _ | U1 _ | U2 _ _ | U3 _ _ =>
          simp [WSt.cdPiv, hst] at hcd
    have hpre : ∀ q ∈ front ++ back,
        q.1.pos ∈ P.recd.base.pad L.block.toV1 ∧ q.2.rid / (d + 5) = q.1.pos := by
      intro q hq
      rcases List.mem_append.mp hq with hq | hq
      · obtain ⟨ij, hij, hst⟩ := mem_product_forall hfront q hq
        obtain ⟨hpos, hdiv⟩ := stopped_pos_rid L x w ij hst
        refine ⟨?_, hdiv⟩
        rw [hpos]
        have hij1 : ij.1 ∈ P.recd.base.strPiv := by
          rw [hskel_strPiv]
          exact (List.of_mem_zip hij).1
        exact hmarks ij.1 (mem_insert_of_mem (List.mem_toFinset.mpr hij1))
      · unfold D4.terminalRows at hback
        cases ht : D4.terminal h with
        | ob lo hi att =>
          simp only [ht, List.mem_singleton] at hback
          rw [hback] at hq; simp at hq
        | wd u =>
          have hu_mem : u ∈ SC.Phi.words h.work := by
            unfold D4.terminal at ht
            cases hgl : h.work.getLast? with
            | none => simp [hgl] at ht
            | some it =>
              simp only [hgl, Option.getD_some] at ht
              subst ht
              exact SC.Phi.mem_words (List.mem_of_getLast? hgl)
          have hu := hwork u (hhist.symm ▸ hu_mem)
          simp only [ht] at hback
          cases hst : u.st with
          | CD piv =>
            simp only [hst, List.mem_map] at hback
            obtain ⟨r0, hr0, rfl⟩ := hback
            rw [List.mem_singleton.mp hq]
            obtain ⟨hpos, hdiv⟩ := atSlot_pos_rid L x w piv piv none slot hr0
            have hpiv : u.s ≤ piv ∧ piv ≤ u.e := by
              have hsp := hu.1; rw [WWord.StPos, hst] at hsp; exact hsp
            exact ⟨hpos ▸ mem_pad_of_Icc hg (hu.2.1.trans hpiv.1) (hpiv.2.trans hu.2.2), hdiv⟩
          | CP a =>
            simp only [hst, List.mem_map] at hback
            obtain ⟨r0, hr0, rfl⟩ := hback
            rw [List.mem_singleton.mp hq]
            obtain ⟨hpos, hdiv⟩ := sideMenu_pos_rid L x w h u .p a hr0
            have hpiv : u.s ≤ a.piv ∧ a.piv ≤ u.e := by
              have hsp := hu.1; rw [WWord.StPos, hst] at hsp; exact hsp
            exact ⟨hpos ▸ mem_pad_of_Icc hg (hu.2.1.trans hpiv.1) (hpiv.2.trans hu.2.2), hdiv⟩
          | CO a b =>
            simp only [hst, List.mem_flatMap, List.mem_filterMap] at hback
            obtain ⟨r0, hr0, q0, hq0, hif⟩ := hback
            split_ifs at hif
            simp only [Option.some.injEq] at hif
            rw [← hif] at hq
            have hsp := hu.1; rw [WWord.StPos, hst] at hsp
            rcases List.mem_cons.mp hq with rfl | hq
            · obtain ⟨hpos, hdiv⟩ := sideMenu_pos_rid L x w h u .oA a hr0
              exact ⟨hpos ▸ mem_pad_of_Icc hg (hu.2.1.trans hsp.2.1) (hsp.2.2.1.trans hu.2.2), hdiv⟩
            · rw [List.mem_singleton.mp hq]
              obtain ⟨hpos, hdiv⟩ := sideMenu_pos_rid L x w h u .oB b hq0
              exact ⟨hpos ▸ mem_pad_of_Icc hg (hu.2.1.trans hsp.2.2.2.1)
                (hsp.2.2.2.2.trans hu.2.2), hdiv⟩
          | U1 _ | U2 _ _ | U3 _ _ =>
            simp [hst] at hback
    have hwired : ∀ q ∈ D4.rows P.recd,
        q.1.pos ∈ P.recd.base.pad L.block.toV1 ∧ q.2.rid / (d + 5) = q.1.pos := by
      intro q hq
      rw [hskel_rows] at hq
      obtain ⟨q0, hq0, harr⟩ := mem_product_forall hqs q hq
      rw [hF_rows] at hq0
      obtain ⟨hpos0, hdiv0⟩ := hpre q0 hq0
      obtain ⟨hpeq, hreq⟩ := arrows_pos_rid x w _ _ harr
      exact ⟨hpeq ▸ hpos0, by rw [hreq, hpeq, hdiv0]⟩
    refine ⟨hmarks, ?_, fun q hq => (hwired q hq).2, ?_⟩
    · intro r hr
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hr
      have hidx' : idx < P.recd.rx.length := hwf.1.symm ▸ hidx
      have hq : (P.recd.base.rows[idx], P.recd.rx[idx]) ∈ D4.rows P.recd := by
        have := List.getElem_mem (l := D4.rows P.recd) (n := idx)
          (by simp [D4.rows, hidx, hidx'])
        simpa [D4.rows] using this
      exact (hwired _ hq).1
    · intro u hu
      obtain ⟨rx, hrx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hu)
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hrx
      have hidx' : idx < P.recd.base.rows.length := hwf.1 ▸ hidx
      have hq : (P.recd.base.rows[idx], P.recd.rx[idx]) ∈ D4.rows P.recd := by
        have := List.getElem_mem (l := D4.rows P.recd) (n := idx)
          (by simp [D4.rows, hidx, hidx'])
        simpa [D4.rows] using this
      have hrc := hwf.2.2.2.2.2.2.2.2.1 _ hq
      rw [hrc.2.2.2.2.2.2]
      exact hmarks _ (rowWord_mem_marks P.recd.base _)
  · simp at h2

private lemma span_bounds_of_mem_spans {g t lo hi : ℕ} {U : Finset ℕ} {z : D4.Span}
    (hz : z ∈ D2.spans g t U) (hU : ∀ m ∈ U, lo ≤ m ∧ m ≤ hi) :
    lo ≤ z.1 ∧ z.1 ≤ z.2 ∧ z.2 ≤ hi := by
  have hint := P3.mem_spans.mp hz
  have h1 := mem_filter.mp (hint.fill (mem_Icc.mpr ⟨le_rfl, hint.ord⟩))
  have h2 := mem_filter.mp (hint.fill (mem_Icc.mpr ⟨hint.ord, le_rfl⟩))
  obtain ⟨a1, ha1, _, _, hle1, _, _⟩ := h1.2
  obtain ⟨_, _, b2, hb2, _, hge2, _⟩ := h2.2
  exact ⟨(hU a1 ha1).1.trans hle1, hint.ord, hge2.trans (hU b2 hb2).2⟩

private lemma wallSpans_bounds {g t lo hi : ℕ} (a : Replay d t) (stop : Bool)
    (hlohi : lo ≤ hi) {z : D4.Span} (hz : z ∈ D4.wallSpans g a lo hi stop) :
    lo ≤ z.1 ∧ z.1 ≤ z.2 ∧ z.2 ≤ hi := by
  refine span_bounds_of_mem_spans hz fun m hm => ?_
  have hpaid : ∀ m ∈ (a.walls.filter (D4.enclosed (lo, hi))).toFinset.biUnion
      fun u => Icc u.1 u.2, lo ≤ m ∧ m ≤ hi := by
    intro k hk
    obtain ⟨u, hu, hk⟩ := mem_biUnion.mp hk
    have henc := (List.mem_filter.mp (List.mem_toFinset.mp hu)).2
    simp only [D4.enclosed, decide_eq_true_eq] at henc
    have hki := mem_Icc.mp hk
    exact ⟨henc.1.trans hki.1, hki.2.trans henc.2⟩
  split_ifs at hm
  · rcases mem_insert.mp hm with rfl | hm'
    · exact ⟨le_rfl, hlohi⟩
    · exact hpaid m hm'
  · exact hpaid m hm

private lemma block_bounds_of_group {g : ℕ} (a : Replay d t)
    (xs : List (Item d)) (ws : List (WWord d))
    (hsep : xs.Pairwise fun i j => i.hi + g < j.lo)
    (hlohi : ∀ y ∈ xs, y.lo ≤ y.hi)
    (hpos : ∀ u ∈ SC.Phi.words xs, u.StPos)
    (hws_cd : ∀ u ∈ ws, u.st.cdPiv.isSome = true ∧ u.StPos ∧ u.s ≤ u.e)
    (hws_ord : ws.Pairwise fun u v => u.e + g < v.s)
    (hws_lt : ∀ u ∈ ws, ∀ y ∈ xs, u.e + g < y.lo)
    {bs : List (D4.Block d)} (hbs : bs ∈ D4.group g a xs ws) :
    ∀ B ∈ bs,
      (∀ u ∈ B.stretch, u.st.cdPiv.isSome = true) ∧
      (∀ u ∈ SC.Phi.words B.work, u.StPos ∧ B.span.1 ≤ u.s ∧ u.e ≤ B.span.2) ∧
      (B.span.1 ≤ B.terminal.lo ∧ B.terminal.lo ≤ B.span.2) := by
  induction xs generalizing ws bs with
  | nil =>
    unfold D4.group at hbs
    split_ifs at hbs
    · rw [List.mem_singleton.mp hbs]; simp
    · simp at hbs
  | cons y rest ih =>
    have ⟨hsep1, hsep2⟩ := List.pairwise_cons.mp hsep
    have hlohi_y := hlohi y List.mem_cons_self
    have hlohi_rest : ∀ z ∈ rest, z.lo ≤ z.hi := fun z hz => hlohi z (List.mem_cons_of_mem _ hz)
    have hpos_rest : ∀ u ∈ SC.Phi.words rest, u.StPos := fun u hu => by
      apply hpos u
      unfold SC.Phi.words at hu ⊢
      obtain ⟨it, hit, hsome⟩ := List.mem_filterMap.mp hu
      exact List.mem_filterMap.mpr ⟨it, List.mem_cons_of_mem _ hit, hsome⟩
    have hblk_ws : ∀ (ws' : List (WWord d)) (term : Item d),
        (∀ u ∈ ws', u.st.cdPiv.isSome = true ∧ u.StPos ∧ u.s ≤ u.e) →
        ws'.Pairwise (fun u v => u.e + g < v.s) →
        (∀ u ∈ ws', u.e < term.lo) →
        term.lo ≤ term.hi →
        (∀ u, term = Item.wd u → u.StPos) →
        let B : D4.Block d := ⟨ws', term⟩
        (∀ u ∈ B.stretch, u.st.cdPiv.isSome = true) ∧
        (∀ u ∈ SC.Phi.words B.work, u.StPos ∧ B.span.1 ≤ u.s ∧ u.e ≤ B.span.2) ∧
        (B.span.1 ≤ B.terminal.lo ∧ B.terminal.lo ≤ B.span.2) := by
      intro ws' term hcd' hord' hlt' htlo htermPos B
      have hspan1_le_term : B.span.1 ≤ term.lo := by
        cases ws' with
        | nil => exact le_rfl
        | cons u0 us =>
          have h1 := (hcd' u0 List.mem_cons_self).2.2
          have h2 := hlt' u0 List.mem_cons_self
          dsimp [B, D4.Block.span]; omega
      have hspan1_le_ws : ∀ u ∈ ws', B.span.1 ≤ u.s := by
        cases ws' with
        | nil => simp
        | cons u0 us =>
          intro u hu
          rcases List.mem_cons.mp hu with rfl | hu'
          · exact le_rfl
          · have h1 := (List.pairwise_cons.mp hord').1 u hu'
            have h2 := (hcd' u0 List.mem_cons_self).2.2
            dsimp [B, D4.Block.span]; omega
      refine ⟨fun u hu => (hcd' u hu).1, ?_, hspan1_le_term, htlo⟩
      intro u hu
      unfold D4.Block.work SC.Phi.words at hu
      obtain ⟨it, hit, hsome⟩ := List.mem_filterMap.mp hu
      rcases List.mem_append.mp hit with hit | hit
      · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hit
        simp only [Option.some.injEq] at hsome
        subst hsome
        have hltv := hlt' v hv
        exact ⟨(hcd' v hv).2.1, hspan1_le_ws v hv, by dsimp [B, D4.Block.span]; omega⟩
      · rw [List.mem_singleton.mp hit] at hsome
        cases term with
        | ob _ _ _ => cases hsome
        | wd v =>
          cases hsome
          exact ⟨htermPos u rfl, hspan1_le_term, le_rfl⟩
    cases y with
    | ob lo hi att =>
      unfold D4.group at hbs
      obtain ⟨bs', hbs', rfl⟩ := List.mem_map.mp hbs
      intro B hB
      rcases List.mem_append.mp hB with hB | hB
      · unfold D4.wallBlocks at hB
        split at hB
        · simp at hB
        · rename_i z zs hwsEq
          have hz_mem : z ∈ D4.wallSpans g a lo hi (!ws.isEmpty) := by rw [hwsEq]; simp
          rcases List.mem_cons.mp hB with rfl | hB
          · have ⟨hz1, hz2, _⟩ := wallSpans_bounds a (!ws.isEmpty) hlohi_y hz_mem
            exact hblk_ws ws (D4.sliceItem att z) hws_cd hws_ord
              (fun u hu => by have := hws_lt u hu (.ob lo hi att) List.mem_cons_self; dsimp [D4.sliceItem, Item.lo] at *; omega)
              hz2 (fun _ h => by cases h)
          · obtain ⟨z', hz', rfl⟩ := List.mem_map.mp hB
            have hz'_mem : z' ∈ D4.wallSpans g a lo hi (!ws.isEmpty) := by
              rw [hwsEq]; exact List.mem_cons_of_mem _ hz'
            have ⟨_, hz2, _⟩ := wallSpans_bounds a (!ws.isEmpty) hlohi_y hz'_mem
            exact hblk_ws [] (D4.sliceItem att z') (by simp) (by simp) (by simp)
              hz2 (fun _ h => by cases h)
      · exact ih [] hsep2 hlohi_rest hpos_rest (by simp) (by simp) (by simp) hbs' B hB
    | wd w0 =>
      unfold D4.group at hbs
      dsimp only at hbs
      split_ifs at hbs with hunf hcd
      · simp at hbs
      · rcases List.mem_append.mp hbs with hcl | hop
        · obtain ⟨bs', hbs', rfl⟩ := List.mem_map.mp hcl
          intro B hB
          rcases List.mem_cons.mp hB with rfl | hB
          · exact hblk_ws ws (.wd w0) hws_cd hws_ord
              (fun u hu => by have := hws_lt u hu (.wd w0) List.mem_cons_self; dsimp [Item.lo] at *; omega)
              hlohi_y (fun u hu => by cases hu; exact hpos w0 (SC.Phi.mem_words List.mem_cons_self))
          · exact ih [] hsep2 hlohi_rest hpos_rest (by simp) (by simp) (by simp) hbs' B hB
        · have hw0_pos : w0.StPos := hpos w0 (SC.Phi.mem_words List.mem_cons_self)
          have hws_cd' : ∀ u ∈ ws ++ [w0], u.st.cdPiv.isSome = true ∧ u.StPos ∧ u.s ≤ u.e := by
            intro u hu
            rcases List.mem_append.mp hu with hu | hu
            · exact hws_cd u hu
            · rw [List.mem_singleton.mp hu]; exact ⟨hcd, hw0_pos, hlohi_y⟩
          have hws_ord' : (ws ++ [w0]).Pairwise fun u v => u.e + g < v.s := by
            rw [List.pairwise_append]
            exact ⟨hws_ord, List.pairwise_singleton _ _, fun u hu v hv => by
              rw [List.mem_singleton.mp hv]
              exact hws_lt u hu (.wd w0) List.mem_cons_self⟩
          have hws_lt' : ∀ u ∈ ws ++ [w0], ∀ z ∈ rest, u.e + g < z.lo := by
            intro u hu z hz
            rcases List.mem_append.mp hu with hu | hu
            · exact hws_lt u hu z (List.mem_cons_of_mem _ hz)
            · rw [List.mem_singleton.mp hu]; exact hsep1 z hz
          exact ih (ws ++ [w0]) hsep2 hlohi_rest hpos_rest hws_cd' hws_ord' hws_lt' hop
      · obtain ⟨bs', hbs', rfl⟩ := List.mem_map.mp hbs
        intro B hB
        rcases List.mem_cons.mp hB with rfl | hB
        · exact hblk_ws ws (.wd w0) hws_cd hws_ord
            (fun u hu => by have := hws_lt u hu (.wd w0) List.mem_cons_self; dsimp [Item.lo] at *; omega)
            hlohi_y (fun u hu => by cases hu; exact hpos w0 (SC.Phi.mem_words List.mem_cons_self))
        · exact ih [] hsep2 hlohi_rest hpos_rest (by simp) (by simp) (by simp) hbs' B hB

/-- Every part `I ∈ c` of every placed configuration `(idx, c) ∈ P21.Occurrence.placed L p x w`
satisfies `InPad L I`. -/
theorem inPad_of_placed {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
    (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    {idx : P21.Path.Index d x.t} {c : List (Part d x.t)}
    (hpl : (idx, c) ∈ P21.Occurrence.placed L p x w) {I : Part d x.t} (hI : I ∈ c) :
    InPad L I := by
  obtain ⟨⟨hidx, hsp⟩, hcomp⟩ := (P21.Occurrence.placed_mem L p x w).mp hpl
  have hne : c ≠ [] := fun he => by simp [he] at hI
  obtain ⟨hc, hv⟩ := hcomp.resolve_left hne
  let P := permanents x.P w
  let a := P21.Path.replayAt L p x P idx
  obtain ⟨bs, hbs, hlay⟩ := P21.Occurrence.layout_of_split (P3.perm_bound x w) hidx hsp
  have hImem : I.hist ∈ bs.map (D4.restrictTo L.block.g p.R a) := by
    rw [← hlay]; exact List.mem_map_of_mem hI
  obtain ⟨B, hB, hBI⟩ := List.mem_map.mp hImem
  obtain ⟨hfirst, hlast, _, _, _, _⟩ := P21.Extraction.shape hc hI hBI.symm
  have ha_mem : a ∈ P3.layer L p x w (rounds L p x P) := P21.Slice.final_mem hidx
  have ha_inv := (P3.layer_valid p x L w hr hg ha_mem).1
  obtain ⟨hcd, hwrk, hterm⟩ := block_bounds_of_group a a.work []
    (P3.separated ha_inv.gap ha_inv.lohi) ha_inv.lohi
    (fun u hu => (ha_inv.pos u hu).2) (by simp) (by simp) (by simp) hbs B hB
  have hstr_eq : D4.stretch I.hist = B.stretch := by
    rw [← hBI]
    change SC.Phi.words (B.stretch.map Item.wd ++ [B.terminal]).dropLast = B.stretch
    rw [List.dropLast_append_of_ne_nil (by simp), List.dropLast_singleton, List.append_nil]
    unfold SC.Phi.words
    induction B.stretch with
    | nil => rfl
    | cons u us ih => simp [ih]
  have hterm_s : I.recd.base.term.s = B.terminal.lo := by
    obtain ⟨fs, hfs, h1⟩ := List.mem_flatMap.mp hc
    obtain ⟨wired, hwire, h2⟩ := List.mem_filterMap.mp h1
    dsimp only at h2
    split at h2
    · cases h2
      obtain ⟨G, hG, rfl⟩ := List.mem_map.mp hI
      obtain ⟨F, hF, hGF⟩ := mem_product_forall hwire G hG
      obtain ⟨h', _, hFh⟩ := mem_product_forall hfs F hF
      obtain ⟨qs, _, hGeq⟩ := List.mem_map.mp hGF
      obtain ⟨slot, _, hF1⟩ := List.mem_flatMap.mp hFh
      obtain ⟨front, _, hF2⟩ := List.mem_flatMap.mp hF1
      obtain ⟨back, _, hFeq⟩ := List.mem_map.mp hF2
      have hheq : h' = D4.restrictTo L.block.g p.R a B := by
        have : (D4.emit L x w (D4.matrix wired) G).hist = h' := by
          show G.hist = h'; rw [← hGeq, ← hFeq]
        exact this.symm.trans hBI.symm
      have ht_eq : D4.terminal h' = B.terminal := by
        rw [hheq]; simp [D4.terminal, D4.restrictTo, D4.Block.work]
      show G.recd.base.term.s = B.terminal.lo
      rw [← hGeq, ← hFeq]
      change (D4.termRec p.R h'.src (D4.terminal h')).s = B.terminal.lo
      rw [ht_eq]
      cases B.terminal <;> rfl
    · simp at h2
  refine inPad_of_decorate (by omega) hc hv hI ?_ ?_ ?_ ?_
  · rw [hstr_eq]; exact hcd
  · intro u hu
    rw [← hBI] at hu
    obtain ⟨h1, h2, h3⟩ := hwrk u hu
    exact ⟨h1, hfirst ▸ h2, hlast ▸ h3⟩
  · rw [hfirst, hterm_s]; exact hterm.1
  · rw [hlast, hterm_s]; exact hterm.2

end InPadGeom

/-! ## 2. Exact `D4.tour`, `D4.cyclesOK`, `D4.parity`, and `D4.decorate` splitting -/

section TourDecorate
variable {d : ℕ}

lemma tour_fuel_mono {rs : List (Inc d)} {start fuel : ℕ} {i : ℕ} {cyc : List (Inc d)}
    (ht : D4.tour rs start fuel i = some cyc) :
    ∀ fuel', fuel ≤ fuel' → D4.tour rs start fuel' i = some cyc := by
  induction fuel generalizing i cyc with
  | zero => simp [D4.tour] at ht
  | succ fuel ih =>
    intro fuel' hle
    cases fuel' with
    | zero => omega
    | succ fuel' =>
      unfold D4.tour at ht ⊢
      cases hfind : rs.find? (fun u => u.2.rid == i) with
      | none => simp [hfind] at ht
      | some q =>
        simp only [hfind, Option.bind_eq_bind, Option.bind_some] at ht ⊢
        cases hrcv : q.2.rcv with
        | none => simp [hrcv] at ht
        | some j =>
          simp only [hrcv, Option.bind_some] at ht ⊢
          split_ifs at ht ⊢ with hjs
          · exact ht
          · cases hrec : D4.tour rs start fuel j with
            | none => simp [hrec] at ht
            | some rest =>
              simp only [hrec, Option.bind_some, Option.pure_def, Option.some.injEq] at ht
              rw [ih hrec fuel' (by omega)]
              simpa [Option.pure_def] using ht

lemma tour_exact_fuel {rs : List (Inc d)} {start fuel i : ℕ} {cyc : List (Inc d)}
    (ht : D4.tour rs start fuel i = some cyc) :
    D4.tour rs start cyc.length i = some cyc := by
  induction fuel generalizing i cyc with
  | zero => simp [D4.tour] at ht
  | succ fuel ih =>
    unfold D4.tour at ht
    cases hfind : rs.find? (fun u => u.2.rid == i) with
    | none => simp [hfind] at ht
    | some q =>
      simp only [hfind, Option.bind_eq_bind, Option.bind_some] at ht
      cases hrcv : q.2.rcv with
      | none => simp [hrcv] at ht
      | some j =>
        simp only [hrcv, Option.bind_some] at ht
        split_ifs at ht with hjs
        · simp only [Option.pure_def, Option.some.injEq] at ht
          subst ht
          simp [D4.tour, hfind, hrcv, hjs]
        · cases hrec : D4.tour rs start fuel j with
          | none => simp [hrec] at ht
          | some rest =>
            simp only [hrec, Option.bind_some, Option.pure_def, Option.some.injEq] at ht
            subst ht
            simp [D4.tour, hfind, hrcv, hjs, ih hrec]

lemma find?_filter_eq {α : Type*} (rs : List α) (P Q : α → Bool)
    (hclosed : ∀ x ∈ rs, Q x = true → P x = true) :
    (rs.filter P).find? Q = rs.find? Q := by
  induction rs with
  | nil => rfl
  | cons a rs ih =>
    have hrest : ∀ x ∈ rs, Q x = true → P x = true :=
      fun x hx => hclosed x (List.mem_cons_of_mem _ hx)
    cases hqa : Q a with
    | true =>
      have hpa : P a = true := hclosed a List.mem_cons_self hqa
      simp [hpa, hqa]
    | false =>
      cases hpa : P a <;> simp [hpa, hqa, ih hrest]

lemma tour_filter_eq (rs : List (Inc d)) (P : Inc d → Bool)
    (hdj : ∀ a ∈ rs, ∀ b ∈ rs, P a = true → P b = false → a.2.rid ≠ b.2.rid)
    (hclosed : ∀ q ∈ rs, P q = true → ∀ j, q.2.rcv = some j →
      ∃ y ∈ rs, P y = true ∧ y.2.rid = j)
    (start : ℕ) :
    ∀ (fuel i : ℕ), (∃ y ∈ rs, P y = true ∧ y.2.rid = i) →
      D4.tour (rs.filter P) start fuel i = D4.tour rs start fuel i := by
  intro fuel
  induction fuel with
  | zero => intro _ _; rfl
  | succ fuel ih =>
    intro i hi
    have hfind_eq : (rs.filter P).find? (fun u => u.2.rid == i) =
        rs.find? (fun u => u.2.rid == i) := by
      refine find?_filter_eq rs P (fun u => u.2.rid == i) fun u hu heq => ?_
      have hrid : u.2.rid = i := beq_iff_eq.mp heq
      obtain ⟨y, hy, hPy, hyi⟩ := hi
      cases hPu : P u with
      | true => rfl
      | false => exact absurd (hyi.trans hrid.symm) (hdj y hy u hu hPy hPu)
    unfold D4.tour
    rw [hfind_eq]
    cases hfind : rs.find? (fun u => u.2.rid == i) with
    | none => rfl
    | some q =>
      simp only [Option.bind_eq_bind, Option.bind_some]
      have hq_mem : q ∈ rs := List.mem_of_find?_eq_some hfind
      have hq_rid : q.2.rid = i := beq_iff_eq.mp (by simpa using List.find?_some hfind)
      have hPq : P q = true := by
        obtain ⟨y, hy, hPy, hyi⟩ := hi
        cases hPu : P q with
        | true => rfl
        | false => exact absurd (hyi.trans hq_rid.symm) (hdj y hy q hq_mem hPy hPu)
      cases hrcv : q.2.rcv with
      | none => rfl
      | some j =>
        simp only [Option.bind_some]
        split_ifs with hjs
        · rfl
        · rw [ih j (hclosed q hq_mem hPq j hrcv)]

private lemma mem_eq_of_map_nodup {α β : Type*} {l : List α} {f : α → β}
    (hnd : (l.map f).Nodup) {u v : α} (hu : u ∈ l) (hv : v ∈ l) (heq : f u = f v) :
    u = v := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
  have h1 : (l.map f)[i]'(by simpa using hi) = (l.map f)[j]'(by simpa using hj) := by
    simpa using heq
  have hij : i = j := by
    have := (List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨i, by simpa using hi⟩)
      (a₂ := ⟨j, by simpa using hj⟩) h1
    exact Fin.mk.inj this
  subst hij; rfl

private lemma tour_chain {rs : List (Inc d)} {start fuel i : ℕ} {cyc : List (Inc d)}
    (ht : D4.tour rs start fuel i = some cyc) :
    (∀ u ∈ cyc, u ∈ rs) ∧
    (0 < cyc.length) ∧
    (∀ h0 : 0 < cyc.length, cyc[0].2.rid = i) ∧
    (∀ k (hk : k + 1 < cyc.length),
      cyc[k].2.rcv = some cyc[k + 1].2.rid ∧ cyc[k + 1].2.rid ≠ start) := by
  induction fuel generalizing i cyc with
  | zero => simp [D4.tour] at ht
  | succ fuel ih =>
    unfold D4.tour at ht
    cases hfind : rs.find? (fun u => u.2.rid == i) with
    | none => simp [hfind] at ht
    | some q =>
      simp only [hfind, Option.bind_eq_bind, Option.bind_some] at ht
      have hq_mem : q ∈ rs := List.mem_of_find?_eq_some hfind
      have hq_rid : q.2.rid = i := beq_iff_eq.mp (by simpa using List.find?_some hfind)
      cases hqrcv : q.2.rcv with
      | none => simp [hqrcv] at ht
      | some j =>
        simp only [hqrcv, Option.bind_some] at ht
        split_ifs at ht with hjs
        · simp only [Option.pure_def, Option.some.injEq] at ht
          subst ht
          refine ⟨fun u hu => by rwa [List.mem_singleton.mp hu], by simp,
            fun _ => hq_rid, fun k hk => by simp at hk⟩
        · cases hrec : D4.tour rs start fuel j with
          | none => simp [hrec] at ht
          | some rest =>
            simp only [hrec, Option.bind_some, Option.pure_def, Option.some.injEq] at ht
            subst ht
            obtain ⟨hmem, hpos, hhd, hstep⟩ := ih hrec
            refine ⟨fun u hu => ?_, by simp, fun _ => hq_rid, fun k hk => ?_⟩
            · rcases List.mem_cons.mp hu with rfl | hu'
              · exact hq_mem
              · exact hmem u hu'
            · cases k with
              | zero =>
                simpa [hqrcv, hhd hpos] using hjs
              | succ k' =>
                exact hstep k' (by simpa using hk)

private lemma tour_nodup_start {rs : List (Inc d)}
    (hrcv : (rs.map fun q => q.2.rcv).Nodup)
    {start fuel : ℕ} {cyc : List (Inc d)}
    (ht : D4.tour rs start fuel start = some cyc) :
    cyc.Nodup := by
  obtain ⟨hmem, hpos, hhd, hstep⟩ := tour_chain ht
  rw [List.nodup_iff_injective_getElem]
  have haux : ∀ n : ℕ, ∀ (a b : Fin cyc.length), a.val + b.val = n →
      cyc[a.val] = cyc[b.val] → a = b := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro a b hsum heq
      by_cases hab : a.val = b.val
      · exact Fin.ext hab
      · wlog hlt : a.val < b.val generalizing a b
        · exact (this b a (by omega) heq.symm (Ne.symm hab) (by omega)).symm
        cases ha : a.val with
        | zero =>
          have hbm : b.val - 1 + 1 = b.val := by omega
          have hne := (hstep (b.val - 1) (by omega)).2
          have heq0 : cyc[0] = cyc[b.val] := by
            have hidx : cyc[0] = cyc[a.val] := by congr 1; exact ha.symm
            exact hidx.trans heq
          have heqb : cyc[b.val - 1 + 1] = cyc[b.val] := by congr 1
          rw [heqb, ← heq0] at hne
          exact absurd (hhd hpos) hne
        | succ a' =>
          let b' := b.val - 1
          have hbe : b' + 1 = b.val := by omega
          have ha'lt : a' < cyc.length := by omega
          have hb'lt : b' < cyc.length := by omega
          have hrcva : cyc[a'].2.rcv = some cyc[a.val].2.rid := by
            have h1 := (hstep a' (by omega)).1
            have h2 : cyc[a' + 1] = cyc[a.val] := by congr 1; omega
            rw [← h2]; exact h1
          have hrcvb : cyc[b'].2.rcv = some cyc[b.val].2.rid := by
            have h1 := (hstep b' (by omega)).1
            have h2 : cyc[b' + 1] = cyc[b.val] := by congr 1
            rw [← h2]; exact h1
          have hrcv_eq : cyc[a'].2.rcv = cyc[b'].2.rcv := by
            rw [hrcva, hrcvb, heq]
          have hprev_eq : cyc[a'] = cyc[b'] :=
            mem_eq_of_map_nodup hrcv (hmem _ (List.getElem_mem ha'lt))
              (hmem _ (List.getElem_mem hb'lt)) hrcv_eq
          have heq' := ih (a' + b') (by omega) ⟨a', ha'lt⟩ ⟨b', hb'lt⟩ rfl hprev_eq
          exact Fin.ext (by have := Fin.mk.inj heq'; omega)
  intro a b heq
  exact haux (a.val + b.val) a b rfl heq

private lemma tour_length_le_of_nodup {rs : List (Inc d)}
    (hrcv : (rs.map fun q => q.2.rcv).Nodup)
    {start fuel : ℕ} {cyc : List (Inc d)}
    (ht : D4.tour rs start fuel start = some cyc) :
    cyc.length ≤ rs.length := by
  classical
  have hnd := tour_nodup_start hrcv ht
  have hmem := (tour_chain ht).1
  calc cyc.length
      = cyc.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
    _ ≤ rs.toFinset.card := card_le_card fun u hu =>
        List.mem_toFinset.mpr (hmem u (List.mem_toFinset.mp hu))
    _ ≤ rs.length := List.toFinset_card_le rs

lemma tour_filter_len_iff (rs : List (Inc d)) (P : Inc d → Bool)
    (hdj : ∀ a ∈ rs, ∀ b ∈ rs, P a = true → P b = false → a.2.rid ≠ b.2.rid)
    (hclosed : ∀ q ∈ rs, P q = true → ∀ j, q.2.rcv = some j →
      ∃ y ∈ rs, P y = true ∧ y.2.rid = j)
    (hrcv : ((rs.filter P).map fun q => q.2.rcv).Nodup)
    {start : ℕ} (hstart : ∃ y ∈ rs, P y = true ∧ y.2.rid = start) (cyc : List (Inc d)) :
    D4.tour (rs.filter P) start (rs.filter P).length start = some cyc ↔
      D4.tour rs start rs.length start = some cyc := by
  constructor
  · intro ht
    have h1 := tour_fuel_mono ht rs.length (List.length_filter_le P rs)
    rwa [tour_filter_eq rs P hdj hclosed start rs.length start hstart] at h1
  · intro ht
    rw [← tour_filter_eq rs P hdj hclosed start rs.length start hstart] at ht
    have hlen := tour_length_le_of_nodup hrcv ht
    exact tour_fuel_mono (tour_exact_fuel ht) (rs.filter P).length hlen

private lemma nodup_map_iff_filter {α β : Type*} (l : List α) (f : α → β) (P : α → Bool) :
    (l.map f).Nodup ↔
      ((l.filter P).map f).Nodup ∧
      ((l.filter fun a => !P a).map f).Nodup ∧
      ∀ a ∈ l, ∀ b ∈ l, P a = true → P b = false → f a ≠ f b := by
  have hperm : l.Perm (l.filter P ++ l.filter fun a => !P a) := by
    induction l with
    | nil => exact List.Perm.refl []
    | cons a l ih =>
      cases hPa : P a with
      | true => simpa [List.filter_cons, hPa] using ih.cons a
      | false =>
        simp only [List.filter_cons, hPa, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
        exact (ih.cons a).trans List.perm_middle.symm
  rw [(hperm.map f).nodup_iff, List.map_append, List.nodup_append]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun a ha b hb hPa hPb heq => ?_⟩
    exact h3 (f a) (List.mem_map_of_mem (List.mem_filter.mpr ⟨ha, hPa⟩))
      (f b) (List.mem_map_of_mem (List.mem_filter.mpr ⟨hb, by simp [hPb]⟩)) heq
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun x hx y hy heq => ?_⟩
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hy
    obtain ⟨haL, hPa⟩ := List.mem_filter.mp ha
    obtain ⟨hbL, hPb⟩ := List.mem_filter.mp hb
    exact h3 a haL b hbL hPa (by simpa using hPb) heq

private lemma tour_some_rcv_mem {rs : List (Inc d)} {start fuel : ℕ} {cyc : List (Inc d)}
    (hrid : (rs.map fun q => q.2.rid).Nodup)
    {q : Inc d} (hq : q ∈ rs) (ht : D4.tour rs start fuel q.2.rid = some cyc) :
    ∃ j, q.2.rcv = some j ∧ (j = start ∨ ∃ y ∈ rs, y.2.rid = j) := by
  cases fuel with
  | zero => simp [D4.tour] at ht
  | succ fuel =>
    unfold D4.tour at ht
    cases hfind : rs.find? (fun u => u.2.rid == q.2.rid) with
    | none => simp [hfind] at ht
    | some q' =>
      have hq'm := List.mem_of_find?_eq_some hfind
      have hq'r : q'.2.rid = q.2.rid := beq_iff_eq.mp (by simpa using List.find?_some hfind)
      have heq : q' = q := mem_eq_of_map_nodup hrid hq'm hq hq'r
      subst heq
      simp only [hfind, Option.bind_eq_bind, Option.bind_some] at ht
      cases hrcv : q'.2.rcv with
      | none => simp [hrcv] at ht
      | some j =>
        simp only [hrcv, Option.bind_some] at ht
        split_ifs at ht with hjs
        · exact ⟨j, rfl, Or.inl hjs⟩
        · cases hrec : D4.tour rs start fuel j with
          | none => simp [hrec] at ht
          | some rest =>
            obtain ⟨hmem, hpos, hhd, _⟩ := tour_chain hrec
            exact ⟨j, rfl, Or.inr ⟨rest[0], hmem _ (List.getElem_mem hpos), hhd hpos⟩⟩

/-- Exact splitting and recombination of `D4.cyclesOK` across any partition with disjoint `rid`s
and no cross-`rcv` edges. -/
theorem cyclesOK_split_iff (rs : List (Inc d)) (P : Inc d → Bool)
    (hdj : ∀ a ∈ rs, ∀ b ∈ rs, P a = true → P b = false → a.2.rid ≠ b.2.rid)
    (hclosedT : ∀ q ∈ rs, P q = true → ∀ j, q.2.rcv = some j →
      ∃ y ∈ rs, P y = true ∧ y.2.rid = j)
    (hclosedF : ∀ q ∈ rs, P q = false → ∀ j, q.2.rcv = some j →
      ∃ y ∈ rs, P y = false ∧ y.2.rid = j) :
    D4.cyclesOK rs ↔ D4.cyclesOK (rs.filter P) ∧ D4.cyclesOK (rs.filter fun q => !P q) := by
  have hdjF : ∀ a ∈ rs, ∀ b ∈ rs, (!P a) = true → (!P b) = false → a.2.rid ≠ b.2.rid :=
    fun a ha b hb hPa hPb => (hdj b hb a ha (by simpa using hPb) (by simpa using hPa)).symm
  have hclosedF' : ∀ q ∈ rs, (!P q) = true → ∀ j, q.2.rcv = some j →
      ∃ y ∈ rs, (!P y) = true ∧ y.2.rid = j := by
    intro q hq hPq j hj
    obtain ⟨y, hy, hPy, hyj⟩ := hclosedF q hq (by simpa using hPq) j hj
    exact ⟨y, hy, by simp [hPy], hyj⟩
  constructor
  · rintro ⟨hrid, hrcv, hcyc⟩
    have ⟨hridT, hridF, _⟩ := (nodup_map_iff_filter rs (fun q => q.2.rid) P).mp hrid
    have ⟨hrcvT, hrcvF, _⟩ := (nodup_map_iff_filter rs (fun q => q.2.rcv) P).mp hrcv
    refine ⟨⟨hridT, hrcvT, fun q hq => ?_⟩, ⟨hridF, hrcvF, fun q hq => ?_⟩⟩
    · obtain ⟨hqm, hPq⟩ := List.mem_filter.mp hq
      obtain ⟨cyc, ht, hlen, hmat⟩ := hcyc q hqm
      exact ⟨cyc, (tour_filter_len_iff rs P hdj hclosedT hrcvT
        ⟨q, hqm, hPq, rfl⟩ cyc).mpr ht, hlen, hmat⟩
    · obtain ⟨hqm, hPq⟩ := List.mem_filter.mp hq
      obtain ⟨cyc, ht, hlen, hmat⟩ := hcyc q hqm
      exact ⟨cyc, (tour_filter_len_iff rs (fun u => !P u) hdjF hclosedF' hrcvF
        ⟨q, hqm, hPq, rfl⟩ cyc).mpr ht, hlen, hmat⟩
  · rintro ⟨⟨hridT, hrcvT, hcycT⟩, ⟨hridF, hrcvF, hcycF⟩⟩
    have hrid : (rs.map fun q => q.2.rid).Nodup :=
      (nodup_map_iff_filter rs (fun q => q.2.rid) P).mpr ⟨hridT, hridF, hdj⟩
    have hrcv : (rs.map fun q => q.2.rcv).Nodup := by
      refine (nodup_map_iff_filter rs (fun q => q.2.rcv) P).mpr ⟨hrcvT, hrcvF, ?_⟩
      intro a ha b hb hPa hPb heq
      obtain ⟨cycA, htA, _, _⟩ := hcycT a (List.mem_filter.mpr ⟨ha, hPa⟩)
      obtain ⟨j, hjA, _⟩ := tour_some_rcv_mem hridT (List.mem_filter.mpr ⟨ha, hPa⟩) htA
      have hjB : b.2.rcv = some j := heq.symm.trans hjA
      obtain ⟨y1, hy1, hPy1, hy1j⟩ := hclosedT a ha hPa j hjA
      obtain ⟨y2, hy2, hPy2, hy2j⟩ := hclosedF b hb hPb j hjB
      exact hdj y1 hy1 y2 hy2 hPy1 hPy2 (hy1j.trans hy2j.symm)
    refine ⟨hrid, hrcv, fun q hq => ?_⟩
    cases hPq : P q with
    | true =>
      obtain ⟨cyc, ht, hlen, hmat⟩ := hcycT q (List.mem_filter.mpr ⟨hq, hPq⟩)
      exact ⟨cyc, (tour_filter_len_iff rs P hdj hclosedT hrcvT
        ⟨q, hq, hPq, rfl⟩ cyc).mp ht, hlen, hmat⟩
    | false =>
      obtain ⟨cyc, ht, hlen, hmat⟩ := hcycF q (List.mem_filter.mpr ⟨hq, by simp [hPq]⟩)
      exact ⟨cyc, (tour_filter_len_iff rs (fun u => !P u) hdjF hclosedF' hrcvF
        ⟨q, hq, by simp [hPq], rfl⟩ cyc).mp ht, hlen, hmat⟩

lemma parity_filter_eq (rs : List (Inc d)) (P : Inc d → Bool)
    (hdj : ∀ a ∈ rs, ∀ b ∈ rs, P a = true → P b = false → a.2.rid ≠ b.2.rid)
    (hclosed : ∀ q ∈ rs, P q = true → ∀ j, q.2.rcv = some j →
      ∃ y ∈ rs, P y = true ∧ y.2.rid = j)
    (hrcv : ((rs.filter P).map fun q => q.2.rcv).Nodup)
    {q : Inc d} (hq : q.1.ch = .mat → ∃ y ∈ rs, P y = true ∧ y.2.rid = q.2.rid) :
    D4.parity (rs.filter P) q = D4.parity rs q := by
  unfold D4.parity
  split_ifs with hmat
  · have hiff := tour_filter_len_iff rs P hdj hclosed hrcv (hq hmat)
    cases h1 : D4.tour (rs.filter P) q.2.rid (rs.filter P).length q.2.rid with
    | some cyc => rw [(hiff cyc).mp h1]
    | none =>
      cases h2 : D4.tour rs q.2.rid rs.length q.2.rid with
      | none => rfl
      | some cyc => exact absurd ((hiff cyc).mpr h2) (by rw [h1]; simp)
  · rfl

/-! ### Interleaving and `D4.decorate` splitting / recombination -/

private abbrev Pairs (d t : ℕ) := List (Frame d t × Frame d t)

private def decls (L : Plan d) (x : Instc d) (w : Word d x.t) (s : Pairs d x.t) :=
  (s.map Prod.fst).flatMap fun F => D4.declarations L x w F.hist F.recd

private def allRows (x : Instc d) (s : Pairs d x.t) :=
  (s.map Prod.fst).flatMap fun F => D4.rows F.recd

private def output (L : Plan d) (x : Instc d) (w : Word d x.t)
    (ms : List (Inc d)) (z : Frame d x.t × Frame d x.t) :=
  D4.emit L x w ms z.2

private def goodPair (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)
    (s : Pairs d x.t) (z : Frame d x.t × Frame d x.t) : Prop :=
  z.1 ∈ D4.frames L p x w z.1.hist ∧
    z.2 ∈ D4.wire x w (decls L x w s) (allRows x s) z.1

private lemma pair_prod {α β : Type} (f : α → List β) {u : List α} {v : List β}
    (h : v ∈ D4.product (u.map f)) :
    ∃ s : List (α × β), s.map Prod.fst = u ∧ s.map Prod.snd = v ∧
      ∀ z ∈ s, z.2 ∈ f z.1 := by
  induction u generalizing v with
  | nil =>
    simp only [List.map_nil, D4.product, List.mem_singleton] at h
    exact ⟨[], rfl, h.symm, by simp⟩
  | cons a u ih =>
    rw [List.map_cons, D4.product] at h
    obtain ⟨b, hb, h⟩ := List.mem_flatMap.mp h
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h
    obtain ⟨s, hu, hv, hs⟩ := ih hv
    refine ⟨(a, b) :: s, by rw [List.map_cons, hu], by rw [List.map_cons, hv], ?_⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact hb
    · exact hs _ hz

private lemma prod_build {α β γ : Type} (s : List γ) (f : α → List β) (a : γ → α) (b : γ → β)
    (h : ∀ z ∈ s, b z ∈ f (a z)) : s.map b ∈ D4.product ((s.map a).map f) := by
  induction s with
  | nil => simp [D4.product]
  | cons z s ih =>
    rw [List.map_cons, List.map_cons, List.map_cons, D4.product]
    exact List.mem_flatMap.mpr ⟨_, h z List.mem_cons_self,
      List.mem_map.mpr ⟨_, ih (fun u hu => h u (List.mem_cons_of_mem _ hu)), rfl⟩⟩

private lemma wire_data {x : Instc d} {w : Word d x.t} {ds : List (Declaration x.V)}
    {rs : List (Inc d)} {F G : Frame d x.t} (h : G ∈ D4.wire x w ds rs F) :
    G.hist = F.hist ∧ G.recd.base.tmark = F.recd.base.tmark ∧
      ∀ q ∈ D4.rows F.recd, q.2.rid ∈ G.recd.rids := by
  obtain ⟨qs, hq, rfl⟩ := List.mem_map.mp h
  refine ⟨rfl, rfl, ?_⟩
  obtain ⟨s, hf, hg, hs⟩ := pair_prod _ hq
  intro q hq
  rw [← hf] at hq
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hq
  have hz' := (arrows_pos_rid x w ds rs (hs z hz)).2
  exact List.mem_map.mpr ⟨z.2.2, List.mem_map.mpr
    ⟨z.2, by rw [← hg]; exact List.mem_map_of_mem hz, rfl⟩, hz'⟩

private lemma frames_self (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)
    {fs : List (Frame d x.t)} {hs : List (Replay d x.t)}
    (hfs : fs ∈ D4.product (hs.map (D4.frames L p x w))) :
    ∀ F ∈ fs, F ∈ D4.frames L p x w F.hist := by
  obtain ⟨s, _, rfl, h⟩ := pair_prod _ hfs
  intro F hf
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hf
  have he : z.2.hist = z.1 := by
    obtain ⟨_, _, hf⟩ := List.mem_flatMap.mp (h z hz)
    obtain ⟨_, _, hg⟩ := List.mem_flatMap.mp hf
    obtain ⟨_, _, he⟩ := List.mem_map.mp hg
    rw [← he]
  rw [he]
  exact h z hz

private lemma obtain_pairs (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)
    {hs : List (Replay d x.t)} {c : List (Part d x.t)}
    (hc : c ∈ D4.decorate L p x w hs) :
    ∃ s : Pairs d x.t, s.map (output L x w (D4.matrix (s.map Prod.snd))) = c ∧
      D4.cyclesOK (D4.matrix (s.map Prod.snd)) ∧ ∀ z ∈ s, goodPair L p x w s z := by
  obtain ⟨fs, hf, hs'⟩ := List.mem_flatMap.mp hc
  obtain ⟨gs, hg, he⟩ := List.mem_filterMap.mp hs'
  obtain ⟨s, rfl, rfl, hwire⟩ := pair_prod _ hg
  dsimp only at he
  split at he
  · next hcy =>
    cases he
    exact ⟨s, List.map_map.symm, hcy, fun z hz =>
      ⟨frames_self L p x w hf _ (List.mem_map_of_mem hz), hwire z hz⟩⟩
  · contradiction

private lemma use_pairs (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)
    (s : Pairs d x.t) {c : List (Part d x.t)}
    (he : s.map (output L x w (D4.matrix (s.map Prod.snd))) = c)
    (hcy : D4.cyclesOK (D4.matrix (s.map Prod.snd)))
    (hg : ∀ z ∈ s, goodPair L p x w s z) :
    c ∈ D4.decorate L p x w (c.map Part.hist) := by
  classical
  subst c
  refine List.mem_flatMap.mpr ⟨s.map Prod.fst, ?_, ?_⟩
  · rw [List.map_map]
    apply prod_build
    intro z hz
    change z.1 ∈ D4.frames L p x w z.2.hist
    rw [(wire_data (hg z hz).2).1]
    exact (hg z hz).1
  · refine List.mem_filterMap.mpr ⟨s.map Prod.snd, ?_, ?_⟩
    · exact prod_build s _ _ _ fun z hz => (hg z hz).2
    · dsimp only
      rw [if_pos hcy, List.map_map]
      rfl

private lemma owner_eq (L : Plan d) (x : Instc d) (w : Word d x.t) (F : Frame d x.t)
    {a : Declaration x.V} (h : a ∈ D4.declarations L x w F.hist F.recd) :
    a.owner = F.recd.base.tmark := by
  unfold D4.declarations at h
  dsimp only at h
  rcases List.mem_append.mp h with h | h
  · split at h
    · contradiction
    · rw [List.mem_singleton.mp h]
  · split at h
    · obtain ⟨⟨⟨k, z⟩, n⟩, _, rfl⟩ := List.mem_map.mp h
      rfl
    · rw [List.mem_singleton.mp h]

private lemma restrict_arrow (x : Instc d) (w : Word d x.t)
    (ds us : List (Declaration x.V)) (rs vs : List (Inc d))
    {q r : Inc d} (ha : r ∈ D4.arrows x w ds rs q)
    (hd : ∀ a ∈ ds, r.1.tgt = some a.owner → a ∈ us)
    (hr : ∀ y ∈ rs, r.2.rcv = some y.2.rid → y ∈ vs) :
    r ∈ D4.arrows x w us vs q := by
  unfold D4.arrows at ha ⊢
  split
  · next h =>
    rw [if_pos h] at ha
    obtain ⟨y, hy, he⟩ := List.mem_filterMap.mp ha
    refine List.mem_filterMap.mpr ⟨y, hr y hy ?_, he⟩
    simp only [D4.matchInput, bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at he
    obtain ⟨_, _, _, _, _, _, rfl⟩ := he; rfl
  · next h =>
    rw [if_neg h] at ha
    split
    · next hg =>
      rw [if_pos hg] at ha
      split
      · next a ht =>
        rw [ht] at ha
        obtain ⟨y, hy, he⟩ := List.mem_filterMap.mp ha
        refine List.mem_filterMap.mpr ⟨y, hd y hy ?_, he⟩
        simp only [D4.land, bind, Option.bind_eq_some_iff, Option.pure_def,
          Option.some.injEq] at he
        obtain ⟨_, _, _, _, rfl⟩ := he; rfl
      · next ht => rw [ht] at ha; contradiction
    · next hg => rwa [if_neg hg] at ha

private lemma goodPair_mono (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)
    {s u : Pairs d x.t} (hu : s ⊆ u) {z}
    (hz : goodPair L p x w s z) : goodPair L p x w u z := by
  obtain ⟨hs, hw⟩ := hz
  obtain ⟨qs, hq, he⟩ := List.mem_map.mp hw
  refine ⟨hs, List.mem_map.mpr ⟨qs, ?_, he⟩⟩
  obtain ⟨l, hl, hq, ha⟩ := pair_prod _ hq
  rw [← hl, ← hq]
  apply prod_build
  intro b hb
  refine restrict_arrow x w _ _ _ _ (ha b hb) ?_ ?_
  · intro a h _
    obtain ⟨F, hF, h⟩ := List.mem_flatMap.mp h
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hF
    exact List.mem_flatMap.mpr ⟨_, List.mem_map_of_mem (hu hv), h⟩
  · intro a h _
    obtain ⟨F, hF, h⟩ := List.mem_flatMap.mp h
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hF
    exact List.mem_flatMap.mpr ⟨_, List.mem_map_of_mem (hu hv), h⟩

private lemma restrict_wire_part (L : Plan d) (x : Instc d) (w : Word d x.t)
    (s u : Pairs d x.t) (ms : List (Inc d))
    (hs : ∀ z ∈ s, z.2 ∈ D4.wire x w (decls L x w s) (allRows x s) z.1)
    (hv : D4.valid L x w (s.map (output L x w ms)))
    (hd : ∀ v ∈ s, v ∉ u → ∀ z ∈ u,
      v.2.recd.base.tmark ∉ z.2.recd.base.tgts)
    (z) (hz : z ∈ u) (hzs : z ∈ s) :
    z.2 ∈ D4.wire x w (decls L x w u) (allRows x u) z.1 := by
  obtain ⟨qs, hq, he⟩ := List.mem_map.mp (hs z hzs)
  refine List.mem_map.mpr ⟨qs, ?_, he⟩
  obtain ⟨l, hl, hq, ha⟩ := pair_prod _ hq
  rw [← hl, ← hq]
  apply prod_build
  intro b hb
  have hrow : b.2 ∈ D4.rows (output L x w ms z).recd := by
    change b.2 ∈ D4.rows z.2.recd
    rw [← he]
    change b.2 ∈ D4.rows (D4.project z.1.recd.base qs)
    rw [project_rows_eq, ← hq]
    exact List.mem_map_of_mem hb
  refine restrict_arrow x w _ _ _ _ (ha b hb) ?_ ?_
  · intro a hda hta
    obtain ⟨F, hF, ha'⟩ := List.mem_flatMap.mp hda
    obtain ⟨v, hv', rfl⟩ := List.mem_map.mp hF
    refine List.mem_flatMap.mpr ⟨_, List.mem_map.mpr ⟨v, ?_, rfl⟩, ha'⟩
    by_contra hn
    have ht := hd v hv' hn z hz
    rw [(wire_data (hs v hv')).2.1, ← owner_eq L x w v.1 ha'] at ht
    exact ht (List.mem_toFinset.mpr
      (List.mem_filterMap.mpr ⟨b.2.1, (List.of_mem_zip hrow).1, hta⟩))
  · intro y hy hy'
    obtain ⟨F, hF, hy⟩ := List.mem_flatMap.mp hy
    obtain ⟨v, hv', rfl⟩ := List.mem_map.mp hF
    refine List.mem_flatMap.mpr ⟨_, List.mem_map.mpr ⟨v, ?_, rfl⟩, hy⟩
    by_contra hn
    have hdR := hv.2.2.2.2.2.2.2.2.1
    have heR := hv.2.2.2.2.2.2.2.2.2.2.2.1
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp (List.mem_map.mpr ⟨v, hv', rfl⟩)
    obtain ⟨j, hj⟩ := List.mem_iff_get.mp (List.mem_map.mpr ⟨z, hzs, rfl⟩)
    have hr : y.2.rid ∈ (D4.placed (s.map (output L x w ms)) i).rids := by
      rw [D4.placed, hi]
      exact (wire_data (hs v hv')).2.2 y hy
    obtain ⟨k, _, hk, htk⟩ := heR j (mem_univ _) b.2 (by rw [D4.placed, hj]; exact hrow) y.2.rid hy'
    have hik : i = k := by
      by_contra hne
      exact disjoint_left.mp (hdR i (mem_univ _) k (mem_univ _) hne)
        (List.mem_toFinset.mpr hr) (List.mem_toFinset.mpr hk)
    subst k
    have htm : (D4.placed (s.map (output L x w ms)) i).base.tmark = v.2.recd.base.tmark := by
      rw [D4.placed, hi]; rfl
    rw [htm] at htk
    exact hd v hv' hn z hz (List.mem_toFinset.mpr
      (List.mem_filterMap.mpr ⟨b.2.1, (List.of_mem_zip hrow).1, htk⟩))

private lemma output_eq_of_parity (L : Plan d) (x : Instc d) (w : Word d x.t)
    (ms₁ ms₂ : List (Inc d)) (z : Frame d x.t × Frame d x.t)
    (hpar : ∀ q ∈ D4.rows z.2.recd, D4.parity ms₁ q = D4.parity ms₂ q) :
    output L x w ms₁ z = output L x w ms₂ z := by
  have hfold : ∀ (l : List (Inc d)) (b : Bool),
      (∀ q ∈ l, D4.parity ms₁ q = D4.parity ms₂ q) →
      l.foldl (fun a q => a ^^ D4.parity ms₁ q) b =
        l.foldl (fun a q => a ^^ D4.parity ms₂ q) b := by
    intro l
    induction l with
    | nil => intro b _; rfl
    | cons q l ih =>
      intro b hl
      simp only [List.foldl_cons, hl q List.mem_cons_self]
      exact ih _ fun r hr => hl r (List.mem_cons_of_mem _ hr)
  have hsgn : D4.signed ms₁ z.2.recd = D4.signed ms₂ z.2.recd := by
    unfold D4.signed
    dsimp only
    rw [hfold _ _ hpar]
  have hroles : D4.roles z.2.hist (D4.signed ms₁ z.2.recd) ms₁ =
      D4.roles z.2.hist (D4.signed ms₂ z.2.recd) ms₂ := by
    rw [hsgn]
    unfold D4.roles
    dsimp only
    congr 1
    exact List.map_congr_left fun q hq => by rw [hpar q hq]
  unfold output D4.emit
  dsimp only
  rw [hroles, hsgn]

private lemma map_filter_eq {α β : Type*} (f : α → β) (P : β → Bool) (s : List α) :
    (s.map f).filter P = (s.filter fun a => P (f a)).map f := by
  induction s with
  | nil => rfl
  | cons a s ih => cases h : P (f a) <;> simp [h, ih]

private def interleave {α β : Type} (P : α → Bool) : List α → List β → List β → List β
  | [], _, _ => []
  | a :: rest, s₁, s₂ =>
    if P a then
      match s₁ with
      | b :: s₁' => b :: interleave P rest s₁' s₂
      | [] => []
    else
      match s₂ with
      | b :: s₂' => b :: interleave P rest s₁ s₂'
      | [] => []

private lemma interleave_map {α β : Type} (P : α → Bool) (f f₁ f₂ : β → α) :
    ∀ (c : List α) (s₁ s₂ : List β),
      s₁.map f₁ = c.filter P →
      s₂.map f₂ = c.filter (fun a => !P a) →
      (∀ b ∈ s₁, f b = f₁ b) →
      (∀ b ∈ s₂, f b = f₂ b) →
      (interleave P c s₁ s₂).map f = c := by
  intro c
  induction c with
  | nil => intro _ _ _ _ _ _; rfl
  | cons a rest ih =>
    intro s₁ s₂ h₁ h₂ hf₁ hf₂
    cases hPa : P a with
    | true =>
      simp only [List.filter_cons, hPa, ↓reduceIte, Bool.not_true, Bool.false_eq_true] at h₁ h₂
      cases s₁ with
      | nil => simp at h₁
      | cons b s₁' =>
        simp only [List.map_cons, List.cons.injEq] at h₁
        simp only [interleave, hPa, ↓reduceIte, List.map_cons,
          hf₁ b List.mem_cons_self, h₁.1]
        congr 1
        exact ih s₁' s₂ h₁.2 h₂ (fun x hx => hf₁ x (List.mem_cons_of_mem _ hx)) hf₂
    | false =>
      simp only [List.filter_cons, hPa, Bool.false_eq_true, ↓reduceIte, Bool.not_false] at h₁ h₂
      cases s₂ with
      | nil => simp at h₂
      | cons b s₂' =>
        simp only [List.map_cons, List.cons.injEq] at h₂
        simp only [interleave, hPa, Bool.false_eq_true, ↓reduceIte, List.map_cons,
          hf₂ b List.mem_cons_self, h₂.1]
        congr 1
        exact ih s₁ s₂' h₁ h₂.2 hf₁ (fun x hx => hf₂ x (List.mem_cons_of_mem _ hx))

private lemma interleave_filter {α β : Type} (P : α → Bool) (B : β → Bool) :
    ∀ (c : List α) (s₁ s₂ : List β),
      s₁.length = (c.filter P).length →
      s₂.length = (c.filter fun a => !P a).length →
      (∀ b ∈ s₁, B b = true) →
      (∀ b ∈ s₂, B b = false) →
      (interleave P c s₁ s₂).filter B = s₁ ∧
      (interleave P c s₁ s₂).filter (fun b => !B b) = s₂ := by
  intro c
  induction c with
  | nil =>
    intro s₁ s₂ h₁ h₂ _ _
    simp only [List.filter_nil, List.length_nil, List.length_eq_zero_iff] at h₁ h₂
    subst h₁; subst h₂; exact ⟨rfl, rfl⟩
  | cons a rest ih =>
    intro s₁ s₂ h₁ h₂ hB₁ hB₂
    cases hPa : P a with
    | true =>
      simp only [List.filter_cons, hPa, ↓reduceIte, Bool.not_true, Bool.false_eq_true,
        List.length_cons] at h₁ h₂
      cases s₁ with
      | nil => simp at h₁
      | cons b s₁' =>
        have hlen₁ : s₁'.length = (rest.filter P).length := Nat.succ.inj h₁
        have ⟨ih1, ih2⟩ := ih s₁' s₂ hlen₁ h₂
          (fun x hx => hB₁ x (List.mem_cons_of_mem _ hx)) hB₂
        have hBb := hB₁ b List.mem_cons_self
        simp [interleave, hPa, hBb, ih1, ih2]
    | false =>
      simp only [List.filter_cons, hPa, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
        List.length_cons] at h₁ h₂
      cases s₂ with
      | nil => simp at h₂
      | cons b s₂' =>
        have hlen₂ : s₂'.length = (rest.filter fun a => !P a).length := Nat.succ.inj h₂
        have ⟨ih1, ih2⟩ := ih s₁ s₂' h₁ hlen₂ hB₁
          (fun x hx => hB₂ x (List.mem_cons_of_mem _ hx))
        have hBb := hB₂ b List.mem_cons_self
        simp [interleave, hPa, hBb, ih1, ih2]

private lemma interleave_mem_iff {α β : Type} (P : α → Bool) :
    ∀ (c : List α) (s₁ s₂ : List β),
      s₁.length = (c.filter P).length →
      s₂.length = (c.filter fun a => !P a).length →
      ∀ b, b ∈ interleave P c s₁ s₂ ↔ b ∈ s₁ ∨ b ∈ s₂ := by
  intro c
  induction c with
  | nil =>
    intro s₁ s₂ h₁ h₂ b
    simp only [List.filter_nil, List.length_nil, List.length_eq_zero_iff] at h₁ h₂
    subst h₁; subst h₂; simp [interleave]
  | cons a rest ih =>
    intro s₁ s₂ h₁ h₂ b
    cases hPa : P a with
    | true =>
      simp only [List.filter_cons, hPa, ↓reduceIte, Bool.not_true, Bool.false_eq_true,
        List.length_cons] at h₁ h₂
      cases s₁ with
      | nil => simp at h₁
      | cons x s₁' =>
        simp only [interleave, hPa, ↓reduceIte, List.mem_cons,
          ih s₁' s₂ (Nat.succ.inj h₁) h₂ b]
        tauto
    | false =>
      simp only [List.filter_cons, hPa, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
        List.length_cons] at h₁ h₂
      cases s₂ with
      | nil => simp at h₂
      | cons x s₂' =>
        simp only [interleave, hPa, Bool.false_eq_true, ↓reduceIte, List.mem_cons,
          ih s₁ s₂' h₁ (Nat.succ.inj h₂) b]
        tauto

/-- Forward half of `D4.decorate` splitting: projecting a valid decoration onto `c.filter P`
when `c.filter P` and `c.filter (!P ·)` have disjoint footprints and `InPad`. -/
theorem decorate_split_left {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
    (hg : 1 ≤ L.block.g) (c : List (Part d x.t)) (P : Part d x.t → Bool)
    (hc : c ∈ D4.decorate L p x w (c.map Part.hist)) (hv : D4.valid L x w c)
    (hdj : Disjoint (Fibre.footprint L (c.filter P)) (Fibre.footprint L (c.filter fun I => !P I)))
    (hIp : ∀ I ∈ c, InPad L I) :
    c.filter P ∈ D4.decorate L p x w ((c.filter P).map Part.hist) := by
  classical
  obtain ⟨s, hmap, hcy, hgood⟩ := obtain_pairs L p x w hc
  set ms := D4.matrix (s.map Prod.snd)
  set E := output L x w ms
  set B : Frame d x.t × Frame d x.t → Bool := fun z => P (E z)
  set s₁ := s.filter B
  set s₂ := s.filter fun z => !B z
  have hdisj_rids : ∀ z₁ ∈ s₁, ∀ z₂ ∈ s₂,
      Disjoint z₁.2.recd.rids.toFinset z₂.2.recd.rids.toFinset := by
    intro z₁ hz₁ z₂ hz₂
    obtain ⟨hz₁s, hBz₁⟩ := List.mem_filter.mp hz₁
    obtain ⟨hz₂s, hBz₂⟩ := List.mem_filter.mp hz₂
    have hE₁ : E z₁ ∈ c.filter P :=
      List.mem_filter.mpr ⟨hmap ▸ List.mem_map_of_mem hz₁s, hBz₁⟩
    have hE₂ : E z₂ ∈ c.filter (fun I => !P I) :=
      List.mem_filter.mpr ⟨hmap ▸ List.mem_map_of_mem hz₂s, hBz₂⟩
    exact rids_disjoint_of_sites hg (hv.1 _ (List.mem_filter.mp hE₁).1).1
      (hv.1 _ (List.mem_filter.mp hE₂).1).1 (hIp _ (List.mem_filter.mp hE₁).1)
      (hIp _ (List.mem_filter.mp hE₂).1) (sites_disjoint_of_footprint hdj hE₁ hE₂)
  set Q : Inc d → Bool := fun q => decide (∃ z ∈ s₁, q.2.rid ∈ z.2.recd.rids)
  have hms_split : ms.filter Q = D4.matrix (s₁.map Prod.snd) ∧
      ms.filter (fun q => !Q q) = D4.matrix (s₂.map Prod.snd) := by
    have haux : ∀ u : Pairs d x.t, u ⊆ s →
        (D4.matrix (u.map Prod.snd)).filter Q = D4.matrix ((u.filter B).map Prod.snd) ∧
        (D4.matrix (u.map Prod.snd)).filter (fun q => !Q q) =
          D4.matrix ((u.filter fun z => !B z).map Prod.snd) := by
      intro u
      induction u with
      | nil => intro _; exact ⟨rfl, rfl⟩
      | cons z u ih =>
        intro hu
        have hzs : z ∈ s := hu List.mem_cons_self
        have ⟨ih1, ih2⟩ := ih fun y hy => hu (List.mem_cons_of_mem _ hy)
        unfold D4.matrix at ih1 ih2 ⊢
        cases hBz : B z with
        | true =>
          have hQT : ∀ q ∈ D4.rows z.2.recd, Q q = true := fun q hq =>
            decide_eq_true ⟨z, List.mem_filter.mpr ⟨hzs, hBz⟩,
              List.mem_map.mpr ⟨q.2, (List.of_mem_zip hq).2, rfl⟩⟩
          constructor
          · simp only [List.filter_cons, hBz, ↓reduceIte, List.map_cons, List.flatMap_cons,
              List.filter_append]
            rw [ih1]; congr 1
            exact List.filter_eq_self.mpr fun q hq => hQT q (List.mem_filter.mp hq).1
          · simp only [List.filter_cons, hBz, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
              List.map_cons, List.flatMap_cons, List.filter_append]
            rw [ih2]
            have he : ((D4.rows z.2.recd).filter fun q => q.1.ch == .mat).filter (fun q => !Q q) =
                [] := List.filter_eq_nil_iff.mpr fun q hq => by simp [hQT q (List.mem_filter.mp hq).1]
            rw [he, List.nil_append]
        | false =>
          have hQF : ∀ q ∈ D4.rows z.2.recd, Q q = false := fun q hq => by
            simp only [Q, decide_eq_false_iff_not, not_exists, not_and]
            intro z₁ hz₁ hm
            exact disjoint_left.mp (hdisj_rids z₁ hz₁ z (List.mem_filter.mpr ⟨hzs, by simp [hBz]⟩))
              (List.mem_toFinset.mpr hm)
              (List.mem_toFinset.mpr (List.mem_map.mpr ⟨q.2, (List.of_mem_zip hq).2, rfl⟩))
          constructor
          · simp only [List.filter_cons, hBz, Bool.false_eq_true, ↓reduceIte, List.map_cons,
              List.flatMap_cons, List.filter_append]
            rw [ih1]
            have he : ((D4.rows z.2.recd).filter fun q => q.1.ch == .mat).filter Q = [] :=
              List.filter_eq_nil_iff.mpr fun q hq => by simp [hQF q (List.mem_filter.mp hq).1]
            rw [he, List.nil_append]
          · simp only [List.filter_cons, hBz, Bool.not_false, ↓reduceIte, List.map_cons,
              List.flatMap_cons, List.filter_append]
            rw [ih2]; congr 1
            exact List.filter_eq_self.mpr fun q hq => by simp [hQF q (List.mem_filter.mp hq).1]
    exact haux s (List.Subset.refl s)
  have hms₁ : ms.filter Q = D4.matrix (s₁.map Prod.snd) := hms_split.1
  have hdj_Q : ∀ a ∈ ms, ∀ b ∈ ms, Q a = true → Q b = false → a.2.rid ≠ b.2.rid := by
    intro a _ b _ hQa hQb heq
    obtain ⟨z₁, hz₁, ha⟩ := of_decide_eq_true hQa
    exact (of_decide_eq_false hQb) ⟨z₁, hz₁, heq ▸ ha⟩
  have hclosed_gen : ∀ (bval : Bool), ∀ q ∈ ms, Q q = bval → ∀ j, q.2.rcv = some j →
      ∃ y ∈ ms, Q y = bval ∧ y.2.rid = j := by
    intro bval q hq hQq j hj
    obtain ⟨cyc, ht, _, _⟩ := hcy.2.2 q hq
    obtain ⟨j', hj', hmem'⟩ := tour_some_rcv_mem hcy.1 hq ht
    have hjj : j' = j := Option.some.inj (hj'.symm.trans hj)
    subst hjj
    have hy_ex : ∃ y ∈ ms, y.2.rid = j' := by
      rcases hmem' with rfl | hy'
      · exact ⟨q, hq, rfl⟩
      · exact hy'
    obtain ⟨y, hy, hyr⟩ := hy_ex
    refine ⟨y, hy, ?_, hyr⟩
    rw [← hQq]
    by_contra hne
    have hq_row : ∃ zq ∈ s, q ∈ D4.rows zq.2.recd := by
      obtain ⟨F, hF, hqF⟩ := List.mem_flatMap.mp (List.mem_filter.mp hq).1
      obtain ⟨zq, hzq, rfl⟩ := List.mem_map.mp hF
      exact ⟨zq, hzq, hqF⟩
    obtain ⟨zq, hzq, hqrow⟩ := hq_row
    have hzq_rid : q.2.rid ∈ zq.2.recd.rids :=
      List.mem_map.mpr ⟨q.2, (List.of_mem_zip hqrow).2, rfl⟩
    have hy_row : ∃ zy ∈ s, y ∈ D4.rows zy.2.recd := by
      obtain ⟨F, hF, hyF⟩ := List.mem_flatMap.mp (List.mem_filter.mp hy).1
      obtain ⟨zy, hzy, rfl⟩ := List.mem_map.mp hF
      exact ⟨zy, hzy, hyF⟩
    obtain ⟨zy, hzy, hyrow⟩ := hy_row
    have hzy_rid : y.2.rid ∈ zy.2.recd.rids :=
      List.mem_map.mpr ⟨y.2, (List.of_mem_zip hyrow).2, rfl⟩
    have hQ_eq : ∀ z ∈ s, ∀ u, u.2.rid ∈ z.2.recd.rids → Q u = B z := by
      intro z hz u hu
      cases hBz : B z with
      | true => exact decide_eq_true ⟨z, List.mem_filter.mpr ⟨hz, hBz⟩, hu⟩
      | false =>
        simp only [Q, decide_eq_false_iff_not, not_exists, not_and]
        intro z₁ hz₁ hu₁
        exact disjoint_left.mp (hdisj_rids z₁ hz₁ z (List.mem_filter.mpr ⟨hz, by simp [hBz]⟩))
          (List.mem_toFinset.mpr hu₁) (List.mem_toFinset.mpr hu)
    have hBne : B zy ≠ B zq := by
      rw [← hQ_eq zy hzy y hzy_rid, ← hQ_eq zq hzq q hzq_rid]; exact hne
    have hdR := hv.2.2.2.2.2.2.2.2.1
    have heR := hv.2.2.2.2.2.2.2.2.2.2.2.1
    obtain ⟨iq, hiq⟩ := List.mem_iff_get.mp (hmap ▸ List.mem_map_of_mem hzq)
    obtain ⟨iy, hiy⟩ := List.mem_iff_get.mp (hmap ▸ List.mem_map_of_mem hzy)
    have hqrow' : q ∈ D4.rows (D4.placed c iq) := by rw [D4.placed, hiq]; exact hqrow
    have hyrid' : y.2.rid ∈ (D4.placed c iy).rids := by rw [D4.placed, hiy]; exact hzy_rid
    obtain ⟨k, _, hk, htk⟩ := heR iq (mem_univ _) q hqrow' y.2.rid (hyr.symm ▸ hj)
    have hiyk : iy = k := by
      by_contra hne'
      exact disjoint_left.mp (hdR iy (mem_univ _) k (mem_univ _) hne')
        (List.mem_toFinset.mpr hyrid') (List.mem_toFinset.mpr hk)
    subst k
    have htgt : (E zy).recd.base.tmark ∈ (E zq).recd.base.tgts := by
      rw [← hiy, ← hiq]
      exact List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨q.1, (List.of_mem_zip hqrow').1, htk⟩)
    cases hBq : B zq with
    | true =>
      have hBy : B zy = false := by cases h : B zy <;> simp_all
      have hEq1 : E zq ∈ c.filter P :=
        List.mem_filter.mpr ⟨hmap ▸ List.mem_map_of_mem hzq, hBq⟩
      have hEy2 : E zy ∈ c.filter (fun I => !P I) :=
        List.mem_filter.mpr ⟨hmap ▸ List.mem_map_of_mem hzy, by simp [B] at hBy; simp [hBy]⟩
      exact tmark_notMem_tgts_of_sites (hv.1 _ (List.mem_filter.mp hEq1).1).1
        (hIp _ (List.mem_filter.mp hEy2).1) (sites_disjoint_of_footprint hdj hEq1 hEy2) htgt
    | false =>
      have hBy : B zy = true := by cases h : B zy <;> simp_all
      have hEq2 : E zq ∈ c.filter (fun I => !P I) :=
        List.mem_filter.mpr ⟨hmap ▸ List.mem_map_of_mem hzq, by simp [B] at hBq; simp [hBq]⟩
      have hEy1 : E zy ∈ c.filter P :=
        List.mem_filter.mpr ⟨hmap ▸ List.mem_map_of_mem hzy, hBy⟩
      exact tmark_notMem_tgts_of_sites (hv.1 _ (List.mem_filter.mp hEq2).1).1
        (hIp _ (List.mem_filter.mp hEy1).1) (sites_disjoint_of_footprint hdj.symm hEq2 hEy1) htgt
  have hcy_split := (cyclesOK_split_iff ms Q hdj_Q (hclosed_gen true) (hclosed_gen false)).mp hcy
  have hcy₁ : D4.cyclesOK (D4.matrix (s₁.map Prod.snd)) := hms₁ ▸ hcy_split.1
  have hmap₁ : s₁.map (output L x w (D4.matrix (s₁.map Prod.snd))) = c.filter P := by
    rw [← hmap, map_filter_eq]
    refine List.map_congr_left fun z hz => ?_
    refine output_eq_of_parity L x w _ _ z fun q hq => ?_
    rw [← hms₁]
    refine parity_filter_eq ms Q hdj_Q (hclosed_gen true) hcy_split.1.2.1 fun hmat => ?_
    have hqms : q ∈ ms := List.mem_filter.mpr
      ⟨List.mem_flatMap.mpr ⟨z.2, List.mem_map_of_mem (List.mem_filter.mp hz).1, hq⟩, by simp [hmat]⟩
    exact ⟨q, hqms, decide_eq_true ⟨z, hz,
      List.mem_map.mpr ⟨q.2, (List.of_mem_zip hq).2, rfl⟩⟩, rfl⟩
  refine use_pairs L p x w s₁ hmap₁ hcy₁ fun z hz => ?_
  have hzs : z ∈ s := (List.mem_filter.mp hz).1
  refine ⟨(hgood z hzs).1, restrict_wire_part L x w s s₁ ms
    (fun y hy => (hgood y hy).2) (hmap.symm ▸ hv) ?_ z hz hzs⟩
  intro v hv' hvn u hu
  have hBv : B v = false := by
    cases h : B v with
    | false => rfl
    | true => exact absurd (List.mem_filter.mpr ⟨hv', h⟩) hvn
  have hEv : E v ∈ c.filter (fun I => !P I) :=
    List.mem_filter.mpr ⟨hmap ▸ List.mem_map_of_mem hv', by simp [B] at hBv; simp [hBv]⟩
  have hEu : E u ∈ c.filter P :=
    List.mem_filter.mpr ⟨hmap ▸ List.mem_map_of_mem (List.mem_filter.mp hu).1,
      (List.mem_filter.mp hu).2⟩
  exact tmark_notMem_tgts_of_sites (hv.1 _ (List.mem_filter.mp hEu).1).1
    (hIp _ (List.mem_filter.mp hEv).1) (sites_disjoint_of_footprint hdj hEu hEv)

/-- Backward half of `D4.decorate` recombination: merging two valid decorations on `c.filter P`
and `c.filter (!P ·)` with disjoint footprints and `InPad` back into `c`. -/
theorem decorate_merge_two {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
    (hg : 1 ≤ L.block.g) (c : List (Part d x.t)) (P : Part d x.t → Bool)
    (hc₁ : c.filter P ∈ D4.decorate L p x w ((c.filter P).map Part.hist))
    (hv₁ : D4.valid L x w (c.filter P))
    (hc₂ : c.filter (fun I => !P I) ∈
      D4.decorate L p x w ((c.filter fun I => !P I).map Part.hist))
    (hv₂ : D4.valid L x w (c.filter fun I => !P I))
    (hdj : Disjoint (Fibre.footprint L (c.filter P)) (Fibre.footprint L (c.filter fun I => !P I)))
    (hIp : ∀ I ∈ c, InPad L I) :
    c ∈ D4.decorate L p x w (c.map Part.hist) := by
  classical
  obtain ⟨s₁, hmap₁, hcy₁, hgood₁⟩ := obtain_pairs L p x w hc₁
  obtain ⟨s₂, hmap₂, hcy₂, hgood₂⟩ := obtain_pairs L p x w hc₂
  set ms₁ := D4.matrix (s₁.map Prod.snd)
  set ms₂ := D4.matrix (s₂.map Prod.snd)
  have hlen₁ : s₁.length = (c.filter P).length := by rw [← hmap₁, List.length_map]
  have hlen₂ : s₂.length = (c.filter fun I => !P I).length := by rw [← hmap₂, List.length_map]
  have hdisj_rids : ∀ z₁ ∈ s₁, ∀ z₂ ∈ s₂,
      Disjoint z₁.2.recd.rids.toFinset z₂.2.recd.rids.toFinset := by
    intro z₁ hz₁ z₂ hz₂
    have hE₁ : output L x w ms₁ z₁ ∈ c.filter P := hmap₁ ▸ List.mem_map_of_mem hz₁
    have hE₂ : output L x w ms₂ z₂ ∈ c.filter (fun I => !P I) := hmap₂ ▸ List.mem_map_of_mem hz₂
    exact rids_disjoint_of_sites hg (hv₁.1 _ hE₁).1 (hv₂.1 _ hE₂).1
      (hIp _ (List.mem_filter.mp hE₁).1) (hIp _ (List.mem_filter.mp hE₂).1)
      (sites_disjoint_of_footprint hdj hE₁ hE₂)
  have hdisj_pairs : ∀ z₁ ∈ s₁, ∀ z₂ ∈ s₂, z₁ ≠ z₂ := by
    intro z₁ hz₁ z₂ hz₂ heq
    subst heq
    have hE₁ : output L x w ms₁ z₁ ∈ c.filter P := hmap₁ ▸ List.mem_map_of_mem hz₁
    have hE₂ : output L x w ms₂ z₁ ∈ c.filter (fun I => !P I) := hmap₂ ▸ List.mem_map_of_mem hz₂
    exact tmark_ne_of_sites hg (hv₁.1 _ hE₁).1 (hv₂.1 _ hE₂).1
      (hIp _ (List.mem_filter.mp hE₁).1) (hIp _ (List.mem_filter.mp hE₂).1)
      (sites_disjoint_of_footprint hdj hE₁ hE₂) rfl
  set s := interleave P c s₁ s₂
  set ms := D4.matrix (s.map Prod.snd)
  set B : Frame d x.t × Frame d x.t → Bool := fun z => decide (z ∈ s₁)
  have hs_flt := interleave_filter P B c s₁ s₂ hlen₁ hlen₂
    (fun z hz => decide_eq_true hz)
    (fun z hz => decide_eq_false fun h1 => hdisj_pairs z h1 z hz rfl)
  have hsub₁ : s₁ ⊆ s := fun z hz => (interleave_mem_iff P c s₁ s₂ hlen₁ hlen₂ z).mpr (Or.inl hz)
  have hsub₂ : s₂ ⊆ s := fun z hz => (interleave_mem_iff P c s₁ s₂ hlen₁ hlen₂ z).mpr (Or.inr hz)
  set Q : Inc d → Bool := fun q => decide (∃ z ∈ s₁, q.2.rid ∈ z.2.recd.rids)
  have hms_Q : ms.filter Q = ms₁ ∧ ms.filter (fun q => !Q q) = ms₂ := by
    have haux : ∀ u : Pairs d x.t, (∀ z ∈ u, z ∈ s₁ ∨ z ∈ s₂) →
        (D4.matrix (u.map Prod.snd)).filter Q = D4.matrix ((u.filter B).map Prod.snd) ∧
        (D4.matrix (u.map Prod.snd)).filter (fun q => !Q q) =
          D4.matrix ((u.filter fun z => !B z).map Prod.snd) := by
      intro u
      induction u with
      | nil => intro _; exact ⟨rfl, rfl⟩
      | cons z u ih =>
        intro hu
        have ⟨ih1, ih2⟩ := ih fun y hy => hu y (List.mem_cons_of_mem _ hy)
        unfold D4.matrix at ih1 ih2 ⊢
        rcases hu z List.mem_cons_self with hz₁ | hz₂
        · have hBz : B z = true := decide_eq_true hz₁
          have hQT : ∀ q ∈ D4.rows z.2.recd, Q q = true := fun q hq =>
            decide_eq_true ⟨z, hz₁, List.mem_map.mpr ⟨q.2, (List.of_mem_zip hq).2, rfl⟩⟩
          constructor
          · simp only [List.filter_cons, hBz, ↓reduceIte, List.map_cons, List.flatMap_cons,
              List.filter_append]
            rw [ih1]; congr 1
            exact List.filter_eq_self.mpr fun q hq => hQT q (List.mem_filter.mp hq).1
          · simp only [List.filter_cons, hBz, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
              List.map_cons, List.flatMap_cons, List.filter_append]
            rw [ih2]
            have he : ((D4.rows z.2.recd).filter fun q => q.1.ch == .mat).filter (fun q => !Q q) =
                [] := List.filter_eq_nil_iff.mpr fun q hq => by simp [hQT q (List.mem_filter.mp hq).1]
            rw [he, List.nil_append]
        · have hBz : B z = false := decide_eq_false fun h1 => hdisj_pairs z h1 z hz₂ rfl
          have hQF : ∀ q ∈ D4.rows z.2.recd, Q q = false := fun q hq => by
            simp only [Q, decide_eq_false_iff_not, not_exists, not_and]
            intro z₁ hz₁ hm
            exact disjoint_left.mp (hdisj_rids z₁ hz₁ z hz₂) (List.mem_toFinset.mpr hm)
              (List.mem_toFinset.mpr (List.mem_map.mpr ⟨q.2, (List.of_mem_zip hq).2, rfl⟩))
          constructor
          · simp only [List.filter_cons, hBz, Bool.false_eq_true, ↓reduceIte, List.map_cons,
              List.flatMap_cons, List.filter_append]
            rw [ih1]
            have he : ((D4.rows z.2.recd).filter fun q => q.1.ch == .mat).filter Q = [] :=
              List.filter_eq_nil_iff.mpr fun q hq => by simp [hQF q (List.mem_filter.mp hq).1]
            rw [he, List.nil_append]
          · simp only [List.filter_cons, hBz, Bool.not_false, ↓reduceIte, List.map_cons,
              List.flatMap_cons, List.filter_append]
            rw [ih2]; congr 1
            exact List.filter_eq_self.mpr fun q hq => by simp [hQF q (List.mem_filter.mp hq).1]
    have ⟨h1, h2⟩ := haux s fun z hz => (interleave_mem_iff P c s₁ s₂ hlen₁ hlen₂ z).mp hz
    rw [hs_flt.1] at h1; rw [hs_flt.2] at h2
    exact ⟨h1, h2⟩
  have hdj_Q : ∀ a ∈ ms, ∀ b ∈ ms, Q a = true → Q b = false → a.2.rid ≠ b.2.rid := by
    intro a _ b _ hQa hQb heq
    obtain ⟨z₁, hz₁, ha⟩ := of_decide_eq_true hQa
    exact (of_decide_eq_false hQb) ⟨z₁, hz₁, heq ▸ ha⟩
  have hclosedT : ∀ q ∈ ms, Q q = true → ∀ j, q.2.rcv = some j →
      ∃ y ∈ ms, Q y = true ∧ y.2.rid = j := by
    intro q hq hQq j hj
    have hq₁ : q ∈ ms₁ := hms_Q.1 ▸ List.mem_filter.mpr ⟨hq, hQq⟩
    obtain ⟨cyc, ht, _, _⟩ := hcy₁.2.2 q hq₁
    obtain ⟨j', hj', hmem'⟩ := tour_some_rcv_mem hcy₁.1 hq₁ ht
    have hjj : j' = j := Option.some.inj (hj'.symm.trans hj)
    subst hjj
    rcases hmem' with rfl | ⟨y, hy₁, hyr⟩
    · exact ⟨q, hq, hQq, rfl⟩
    · rw [← hms_Q.1] at hy₁
      obtain ⟨hym, hQy⟩ := List.mem_filter.mp hy₁
      exact ⟨y, hym, hQy, hyr⟩
  have hclosedF : ∀ q ∈ ms, Q q = false → ∀ j, q.2.rcv = some j →
      ∃ y ∈ ms, Q y = false ∧ y.2.rid = j := by
    intro q hq hQq j hj
    have hq₂ : q ∈ ms₂ := hms_Q.2 ▸ List.mem_filter.mpr ⟨hq, by simp [hQq]⟩
    obtain ⟨cyc, ht, _, _⟩ := hcy₂.2.2 q hq₂
    obtain ⟨j', hj', hmem'⟩ := tour_some_rcv_mem hcy₂.1 hq₂ ht
    have hjj : j' = j := Option.some.inj (hj'.symm.trans hj)
    subst hjj
    rcases hmem' with rfl | ⟨y, hy₂, hyr⟩
    · exact ⟨q, hq, hQq, rfl⟩
    · rw [← hms_Q.2] at hy₂
      obtain ⟨hym, hQy⟩ := List.mem_filter.mp hy₂
      exact ⟨y, hym, by simpa using hQy, hyr⟩
  have hcy : D4.cyclesOK ms :=
    (cyclesOK_split_iff ms Q hdj_Q hclosedT hclosedF).mpr ⟨hms_Q.1.symm ▸ hcy₁, hms_Q.2.symm ▸ hcy₂⟩
  have hdj_QF : ∀ a ∈ ms, ∀ b ∈ ms, (!Q a) = true → (!Q b) = false → a.2.rid ≠ b.2.rid :=
    fun a ha b hb hQa hQb => (hdj_Q b hb a ha (by simpa using hQb) (by simpa using hQa)).symm
  have hclosedF' : ∀ q ∈ ms, (!Q q) = true → ∀ j, q.2.rcv = some j →
      ∃ y ∈ ms, (!Q y) = true ∧ y.2.rid = j := by
    intro q hq hQq j hj
    obtain ⟨y, hy, hQy, hyj⟩ := hclosedF q hq (by simpa using hQq) j hj
    exact ⟨y, hy, by simp [hQy], hyj⟩
  have hmap : s.map (output L x w ms) = c := by
    refine interleave_map P (output L x w ms) (output L x w ms₁) (output L x w ms₂) c s₁ s₂
      hmap₁ hmap₂ ?_ ?_
    · intro z hz
      refine output_eq_of_parity L x w ms ms₁ z fun q hq => ?_
      rw [← hms_Q.1]
      symm
      refine parity_filter_eq ms Q hdj_Q hclosedT (hms_Q.1.symm ▸ hcy₁.2.1) fun hmat => ?_
      have hqms : q ∈ ms := List.mem_filter.mpr
        ⟨List.mem_flatMap.mpr ⟨z.2, List.mem_map_of_mem (hsub₁ hz), hq⟩, by simp [hmat]⟩
      exact ⟨q, hqms, decide_eq_true ⟨z, hz,
        List.mem_map.mpr ⟨q.2, (List.of_mem_zip hq).2, rfl⟩⟩, rfl⟩
    · intro z hz
      refine output_eq_of_parity L x w ms ms₂ z fun q hq => ?_
      rw [← hms_Q.2]
      symm
      refine parity_filter_eq ms (fun u => !Q u) hdj_QF hclosedF' (hms_Q.2.symm ▸ hcy₂.2.1)
        fun hmat => ?_
      have hqms : q ∈ ms := List.mem_filter.mpr
        ⟨List.mem_flatMap.mpr ⟨z.2, List.mem_map_of_mem (hsub₂ hz), hq⟩, by simp [hmat]⟩
      have hQq : Q q = false := by
        simp only [Q, decide_eq_false_iff_not, not_exists, not_and]
        intro z₁ hz₁ hm
        exact disjoint_left.mp (hdisj_rids z₁ hz₁ z hz) (List.mem_toFinset.mpr hm)
          (List.mem_toFinset.mpr (List.mem_map.mpr ⟨q.2, (List.of_mem_zip hq).2, rfl⟩))
      exact ⟨q, hqms, by simp [hQq], rfl⟩
  refine use_pairs L p x w s hmap hcy fun z hz => ?_
  rcases (interleave_mem_iff P c s₁ s₂ hlen₁ hlen₂ z).mp hz with hz₁ | hz₂
  · exact goodPair_mono L p x w hsub₁ (hgood₁ z hz₁)
  · exact goodPair_mono L p x w hsub₂ (hgood₂ z hz₂)

end TourDecorate

end CritFPTAS.CA1V2J.P16.altAgy.W2
end
