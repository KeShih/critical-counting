import CritFPTAS.CA1V2_P25_alt_agy_RowsZ4Bounds

/-!
# CA-1 v2, P25 (`altAgy`). Complete reduction of `Budget.Rows` to `VariationBumpBounds`

Recorded-part structural decomposition (`D4.group`, `D4.frames`, `D4.wire`, `P5.pad_cost`)
and row-budget assembly proving `Budget.Rows hd Q ε h p x` from `VariationBumpBounds hd Q ε h`.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P25.altAgy.RowsZ4

open Finset AH ReadoutAsm CA2 SC.Phi SC.Words SC.Proj SCShort
open CritFPTAS.CA1V2J.P25.altAgy.RowsBase
open CritFPTAS.CA1V2J.P25.altAgy.RowsBefore
open CritFPTAS.CA1V2J.P25.altAgy.RowsZ4Disk
open CritFPTAS.CA1V2J.P25.altAgy.RowsZ4Change
open CritFPTAS.CA1V2J.P25.altAgy.RowsZ4Inspects
open CritFPTAS.CA1V2J.P25.altAgy.RowsZ4Bounds

open private P5.in_product P5.group_proper P5.Before P5.Proper P5.shape_of_frame
  P5.Shape P5.Shape.first P5.Shape.last P5.Shape.cost P5.Shape.mark P5.terminal_local
  P5.pad_cost P5.wall_bounds P5.site_price P5.radius from CritFPTAS.CA1V2_P5

set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

/-! ## 3. Recorded-part structural decomposition and `Budget.Rows` -/

section RecordedRows

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d)
local notation "L₀" => plan hd Q ε h
local notation "A" => base hd ε h

/-- Strict ordering and pivot alignment of a block `B` produced by `D4.group`. -/
private def StretchOK (B : D4.Block d) : Prop :=
  B.stretch.Pairwise (fun u v => u.e < v.s) ∧
  (∀ w ∈ B.stretch, w.s ≤ w.st.cdPiv.getD 0 ∧ w.st.cdPiv.getD 0 ≤ w.e ∧ w.e < B.terminal.lo) ∧
  (∀ u, B.terminal = .wd u → u.s ≤ u.e ∧ u.StPos) ∧
  B.terminal.lo ≤ D4.mark B.terminal ∧ D4.mark B.terminal ≤ B.terminal.hi

private lemma stPos_pivot {u : WWord d} (hp : u.StPos) (hu : u.s ≤ u.e) :
    (u.st.cdPiv.isSome → u.s ≤ u.st.cdPiv.getD 0 ∧ u.st.cdPiv.getD 0 ≤ u.e) ∧
    u.s ≤ u.st.cdPiv.getD u.s ∧ u.st.cdPiv.getD u.s ≤ u.e := by
  unfold WWord.StPos at hp
  cases he : u.st <;> simp_all [WSt.cdPiv]

private lemma group_stretchOK {g : ℕ} {a : Replay d x.t} (ha : SC.Phi.Inv g a.work) :
    ∀ {xs : List (Item d)}, xs ⊆ a.work →
      xs.Pairwise (fun u v => u.hi + g < v.lo) →
      ∀ {ws : List (WWord d)},
      ws.Pairwise (fun u v => u.e < v.s) →
      (∀ w ∈ ws, w.s ≤ w.st.cdPiv.getD 0 ∧ w.st.cdPiv.getD 0 ≤ w.e) →
      (∀ w ∈ ws, ∀ y ∈ xs, w.e < y.lo) →
      ∀ bs ∈ D4.group g a xs ws, ∀ B ∈ bs, StretchOK B := by
  intro xs
  induction xs with
  | nil =>
    intro _ _ ws _ _ _ bs hbs B hB
    rw [D4.group] at hbs; split_ifs at hbs <;> simp at hbs
    subst hbs; cases hB
  | cons y ys ih =>
    intro hxs hp ws hws_pair hws_piv hws_bef bs hbs B hB
    obtain ⟨hgap, hpair⟩ := List.pairwise_cons.mp hp
    have hys : ys ⊆ a.work := fun z hz => hxs (List.mem_cons_of_mem _ hz)
    have hrest := ih hys hpair List.Pairwise.nil (fun _ h => by cases h) (fun _ h => by cases h)
    cases y with
    | ob lo hi att =>
      rw [D4.group] at hbs
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hbs
      rcases List.mem_append.mp hB with hB | hB
      · unfold D4.wallBlocks at hB
        cases hw : D4.wallSpans g a lo hi (!ws.isEmpty) with
        | nil => simp [hw] at hB
        | cons z zs =>
          simp only [hw] at hB
          rcases List.mem_cons.mp hB with rfl | hB
          · have hz : z ∈ D4.wallSpans g a lo hi (!ws.isEmpty) := by simp [hw]
            have hwb := P5.wall_bounds hz
            refine ⟨hws_pair, fun w hwm => ⟨(hws_piv w hwm).1, (hws_piv w hwm).2,
                lt_of_lt_of_le (hws_bef w hwm _ List.mem_cons_self) hwb.1⟩,
              fun _ h => (by cases h), le_rfl, hwb.2.1⟩
          · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hB
            have hu' : u ∈ D4.wallSpans g a lo hi (!ws.isEmpty) := by simp [hw, hu]
            have hwb := P5.wall_bounds hu'
            exact ⟨List.Pairwise.nil, fun _ h => (by cases h), fun _ h => (by cases h), le_rfl, hwb.2.1⟩
      · exact hrest l hl B hB
    | wd v =>
      have hv_mem : Item.wd v ∈ a.work := hxs List.mem_cons_self
      have hv_lohi : v.s ≤ v.e := ha.lohi _ hv_mem
      have hv_pos : v.StPos := (ha.pos v (SC.Phi.mem_words hv_mem)).2
      have hvp := stPos_pivot hv_pos hv_lohi
      have hclose : ∀ bs ∈ (D4.group g a ys []).map (⟨ws, .wd v⟩ :: ·), ∀ B ∈ bs, StretchOK B := by
        intro bs' hbs' B' hB'
        obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hbs'
        rcases List.mem_cons.mp hB' with rfl | hB'
        · refine ⟨hws_pair, fun w hwm => ⟨(hws_piv w hwm).1, (hws_piv w hwm).2,
              hws_bef w hwm _ List.mem_cons_self⟩,
            fun u hu => by cases hu; exact ⟨hv_lohi, hv_pos⟩, hvp.2.1, hvp.2.2⟩
        · exact hrest l hl B' hB'
      rw [D4.group] at hbs
      split_ifs at hbs with hunf hcd
      · simp at hbs
      · rcases List.mem_append.mp hbs with hbs | hbs
        · exact hclose bs hbs B hB
        · have hpair' : (ws ++ [v]).Pairwise fun u w => u.e < w.s := by
            rw [List.pairwise_append]
            refine ⟨hws_pair, List.pairwise_singleton _ _, fun u hu w hw => ?_⟩
            rw [List.mem_singleton.mp hw]
            exact hws_bef u hu _ List.mem_cons_self
          have hpiv' : ∀ w ∈ ws ++ [v], w.s ≤ w.st.cdPiv.getD 0 ∧ w.st.cdPiv.getD 0 ≤ w.e := by
            intro w hw
            rcases List.mem_append.mp hw with hw | hw
            · exact hws_piv w hw
            · rw [List.mem_singleton.mp hw]; exact hvp.1 hcd
          have hbef' : ∀ w ∈ ws ++ [v], ∀ y' ∈ ys, w.e < y'.lo := by
            intro w hw y' hy'
            rcases List.mem_append.mp hw with hw | hw
            · exact hws_bef w hw y' (List.mem_cons_of_mem _ hy')
            · rw [List.mem_singleton.mp hw]
              have := hgap y' hy'; change v.e + g < y'.lo at this; omega
          exact ih hys hpair hpair' hpiv' hbef' bs hbs B hB
      · exact hclose bs hbs B hB

/-! ### Telescoping bounds for `front` stop rows -/

private lemma find_unique_of_nodup {α : Type*} (l : List (ℕ × α))
    (hnd : (l.map Prod.fst).Nodup) {p : ℕ × α} (hp : p ∈ l) :
    l.find? (fun a => a.1 == p.1) = some p := by
  induction l with
  | nil => cases hp
  | cons q rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hp with rfl | hp
    · simp
    · have hne : (q.1 == p.1) = false := by
        rw [beq_eq_false_iff_ne]
        intro h; exact hnd.1 (h ▸ List.mem_map.mpr ⟨p, hp, rfl⟩)
      simp only [List.find?_cons, hne]
      exact ih hnd.2 hp

private lemma telescope_links_sum :
    ∀ (ws : List (WWord d)) (tm : ℕ),
      ws.Pairwise (fun u v => u.e < v.s) →
      (∀ w ∈ ws, w.s ≤ w.st.cdPiv.getD 0 ∧ w.st.cdPiv.getD 0 ≤ w.e ∧ w.e < tm) →
      let ps := ws.map fun w => w.st.cdPiv.getD 0
      ps.Nodup ∧
      ((ps.zip (ps.tail ++ [tm])).map fun ij => ij.2 - ij.1).sum ≤
        tm - ps.head?.getD tm ∧
      ((ps.zip ws).map fun pw => (pw.1 - pw.2.s) + (pw.2.e - pw.1)).sum ≤
        tm - (ws.head?.map (·.s)).getD tm
  | [], tm, _, _ => by simp
  | w :: ws, tm, hpair, hbound => by
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hpair
    have hw := hbound w List.mem_cons_self
    have hws_bd : ∀ u ∈ ws, u.s ≤ u.st.cdPiv.getD 0 ∧ u.st.cdPiv.getD 0 ≤ u.e ∧ u.e < tm :=
      fun u hu => hbound u (List.mem_cons_of_mem _ hu)
    obtain ⟨hnd_t, hsum1_t, hsum2_t⟩ := telescope_links_sum ws tm htail hws_bd
    have hnotmem : w.st.cdPiv.getD 0 ∉ ws.map fun u => u.st.cdPiv.getD 0 := by
      intro hm
      obtain ⟨u, hu, heq⟩ := List.mem_map.mp hm
      have hlt := hhead u hu
      have hu' := hws_bd u hu
      omega
    refine ⟨List.nodup_cons.mpr ⟨hnotmem, hnd_t⟩, ?_, ?_⟩
    · cases ws with
      | nil =>
        simp only [List.map_nil, List.map_cons, List.tail_cons, List.nil_append, List.zip_cons_cons,
          List.zip_nil_left, List.sum_cons, List.sum_nil, add_zero, List.head?_cons, Option.getD_some]
        omega
      | cons w₂ ws' =>
        simp only [List.map_cons, List.tail_cons, List.cons_append, List.zip_cons_cons,
          List.sum_cons, List.head?_cons, Option.getD_some] at hsum1_t ⊢
        have hlt := hhead w₂ List.mem_cons_self
        have hw2 := hws_bd w₂ List.mem_cons_self
        omega
    · cases ws with
      | nil =>
        simp only [List.map_nil, List.map_cons, List.zip_cons_cons, List.zip_nil_left,
          List.sum_cons, List.sum_nil, add_zero, List.head?_cons, Option.map_some, Option.getD_some]
        omega
      | cons w₂ ws' =>
        simp only [List.map_cons, List.zip_cons_cons, List.sum_cons, List.head?_cons,
          Option.map_some, Option.getD_some] at hsum2_t ⊢
        have hlt := hhead w₂ List.mem_cons_self
        omega

private lemma front_product_sums (I : IRec d) (ws : List (WWord d)) (tm : ℕ)
    (hstr : I.str = ws.map WWord.toRec)
    (hpiv : I.strPiv = ws.map fun w => w.st.cdPiv.getD 0)
    (htmark : I.tmark = tm)
    (hpair : ws.Pairwise fun u v => u.e < v.s)
    (hbound : ∀ w ∈ ws, w.s ≤ w.st.cdPiv.getD 0 ∧ w.st.cdPiv.getD 0 ≤ w.e ∧ w.e < tm)
    (w : Word d x.t) {front : List (D4.Inc d)}
    (hfront : front ∈ D4.product (D4.stopMenus L₀ x w I)) :
    (∀ q ∈ front, GoodRow q ∧ q.1.ch = .stop ∧ q.2.nm = none) ∧
    (front.map fun q => D5.stopGap I q.1.pos).sum ≤ tm - (ws.head?.map (·.s)).getD tm ∧
    (front.map fun q => (D5.extents I q.1).1).sum ≤ tm - (ws.head?.map (·.s)).getD tm ∧
    (front.map fun q => (D5.extents I q.1).2).sum ≤ 2 * (tm - (ws.head?.map (·.s)).getD tm) := by
  obtain ⟨hnd, hsum1_raw, hsum2⟩ := telescope_links_sum ws tm hpair hbound
  let ps := ws.map fun w => w.st.cdPiv.getD 0
  let links := ps.zip (ps.tail ++ [tm])
  have hsum1 : (links.map fun ij => ij.2 - ij.1).sum ≤ tm - (ws.head?.map (·.s)).getD tm := by
    refine hsum1_raw.trans ?_
    cases ws with
    | nil => simp
    | cons w₀ _ =>
      simp only [List.map_cons, List.head?_cons, Option.getD_some, Option.map_some]
      have := hbound w₀ List.mem_cons_self; omega
  have hsum2' : ((ps.zip ws).map fun pw => (pw.1 - pw.2.s) + (pw.2.e - pw.1)).sum ≤
      tm - (ws.head?.map (·.s)).getD tm := hsum2
  have hps_len : ps.length = ws.length := List.length_map _
  have hzip_len : (ps.zip ws).length = ws.length := by rw [List.length_zip, hps_len, min_self]
  have hlinks_len : links.length = ps.length := by
    simp only [links, List.length_zip]
    cases ps with
    | nil => simp
    | cons _ _ => simp
  have hlinks_fst : links.map Prod.fst = ps := by
    refine List.ext_getElem (by rw [List.length_map, hlinks_len]) fun i hi _ => ?_
    simp only [links, List.getElem_map, List.getElem_zip]
  have hstr_zip_fst : (ps.zip (ws.map WWord.toRec)).map Prod.fst = ps := by
    refine List.ext_getElem (by simp [ps]) fun i hi _ => ?_
    simp only [List.getElem_map, List.getElem_zip]
  have hmem_product : ∀ (ls : List D4.Span) (qs : List (D4.Inc d)),
      qs ∈ D4.product (ls.map (D4.stopped L₀ x w)) →
      qs.length = ls.length ∧
      (∀ q ∈ qs, GoodRow q ∧ q.1.ch = .stop ∧ q.2.nm = none) ∧
      qs.map (fun q => q.1.pos) = ls.map Prod.fst := by
    intro ls
    induction ls with
    | nil =>
      intro qs hqs; simp only [List.map_nil, D4.product, List.mem_singleton] at hqs
      subst hqs; simp
    | cons ij rest ih =>
      intro qs hqs
      rw [List.map_cons, D4.product] at hqs
      obtain ⟨q, hq, htail⟩ := List.mem_flatMap.mp hqs
      obtain ⟨qs', hqs', rfl⟩ := List.mem_map.mp htail
      obtain ⟨hg, hpos, hch, hnm⟩ := stopped_good L₀ x w ij hq
      obtain ⟨hlen, hgood, hmap⟩ := ih qs' hqs'
      refine ⟨by simp [hlen], fun r hr => ?_, by simp [hpos, hmap]⟩
      rcases List.mem_cons.mp hr with rfl | hr
      · exact ⟨hg, hch, hnm⟩
      · exact hgood r hr
  have hsm : D4.stopMenus L₀ x w I = links.map (D4.stopped L₀ x w) := by
    unfold D4.stopMenus; rw [hpiv, htmark]
  rw [hsm] at hfront
  obtain ⟨hflen, hfgood, hfpos⟩ := hmem_product links front hfront
  have hgap_eq : front.map (fun q => D5.stopGap I q.1.pos) = links.map (fun ij => ij.2 - ij.1) := by
    refine List.ext_getElem (by simp [hflen]) fun i hi hi' => ?_
    simp only [List.length_map] at hi hi'
    simp only [List.getElem_map]
    change D5.stopGap I (front[i]'hi).1.pos = (links[i]'hi').2 - (links[i]'hi').1
    have hpi : (front[i]'hi).1.pos = (links[i]'hi').1 := by
      have := congrArg (fun l => l[i]?) hfpos
      simp only [List.getElem?_map, List.getElem?_eq_getElem hi,
        List.getElem?_eq_getElem hi', Option.map_some, Option.some.injEq] at this
      exact this
    unfold D5.stopGap
    rw [hpiv, htmark, hpi]
    change (((links.find? fun a => a.1 == (links[i]'hi').1).map fun a => a.2 - (links[i]'hi').1).getD 0) = _
    rw [find_unique_of_nodup links (by rw [hlinks_fst]; exact hnd) (List.getElem_mem hi')]
    rfl
  have hex_le :
      (front.map fun q => (D5.extents I q.1).1).sum ≤
        ((ps.zip ws).map fun pw => (pw.1 - pw.2.s) + (pw.2.e - pw.1)).sum ∧
      (front.map fun q => (D5.extents I q.1).2).sum ≤
        (front.map fun q => D5.stopGap I q.1.pos).sum +
        ((ps.zip ws).map fun pw => (pw.1 - pw.2.s) + (pw.2.e - pw.1)).sum := by
    have hfl : front.length = (ps.zip ws).length := by omega
    have h1 : ∀ (i : ℕ) (hi : i < front.length),
        (D5.extents I front[i].1).1 ≤
          ((ps.zip ws)[i]'(by omega)).1 - ((ps.zip ws)[i]'(by omega)).2.s ∧
        (D5.extents I front[i].1).2 ≤
          D5.stopGap I front[i].1.pos +
          (((ps.zip ws)[i]'(by omega)).2.e - ((ps.zip ws)[i]'(by omega)).1) := by
      intro i hi
      have hi_ws : i < ws.length := by omega
      have hi_ps : i < ps.length := by omega
      have hi_links : i < links.length := by omega
      have hpi : front[i].1.pos = ps[i]'hi_ps := by
        have := congrArg (fun l => l[i]?) hfpos
        simp only [List.getElem?_map, List.getElem?_eq_getElem hi,
          List.getElem?_eq_getElem hi_links, Option.map_some, Option.some.injEq] at this
        have h2 := congrArg (fun l => l[i]?) hlinks_fst
        simp only [List.getElem?_map, List.getElem?_eq_getElem hi_links,
          List.getElem?_eq_getElem hi_ps, Option.map_some, Option.some.injEq] at h2
        exact this.trans h2
      have hch_i : front[i].1.ch = .stop := (hfgood _ (List.getElem_mem hi)).2.1
      unfold D5.extents
      rw [if_pos hch_i, hpiv, hstr]
      have hpair_mem : (ps[i]'hi_ps, (ws[i]'hi_ws).toRec) ∈ ps.zip (ws.map WWord.toRec) := by
        have hi' : i < (ps.zip (ws.map WWord.toRec)).length := by
          simp only [ps, List.length_zip, List.length_map, min_self]; exact hi_ws
        have heq : (ps.zip (ws.map WWord.toRec))[i]'hi' = (ps[i]'hi_ps, (ws[i]'hi_ws).toRec) := by
          simp
        rw [← heq]; exact List.getElem_mem hi'
      have hfind := find_unique_of_nodup (ps.zip (ws.map WWord.toRec)) (by rw [hstr_zip_fst]; exact hnd) hpair_mem
      dsimp only at hfind
      rw [hpi, hfind]
      simp only [Option.map_some, Option.getD_some, List.getElem_zip]
      exact ⟨le_rfl, max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)⟩
    have hsum_le_zip : ∀ {l₁ l₂ : List ℕ} (hlen : l₁.length = l₂.length),
        (∀ (i : ℕ) (hi : i < l₁.length), l₁[i]'hi ≤ l₂[i]'(hlen ▸ hi)) → l₁.sum ≤ l₂.sum := by
      intro l₁
      induction l₁ with
      | nil => intro l₂ hlen _; cases l₂ <;> simp at hlen ⊢
      | cons a t ih =>
        intro l₂ hlen hle
        cases l₂ with
        | nil => simp at hlen
        | cons b t' =>
          simp only [List.sum_cons]
          exact Nat.add_le_add (hle 0 (by simp)) (ih (by simp at hlen; omega) fun i hi => by
            have := hle (i + 1) (by simp; omega); simpa using this)
    constructor
    · refine hsum_le_zip (by simp [hfl]) fun i hi => ?_
      simp only [List.length_map] at hi
      simp only [List.getElem_map]
      exact (h1 i hi).1.trans (Nat.le_add_right _ _)
    · have hadd : (front.map fun q => D5.stopGap I q.1.pos).sum +
          ((ps.zip ws).map fun pw => (pw.1 - pw.2.s) + (pw.2.e - pw.1)).sum =
          ((List.range front.length).map fun i =>
            if hi : i < front.length then
              D5.stopGap I front[i].1.pos +
                (((ps.zip ws)[i]'(by omega)).1 - ((ps.zip ws)[i]'(by omega)).2.s +
                  (((ps.zip ws)[i]'(by omega)).2.e - ((ps.zip ws)[i]'(by omega)).1))
            else 0).sum := by
        have hmap_range : ∀ {α : Type} (l : List α) (n : ℕ) (hn : n = l.length) (f : α → ℕ),
            (l.map f).sum = ((List.range n).map fun i => if hi : i < l.length then f (l[i]'hi) else 0).sum := by
          intro α l n hn f
          subst hn
          congr 1
          refine List.ext_getElem (by simp) fun i hi _ => ?_
          simp only [List.length_map] at hi
          simp [hi]
        rw [hmap_range front front.length rfl, hmap_range (ps.zip ws) front.length hfl]
        have hsum_add : ∀ (l : List ℕ) (f g : ℕ → ℕ),
            (l.map f).sum + (l.map g).sum = (l.map fun i => f i + g i).sum := by
          intro l f g; induction l with
          | nil => simp
          | cons a t ih => simp only [List.map_cons, List.sum_cons]; omega
        rw [hsum_add]
        congr 1; refine List.map_congr_left fun i hi => ?_
        have hlt : i < front.length := List.mem_range.mp hi
        have hlt2 : i < (ps.zip ws).length := by omega
        simp only [dif_pos hlt, dif_pos hlt2]
      rw [hadd]
      refine hsum_le_zip (by simp) fun i hi => ?_
      simp only [List.length_map] at hi
      simp only [List.getElem_map, List.getElem_range, dif_pos hi]
      exact (h1 i hi).2.trans (by omega)
  refine ⟨hfgood, ?_, hex_le.1.trans hsum2', ?_⟩
  · rw [hgap_eq]; exact hsum1
  · rw [hgap_eq] at hex_le; omega

private lemma back_rows_good {a : Replay d x.t} {B : D4.Block d} (hst : StretchOK B)
    (w : Word d x.t) (s : Fin d) {back : List (D4.Inc d)}
    (hb : back ∈ D4.terminalRows L₀ x w (D4.restrictTo (L₀).block.g p.R a B) s) :
    back.length ≤ 2 ∧
    ∀ q ∈ back, GoodRow q ∧ q.1.ch ≠ .stop ∧
      B.terminal.lo ≤ q.1.pos ∧ q.1.pos ≤ B.terminal.hi ∧
      (q.2.nm.isSome → q.1.pos < x.t) := by
  unfold D4.terminalRows at hb
  rw [P5.terminal_local] at hb
  cases ht : B.terminal with
  | ob lo hi att =>
    simp only [ht, List.mem_singleton] at hb; subst hb; simp
  | wd u =>
    simp only [ht] at hb
    obtain ⟨hule, hupos⟩ := hst.2.2.1 u ht
    have hside : ∀ (role : Role) (sd : Side d) (hlo : u.s ≤ sd.piv) (hhi : sd.piv ≤ u.e)
        {q : D4.Inc d}, q ∈ D4.sideMenu L₀ x w (D4.restrictTo (L₀).block.g p.R a B) u role sd →
        GoodRow q ∧ q.1.ch ≠ .stop ∧ u.s ≤ q.1.pos ∧ q.1.pos ≤ u.e ∧
          (q.2.nm.isSome → q.1.pos < x.t) := by
      intro role sd hlo hhi q hq
      unfold D4.sideMenu at hq
      split_ifs at hq with hlt
      · obtain ⟨l, _, hq⟩ := List.mem_flatMap.mp hq
        obtain ⟨hg, hpos, hch, _⟩ := atSlot_good L₀ x w _ _ _ _ hq
        exact ⟨hg, hch, hpos ▸ hlo, hpos ▸ hhi, fun _ => hpos ▸ hlt⟩
      · cases hq
    unfold WWord.StPos at hupos
    cases hu : u.st with
    | CD i =>
      simp only [hu] at hupos hb
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hb
      obtain ⟨hg, hpos, hch, hnm⟩ := atSlot_good L₀ x w i i none s hq
      refine ⟨by simp, fun r hr => ?_⟩
      rw [List.mem_singleton.mp hr]
      exact ⟨hg, hch, hpos ▸ hupos.1, hpos ▸ hupos.2, by simp [hnm]⟩
    | CP sd =>
      simp only [hu] at hupos hb
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hb
      refine ⟨by simp, fun r hr => ?_⟩
      rw [List.mem_singleton.mp hr]
      exact hside .p sd hupos.1 hupos.2 hq
    | CO sd₁ sd₂ =>
      simp only [hu] at hupos hb
      obtain ⟨r, hr, hfm⟩ := List.mem_flatMap.mp hb
      obtain ⟨q, hq, hif⟩ := List.mem_filterMap.mp hfm
      by_cases hpok : D4.pairOK x sd₁ sd₂ r.1 q.1
      · simp only [if_pos hpok, Option.some.injEq] at hif; subst hif
        refine ⟨by simp, fun z hz => ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl
        · exact hside .oA sd₁ hupos.2.1 hupos.2.2.1 hr
        · exact hside .oB sd₂ hupos.2.2.2.1 hupos.2.2.2.2 hq
      · simp [hpok] at hif
    | _ => simp [hu] at hb

private lemma wired_preserves_rows {ds : List (D4.Declaration x.V)} {rs : List (D4.Inc d)}
    {us vs : List (D4.Inc d)} (w : Word d x.t)
    (hv : vs ∈ D4.product (us.map (D4.arrows x w ds rs))) :
    ∃ hlen : vs.length = us.length,
    ∀ (i : ℕ) (hi : i < vs.length),
      let r := vs[i]'hi
      let q := us[i]'(hlen ▸ hi)
      r.1.pos = q.1.pos ∧ r.1.ch = q.1.ch ∧ r.1.term = q.1.term ∧ r.1.alt = q.1.alt ∧
      r.1.traj = q.1.traj ∧ r.1.rho = q.1.rho ∧ r.1.qry = q.1.qry ∧ r.1.slot = q.1.slot ∧
      r.1.site = q.1.site ∧ r.1.legs = q.1.legs ∧ r.1.phase = q.1.phase ∧
      r.1.matIO = q.1.matIO ∧ r.2.nm = q.2.nm ∧ r.1.kappa = q.1.kappa := by
  induction us generalizing vs with
  | nil =>
    simp only [List.map_nil, D4.product, List.mem_singleton] at hv
    subst hv; exact ⟨rfl, fun i hi => by cases hi⟩
  | cons u us ih =>
    rw [List.map_cons, D4.product] at hv
    obtain ⟨v, hv1, hrest⟩ := List.mem_flatMap.mp hv
    obtain ⟨vs', hvs', rfl⟩ := List.mem_map.mp hrest
    obtain ⟨hlen, hpres⟩ := ih hvs'
    refine ⟨by simp [hlen], fun i hi => ?_⟩
    cases i with
    | zero => exact arrows_preserve x w ds rs hv1
    | succ i' => exact hpres i' (by simp at hi; omega)

private lemma row_project_eq (I : IRec d) (qs : List (D4.Inc d)) :
    D4.rows (D4.project I qs) = qs := by
  change (qs.map Prod.fst).zip (qs.map Prod.snd) = qs
  induction qs with
  | nil => rfl
  | cons a t ih => simp [ih]

/-- Per-row exponent of `base hd ε h` in `RowBudget`. Zero when `q.1.pos > x.t` (unreachable
when `D6.index x I q = some i` on recorded rows). -/
def rowExp (w : Word d x.t) (I : IRec2 d) (q : D4.Inc d) : ℕ :=
  if q.1.pos ≤ x.t then
    17 * ((D5.header x I q).length + (D5.window L₀ x w I.base q.1).length + 4 +
      (4 + d) *
        match q.1.ch with
        | .fore => 1
        | .stop => (D5.stopGap I.base q.1.pos + 1) * (2 * d ^ (D0.layout hd ε).Lblk + 1)
        | _ =>
          ((D4.mainLeg q.1).length + 1) * (2 * d ^ (D0.layout hd ε).Lblk + 1) +
            ((q.1.alt.map Prod.fst).getD 0 + 1) + ((q.1.legs[1]?.map List.length).getD 0 + 1)) +
    diskExp hd ε I q.1
  else 0

private lemma rowExp_gives_estimate (w : Word d x.t) (hw : x.P.live w) (η : Ω L₀ p x)
    (I : IRec2 d) (q : D4.Inc d) (hnm_lt : q.2.nm.isSome → q.1.pos < x.t)
    (hb : VariationBumpBounds hd Q ε h) :
    RowEstimate hd Q ε h p x w η I q (A ^ rowExp hd Q ε h x w I q) := by
  intro i hi
  have hpos : q.1.pos ≤ x.t := by
    cases hnm : q.2.nm with
    | some a => exact (hnm_lt (by simp [hnm])).le
    | none =>
      unfold D6.index at hi
      cases hsl : q.1.slot with
      | none => simp [hsl] at hi
      | some k =>
        simp only [hsl, hnm] at hi
        cases hf : D6.atFin (x.t + 1) q.1.pos with
        | none => simp [hf] at hi
        | some j =>
          unfold D6.atFin at hf
          by_cases hlt : q.1.pos < x.t + 1
          · omega
          · simp [hlt] at hf
  have hre : rowExp hd Q ε h x w I q =
      17 * inspectBase L₀ x ⟨w, I, q, i⟩ + diskExp hd ε I q.1 := by
    unfold rowExp inspectBase; rw [if_pos hpos]; rfl
  rw [hre]
  have hA1 : (1 : ℝ) ≤ A := one_le_base hd ε h
  constructor
  · intro ht
    refine (before_le_base_pow hd Q ε h p x w hw η I q.1 ht i hb).trans ?_
    exact pow_le_pow_right₀ hA1 (Nat.le_add_left _ _)
  · dsimp only
    intro _ _
    set a : D8.Request x := ⟨w, I, q, i⟩
    refine ⟨inspectBase L₀ x a, inspectSlope d (D0.layout hd ε).Lblk,
      changeDiskBound hd ε x a, 1 / diskRad d (D0.layout hd ε).Lblk,
      changeDiskBound_nonneg hd ε x a, (one_div_pos.mpr (diskRad_pos hd _)).le,
      disc_absorbs_z4 hd Q ε h p hb,
      fun b _ => change_inspects hd Q ε h p x η a hw b,
      fun b _ B _ => taylorCoef_change_norm_le hd Q ε h p x η a hw B b, ?_⟩
    have hbp := bitPrice_le hd Q ε h hb
    have hbp_nn : 0 ≤ P25.Masks.bitPrice L₀ :=
      (P25.Masks.bitPrice_pos L₀ (P25.fourier_nonneg hd Q ε h)).le
    have hcd := changeDiskBound_mul2_le hd Q ε h x a hb
    rw [mul_assoc, pow_add]
    exact mul_le_mul ((pow_le_pow_left₀ hbp_nn hbp _).trans (le_of_eq (by rw [← pow_mul, mul_comm])))
      hcd (mul_nonneg (changeDiskBound_nonneg hd ε x a) (by norm_num)) (by positivity)

private lemma list_prod_pow {α : Type*} (l : List α) (B : ℝ) (e : α → ℕ) :
    (l.map fun q => B ^ e q).prod = B ^ (l.map e).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp only [List.map_cons, List.prod_cons, List.sum_cons, ih, pow_add]

private lemma rowExp_bound_per_row (w : Word d x.t) (I : IRec2 d) (q : D4.Inc d)
    (hg : GoodRow q) :
    let K := D0.layout hd ε
    rowExp hd Q ε h x w I q ≤
      17 * ((2 * d + 8) * q.1.kappa + 9 * d + 46 +
        (D5.extents I.base q.1).1 + (D5.extents I.base q.1).2 +
        (if q.1.ch = .stop then D5.stopGap I.base q.1.pos else 0) +
        (D5.vector (D5.own I q)).length +
        ((d + 3) * ((D5.extents I.base q.1).1 + (D5.extents I.base q.1).2 +
          4 * q.1.kappa + 2 * K.Bbuf + 12) + 4) + 4 +
        (4 + d) * ((2 * d ^ K.Lblk + 1) *
          ((if q.1.ch = .stop then D5.stopGap I.base q.1.pos else 0) + q.1.kappa + 4) +
          2 * q.1.kappa + 5)) +
      (2 * d + 7 + 5 * (d + 2) * d ^ K.Blast + (d + 3) * (q.1.kappa + 3) +
        (d + 3) * (if q.1.ch = .stop then D5.stopGap I.base q.1.pos else 0)) := by
  dsimp only
  set K := D0.layout hd ε
  unfold rowExp
  by_cases hpos : q.1.pos ≤ x.t
  · rw [if_pos hpos]
    have hhd := header_length_le x I hg
    have hwin : (D5.window L₀ x w I.base q.1).length ≤
        (d + 3) * ((D5.extents I.base q.1).1 + (D5.extents I.base q.1).2 +
          4 * q.1.kappa + 2 * K.Bbuf + 12) + 4 := window_length_le L₀ x w I hg hpos
    have hmain_len : (D4.mainLeg q.1).length ≤ q.1.kappa + 3 := by
      unfold D4.mainLeg
      cases hl : q.1.legs with
      | nil => simp
      | cons leg _ =>
        simp only [List.head?_cons, Option.getD_some]
        exact hg.2.2.1 leg (hl ▸ List.mem_cons_self)
    have hleg1_len : (q.1.legs[1]?.map List.length).getD 0 ≤ q.1.kappa + 3 := by
      cases hl : q.1.legs[1]? with
      | none => simp
      | some leg1 =>
        simp only [Option.map_some, Option.getD_some]
        exact hg.2.2.1 leg1 (List.mem_of_getElem? hl)
    have halt_le := alt_le_kappa q.1
    have hmatch : (match q.1.ch with
        | .fore => 1
        | .stop => (D5.stopGap I.base q.1.pos + 1) * (2 * d ^ (D0.layout hd ε).Lblk + 1)
        | _ => ((D4.mainLeg q.1).length + 1) * (2 * d ^ (D0.layout hd ε).Lblk + 1) +
               ((q.1.alt.map Prod.fst).getD 0 + 1) + ((q.1.legs[1]?.map List.length).getD 0 + 1)) ≤
        (2 * d ^ K.Lblk + 1) * ((if q.1.ch = .stop then D5.stopGap I.base q.1.pos else 0) +
          q.1.kappa + 4) + 2 * q.1.kappa + 5 := by
      change (match q.1.ch with
        | .fore => 1
        | .stop => (D5.stopGap I.base q.1.pos + 1) * (2 * d ^ K.Lblk + 1)
        | _ => ((D4.mainLeg q.1).length + 1) * (2 * d ^ K.Lblk + 1) +
               ((q.1.alt.map Prod.fst).getD 0 + 1) + ((q.1.legs[1]?.map List.length).getD 0 + 1)) ≤ _
      cases hch : q.1.ch with
      | fore =>
        have h1 : 1 ≤ (2 * d ^ K.Lblk + 1) * (0 + q.1.kappa + 4) :=
          Nat.mul_pos (by omega) (by omega)
        simp only [reduceCtorEq, ↓reduceIte]; omega
      | stop =>
        simp only [↓reduceIte]
        have h1 : (D5.stopGap I.base q.1.pos + 1) * (2 * d ^ K.Lblk + 1) ≤
            (2 * d ^ K.Lblk + 1) * (D5.stopGap I.base q.1.pos + q.1.kappa + 4) := by
          rw [mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
        omega
      | phys | aux | mat =>
        simp only [reduceCtorEq, ↓reduceIte]
        have h1 : ((D4.mainLeg q.1).length + 1) * (2 * d ^ K.Lblk + 1) ≤
            (2 * d ^ K.Lblk + 1) * (0 + q.1.kappa + 4) := by
          rw [mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
        omega
    have hdisk : diskExp hd ε I q.1 ≤
        2 * d + 7 + 5 * (d + 2) * d ^ K.Blast + (d + 3) * (q.1.kappa + 3) +
          (d + 3) * (if q.1.ch = .stop then D5.stopGap I.base q.1.pos else 0) := by
      unfold diskExp
      cases hch : q.1.ch with
      | fore => simp only [reduceCtorEq, ↓reduceIte]; omega
      | stop => simp only [↓reduceIte]; omega
      | phys | aux | mat =>
        simp only [reduceCtorEq, ↓reduceIte]
        have h1 := Nat.mul_le_mul_left (d + 3) hmain_len
        change 2 * d + 7 + 5 * (d + 2) * d ^ K.Blast + (d + 3) * (D4.mainLeg q.1).length ≤ _
        omega
    have h4m := Nat.mul_le_mul_left (4 + d) hmatch
    omega
  · rw [if_neg hpos]; exact Nat.zero_le _

/-- Main theorem: `Budget.Rows` follows from `VariationBumpBounds` (no other bump hypotheses). -/
theorem rows_of_bump_bounds (hr : 1 ≤ p.R) (hb : VariationBumpBounds hd Q ε h) :
    Budget.Rows hd Q ε h p x := by
  classical
  intro w hw c hc I hI η
  have hg : 2 ≤ (L₀).block.g := by
    change 2 ≤ D0.gap d (D0.small hd ε); unfold D0.gap; omega
  -- Unpack `c ∈ recorded L₀ p x w` and `I ∈ c` to get the full frame & wiring decomposition.
  have hm := ((D9.mem_recorded L₀ p x w c).mp hc).1
  obtain ⟨hc', _⟩ := List.mem_filter.mp hm
  obtain ⟨a, ha, hc_sp⟩ := List.mem_flatMap.mp hc'
  unfold split at hc_sp
  split at hc_sp
  · simp at hc_sp
  split at hc_sp
  · simp at hc_sp; simp [hc_sp] at hI
  obtain ⟨bs, hbs, hm_bs⟩ := List.mem_flatMap.mp hc_sp
  obtain ⟨v, _, hv⟩ := mem_biUnion.mp (mem_toList.mp (List.mem_filter.mp hm_bs).1)
  obtain ⟨fs, hfs, hv⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hv)
  obtain ⟨wired, hwire, he⟩ := List.mem_filterMap.mp hv
  dsimp only at he
  split at he
  · cases he
    obtain ⟨G, hG, rfl⟩ := List.mem_map.mp hI
    obtain ⟨F, hF, hG_wire⟩ := P5.in_product hwire hG
    obtain ⟨a', ha', hF_fr⟩ := P5.in_product hfs hF
    obtain ⟨B, hB, rfl⟩ := List.mem_map.mp ha'
    obtain ⟨vs, hvs_prod, rfl⟩ := List.mem_map.mp hG_wire
    have hshape := P5.shape_of_frame p x L₀ v a B vs (D4.matrix wired) hF_fr
    have ha' : a ∈ P3.layer L₀ p x w (rounds L₀ p x (permanents x.P w)) := ha
    have hInv := (P3.layer_valid p x L₀ w hr hg ha').1
    have hP := P5.group_proper (P3.Barrier.all_gaps hInv.gap hInv.lohi) hInv.lohi
      (by simp [P5.Before]) bs hbs B hB
    have hSt := group_stretchOK x hInv (List.Subset.refl a.work)
      (P3.Barrier.all_gaps hInv.gap hInv.lohi) List.Pairwise.nil
      (fun _ h => by cases h) (fun _ h => by cases h) bs hbs B hB
    obtain ⟨hcost_pos, hpad_le⟩ := P5.pad_cost p x L₀ w hr hg
      (P5.site_price d (D0.small hd ε)) ha' hP hshape
    have hspan_le : Volume.spanUnits B.span ≤ (L₀).site * (D4.emit L₀ x v (D4.matrix wired)
        { F with recd := D4.project F.recd.base vs }).cost := by
      refine le_trans ?_ hpad_le
      rw [IRec.pad, P5.Shape.first hshape, P5.Shape.last hshape, padIv, Nat.card_Icc]
      change B.span.2 + 1 - B.span.1 ≤ B.span.2 + (L₀).block.g - ell0 + 1 - (B.span.1 - ell0)
      unfold ell0; omega
    -- Decompose `F` into `front ++ back` from `D4.frames`.
    obtain ⟨slot, _, hF1⟩ := List.mem_flatMap.mp hF_fr
    obtain ⟨front, hfront, hF2⟩ := List.mem_flatMap.mp hF1
    obtain ⟨back, hback, rfl⟩ := List.mem_map.mp hF2
    set I0 := D4.skeleton p.R (D4.restrictTo (L₀).block.g p.R a B) slot
    set Ipart := D4.emit L₀ x v (D4.matrix wired)
      { hist := D4.restrictTo (L₀).block.g p.R a B,
        recd := D4.project (D4.project I0 (front ++ back)).base vs }
    set Irec := Ipart.recd
    have hrows_eq : D4.rows Irec = vs := row_project_eq (D4.project I0 (front ++ back)).base vs
    have hFrows_eq : D4.rows (D4.project I0 (front ++ back)) = front ++ back :=
      row_project_eq I0 (front ++ back)
    rw [hFrows_eq] at hvs_prod
    obtain ⟨hvs_len, hvs_pres⟩ := wired_preserves_rows x v hvs_prod
    have hstr_eq : D4.stretch (D4.restrictTo (L₀).block.g p.R a B) = B.stretch := by
      change SC.Phi.words (B.stretch.map Item.wd ++ [B.terminal]).dropLast = _
      rw [List.dropLast_concat]; unfold SC.Phi.words; simp [List.filterMap_map]
    have hI0_str : I0.str = B.stretch.map WWord.toRec := by
      simp only [I0, D4.skeleton, hstr_eq]
    have hI0_piv : I0.strPiv = B.stretch.map fun u => u.st.cdPiv.getD 0 := by
      simp only [I0, D4.skeleton, hstr_eq]
    have hI0_tm : I0.tmark = D4.mark B.terminal := by
      simp only [I0, D4.skeleton, P5.terminal_local]
    have hI0_term : I0.term.s = B.terminal.lo ∧ I0.term.e = B.terminal.hi := by
      simp only [I0, D4.skeleton, P5.terminal_local]
      cases B.terminal <;> exact ⟨rfl, rfl⟩
    have hIrec_base : Irec.base.str = I0.str ∧ Irec.base.strPiv = I0.strPiv ∧
        Irec.base.tmark = I0.tmark ∧ Irec.base.term = I0.term := ⟨rfl, rfl, rfl, rfl⟩
    obtain ⟨hfgood, hf_gap, hf_l, hf_h⟩ := front_product_sums hd Q ε h x I0 B.stretch (D4.mark B.terminal)
      hI0_str hI0_piv hI0_tm hSt.1
      (fun u hu => ⟨(hSt.2.1 u hu).1, (hSt.2.1 u hu).2.1, lt_of_lt_of_le (hSt.2.1 u hu).2.2 hSt.2.2.2.1⟩)
      v hfront
    obtain ⟨hblen, hbgood⟩ := back_rows_good hd Q ε h p x hSt v slot hback
    -- Split `vs` into `vsF ++ vsB` matching `front` and `back`.
    set vsF := vs.take front.length
    set vsB := vs.drop front.length
    have hvs_split : vs = vsF ++ vsB := (List.take_append_drop front.length vs).symm
    have hvsF_len : vsF.length = front.length := by
      simp only [vsF, List.length_take, hvs_len, List.length_append]; omega
    have hvsB_len : vsB.length = back.length := by
      simp only [vsB, List.length_drop, hvs_len, List.length_append]; omega
    -- Every `q ∈ vs` is `GoodRow` and satisfies `q.2.nm.isSome → q.1.pos < x.t`.
    have hvs_good : ∀ (i : ℕ) (hi : i < vs.length),
        GoodRow (vs[i]'hi) ∧ ((vs[i]'hi).2.nm.isSome → (vs[i]'hi).1.pos < x.t) := by
      intro i hi
      obtain ⟨hpos, hch, hterm, halt, htraj, hrho, hqry, hslot, hsite, hlegs, hphase, hmat, hnm, hkap⟩ :=
        hvs_pres i hi
      have hsrc : GoodRow ((front ++ back)[i]'(by omega)) ∧
          (((front ++ back)[i]'(by omega)).2.nm.isSome → ((front ++ back)[i]'(by omega)).1.pos < x.t) := by
        by_cases hlt : i < front.length
        · have heq : (front ++ back)[i]'(by omega) = front[i]'hlt := List.getElem_append_left hlt
          rw [heq]
          have hf := hfgood _ (List.getElem_mem hlt)
          exact ⟨hf.1, by simp [hf.2.2]⟩
        · have hge : front.length ≤ i := Nat.not_lt.mp hlt
          have hi_b : i - front.length < back.length := by
            have : i < front.length + back.length := by rw [← List.length_append, ← hvs_len]; exact hi
            omega
          have heq : (front ++ back)[i]'(by omega) = back[i - front.length]'hi_b :=
            List.getElem_append_right hge
          rw [heq]
          have hb' := hbgood _ (List.getElem_mem hi_b)
          exact ⟨hb'.1, hb'.2.2.2.2⟩
      obtain ⟨⟨hl1, ht1, hvs1, hsl1, hrh1, hst1⟩, hlt1⟩ := hsrc
      refine ⟨⟨by rw [hlegs]; exact hl1, by unfold legsEdgeCount at ht1 ⊢; rw [htraj, hlegs]; exact ht1,
          fun leg hleg => by rw [hlegs] at hleg; rw [hkap]; exact hvs1 leg hleg,
          by rw [hslot]; exact hsl1, fun hne => by rw [hrho]; exact hrh1 (hterm ▸ hne),
          fun hst => by rw [hch] at hst; rw [hnm, hlegs, halt]; exact hst1 hst⟩,
        fun hsome => by rw [hpos]; exact hlt1 (hnm ▸ hsome)⟩
    -- Transfer `front` sums (`stopGap`, `extents`) to `vsF` via indexwise equality.
    have htm_span : D4.mark B.terminal - (B.stretch.head?.map (·.s)).getD (D4.mark B.terminal) ≤
        Volume.spanUnits B.span := by
      have hspan1 : B.span.1 = (B.stretch.head?.map (·.s)).getD B.terminal.lo := rfl
      have hspan2 : B.span.2 = B.terminal.hi := rfl
      have h1 : B.span.1 ≤ (B.stretch.head?.map (·.s)).getD (D4.mark B.terminal) := by
        rw [hspan1]; cases B.stretch <;> simp [hSt.2.2.2.1]
      have h2 := hSt.2.2.2.2
      unfold Volume.spanUnits; omega
    have hvsF_eq : ∀ (f : D4.Inc d → ℕ),
        (∀ q r : D4.Inc d, q.1.pos = r.1.pos → q.1.ch = r.1.ch → q.1.alt = r.1.alt → f q = f r) →
        vsF.map f = front.map f := by
      intro f hf
      refine List.ext_getElem (by simp [hvsF_len]) fun i hi _ => ?_
      simp only [List.length_map, hvsF_len] at hi
      simp only [List.getElem_map, vsF, List.getElem_take]
      have hi_vs : i < vs.length := by rw [hvs_len, List.length_append]; omega
      obtain ⟨hpos, hch, _, halt, _⟩ := hvs_pres i hi_vs
      have hfb : (front ++ back)[i]'(by omega) = front[i]'hi := List.getElem_append_left hi
      rw [hfb] at hpos hch halt
      exact hf _ _ hpos hch halt
    have hvsF_gap : (vsF.map fun q => if q.1.ch = .stop then D5.stopGap Irec.base q.1.pos else 0).sum ≤
        Volume.spanUnits B.span := by
      have heq : vsF.map (fun q => if q.1.ch = .stop then D5.stopGap Irec.base q.1.pos else 0) =
          front.map (fun q => D5.stopGap I0 q.1.pos) := by
        refine (hvsF_eq _ (fun q r hp hc _ => by simp [hp, hc])).trans ?_
        refine List.map_congr_left fun q hq => ?_
        rw [if_pos (hfgood q hq).2.1]
        simp only [D5.stopGap, hIrec_base.2.1, hIrec_base.2.2.1]
      rw [heq]; exact hf_gap.trans htm_span
    have hvsF_l : (vsF.map fun q => (D5.extents Irec.base q.1).1).sum ≤ Volume.spanUnits B.span := by
      have heq : vsF.map (fun q => (D5.extents Irec.base q.1).1) =
          front.map (fun q => (D5.extents I0 q.1).1) := by
        refine (hvsF_eq _ (fun q r hp hc ha' => by simp [D5.extents, hp, hc, ha'])).trans ?_
        refine List.map_congr_left fun q _ => ?_
        simp only [D5.extents, D5.stopGap, hIrec_base.1, hIrec_base.2.1, hIrec_base.2.2.1, hIrec_base.2.2.2]
      rw [heq]; exact hf_l.trans htm_span
    have hvsF_h : (vsF.map fun q => (D5.extents Irec.base q.1).2).sum ≤ 2 * Volume.spanUnits B.span := by
      have heq : vsF.map (fun q => (D5.extents Irec.base q.1).2) =
          front.map (fun q => (D5.extents I0 q.1).2) := by
        refine (hvsF_eq _ (fun q r hp hc ha' => by simp [D5.extents, hp, hc, ha'])).trans ?_
        refine List.map_congr_left fun q _ => ?_
        simp only [D5.extents, D5.stopGap, hIrec_base.1, hIrec_base.2.1, hIrec_base.2.2.1, hIrec_base.2.2.2]
      rw [heq]; exact hf_h.trans (Nat.mul_le_mul_left 2 htm_span)
    -- Properties of `vsB` rows (at most 2, non-stop, pos in `[B.terminal.lo, B.terminal.hi]`).
    have hvsB_props : ∀ q ∈ vsB, q.1.ch ≠ .stop ∧
        B.terminal.lo ≤ q.1.pos ∧ q.1.pos ≤ B.terminal.hi := by
      intro q hq
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hq
      have hidx : front.length + j < vs.length := by
        rw [hvs_len, List.length_append]; rw [hvsB_len] at hj; omega
      have hget : vsB[j]'hj = vs[front.length + j]'hidx := by simp [vsB]
      rw [hget]
      obtain ⟨hpos, hch, _⟩ := hvs_pres (front.length + j) hidx
      have hj_b : j < back.length := by rw [← hvsB_len]; exact hj
      have hfb : (front ++ back)[front.length + j]'(by omega) = back[j]'hj_b := by
        rw [List.getElem_append_right (Nat.le_add_right _ _)]; simp
      rw [hfb] at hpos hch
      have hb' := hbgood _ (List.getElem_mem hj_b)
      exact ⟨hch.symm ▸ hb'.2.1, hpos ▸ hb'.2.2.1, hpos ▸ hb'.2.2.2.1⟩
    have hvsF_nm : ∀ q ∈ vsF, q.2.nm = none := by
      intro q hq
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hq
      have hlt : j < front.length := by rwa [hvsF_len] at hj
      have hi_vs : j < vs.length := by rw [hvs_len, List.length_append]; omega
      have hget : vsF[j]'hj = vs[j]'hi_vs := by simp [vsF]
      rw [hget]
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hnm, _⟩ := hvs_pres j hi_vs
      have hfb : (front ++ back)[j]'(by omega) = front[j]'hlt := List.getElem_append_left hlt
      rw [hfb] at hnm
      exact hnm.trans (hfgood _ (List.getElem_mem hlt)).2.2
    -- `D5.own Irec q` length bound: `0` on `vsF`, `≤ 19 + 4 * spanUnits B.span` on `vsB`.
    have hown_vsF : (vsF.map fun q => (D5.vector (D5.own Irec q)).length).sum ≤ vsF.length := by
      have h1 : ∀ q ∈ vsF, (D5.vector (D5.own Irec q)).length = 1 := fun q hq => by
        simp [D5.own, hvsF_nm q hq, vector_length]
      calc (vsF.map fun q => (D5.vector (D5.own Irec q)).length).sum
          = (vsF.map fun _ => 1).sum := congrArg List.sum (List.map_congr_left h1)
        _ = vsF.length := by simp
        _ ≤ vsF.length := le_rfl
    have hown_vsB_pt : ∀ q ∈ vsB, (D5.vector (D5.own Irec q)).length ≤ 19 + 4 * Volume.spanUnits B.span := by
      intro q hq
      obtain ⟨_, hq_lo, hq_hi⟩ := hvsB_props q hq
      rw [vector_length]
      unfold D5.own
      split_ifs
      · rw [hrows_eq, hvs_split, List.flatMap_append]
        have hnil : ∀ f : D4.Inc d → List ℕ, (∀ a ∈ vsF, f a = []) → vsF.flatMap f = [] :=
          fun _ hf => List.flatMap_eq_nil_iff.mpr hf
        rw [hnil _ (fun a ha => by simp [hvsF_nm a ha]), List.nil_append]
        let f : D4.Inc d → List ℕ := fun a => match a.2.nm with
          | none => [] | some n => [D4.roleNo n.role, q.1.pos - a.1.pos, a.1.pos - q.1.pos]
        change 2 * (vsB.flatMap f).length + (vsB.flatMap f).sum + 1 ≤ 19 + 4 * Volume.spanUnits B.span
        have hlen_le : (vsB.flatMap f).length ≤ 6 := by
          rw [List.length_flatMap]
          have hm : ∀ k ∈ vsB.map (fun a => (f a).length), k ≤ 3 := by
            intro k hk; obtain ⟨a, _, rfl⟩ := List.mem_map.mp hk
            dsimp only [f]; cases a.2.nm <;> simp
          calc _ ≤ vsB.length * 3 := by
                have := List.sum_le_card_nsmul _ 3 hm; rwa [List.length_map] at this
            _ ≤ 2 * 3 := Nat.mul_le_mul_right 3 (by omega)
            _ = 6 := rfl
        have hsum_le : (vsB.flatMap f).sum ≤ 6 + 4 * Volume.spanUnits B.span := by
          have hflat_sum : ∀ (l : List (D4.Inc d)) (g : D4.Inc d → List ℕ),
              (l.flatMap g).sum = (l.map fun a => (g a).sum).sum := by
            intro l g; induction l with
            | nil => simp
            | cons a t ih => simp [List.flatMap_cons, List.sum_append, ih]
          rw [hflat_sum]
          have hm : ∀ k ∈ vsB.map (fun a => (f a).sum), k ≤ 3 + 2 * Volume.spanUnits B.span := by
            intro k hk; obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hk
            obtain ⟨_, ha_lo, ha_hi⟩ := hvsB_props a ha
            have hstart := hP.1
            have hspan2 : B.span.2 = B.terminal.hi := rfl
            dsimp only [f]
            cases ha_nm : a.2.nm with
            | none => simp
            | some n =>
              have hr : D4.roleNo n.role ≤ 3 := by cases n.role <;> decide
              simp only [List.sum_cons, List.sum_nil, add_zero]
              unfold Volume.spanUnits; omega
          calc _ ≤ vsB.length * (3 + 2 * Volume.spanUnits B.span) := by
                have := List.sum_le_card_nsmul _ _ hm; rwa [List.length_map] at this
            _ ≤ 2 * (3 + 2 * Volume.spanUnits B.span) := Nat.mul_le_mul_right _ (by omega)
            _ = 6 + 4 * Volume.spanUnits B.span := by ring
        omega
      · simp; omega
    -- Combine `vsF` and `vsB` sums for `gap`, `l`, `h`, `own`.
    have hterm_span : B.terminal.hi - B.terminal.lo ≤ Volume.spanUnits B.span := by
      have h1 := hP.1; have h2 : B.span.2 = B.terminal.hi := rfl
      unfold Volume.spanUnits; omega
    have hvs_gap : (vs.map fun q => if q.1.ch = .stop then D5.stopGap Irec.base q.1.pos else 0).sum ≤
        Volume.spanUnits B.span := by
      rw [hvs_split, List.map_append, List.sum_append]
      have hzero : (vsB.map fun q => if q.1.ch = .stop then D5.stopGap Irec.base q.1.pos else 0).sum = 0 :=
        List.sum_eq_zero fun n hn => by
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hn
          rw [if_neg (hvsB_props q hq).1]
      omega
    have hvsB_l : (vsB.map fun q => (D5.extents Irec.base q.1).1).sum ≤ 2 * Volume.spanUnits B.span := by
      have hm : ∀ k ∈ vsB.map (fun q => (D5.extents Irec.base q.1).1), k ≤ Volume.spanUnits B.span := by
        intro k hk; obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hk
        obtain ⟨hch, hlo, hhi⟩ := hvsB_props q hq
        unfold D5.extents; rw [if_neg hch]; dsimp only
        rw [hIrec_base.2.2.2, hI0_term.1]; omega
      calc _ ≤ vsB.length * Volume.spanUnits B.span := by
            have := List.sum_le_card_nsmul _ _ hm; rwa [List.length_map] at this
        _ ≤ 2 * Volume.spanUnits B.span := Nat.mul_le_mul_right _ (by omega)
    have hvsB_h : (vsB.map fun q => (D5.extents Irec.base q.1).2).sum ≤
        2 * Volume.spanUnits B.span + (vsB.map fun q => q.1.kappa).sum := by
      have hle_pt : ∀ q ∈ vsB, (D5.extents Irec.base q.1).2 ≤ Volume.spanUnits B.span + q.1.kappa := by
        intro q hq; obtain ⟨hch, hlo, hhi⟩ := hvsB_props q hq
        unfold D5.extents; rw [if_neg hch]; dsimp only
        rw [hIrec_base.2.2.2, hI0_term.2]
        have halt := alt_le_kappa q.1; omega
      have h1 : (vsB.map fun q => (D5.extents Irec.base q.1).2).sum ≤
          (vsB.map fun q => Volume.spanUnits B.span + q.1.kappa).sum := by
        have hgen : ∀ l : List (D4.Inc d),
            (∀ q ∈ l, (D5.extents Irec.base q.1).2 ≤ Volume.spanUnits B.span + q.1.kappa) →
            (l.map fun q => (D5.extents Irec.base q.1).2).sum ≤
            (l.map fun q => Volume.spanUnits B.span + q.1.kappa).sum := by
          intro l hl
          induction l with
          | nil => simp
          | cons q t ih =>
            simp only [List.map_cons, List.sum_cons]
            exact Nat.add_le_add (hl q List.mem_cons_self)
              (ih fun r hr => hl r (List.mem_cons_of_mem _ hr))
        exact hgen vsB hle_pt
      have h2 : (vsB.map fun q => Volume.spanUnits B.span + q.1.kappa).sum =
          vsB.length * Volume.spanUnits B.span + (vsB.map fun q => q.1.kappa).sum := by
        have hgen : ∀ l : List (D4.Inc d),
            (l.map fun q => Volume.spanUnits B.span + q.1.kappa).sum =
            l.length * Volume.spanUnits B.span + (l.map fun q => q.1.kappa).sum := by
          intro l; induction l with
          | nil => simp
          | cons q t ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; ring
        exact hgen vsB
      have h3 : vsB.length * Volume.spanUnits B.span ≤ 2 * Volume.spanUnits B.span :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    have hvs_l : (vs.map fun q => (D5.extents Irec.base q.1).1).sum ≤ 3 * Volume.spanUnits B.span := by
      rw [hvs_split, List.map_append, List.sum_append]; omega
    have hvs_h : (vs.map fun q => (D5.extents Irec.base q.1).2).sum ≤
        4 * Volume.spanUnits B.span + (vs.map fun q => q.1.kappa).sum := by
      rw [hvs_split, List.map_append, List.sum_append, List.map_append, List.sum_append]; omega
    have hvs_own : (vs.map fun q => (D5.vector (D5.own Irec q)).length).sum ≤
        vs.length + 38 + 8 * Volume.spanUnits B.span := by
      rw [hvs_split, List.map_append, List.sum_append, List.length_append]
      have hB : (vsB.map fun q => (D5.vector (D5.own Irec q)).length).sum ≤
          38 + 8 * Volume.spanUnits B.span := by
        have hm : ∀ k ∈ vsB.map (fun q => (D5.vector (D5.own Irec q)).length),
            k ≤ 19 + 4 * Volume.spanUnits B.span := fun k hk => by
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hk; exact hown_vsB_pt q hq
        calc _ ≤ vsB.length * (19 + 4 * Volume.spanUnits B.span) := by
              have := List.sum_le_card_nsmul _ _ hm; rwa [List.length_map] at this
          _ ≤ 2 * (19 + 4 * Volume.spanUnits B.span) := Nat.mul_le_mul_right _ (by omega)
          _ = 38 + 8 * Volume.spanUnits B.span := by ring
      omega
    -- Cost accounting: `vs.length ≤ Ipart.cost`, `(vs.map kappa).sum ≤ Ipart.cost`, `1 ≤ Ipart.cost`.
    have hcost_eq : Ipart.cost = Irec.base.cost (L₀).block.toV1 := rfl
    have hN_le : vs.length ≤ Ipart.cost := by
      rw [hcost_eq]; unfold IRec.cost; change vs.length ≤ _
      have : Irec.base.rows.length = vs.length := by simp [Irec, Ipart, D4.emit, D4.signed, D4.project]
      omega
    have hK_le : (vs.map fun q => q.1.kappa).sum ≤ Ipart.cost := by
      rw [hcost_eq]; unfold IRec.cost
      have : (Irec.base.rows.map RowD.kappa).sum = (vs.map fun q => q.1.kappa).sum := by
        simp [Irec, Ipart, D4.emit, D4.signed, D4.project, List.map_map, Function.comp_def]
      omega
    -- Bound `(vs.map (rowExp ...)).sum ≤ (D0.contour hd ε / 4) * Ipart.cost`.
    set K := D0.layout hd ε
    set S_N := vs.length
    set S_K := (vs.map fun q => q.1.kappa).sum
    set S_g := (vs.map fun q => if q.1.ch = .stop then D5.stopGap Irec.base q.1.pos else 0).sum
    set S_l := (vs.map fun q => (D5.extents Irec.base q.1).1).sum
    set S_h := (vs.map fun q => (D5.extents Irec.base q.1).2).sum
    set S_o := (vs.map fun q => (D5.vector (D5.own Irec q)).length).sum
    have hrow_sum_le : (vs.map (rowExp hd Q ε h x w Irec)).sum ≤
        17 * ((2 * d + 8) * S_K + (9 * d + 46) * S_N + S_l + S_h + S_g + S_o +
          ((d + 3) * (S_l + S_h + 4 * S_K + (2 * K.Bbuf + 12) * S_N) + 4 * S_N) + 4 * S_N +
          (4 + d) * ((2 * d ^ K.Lblk + 1) * (S_g + S_K + 4 * S_N) + 2 * S_K + 5 * S_N)) +
        ((2 * d + 7 + 5 * (d + 2) * d ^ K.Blast) * S_N + (d + 3) * (S_K + 3 * S_N) + (d + 3) * S_g) := by
      have haux : ∀ (l : List (D4.Inc d)), (∀ q ∈ l, GoodRow q) →
          (l.map (rowExp hd Q ε h x w Irec)).sum ≤
          17 * ((2 * d + 8) * (l.map fun q => q.1.kappa).sum + (9 * d + 46) * l.length +
            (l.map fun q => (D5.extents Irec.base q.1).1).sum +
            (l.map fun q => (D5.extents Irec.base q.1).2).sum +
            (l.map fun q => if q.1.ch = .stop then D5.stopGap Irec.base q.1.pos else 0).sum +
            (l.map fun q => (D5.vector (D5.own Irec q)).length).sum +
            ((d + 3) * ((l.map fun q => (D5.extents Irec.base q.1).1).sum +
              (l.map fun q => (D5.extents Irec.base q.1).2).sum +
              4 * (l.map fun q => q.1.kappa).sum + (2 * K.Bbuf + 12) * l.length) + 4 * l.length) +
            4 * l.length +
            (4 + d) * ((2 * d ^ K.Lblk + 1) *
              ((l.map fun q => if q.1.ch = .stop then D5.stopGap Irec.base q.1.pos else 0).sum +
                (l.map fun q => q.1.kappa).sum + 4 * l.length) +
              2 * (l.map fun q => q.1.kappa).sum + 5 * l.length)) +
          ((2 * d + 7 + 5 * (d + 2) * d ^ K.Blast) * l.length +
            (d + 3) * ((l.map fun q => q.1.kappa).sum + 3 * l.length) +
            (d + 3) * (l.map fun q => if q.1.ch = .stop then D5.stopGap Irec.base q.1.pos else 0).sum) := by
        intro l hl
        induction l with
        | nil => simp
        | cons q t ih =>
          have hq := rowExp_bound_per_row hd Q ε h x w Irec q (hl q List.mem_cons_self)
          have ht := ih (fun r hr => hl r (List.mem_cons_of_mem _ hr))
          simp only [List.map_cons, List.sum_cons, List.length_cons] at hq ht ⊢
          set r1 := rowExp hd Q ε h x w Irec q
          set r2 := (t.map (rowExp hd Q ε h x w Irec)).sum
          linarith
      exact haux vs fun q hq => by
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hq
        exact (hvs_good i hi).1
    have hsum_budget : (vs.map (rowExp hd Q ε h x w Irec)).sum ≤
        (D0.contour hd ε / 4) * Ipart.cost := by
      set C := Ipart.cost
      set M := (L₀).site + K.Bbuf + 5
      set P := d ^ K.Blast
      have hLB := Lblk_le_Blast hd ε
      have hpowL : d ^ K.Lblk ≤ P := Nat.pow_le_pow_right (by omega) hLB
      have h1P : 1 ≤ P := Nat.one_le_pow _ _ (by omega)
      have h1C : 1 ≤ C := hcost_pos
      have hS_N : S_N ≤ C := hN_le
      have hS_K : S_K ≤ C := hK_le
      have hS_g : S_g ≤ (L₀).site * C := hvs_gap.trans hspan_le
      have hS_l : S_l ≤ 3 * ((L₀).site * C) := hvs_l.trans (Nat.mul_le_mul_left 3 hspan_le)
      have hS_h : S_h ≤ 4 * ((L₀).site * C) + C := by
        have := hvs_h.trans (Nat.add_le_add (Nat.mul_le_mul_left 4 hspan_le) hK_le); omega
      have hS_o : S_o ≤ 39 * C + 8 * ((L₀).site * C) := by
        have := hvs_own.trans (Nat.add_le_add (Nat.add_le_add hS_N (by omega : 38 ≤ 38 * C))
          (Nat.mul_le_mul_left 8 hspan_le))
        omega
      -- Bound every piece by multiples of `M * (d + 2) ^ 2 * P * C`.
      have hsite_M : (L₀).site ≤ M := by dsimp only [M]; omega
      have hbuf_M : K.Bbuf + 5 ≤ M := by dsimp only [M]; omega
      have h1_M : 1 ≤ M := by dsimp only [M]; omega
      have h1_d2 : 1 ≤ d + 2 := by omega
      have hd3_2 : d + 3 ≤ 2 * (d + 2) := by omega
      have h4d_2 : 4 + d ≤ 2 * (d + 2) := by omega
      have hP2 : P ≤ d ^ (2 * K.Blast + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      have h2L : 2 * d ^ K.Lblk + 1 ≤ 3 * P := by omega
      have hS_gM : S_g ≤ M * C := hS_g.trans (Nat.mul_le_mul_right C hsite_M)
      have hS_lM : S_l ≤ 3 * (M * C) := hS_l.trans (Nat.mul_le_mul_left 3 (Nat.mul_le_mul_right C hsite_M))
      have hS_hM : S_h ≤ 5 * (M * C) := by
        have h1 : 4 * ((L₀).site * C) ≤ 4 * (M * C) := Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right C hsite_M)
        have h2 : C ≤ M * C := Nat.le_mul_of_pos_left C (by omega)
        omega
      have hS_oM : S_o ≤ 47 * (M * C) := by
        have h1 : 8 * ((L₀).site * C) ≤ 8 * (M * C) := Nat.mul_le_mul_left 8 (Nat.mul_le_mul_right C hsite_M)
        have h2 : 39 * C ≤ 39 * (M * C) := Nat.mul_le_mul_left 39 (Nat.le_mul_of_pos_left C (by omega))
        omega
      have hC_MC : C ≤ M * C := Nat.le_mul_of_pos_left C (by omega)
      -- Part 1: header linear terms `≤ 68 * (d + 2) * M * C`.
      have hpart1 : (2 * d + 8) * S_K + (9 * d + 46) * S_N + S_l + S_h + S_g + S_o + 8 * S_N ≤
          90 * (d + 2) * (M * C) := by
        have h1 : (2 * d + 8) * S_K ≤ 4 * (d + 2) * (M * C) :=
          Nat.mul_le_mul (by omega) (hS_K.trans hC_MC)
        have h2 : (9 * d + 54) * S_N ≤ 27 * (d + 2) * (M * C) :=
          Nat.mul_le_mul (by omega) (hS_N.trans hC_MC)
        have h3 : S_l + S_h + S_g + S_o ≤ 56 * (M * C) := by omega
        have h4 : 56 * (M * C) ≤ 56 * (d + 2) * (M * C) := by
          rw [mul_assoc]; exact Nat.mul_le_mul_left 56 (Nat.le_mul_of_pos_left _ (by omega))
        calc (2 * d + 8) * S_K + (9 * d + 46) * S_N + S_l + S_h + S_g + S_o + 8 * S_N
            = (2 * d + 8) * S_K + (9 * d + 54) * S_N + (S_l + S_h + S_g + S_o) := by ring
          _ ≤ 4 * (d + 2) * (M * C) + 27 * (d + 2) * (M * C) + 56 * (d + 2) * (M * C) := by omega
          _ = 87 * (d + 2) * (M * C) := by ring
          _ ≤ 90 * (d + 2) * (M * C) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
      -- Part 2: window term `≤ 36 * (d + 2) * M * C`.
      have hpart2 : (d + 3) * (S_l + S_h + 4 * S_K + (2 * K.Bbuf + 12) * S_N) ≤
          36 * (d + 2) * (M * C) := by
        have hb2 : (2 * K.Bbuf + 12) * S_N ≤ 3 * (M * C) := by
          have : 2 * K.Bbuf + 12 ≤ 3 * M := by dsimp only [M]; omega
          calc (2 * K.Bbuf + 12) * S_N ≤ (3 * M) * C := Nat.mul_le_mul this hS_N
            _ = 3 * (M * C) := by ring
        have hin : S_l + S_h + 4 * S_K + (2 * K.Bbuf + 12) * S_N ≤ 15 * (M * C) := by
          have : 4 * S_K ≤ 4 * (M * C) := Nat.mul_le_mul_left 4 (hS_K.trans hC_MC)
          omega
        calc (d + 3) * (S_l + S_h + 4 * S_K + (2 * K.Bbuf + 12) * S_N)
            ≤ (2 * (d + 2)) * (15 * (M * C)) := Nat.mul_le_mul hd3_2 hin
          _ = 30 * (d + 2) * (M * C) := by ring
          _ ≤ 36 * (d + 2) * (M * C) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
      -- Part 3: inspectBase trie term `≤ 50 * (d + 2) * P * M * C`.
      have hpart3 : (4 + d) * ((2 * d ^ K.Lblk + 1) * (S_g + S_K + 4 * S_N) + 2 * S_K + 5 * S_N) ≤
          50 * (d + 2) * P * (M * C) := by
        have h1 : S_g + S_K + 4 * S_N ≤ 6 * (M * C) := by
          have : S_K + 4 * S_N ≤ 5 * (M * C) := by
            have := Nat.mul_le_mul_left 5 hC_MC; omega
          omega
        have h2 : (2 * d ^ K.Lblk + 1) * (S_g + S_K + 4 * S_N) ≤ 18 * P * (M * C) := by
          calc _ ≤ (3 * P) * (6 * (M * C)) := Nat.mul_le_mul h2L h1
            _ = 18 * P * (M * C) := by ring
        have h3 : 2 * S_K + 5 * S_N ≤ 7 * P * (M * C) := by
          calc 2 * S_K + 5 * S_N ≤ 7 * (M * C) := by
                have := Nat.mul_le_mul_left 7 hC_MC; omega
            _ ≤ 7 * P * (M * C) := by
                rw [mul_assoc]; exact Nat.mul_le_mul_left 7 (Nat.le_mul_of_pos_left _ h1P)
        calc (4 + d) * ((2 * d ^ K.Lblk + 1) * (S_g + S_K + 4 * S_N) + 2 * S_K + 5 * S_N)
            = (4 + d) * ((2 * d ^ K.Lblk + 1) * (S_g + S_K + 4 * S_N) + (2 * S_K + 5 * S_N)) := by ring
          _ ≤ (2 * (d + 2)) * (18 * P * (M * C) + 7 * P * (M * C)) :=
              Nat.mul_le_mul h4d_2 (Nat.add_le_add h2 h3)
          _ = 50 * (d + 2) * P * (M * C) := by ring
      -- Part 4: diskExp term `≤ 20 * (d + 2) * P * M * C`.
      have hpart4 : (2 * d + 7 + 5 * (d + 2) * P) * S_N + (d + 3) * (S_K + 3 * S_N) + (d + 3) * S_g ≤
          20 * (d + 2) * P * (M * C) := by
        have h1 : 2 * d + 7 + 5 * (d + 2) * P ≤ 10 * (d + 2) * P := by
          have : 2 * d + 7 ≤ 5 * (d + 2) := by omega
          have : 2 * d + 7 ≤ 5 * (d + 2) * P := this.trans (Nat.le_mul_of_pos_right _ h1P)
          have : 5 * (d + 2) * P + 5 * (d + 2) * P = 10 * (d + 2) * P := by ring
          omega
        have h2 : (2 * d + 7 + 5 * (d + 2) * P) * S_N ≤ 10 * (d + 2) * P * (M * C) :=
          Nat.mul_le_mul h1 (hS_N.trans hC_MC)
        have h3 : (d + 3) * (S_K + 3 * S_N) ≤ 8 * (d + 2) * P * (M * C) := by
          have ha : S_K + 3 * S_N ≤ 4 * (M * C) := by
            have := Nat.mul_le_mul_left 4 hC_MC; omega
          calc (d + 3) * (S_K + 3 * S_N) ≤ (2 * (d + 2)) * (4 * (M * C)) := Nat.mul_le_mul hd3_2 ha
            _ = 8 * (d + 2) * 1 * (M * C) := by ring
            _ ≤ 8 * (d + 2) * P * (M * C) :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h1P)
        have h4 : (d + 3) * S_g ≤ 2 * (d + 2) * P * (M * C) := by
          calc (d + 3) * S_g ≤ (2 * (d + 2)) * (M * C) := Nat.mul_le_mul hd3_2 hS_gM
            _ = 2 * (d + 2) * 1 * (M * C) := by ring
            _ ≤ 2 * (d + 2) * P * (M * C) :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h1P)
        calc _ ≤ 10 * (d + 2) * P * (M * C) + 8 * (d + 2) * P * (M * C) + 2 * (d + 2) * P * (M * C) :=
              Nat.add_le_add (Nat.add_le_add h2 h3) h4
          _ = 20 * (d + 2) * P * (M * C) := by ring
      -- Grand total `≤ 3012 * (d + 2) * P * M * C`, vs `contour / 4 ≥ 256 * M * (d+2)^2 * d^(2*Blast+2)`.
      -- Note `d^Blast ≥ 2^8 = 256`, so `d^(2*Blast+2) ≥ 256 * 4 * P = 1024 * P`, and `(d+2)^2 ≥ 4*(d+2)`.
      have hgrand : (vs.map (rowExp hd Q ε h x w Irec)).sum ≤ 3012 * (d + 2) * P * (M * C) := by
        have h12 : 90 * (d + 2) * (M * C) + 36 * (d + 2) * (M * C) ≤ 126 * (d + 2) * P * (M * C) := by
          calc _ = 126 * (d + 2) * 1 * (M * C) := by ring
            _ ≤ 126 * (d + 2) * P * (M * C) :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h1P)
        have h123 : 17 * (90 * (d + 2) * (M * C) + 36 * (d + 2) * (M * C) + 50 * (d + 2) * P * (M * C)) +
            20 * (d + 2) * P * (M * C) ≤ 3012 * (d + 2) * P * (M * C) := by
          have : 17 * (126 * (d + 2) * P * (M * C) + 50 * (d + 2) * P * (M * C)) +
              20 * (d + 2) * P * (M * C) = 3012 * (d + 2) * P * (M * C) := by ring
          omega
        exact hrow_sum_le.trans ((Nat.add_le_add (Nat.mul_le_mul_left 17 (by omega)) hpart4).trans h123)
      have hcoeff_mega : 3012 * (d + 2) * P * M ≤ D0.contour hd ε / 4 := by
        have hB8 : 8 ≤ K.Blast := (Lblk_ge_eight hd ε).trans (Lblk_le_Blast hd ε)
        have hP256 : 16 * P ≤ d ^ (2 * K.Blast + 2) := by
          have h1 : 16 ≤ d ^ (K.Blast + 2) := by
            calc 16 = 2 ^ 4 := by decide
              _ ≤ d ^ 4 := Nat.pow_le_pow_left hd 4
              _ ≤ d ^ (K.Blast + 2) := Nat.pow_le_pow_right (by omega) (by omega)
          calc 16 * P ≤ d ^ (K.Blast + 2) * d ^ K.Blast := Nat.mul_le_mul_right P h1
            _ = d ^ (2 * K.Blast + 2) := by rw [← pow_add]; congr 1; omega
        have hd2_4 : 4 * (d + 2) ≤ (d + 2) ^ 2 := by
          rw [sq]; exact Nat.mul_le_mul_right (d + 2) (by omega)
        calc 3012 * (d + 2) * P * M
            ≤ 16384 * (d + 2) * P * M := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))
          _ = 256 * M * (4 * (d + 2)) * (16 * P) := by ring
          _ ≤ 256 * M * (d + 2) ^ 2 * d ^ (2 * K.Blast + 2) :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ hd2_4) hP256
          _ ≤ D0.contour hd ε / 4 := contour_div4_mega hd Q ε h
      calc (vs.map (rowExp hd Q ε h x w Irec)).sum
          ≤ (3012 * (d + 2) * P * M) * C := by rw [mul_assoc]; exact hgrand
        _ ≤ (D0.contour hd ε / 4) * C := Nat.mul_le_mul_right C hcoeff_mega
    -- Assemble `RowBudget` with `f q := A ^ rowExp hd Q ε h x w Irec q`.
    have hA1 : (1 : ℝ) ≤ A := one_le_base hd ε h
    refine ⟨fun q => A ^ rowExp hd Q ε h x w Irec q, ?_, fun q hq => ?_⟩
    · change ((D4.rows Irec).map fun q => A ^ rowExp hd Q ε h x w Irec q).prod ≤
        Budget.allowance hd ε h ^ Ipart.cost
      rw [hrows_eq, list_prod_pow, allowance_eq, ← pow_mul]
      exact pow_le_pow_right₀ hA1 hsum_budget
    · change q ∈ D4.rows Irec at hq
      rw [hrows_eq] at hq
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hq
      exact ⟨pow_nonneg (base_pos hd ε h).le _,
        rowExp_gives_estimate hd Q ε h p x w hw η Irec (vs[i]'hi) (hvs_good i hi).2 hb⟩
  · contradiction

/-- Unconditional `Budget.Rows` proof at Revision 5. -/
theorem rows (hr : 1 ≤ p.R) : Budget.Rows hd Q ε h p x :=
  rows_of_bump_bounds hd Q ε h p x hr (variationBumpBounds hd Q ε h)

end RecordedRows

end CritFPTAS.CA1V2J.P25.altAgy.RowsZ4
end
