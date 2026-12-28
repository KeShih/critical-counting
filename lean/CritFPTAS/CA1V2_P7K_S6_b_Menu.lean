import CritFPTAS.CA1V2_P7K_S6_b_Row

/-!
# CA-1 v2, P7K, Step 6, piece 6b (menus). The slot menus are label menus times variants

`D4.atSlot`, `D4.sideMenu` and `D4.stopped` are the label-level menus `atSlotL`, `sideMenuL`,
`stoppedL` (CA1V2_P7K_S6_I.lean) with every label replaced by its list of variants
(`atSlot_eq`, `sideMenu_eq`, `stopped_eq`). For a stop link the gap of `D4.stopped` is the gap
`D5.stopGap` recovered by `variants`, as soon as the pivots of the stretch are distinct
(`stopGap_link`); on the blocks of a residual grouping they are (`strPiv_nodup`). The variants of
a label are free of repetitions (`variants_nodup`).
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P7K.S6
open Finset MeasureTheory AH ReadoutAsm CA2 SC.Phi SC.Words
open AH.N.RD8S (slotL)

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {d m : ℕ}

namespace MP

section Menus
variable (L : Plan d) (x : Instc d) (w : Word d x.t)

theorem labelsAt_props {i : ℕ} {s : Fin d} {lab : RowD} (h : lab ∈ labelsAt x w i s) :
    labRow lab = lab ∧ lab.slot = some s.val ∧ lab.ch ≠ .stop ∧ lab.tgt = none := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := labelsAt_label x w i s lab h
  have hp := P7K.S1.label_props (x := x) (w := w) (i := i) (s := s) (ℓ := lab) h
  refine ⟨labRow_eq h1 h2 h3 h4 h5, hp.2.2.2.2.1, h6, ?_⟩
  have := hp.2.2.2.2.2.2
  simp only [P7K.S1.wf, Prod.mk.injEq] at this
  exact this.1

/-- **The slot menu is the label menu with its variants.** -/
theorem atSlot_eq (I : IRec2 d) (wd i : ℕ) (name : Option (TieName d)) (s : Fin d) :
    D4.atSlot L x w wd i name s = (atSlotL x w wd i name s).flatMap (variants L x w I) := by
  unfold D4.atSlot atSlotL
  dsimp only
  rw [List.flatMap_map, List.flatMap_assoc, List.map_flatMap]
  refine List.flatMap_congr fun lab hlab => ?_
  obtain ⟨-, hs, hc, -⟩ := labelsAt_props x w hlab
  rw [variants_annotate, rawsOf_annotate L x w I wd name hs, if_neg hc]

theorem sideMenu_eq (I : IRec2 d) (h : Replay d x.t) (u : WWord d) (role : Role) (a : Side d) :
    D4.sideMenu L x w h u role a = (sideMenuL x w h u role a).flatMap (variants L x w I) := by
  unfold D4.sideMenu sideMenuL
  by_cases hi : a.piv < x.t
  · rw [dif_pos hi, dif_pos hi]
    dsimp only
    rw [List.flatMap_assoc]
    exact List.flatMap_congr fun l _ => atSlot_eq L x w I _ _ _ _
  · rw [dif_neg hi, dif_neg hi]
    rfl

/-- **A stop link is its label with its variants**, when the recovered gap is the link. -/
theorem stopped_eq (I : IRec2 d) (ij : D4.Span) (hg : D5.stopGap I.base ij.1 = ij.2 - ij.1) :
    D4.stopped L x w ij = (stoppedL x w ij).flatMap (variants L x w I) := by
  unfold D4.stopped stoppedL
  dsimp only
  by_cases hi : ij.1 < x.t
  · rw [dif_pos hi, dif_pos hi, List.flatMap_singleton, variants_annotate,
      rawsOf_annotate L x w I ij.1 none (s := slotL (letterAt w ⟨ij.1, hi⟩)) rfl, ← hg]
    rfl
  · rw [dif_neg hi, dif_neg hi]
    rfl

theorem stoppedL_props {ij : D4.Span} {z : D4.Inc d} (hz : z ∈ stoppedL x w ij) :
    Lab z ∧ Unw z := by
  unfold stoppedL at hz
  split at hz
  · rw [List.mem_singleton.mp hz]
    exact ⟨lab_annotate _ _ rfl, unw_annotate _ _ rfl⟩
  · simp at hz

theorem atSlotL_props {wd i : ℕ} {name : Option (TieName d)} {s : Fin d} {z : D4.Inc d}
    (hz : z ∈ atSlotL x w wd i name s) : Lab z ∧ Unw z := by
  obtain ⟨lab, hlab, rfl⟩ := List.mem_map.mp hz
  obtain ⟨hl, -, -, ht⟩ := labelsAt_props x w hlab
  exact ⟨lab_annotate _ _ hl, unw_annotate _ _ ht⟩

theorem sideMenuL_props {h : Replay d x.t} {u : WWord d} {role : Role} {a : Side d}
    {z : D4.Inc d} (hz : z ∈ sideMenuL x w h u role a) : Lab z ∧ Unw z := by
  unfold sideMenuL at hz
  split at hz
  · obtain ⟨l, -, hz⟩ := List.mem_flatMap.mp hz
    exact atSlotL_props x w hz
  · simp at hz

/-! ## Repetitions -/

theorem alt_terms_nodup (s : Fin d) (dir : Bool) {r : RowD} (hr : labRow r = r) :
    ((D4.alternatives x.t dir r).flatMap (D4.terms L x w s dir 0)).Nodup := by
  have he : P7K.S1.rowMenu L x w s dir r =
      (D4.alternatives x.t dir r).flatMap (D4.terms L x w s dir 0) := by
    unfold P7K.S1.rowMenu
    have : P7K.S1.er r = {r with traj := legsEdgeCount r} := by
      rw [← hr]
      rfl
    rw [this, P7K.S1.alternatives_traj, List.flatMap_map]
    exact List.flatMap_congr fun v _ => P7K.S1.terms_traj L x w s dir 0 v _
  rw [← he]
  exact P7K.S1.rowMenu_nodup s dir r

theorem rawsOf_nodup (I : IRec2 d) {z : D4.Inc d} (hz : labRow z.1 = z.1) :
    (rawsOf L x w I z).Nodup := by
  unfold rawsOf
  cases slotFin (d := d) z.1 with
  | none => exact List.nodup_nil
  | some s =>
    dsimp only
    split
    · have ht : z.1.term = .static := by rw [← hz]; rfl
      exact P7K.S1.terms_nodup s true _ z.1 ht
    · exact alt_terms_nodup L x w s _ hz

/-- **The variants of a label row have no repeats.** -/
theorem variants_nodup (I : IRec2 d) {z : D4.Inc d} (hz : Lab z) :
    (variants L x w I z).Nodup := by
  obtain ⟨lab, wd, nm, c, o, r, hl, rfl⟩ := hz
  rw [variants_wire, variants_annotate]
  rw [List.map_map]
  refine List.Nodup.map_on ?_ (rawsOf_nodup L x w I (z := D4.annotate wd nm lab) hl)
  intro t ht t' ht' he
  have h1 := congrArg (fun q : D4.Inc d => q.1) he
  have e1 := labRow_raws L x w ht
  have e2 := labRow_raws L x w ht'
  have htg : t.tgt = t'.tgt := by
    have a1 := congrArg RowD.tgt e1
    have a2 := congrArg RowD.tgt e2
    exact a1.trans a2.symm
  simp only [Function.comp_apply, wire, D4.annotate] at h1
  cases t
  cases t'
  simp only [RowD.mk.injEq] at h1 htg ⊢
  tauto

/-! ## Wiring and labels of variants -/

theorem wiring_variant (I : IRec2 d) {z y : D4.Inc d} (hy : y ∈ variants L x w I z) :
    y.1.tgt = z.1.tgt ∧ y.2.out = z.2.out ∧ y.2.rcv = z.2.rcv := by
  rw [variants_eq] at hy
  obtain ⟨t, -, rfl⟩ := List.mem_map.mp hy
  exact ⟨rfl, rfl, rfl⟩

theorem unw_variant (I : IRec2 d) {z y : D4.Inc d} (hz : Unw z) (hy : y ∈ variants L x w I z) :
    Unw y := by
  obtain ⟨h1, h2, h3⟩ := wiring_variant L x w I hy
  exact ⟨h1.trans hz.1, h2.trans hz.2.1, h3.trans hz.2.2⟩

/-- A variant of a wired label is a wired variant. -/
theorem mem_variants_wire (I : IRec2 d) {c : Option ℕ} {o : OutK} {r : Option ℕ} {z y : D4.Inc d}
    (hy : y ∈ variants L x w I (wire c o r z)) : ∃ y0 ∈ variants L x w I z, y = wire c o r y0 := by
  rw [variants_wire] at hy
  obtain ⟨y0, hy0, rfl⟩ := List.mem_map.mp hy
  exact ⟨y0, hy0, rfl⟩

end Menus

/-! ## The stop gap of a link -/

theorem find?_fst {l : List (ℕ × ℕ)} (hnd : (l.map Prod.fst).Nodup) {a : ℕ × ℕ} (ha : a ∈ l) :
    l.find? (fun b => b.1 == a.1) = some a := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    rw [List.find?_cons]
    by_cases hb : b.1 = a.1
    · rw [show (b.1 == a.1) = true from by simpa using hb]
      rcases List.mem_cons.mp ha with rfl | ha'
      · rfl
      · exact absurd (hb ▸ List.mem_map_of_mem (f := Prod.fst) ha') hnd.1
    · rw [show (b.1 == a.1) = false from by simpa using hb]
      rcases List.mem_cons.mp ha with rfl | ha'
      · exact absurd rfl hb
      · exact ih hnd.2 ha'

/-- With distinct pivots, `D5.stopGap` recovers the gap of every link of the stretch. -/
theorem stopGap_link {I : IRec d} (hnd : I.strPiv.Nodup) {ij : ℕ × ℕ}
    (hij : ij ∈ I.strPiv.zip (I.strPiv.tail ++ [I.tmark])) : D5.stopGap I ij.1 = ij.2 - ij.1 := by
  unfold D5.stopGap
  have hl : I.strPiv.length ≤ (I.strPiv.tail ++ [I.tmark]).length := by
    simp only [List.length_append, List.length_tail, List.length_singleton]
    omega
  have hm : ((I.strPiv.zip (I.strPiv.tail ++ [I.tmark])).map Prod.fst).Nodup := by
    rw [List.map_fst_zip hl]
    exact hnd
  dsimp only
  rw [find?_fst hm hij]
  rfl

/-- The pivots of the stretch of a block of a residual grouping are distinct. -/
theorem strPiv_nodup {L : Plan d} {p : Par} {x : Instc d} {r : Replay d x.t} {b : D4.Block d}
    (hb : P7K.S3w.BlockOK L.block.g x.t b) (s : Fin d) :
    (D4.skeleton p.R (D4.restrictTo L.block.g p.R r b) s).strPiv.Nodup := by
  have hstr := P7K.S3w.restrict_stretch L.block.g p.R r b
  have hsp : (D4.skeleton p.R (D4.restrictTo L.block.g p.R r b) s).strPiv =
      b.stretch.map (fun v => v.st.cdPiv.getD 0) := by
    change (D4.stretch _).map _ = _
    rw [hstr]
  rw [hsp]
  have hwork : b.work = b.stretch.map Item.wd ++ [b.terminal] := rfl
  have hgap := hb.gap
  rw [hwork, List.pairwise_append] at hgap
  have hsw : b.stretch.Pairwise (fun v v' => v.e + L.block.g < v'.s) :=
    List.pairwise_map.mp hgap.1
  have hmemw : ∀ v ∈ b.stretch, Item.wd v ∈ b.work := fun v hv => by
    rw [hwork]
    exact List.mem_append_left _ (List.mem_map.mpr ⟨v, hv, rfl⟩)
  have hsv : ∀ v ∈ b.stretch, ∃ i, v.st = .CD i ∧ v.s ≤ i ∧ i ≤ v.e := by
    intro v hv
    obtain ⟨i, hi⟩ := hb.stretchCD v hv
    have hp := (hb.words v (hmemw v hv)).2
    unfold WWord.StPos at hp
    rw [hi] at hp
    exact ⟨i, hi, hp.1, hp.2⟩
  have hsorted : (b.stretch.map (fun v => v.st.cdPiv.getD 0)).Pairwise (· < ·) := by
    rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ hsw
    intro v v' hv hv' hvv
    obtain ⟨i, hi, h1, h2⟩ := hsv v hv
    obtain ⟨i', hi', h1', h2'⟩ := hsv v' hv'
    simp only [hi, hi', WSt.cdPiv, Option.getD_some]
    omega
  exact hsorted.nodup

end MP

end CritFPTAS.CA1V2J.P7K.S6
end
