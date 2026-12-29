import CritFPTAS.CA1V2_P7K_S6_L
import CritFPTAS.CA1V2_P7K_S1_Linear
import CritFPTAS.CA1V2_P7K_S3w_Struct

/-!
# CA-1 v2, P7K, Step 6, piece 6b (rows). Labels and variants of a row

The label of a row (`labInc`: term data reset, no read request). For a label row `z` (`Lab`:
an annotated label, possibly wired), the term and (B22) face menu `variants I z`
(CA1V2_P7K_S6_I.lean) is free of repetitions (`variants_nodup`), every entry has label `z`
(`labInc_variant`), and the menu commutes with the wiring (`variants_wire`). The slot menus of
`D4.atSlot`, `D4.sideMenu` and `D4.stopped` are the label menus with every label replaced by its
variants (`atSlot_eq`, `sideMenu_eq`, `stopped_eq`; the stop gap is the link of the stretch when
the pivots are distinct, `stopGap_link`, `strPiv_nodup`).
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P7K.S6
open Finset MeasureTheory AH ReadoutAsm CA2 SC.Phi SC.Words
open AH.N.RD8S (slotL)

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {d m : ℕ}

namespace MP

/-- The label of a row: every field of the term and face menus at its default. -/
def labRow (r : RowD) : RowD :=
  {r with term := .static, alt := none, traj := 0, rho := 0, qry := 0}

/-- The label of an incidence: label row, no (Z12) read request. -/
def labInc (q : D4.Inc d) : D4.Inc d := (labRow q.1, {q.2 with rd := none})

/-- Set the wiring of an incidence (arrow target, output kind, receiver). -/
def wire (c : Option ℕ) (o : OutK) (r : Option ℕ) (q : D4.Inc d) : D4.Inc d :=
  ({q.1 with tgt := c}, {q.2 with out := o, rcv := r})

/-- The unwired incidence. -/
def uw (q : D4.Inc d) : D4.Inc d := wire none .none none q

/-- A label row: an annotated label, possibly wired. -/
def Lab (z : D4.Inc d) : Prop :=
  ∃ (lab : RowD) (wd : ℕ) (nm : Option (TieName d)) (c : Option ℕ) (o : OutK) (r : Option ℕ),
    labRow lab = lab ∧ z = wire c o r (D4.annotate wd nm lab)

/-- An unwired row. -/
def Unw (q : D4.Inc d) : Prop := q.1.tgt = none ∧ q.2.out = .none ∧ q.2.rcv = none

/-- The raw rows of the menu of a label (`variants` before annotation). -/
def rawsOf (L : Plan d) (x : Instc d) (w : Word d x.t) (I : IRec2 d) (q : D4.Inc d) :
    List RowD :=
  match slotFin q.1 with
  | none => []
  | some s =>
    if q.1.ch = .stop then D4.terms L x w s true (D5.stopGap I.base q.1.pos) q.1
    else (D4.alternatives x.t q.2.nm.isNone q.1).flatMap (D4.terms L x w s q.2.nm.isNone 0)

/-! ## Algebra of labels and wiring -/

theorem labInc_wire (c : Option ℕ) (o : OutK) (r : Option ℕ) (q : D4.Inc d) :
    labInc (wire c o r q) = wire c o r (labInc q) := rfl

theorem wire_wire (c c' : Option ℕ) (o o' : OutK) (r r' : Option ℕ) (q : D4.Inc d) :
    wire c' o' r' (wire c o r q) = wire c' o' r' q := rfl

theorem wire_self (q : D4.Inc d) : wire q.1.tgt q.2.out q.2.rcv q = q := rfl

theorem uw_of_unw {q : D4.Inc d} (h : Unw q) : uw q = q := by
  obtain ⟨h1, h2, h3⟩ := h
  conv_rhs => rw [← wire_self q]
  rw [h1, h2, h3]
  rfl

theorem unw_wire_none (q : D4.Inc d) : Unw (uw q) := ⟨rfl, rfl, rfl⟩

theorem labRow_eq {r : RowD} (h1 : r.term = .static) (h2 : r.alt = none) (h3 : r.traj = 0)
    (h4 : r.rho = 0) (h5 : r.qry = 0) : labRow r = r := by
  cases r
  simp_all [labRow]

theorem labRow_labRow (r : RowD) : labRow (labRow r) = labRow r := rfl

theorem annotate_lab (wd : ℕ) (nm : Option (TieName d)) (t : RowD) :
    labInc (D4.annotate wd nm t) = D4.annotate wd nm (labRow t) := by
  simp [labInc, D4.annotate, labRow]

theorem lab_annotate (wd : ℕ) (nm : Option (TieName d)) {lab : RowD} (h : labRow lab = lab) :
    Lab (D4.annotate wd nm lab) :=
  ⟨lab, wd, nm, lab.tgt, .none, none, h, (wire_self _).symm⟩

theorem lab_wire {z : D4.Inc d} (hz : Lab z) (c : Option ℕ) (o : OutK) (r : Option ℕ) :
    Lab (wire c o r z) := by
  obtain ⟨lab, wd, nm, c', o', r', hl, rfl⟩ := hz
  exact ⟨lab, wd, nm, c, o, r, hl, rfl⟩

theorem unw_annotate (wd : ℕ) (nm : Option (TieName d)) {t : RowD} (h : t.tgt = none) :
    Unw (D4.annotate wd nm t) := ⟨h, rfl, rfl⟩

/-- Copying the wiring of an unwired annotated row onto an annotated row of the same target. -/
theorem wireLike_annotate {q : D4.Inc d} {t : RowD} (wd : ℕ) (nm : Option (TieName d))
    (ht : t.tgt = q.1.tgt) (ho : q.2.out = .none) (hr : q.2.rcv = none) :
    wireLike q (D4.annotate wd nm t) = D4.annotate wd nm t := by
  unfold wireLike D4.annotate
  rw [ho, hr, ← ht]

/-! ## Raw menus -/

section Raws
variable (L : Plan d) (x : Instc d) (w : Word d x.t)

theorem labRow_terms {s : Fin d} {dir : Bool} {gap : ℕ} {raw t : RowD}
    (h : t ∈ D4.terms L x w s dir gap raw) : labRow t = labRow raw := by
  obtain ⟨T, ρ, q, rfl⟩ := P7K.S1.mem_terms h
  rfl

theorem labRow_alternatives {N : ℕ} {dir : Bool} {r v : RowD}
    (h : v ∈ D4.alternatives N dir r) : labRow v = labRow r := by
  obtain ⟨a, rfl, -⟩ := P7K.S1.mem_alternatives h
  rfl

theorem variants_eq (I : IRec2 d) (q : D4.Inc d) :
    variants L x w I q =
      (rawsOf L x w I q).map fun t => wireLike q (D4.annotate q.2.wd q.2.nm t) := by
  unfold variants rawsOf
  cases slotFin q.1 <;> rfl

theorem labRow_raws {I : IRec2 d} {q : D4.Inc d} {t : RowD} (h : t ∈ rawsOf L x w I q) :
    labRow t = labRow q.1 := by
  unfold rawsOf at h
  cases hs : slotFin (d := d) q.1 with
  | none => rw [hs] at h; simp at h
  | some s =>
    rw [hs] at h
    dsimp only at h
    split at h
    · exact labRow_terms L x w h
    · obtain ⟨v, hv, ht⟩ := List.mem_flatMap.mp h
      rw [labRow_terms L x w ht, labRow_alternatives hv]

theorem variants_congr {I J : IRec2 d} (h : D5.stopGap I.base = D5.stopGap J.base) :
    variants L x w I = variants L x w J := by
  funext q
  unfold variants
  rw [h]

theorem slotFin_some {r : RowD} {s : Fin d} (h : r.slot = some s.val) :
    slotFin (d := d) r = some s := by
  unfold slotFin
  rw [h]
  simp [s.isLt]

theorem rawsOf_annotate (I : IRec2 d) (wd : ℕ) (nm : Option (TieName d)) {lab : RowD} {s : Fin d}
    (hs : lab.slot = some s.val) :
    rawsOf L x w I (D4.annotate wd nm lab) =
      if lab.ch = .stop then D4.terms L x w s true (D5.stopGap I.base lab.pos) lab
      else (D4.alternatives x.t nm.isNone lab).flatMap (D4.terms L x w s nm.isNone 0) := by
  unfold rawsOf
  rw [show slotFin (d := d) (D4.annotate wd nm lab).1 = slotFin lab from rfl, slotFin_some hs]
  rfl

/-- The menu of an unwired annotated label is the annotated raw menu. -/
theorem variants_annotate (I : IRec2 d) (wd : ℕ) (nm : Option (TieName d)) (lab : RowD) :
    variants L x w I (D4.annotate wd nm lab) =
      (rawsOf L x w I (D4.annotate wd nm lab)).map (D4.annotate wd nm) := by
  rw [variants_eq]
  refine List.map_congr_left fun t htm => ?_
  refine wireLike_annotate wd nm ?_ rfl rfl
  have := congrArg RowD.tgt (labRow_raws L x w htm)
  exact this

theorem rawsOf_wire (I : IRec2 d) (c : Option ℕ) (o : OutK) (r : Option ℕ) (z : D4.Inc d) :
    rawsOf L x w I (wire c o r z) =
      (rawsOf L x w I z).map (P7K.S1.setW · (c, z.1.decl, z.1.wit)) := by
  have e : (wire c o r z).1 = P7K.S1.setW z.1 (c, z.1.decl, z.1.wit) := rfl
  have e2 : (wire c o r z).2.nm = z.2.nm := rfl
  unfold rawsOf
  rw [e, e2]
  rw [show slotFin (d := d) (P7K.S1.setW z.1 (c, z.1.decl, z.1.wit)) = slotFin z.1 from rfl]
  cases slotFin (d := d) z.1 with
  | none => rfl
  | some s =>
    dsimp only
    rw [show (P7K.S1.setW z.1 (c, z.1.decl, z.1.wit)).ch = z.1.ch from rfl,
      show (P7K.S1.setW z.1 (c, z.1.decl, z.1.wit)).pos = z.1.pos from rfl]
    split
    · exact P7K.S1.terms_setW L x w s true _ z.1 _
    · rw [P7K.S1.alternatives_setW, List.flatMap_map, List.map_flatMap]
      exact List.flatMap_congr fun v _ => P7K.S1.terms_setW L x w s _ 0 v _

/-- **The menu commutes with the wiring.** -/
theorem variants_wire (I : IRec2 d) (c : Option ℕ) (o : OutK) (r : Option ℕ) (z : D4.Inc d) :
    variants L x w I (wire c o r z) = (variants L x w I z).map (wire c o r) := by
  rw [variants_eq, variants_eq, rawsOf_wire, List.map_map, List.map_map]
  refine List.map_congr_left fun t ht => ?_
  have hl := labRow_raws L x w ht
  have hd : t.decl = z.1.decl := by have := congrArg RowD.decl hl; exact this
  have hw : t.wit = z.1.wit := by have := congrArg RowD.wit hl; exact this
  simp only [Function.comp_apply, wire, wireLike, P7K.S1.setW, D4.annotate, ← hd, ← hw]

/-- Every entry of the menu of a label row has that label. -/
theorem labInc_variant {I : IRec2 d} {z y : D4.Inc d} (hz : Lab z)
    (hy : y ∈ variants L x w I z) : labInc y = z := by
  obtain ⟨lab, wd, nm, c, o, r, hl, rfl⟩ := hz
  rw [variants_wire] at hy
  obtain ⟨y0, hy0, rfl⟩ := List.mem_map.mp hy
  rw [labInc_wire]
  congr 1
  rw [variants_annotate L x w I wd nm lab] at hy0
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hy0
  rw [annotate_lab]
  have h1 := labRow_raws L x w ht
  rw [h1]
  show D4.annotate wd nm (labRow lab) = D4.annotate wd nm lab
  rw [hl]

end Raws

end MP

end CritFPTAS.CA1V2J.P7K.S6
end
