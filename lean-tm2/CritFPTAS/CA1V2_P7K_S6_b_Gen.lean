import CritFPTAS.CA1V2_P7K_S6_b_Frame

/-!
# CA-1 v2, P7K, Step 6, piece 6b (wirings). Wired frame tuples and their labels

`decoratePre` and `decorateL` are the placements (`place`) of their wired frame tuples
(`genList`, `genListL`; membership `Gen`, `GenL`). Labelling every row (`labF`) maps a wired
tuple of `decoratePre` to one of `decorateL`, each wired row being a variant of its label
(`gen_lab`); replacing the rows of a wired label tuple by variants (`rebW`) gives a wired tuple of
`decoratePre` (`gen_lift`); the two operations are inverse (`rebW_lab`, `lab_rebW`), and `place`
is injective on wired tuples (`place_inj`).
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

theorem forall₂_trans' {α β γ : Type} {R : α → β → Prop} {S : β → γ → Prop} {T : α → γ → Prop}
    (H : ∀ a b c, R a b → S b c → T a c) {xs : List α} {ys : List β} {zs : List γ}
    (h1 : List.Forall₂ R xs ys) (h2 : List.Forall₂ S ys zs) : List.Forall₂ T xs zs := by
  induction h1 generalizing zs with
  | nil => cases h2; exact .nil
  | cons hab _ ih =>
    cases h2 with
    | cons hbc h2' => exact .cons (H _ _ _ hab hbc) (ih h2')

theorem forall₂_imp_mem {α β : Type} {R S : α → β → Prop} {xs : List α} {ys : List β}
    (h : List.Forall₂ R xs ys) (H : ∀ a ∈ xs, ∀ b ∈ ys, R a b → S a b) : List.Forall₂ S xs ys := by
  induction h with
  | nil => exact .nil
  | cons hab _ ih =>
    exact .cons (H _ List.mem_cons_self _ List.mem_cons_self hab)
      (ih fun a ha b hb => H a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))

theorem filterMap_ite {α β : Type} (l : List α) (P : α → Prop) [DecidablePred P] (g : α → β) :
    (l.filterMap fun a => if P a then some (g a) else none) = (l.filter fun a => decide (P a)).map g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases h : P a
    · simp [h, ih]
    · simp [h, ih]

/-! ## Wired tuples -/

/-- All rows of a list of frames. -/
def rsOf {t : ℕ} (fs : List (D4.Frame d t)) : List (D4.Inc d) := fs.flatMap fun F => D4.rows F.recd

/-- Replace the rows of each frame by a given list. -/
def rebW {t : ℕ} (WL : List (D4.Frame d t)) (tt : List (List (D4.Inc d))) : List (D4.Frame d t) :=
  List.zipWith (fun F ys => (⟨F.hist, D4.project F.recd.base ys⟩ : D4.Frame d t)) WL tt

/-- The frame with its matrix sign removed (inverse of `D4.emit` on frames). -/
def unemit {t : ℕ} (P : Part d t) : D4.Frame d t :=
  ⟨P.hist, ⟨{P.recd.base with sgn := P.hist.src.sign}, P.recd.rx⟩⟩

section Gen
variable (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)

/-- The wired frame tuples of `decoratePre`. -/
def Gen (hs : List (Replay d x.t)) (W : List (D4.Frame d x.t)) : Prop :=
  ∃ fs, List.Forall₂ (fun h F => F ∈ D4.frames L p x w h) hs fs ∧
    List.Forall₂ (fun F W => W ∈ wirePre x (rsOf fs) F) fs W ∧ D4.cyclesOK (D4.matrix W)

/-- The wired frame tuples of `decorateL`. -/
def GenL (hs : List (Replay d x.t)) (W : List (D4.Frame d x.t)) : Prop :=
  ∃ fs, List.Forall₂ (fun h F => F ∈ framesL p x w h) hs fs ∧
    List.Forall₂ (fun F W => W ∈ wirePre x (rsOf fs) F) fs W ∧ D4.cyclesOK (D4.matrix W)

/-- The placement of a wired frame tuple. -/
def place (W : List (D4.Frame d x.t)) : List (Part d x.t) := W.map (D4.emit L x w (D4.matrix W))

open Classical in
/-- The wired frame tuples of `decoratePre`, as generated. -/
def genList (hs : List (Replay d x.t)) : List (List (D4.Frame d x.t)) :=
  (D4.product (hs.map (D4.frames L p x w))).flatMap fun fs =>
    (D4.product (fs.map (wirePre x (rsOf fs)))).filter fun W => decide (D4.cyclesOK (D4.matrix W))

open Classical in
/-- The wired frame tuples of `decorateL`, as generated. -/
def genListL (hs : List (Replay d x.t)) : List (List (D4.Frame d x.t)) :=
  (D4.product (hs.map (framesL p x w))).flatMap fun fs =>
    (D4.product (fs.map (wirePre x (rsOf fs)))).filter fun W => decide (D4.cyclesOK (D4.matrix W))

theorem decoratePre_eq (hs : List (Replay d x.t)) :
    decoratePre L p x w hs = (genList L p x w hs).map (place L x w) := by
  classical
  unfold decoratePre genList
  rw [List.map_flatMap]
  refine List.flatMap_congr fun fs _ => ?_
  exact filterMap_ite _ _ _

theorem decorateL_eq (hs : List (Replay d x.t)) :
    decorateL L p x w hs = (genListL p x w hs).map (place L x w) := by
  classical
  unfold decorateL genListL
  rw [List.map_flatMap]
  refine List.flatMap_congr fun fs _ => ?_
  exact filterMap_ite _ _ _

theorem mem_genList {hs : List (Replay d x.t)} {W : List (D4.Frame d x.t)} :
    W ∈ genList L p x w hs ↔ Gen L p x w hs W := by
  classical
  unfold genList Gen
  simp only [List.mem_flatMap, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨fs, hfs, hW, hc⟩
    exact ⟨fs, mem_product_map.mp hfs, mem_product_map.mp hW, hc⟩
  · rintro ⟨fs, hfs, hW, hc⟩
    exact ⟨fs, mem_product_map.mpr hfs, mem_product_map.mpr hW, hc⟩

theorem mem_genListL {hs : List (Replay d x.t)} {W : List (D4.Frame d x.t)} :
    W ∈ genListL p x w hs ↔ GenL p x w hs W := by
  classical
  unfold genListL GenL
  simp only [List.mem_flatMap, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨fs, hfs, hW, hc⟩
    exact ⟨fs, mem_product_map.mp hfs, mem_product_map.mp hW, hc⟩
  · rintro ⟨fs, hfs, hW, hc⟩
    exact ⟨fs, mem_product_map.mpr hfs, mem_product_map.mpr hW, hc⟩

end Gen

/-! ## Wiring of one frame -/

section Wire
variable (L : Plan d) (x : Instc d) (w : Word d x.t)

theorem mem_wirePre {rs : List (D4.Inc d)} {F W : D4.Frame d x.t} :
    W ∈ wirePre x rs F ↔ ∃ qs, List.Forall₂ (fun q q' => q' ∈ arrowsPre rs q) (D4.rows F.recd) qs ∧
      W = {F with recd := D4.project F.recd.base qs} := by
  unfold wirePre
  rw [List.mem_map]
  constructor
  · rintro ⟨qs, hq, rfl⟩
    exact ⟨qs, mem_product_map.mp hq, rfl⟩
  · rintro ⟨qs, hq, rfl⟩
    exact ⟨qs, mem_product_map.mpr hq, rfl⟩

theorem arrowsPre_lab {rs : List (D4.Inc d)} {q q' : D4.Inc d} (h : q' ∈ arrowsPre rs q) :
    labInc q' ∈ arrowsPre (rs.map labInc) (labInc q) := by
  unfold arrowsPre at h ⊢
  rw [show (labInc q).1.ch = q.1.ch from rfl]
  split at h
  · rename_i hc
    rw [if_pos hc]
    obtain ⟨y, hy, hm⟩ := List.mem_filterMap.mp h
    refine List.mem_filterMap.mpr ⟨labInc y, List.mem_map_of_mem hy, ?_⟩
    obtain ⟨a, e, a', b, h1, h2, h3, h4, rfl⟩ := P7K.S1.matchInput_some.mp hm
    exact P7K.S1.matchInput_some.mpr ⟨a, e, a', b, h1, h2, h3, h4, rfl⟩
  · rename_i hc
    rw [if_neg hc, List.mem_singleton.mp h]
    exact List.mem_singleton_self _

/-- A wired row is a wired label: `z' = wire c o r z`. -/
theorem arrowsPre_wire {rs : List (D4.Inc d)} {z z' : D4.Inc d} (h : z' ∈ arrowsPre rs z) :
    ∃ c o r, z' = wire c o r z := by
  unfold arrowsPre at h
  split at h
  · obtain ⟨y, -, hm⟩ := List.mem_filterMap.mp h
    obtain ⟨a, e, a', b, -, -, -, -, rfl⟩ := P7K.S1.matchInput_some.mp hm
    exact ⟨_, _, _, rfl⟩
  · rw [List.mem_singleton.mp h]
    exact ⟨_, _, _, (wire_self z).symm⟩

theorem arrowsPre_variant (I : IRec2 d) {rs : List (D4.Inc d)} {q q' : D4.Inc d}
    (h : q' ∈ arrowsPre rs q) (hv : q ∈ variants L x w I (labInc q)) (hl : Lab (labInc q)) :
    q' ∈ variants L x w I (labInc q') ∧ Lab (labInc q') := by
  obtain ⟨c, o, r, rfl⟩ := arrowsPre_wire h
  rw [labInc_wire, variants_wire]
  exact ⟨List.mem_map_of_mem hv, lab_wire hl _ _ _⟩

theorem wirePre_lab {rs : List (D4.Inc d)} {F W : D4.Frame d x.t} (hW : W ∈ wirePre x rs F) :
    labF W ∈ wirePre x (rs.map labInc) (labF F) := by
  obtain ⟨qs, hqs, rfl⟩ := (mem_wirePre x).mp hW
  refine (mem_wirePre x).mpr ⟨qs.map labInc, ?_, ?_⟩
  · rw [rows_labF, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    exact hqs.imp fun q q' h => arrowsPre_lab h
  · show (⟨F.hist, D4.project (D4.project F.recd.base qs).base
      ((D4.rows (D4.project F.recd.base qs)).map labInc)⟩ : D4.Frame d x.t) = _
    rw [rows_project]
    rfl

theorem wirePre_props {rs : List (D4.Inc d)} {F W : D4.Frame d x.t} (hW : W ∈ wirePre x rs F) :
    W.hist = F.hist ∧ W.recd.base.sgn = F.recd.base.sgn ∧
      W.recd = D4.project W.recd.base (D4.rows W.recd) ∧
      D5.stopGap W.recd.base = D5.stopGap F.recd.base := by
  obtain ⟨qs, hqs, rfl⟩ := (mem_wirePre x).mp hW
  exact ⟨rfl, rfl, (project_rows _ _).symm, rfl⟩

theorem wirePre_variants (I : IRec2 d) {rs : List (D4.Inc d)} {F W : D4.Frame d x.t}
    (hW : W ∈ wirePre x rs F)
    (hv : ∀ y ∈ D4.rows F.recd, y ∈ variants L x w I (labInc y) ∧ Lab (labInc y)) :
    ∀ y ∈ D4.rows W.recd, y ∈ variants L x w I (labInc y) ∧ Lab (labInc y) := by
  obtain ⟨qs, hqs, rfl⟩ := (mem_wirePre x).mp hW
  intro y hy
  change y ∈ D4.rows (D4.project F.recd.base qs) at hy
  rw [rows_project] at hy
  obtain ⟨q, hq, hqy⟩ := forall₂_mem_right hqs hy
  exact arrowsPre_variant L x w I hqy (hv q hq).1 (hv q hq).2

/-- Unwiring a variant of a wired label gives a variant of the label. -/
theorem wired_unwire (I : IRec2 d) {rsL : List (D4.Inc d)} {z z' y : D4.Inc d} (hu : Unw z)
    (hz' : z' ∈ arrowsPre rsL z) (hy : y ∈ variants L x w I z') :
    uw y ∈ variants L x w I z ∧ ∃ c o r, z' = wire c o r z ∧ y = wire c o r (uw y) := by
  obtain ⟨c, o, r, rfl⟩ := arrowsPre_wire hz'
  obtain ⟨y0, hy0, rfl⟩ := mem_variants_wire L x w I hy
  have h0 : uw (wire c o r y0) = y0 := by
    rw [uw, wire_wire]
    exact uw_of_unw (unw_variant L x w I hu hy0)
  rw [h0]
  exact ⟨hy0, c, o, r, rfl, rfl⟩

/-- A variant of a wired label is the wiring of the unwired variant, against the same rows. -/
theorem arrowsPre_lift (I : IRec2 d) {rs rsL : List (D4.Inc d)} {z z' y : D4.Inc d} (hz : Lab z)
    (hu : Unw z) (hz' : z' ∈ arrowsPre rsL z) (hy : y ∈ variants L x w I z')
    (hcorr : ∀ zt ∈ rsL, ∃ yt ∈ rs,
      yt.1.matIO = zt.1.matIO ∧ yt.2.wd = zt.2.wd ∧ yt.2.rid = zt.2.rid) :
    y ∈ arrowsPre rs (uw y) := by
  obtain ⟨hy0, c, o, r, hze, hye⟩ := wired_unwire L x w I hu hz' hy
  have hl : labInc (uw y) = z := labInc_variant L x w hz hy0
  have hch : (uw y).1.ch = z.1.ch := by have := congrArg (fun q : D4.Inc d => q.1.ch) hl; exact this
  have hmi : (uw y).1.matIO = z.1.matIO := by
    have := congrArg (fun q : D4.Inc d => q.1.matIO) hl; exact this
  have hwd : (uw y).2.wd = z.2.wd := by have := congrArg (fun q : D4.Inc d => q.2.wd) hl; exact this
  unfold arrowsPre at hz' ⊢
  rw [hch]
  split at hz'
  · rename_i hc
    rw [if_pos hc]
    obtain ⟨zt, hzt, hm⟩ := List.mem_filterMap.mp hz'
    obtain ⟨yt, hyt, h1, h2, h3⟩ := hcorr zt hzt
    refine List.mem_filterMap.mpr ⟨yt, hyt, ?_⟩
    rw [P7K.S1.matchInput_congr h1 h2 h3]
    obtain ⟨a, e, a', b, e1, e2, e3, e4, e5⟩ := P7K.S1.matchInput_some.mp hm
    rw [hze] at e5
    have hc' : c = some zt.2.wd := by have := congrArg (fun q : D4.Inc d => q.1.tgt) e5; exact this
    have ho' : o = .mat := by have := congrArg (fun q : D4.Inc d => q.2.out) e5; exact this
    have hr' : r = some zt.2.rid := by have := congrArg (fun q : D4.Inc d => q.2.rcv) e5; exact this
    refine P7K.S1.matchInput_some.mpr ⟨a, e, a', b, hmi.trans e1, e2, hwd ▸ e3, e4, ?_⟩
    rw [hye, hc', ho', hr']
    rfl
  · rename_i hc
    rw [if_neg hc]
    rw [List.mem_singleton.mp hz'] at hy
    rw [uw_of_unw (unw_variant L x w I hu hy)]
    exact List.mem_singleton_self _

end Wire

/-! ## Labels of wired tuples -/

section Lab
variable (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)

theorem rsOf_labF {t : ℕ} (fs : List (D4.Frame d t)) : rsOf (fs.map labF) = (rsOf fs).map labInc := by
  unfold rsOf
  rw [List.flatMap_map, List.map_flatMap]
  exact List.flatMap_congr fun F _ => rows_labF F

theorem matrix_labF (W : List (D4.Frame d x.t)) :
    (D4.matrix (W.map labF)).map P7K.S1.mdat = (D4.matrix W).map P7K.S1.mdat := by
  refine P7K.S1.matrix_congr x ?_
  change (rsOf (W.map labF)).map P7K.S1.mdat = (rsOf W).map P7K.S1.mdat
  rw [rsOf_labF, List.map_map]
  rfl

/-- **Labelling a wired tuple of `decoratePre` gives a wired tuple of `decorateL`.** -/
theorem gen_lab {hs : List (Replay d x.t)} (hnd : ∀ h ∈ hs, ∀ s, (D4.skeleton p.R h s).strPiv.Nodup)
    {W : List (D4.Frame d x.t)} (hW : Gen L p x w hs W) :
    GenL p x w hs (W.map labF) ∧
      ∀ F ∈ W, ∀ y ∈ D4.rows F.recd, y ∈ variants L x w F.recd (labInc y) ∧ Lab (labInc y) := by
  obtain ⟨fs, hfs, hwd, hcyc⟩ := hW
  have hfr : ∀ h ∈ hs, ∀ F ∈ fs, F ∈ D4.frames L p x w h →
      labF F ∈ framesL p x w h ∧
        ∀ y ∈ D4.rows F.recd, y ∈ variants L x w F.recd (labInc y) ∧ Lab (labInc y) ∧ Unw y :=
    fun h hh F _ hF => frames_lab L p x w (hnd h hh) hF
  refine ⟨⟨fs.map labF, ?_, ?_, ?_⟩, ?_⟩
  · rw [List.forall₂_map_right_iff]
    exact forall₂_imp_mem hfs fun h hh F hF h' => (hfr h hh F hF h').1
  · rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, rsOf_labF]
    exact hwd.imp fun F W hW => wirePre_lab x hW
  · rw [P7K.S1.cyclesOK_congr (matrix_labF x W)]
    exact hcyc
  · intro F hF y hy
    obtain ⟨F0, hF0, hFW⟩ := forall₂_mem_right hwd hF
    obtain ⟨h, hh, hfh⟩ := forall₂_mem_right hfs hF0
    have hv := (hfr h hh F0 hF0 hfh).2
    have hg := (wirePre_props x hFW).2.2.2
    rw [variants_congr L x w hg]
    exact wirePre_variants L x w F0.recd hFW (fun y hy => ⟨(hv y hy).1, (hv y hy).2.1⟩) y hy

theorem genL_props {hs : List (Replay d x.t)} {W : List (D4.Frame d x.t)} (hW : GenL p x w hs W) :
    ∀ F ∈ W, F.recd.base.sgn = F.hist.src.sign ∧ F.recd = D4.project F.recd.base (D4.rows F.recd) ∧
      ∀ z ∈ D4.rows F.recd, Lab z := by
  obtain ⟨fs, hfs, hwd, -⟩ := hW
  intro F hF
  obtain ⟨F0, hF0, hFW⟩ := forall₂_mem_right hwd hF
  obtain ⟨h, -, hfh⟩ := forall₂_mem_right hfs hF0
  obtain ⟨e1, e2, e3⟩ := framesL_props p x w hfh
  obtain ⟨f1, f2, f3, -⟩ := wirePre_props x hFW
  refine ⟨by rw [f2, e2, f1, e1], f3, fun z hz => ?_⟩
  obtain ⟨qs, hqs, rfl⟩ := (mem_wirePre x).mp hFW
  change z ∈ D4.rows (D4.project F0.recd.base qs) at hz
  rw [rows_project] at hz
  obtain ⟨q, hq, hqz⟩ := forall₂_mem_right hqs hz
  obtain ⟨c, o, r, rfl⟩ := arrowsPre_wire hqz
  exact lab_wire (e3 q hq).1 c o r

theorem gen_props {hs : List (Replay d x.t)} {W : List (D4.Frame d x.t)} (hW : Gen L p x w hs W) :
    ∀ F ∈ W, F.recd.base.sgn = F.hist.src.sign ∧ F.recd = D4.project F.recd.base (D4.rows F.recd) := by
  obtain ⟨fs, hfs, hwd, -⟩ := hW
  intro F hF
  obtain ⟨F0, hF0, hFW⟩ := forall₂_mem_right hwd hF
  obtain ⟨h, -, hfh⟩ := forall₂_mem_right hfs hF0
  obtain ⟨e1, e2, -⟩ := frames_props L p x w hfh
  obtain ⟨f1, f2, f3, -⟩ := wirePre_props x hFW
  exact ⟨by rw [f2, e2, f1, e1], f3⟩

end Lab

/-! ## Rebuilding a wired tuple from variants -/

section Lift
variable (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)

theorem rebW_cons {t : ℕ} (F : D4.Frame d t) (WL : List (D4.Frame d t)) (ys : List (D4.Inc d))
    (tt : List (List (D4.Inc d))) :
    rebW (F :: WL) (ys :: tt) = ⟨F.hist, D4.project F.recd.base ys⟩ :: rebW WL tt := rfl

theorem forall₂_trans_mem {α β γ : Type} {R : α → β → Prop} {S : β → γ → Prop}
    {T : α → γ → Prop} {xs : List α} {ys : List β} {zs : List γ}
    (H : ∀ a ∈ xs, ∀ b c, R a b → S b c → T a c)
    (h1 : List.Forall₂ R xs ys) (h2 : List.Forall₂ S ys zs) : List.Forall₂ T xs zs := by
  induction h1 generalizing zs with
  | nil => cases h2; exact .nil
  | cons hab _ ih =>
    cases h2 with
    | cons hbc h2' =>
      exact .cons (H _ List.mem_cons_self _ _ hab hbc)
        (ih (fun a ha b c => H a (List.mem_cons_of_mem _ ha) b c) h2')

/-- The rows of one wired label frame, replaced by variants: unwired variants of the frame, and
for each variant the label and wired label it comes from. -/
theorem lift_frame_rows {rsL : List (D4.Inc d)} {FL W : D4.Frame d x.t}
    (hlab : ∀ z ∈ D4.rows FL.recd, Lab z ∧ Unw z) (hW : W ∈ wirePre x rsL FL)
    {ys : List (D4.Inc d)}
    (hys : List.Forall₂ (fun z y => y ∈ variants L x w W.recd z) (D4.rows W.recd) ys) :
    List.Forall₂ (fun z y => y ∈ variants L x w FL.recd z) (D4.rows FL.recd) (ys.map uw) ∧
      ∀ y ∈ ys, ∃ z ∈ D4.rows FL.recd, (Lab z ∧ Unw z) ∧
        ∃ z', z' ∈ arrowsPre rsL z ∧ y ∈ variants L x w FL.recd z' := by
  have hg := (wirePre_props x hW).2.2.2
  rw [variants_congr L x w hg] at hys
  obtain ⟨qs, hqs, rfl⟩ := (mem_wirePre x).mp hW
  change List.Forall₂ (fun z y => y ∈ variants L x w FL.recd z)
    (D4.rows (D4.project FL.recd.base qs)) ys at hys
  rw [rows_project] at hys
  refine ⟨?_, ?_⟩
  · rw [List.forall₂_map_right_iff]
    exact forall₂_trans_mem (R := fun z z' => z' ∈ arrowsPre rsL z)
      (S := fun z' y => y ∈ variants L x w FL.recd z') (fun z hz z' y hzz hzy =>
      (wired_unwire L x w FL.recd (hlab z hz).2 hzz hzy).1) hqs hys
  · have h3 : List.Forall₂ (fun z y => (Lab z ∧ Unw z) ∧
        ∃ z', z' ∈ arrowsPre rsL z ∧ y ∈ variants L x w FL.recd z') (D4.rows FL.recd) ys :=
      forall₂_trans_mem (R := fun z z' => z' ∈ arrowsPre rsL z)
        (S := fun z' y => y ∈ variants L x w FL.recd z')
        (fun z hz z' y hzz hzy => ⟨hlab z hz, z', hzz, hzy⟩) hqs hys
    intro y hy
    obtain ⟨z, hz, h⟩ := forall₂_mem_right h3 hy
    exact ⟨z, hz, h⟩

theorem lift_rows {hs : List (Replay d x.t)} {fsL WL : List (D4.Frame d x.t)}
    {tt : List (List (D4.Inc d))} (rsL : List (D4.Inc d))
    (hfs : List.Forall₂ (fun h F => F ∈ framesL p x w h) hs fsL)
    (hwd : List.Forall₂ (fun F W => W ∈ wirePre x rsL F) fsL WL)
    (htt : List.Forall₂ (fun F ys => List.Forall₂ (fun z y => y ∈ variants L x w F.recd z)
      (D4.rows F.recd) ys) WL tt) :
    List.Forall₂ (fun FL ys =>
      List.Forall₂ (fun z y => y ∈ variants L x w FL.recd z) (D4.rows FL.recd) (ys.map uw) ∧
        ∀ y ∈ ys, ∃ z ∈ D4.rows FL.recd, (Lab z ∧ Unw z) ∧
          ∃ z', z' ∈ arrowsPre rsL z ∧ y ∈ variants L x w FL.recd z') fsL tt := by
  induction hfs generalizing WL tt with
  | nil => cases hwd; cases htt; exact .nil
  | @cons h FL hs' fsL' hFL _ ih =>
    cases hwd with
    | @cons _ WL₀ _ WL' hW hwd' =>
      cases htt with
      | @cons _ ys _ tt' hys htt' =>
        exact .cons (lift_frame_rows L x w (framesL_props p x w hFL).2.2 hW hys) (ih hwd' htt')

theorem lift_frames {hs : List (Replay d x.t)}
    (hnd : ∀ h ∈ hs, ∀ s, (D4.skeleton p.R h s).strPiv.Nodup) {fsL : List (D4.Frame d x.t)}
    {tt : List (List (D4.Inc d))} (hfs : List.Forall₂ (fun h F => F ∈ framesL p x w h) hs fsL)
    (hr : List.Forall₂ (fun FL ys =>
      List.Forall₂ (fun z y => y ∈ variants L x w FL.recd z) (D4.rows FL.recd) (ys.map uw))
      fsL tt) :
    List.Forall₂ (fun h F => F ∈ D4.frames L p x w h) hs (rebW fsL (tt.map fun ys => ys.map uw)) := by
  induction hfs generalizing tt with
  | nil => cases hr; exact .nil
  | @cons h FL hs' fsL' hFL _ ih =>
    cases hr with
    | @cons _ ys _ tt' hys hr' =>
      rw [List.map_cons, rebW_cons]
      exact .cons (frames_lift L p x w (hnd h List.mem_cons_self) hFL hys)
        (ih (fun h' hh' => hnd h' (List.mem_cons_of_mem _ hh')) hr')

theorem lift_corr {fsL : List (D4.Frame d x.t)} {tt : List (List (D4.Inc d))}
    (hlab : ∀ FL ∈ fsL, ∀ z ∈ D4.rows FL.recd, Lab z)
    (hr : List.Forall₂ (fun FL ys =>
      List.Forall₂ (fun z y => y ∈ variants L x w FL.recd z) (D4.rows FL.recd) (ys.map uw))
      fsL tt) :
    ∀ zt ∈ rsOf fsL, ∃ yt ∈ rsOf (rebW fsL (tt.map fun ys => ys.map uw)),
      yt.1.matIO = zt.1.matIO ∧ yt.2.wd = zt.2.wd ∧ yt.2.rid = zt.2.rid := by
  induction hr with
  | nil => intro zt hzt; simp [rsOf] at hzt
  | @cons FL ys fsL' tt' hys hr' ih =>
    intro zt hzt
    rw [List.map_cons, rebW_cons]
    unfold rsOf at hzt ⊢
    rw [List.flatMap_cons] at hzt ⊢
    rcases List.mem_append.mp hzt with hzt | hzt
    · obtain ⟨yt, hyt, hv⟩ := P7K.S3w.forall₂_mem_left hys hzt
      have hl := labInc_variant L x w (hlab FL List.mem_cons_self zt hzt) hv
      refine ⟨yt, List.mem_append_left _ ?_, ?_⟩
      · change yt ∈ D4.rows (D4.project FL.recd.base (ys.map uw))
        rw [rows_project]
        exact hyt
      · rw [← hl]
        exact ⟨rfl, rfl, rfl⟩
    · obtain ⟨yt, hyt, h⟩ := ih (fun F hF => hlab F (List.mem_cons_of_mem _ hF)) zt hzt
      exact ⟨yt, List.mem_append_right _ hyt, h⟩

theorem lift_wire {fsL WL : List (D4.Frame d x.t)} {tt : List (List (D4.Inc d))}
    {rs rsL : List (D4.Inc d)}
    (hcorr : ∀ zt ∈ rsL, ∃ yt ∈ rs,
      yt.1.matIO = zt.1.matIO ∧ yt.2.wd = zt.2.wd ∧ yt.2.rid = zt.2.rid)
    (hwd : List.Forall₂ (fun F W => W ∈ wirePre x rsL F) fsL WL)
    (hr : List.Forall₂ (fun FL ys => ∀ y ∈ ys, ∃ z ∈ D4.rows FL.recd, (Lab z ∧ Unw z) ∧
      ∃ z', z' ∈ arrowsPre rsL z ∧ y ∈ variants L x w FL.recd z') fsL tt) :
    List.Forall₂ (fun F W => W ∈ wirePre x rs F)
      (rebW fsL (tt.map fun ys => ys.map uw)) (rebW WL tt) := by
  induction hwd generalizing tt with
  | nil => cases hr; exact .nil
  | @cons FL WL₀ fsL' WL' hW _ ih =>
    cases hr with
    | @cons _ ys _ tt' hys hr' =>
      rw [List.map_cons, rebW_cons, rebW_cons]
      refine .cons ?_ (ih hr')
      obtain ⟨qs, -, rfl⟩ := (mem_wirePre x).mp hW
      refine (mem_wirePre x).mpr ⟨ys, ?_, rfl⟩
      change List.Forall₂ _ (D4.rows (D4.project FL.recd.base (ys.map uw))) ys
      rw [rows_project, List.forall₂_map_left_iff, List.forall₂_same]
      intro y hy
      obtain ⟨z, -, ⟨hzl, hzu⟩, z', hzz, hzy⟩ := hys y hy
      exact arrowsPre_lift L x w FL.recd hzl hzu hzz hzy hcorr

theorem forall₂_map_eq_mem {α β γ : Type} {R : α → β → Prop} {u : α → γ} {v : β → γ}
    {xs : List α} {ys : List β} (H : ∀ a ∈ xs, ∀ b, R a b → v b = u a)
    (hf : List.Forall₂ R xs ys) : ys.map v = xs.map u := by
  induction hf with
  | nil => rfl
  | cons hab _ ih =>
    rw [List.map_cons, List.map_cons, H _ List.mem_cons_self _ hab,
      ih fun a ha b h => H a (List.mem_cons_of_mem _ ha) b h]

/-- Data of rows not read by labels agree between a wired label tuple and its variants. -/
theorem rsOf_rebW_map {β : Type} (f : D4.Inc d → β) (hf : ∀ q, f (labInc q) = f q)
    {WL : List (D4.Frame d x.t)} {tt : List (List (D4.Inc d))}
    (hlab : ∀ F ∈ WL, ∀ z ∈ D4.rows F.recd, Lab z)
    (htt : List.Forall₂ (fun F ys => List.Forall₂ (fun z y => y ∈ variants L x w F.recd z)
      (D4.rows F.recd) ys) WL tt) :
    (rsOf (rebW WL tt)).map f = (rsOf WL).map f := by
  induction htt with
  | nil => rfl
  | @cons F ys WL' tt' hys _ ih =>
    rw [rebW_cons]
    unfold rsOf at ih ⊢
    rw [List.flatMap_cons, List.flatMap_cons, List.map_append, List.map_append,
      ih (fun F' hF' => hlab F' (List.mem_cons_of_mem _ hF'))]
    congr 1
    change (D4.rows (D4.project F.recd.base ys)).map f = _
    rw [rows_project]
    refine forall₂_map_eq_mem (fun z hz y hzy => ?_) hys
    rw [← hf y, labInc_variant L x w (hlab F List.mem_cons_self z hz) hzy]

theorem rows_rebW {WL : List (D4.Frame d x.t)} {tt : List (List (D4.Inc d))}
    (hl : WL.length = tt.length) : (rebW WL tt).map (fun F => D4.rows F.recd) = tt := by
  induction WL generalizing tt with
  | nil =>
    cases tt with
    | nil => rfl
    | cons _ _ => simp at hl
  | cons F WL ih =>
    cases tt with
    | nil => simp at hl
    | cons ys tt =>
      rw [rebW_cons, List.map_cons, ih (by simpa using hl)]
      change D4.rows (D4.project F.recd.base ys) :: tt = ys :: tt
      rw [rows_project]

/-- **Replacing the rows of a wired label tuple by variants is a wired tuple.** -/
theorem gen_lift {hs : List (Replay d x.t)}
    (hnd : ∀ h ∈ hs, ∀ s, (D4.skeleton p.R h s).strPiv.Nodup) {WL : List (D4.Frame d x.t)}
    (hWL : GenL p x w hs WL) {tt : List (List (D4.Inc d))}
    (htt : List.Forall₂ (fun F ys => List.Forall₂ (fun z y => y ∈ variants L x w F.recd z)
      (D4.rows F.recd) ys) WL tt) :
    Gen L p x w hs (rebW WL tt) := by
  have hlabW := genL_props p x w hWL
  obtain ⟨fsL, hfs, hwd, hcyc⟩ := hWL
  have hpf := lift_rows L p x w (rsOf fsL) hfs hwd htt
  have hlabF : ∀ FL ∈ fsL, ∀ z ∈ D4.rows FL.recd, Lab z := fun FL hFL z hz => by
    obtain ⟨h, -, hh⟩ := forall₂_mem_right hfs hFL
    exact ((framesL_props p x w hh).2.2 z hz).1
  have hB := lift_frames L p x w hnd hfs (hpf.imp fun _ _ h => h.1)
  have hC := lift_corr L x w hlabF (hpf.imp fun _ _ h => h.1)
  have hD := lift_wire L x w hC hwd (hpf.imp fun _ _ h => h.2)
  refine ⟨_, hB, hD, ?_⟩
  have hm : (D4.matrix (rebW WL tt)).map P7K.S1.mdat = (D4.matrix WL).map P7K.S1.mdat :=
    P7K.S1.matrix_congr x (rsOf_rebW_map L x w P7K.S1.mdat (fun _ => rfl)
      (fun F hF => (hlabW F hF).2.2) htt)
  rw [P7K.S1.cyclesOK_congr hm]
  exact hcyc

/-- Labelling a rebuilt tuple gives back the label tuple. -/
theorem lab_rebW {hs : List (Replay d x.t)} {WL : List (D4.Frame d x.t)}
    (hWL : GenL p x w hs WL) {tt : List (List (D4.Inc d))}
    (htt : List.Forall₂ (fun F ys => List.Forall₂ (fun z y => y ∈ variants L x w F.recd z)
      (D4.rows F.recd) ys) WL tt) :
    (rebW WL tt).map labF = WL := by
  have hp := genL_props p x w hWL
  clear hWL
  induction htt with
  | nil => rfl
  | @cons F ys WL' tt' hys _ ih =>
    rw [rebW_cons, List.map_cons, ih (fun F' hF' => hp F' (List.mem_cons_of_mem _ hF'))]
    obtain ⟨-, hform, hlab⟩ := hp F List.mem_cons_self
    congr 1
    have hmap : ys.map labInc = D4.rows F.recd := by
      have := forall₂_map_eq_mem (u := id) (v := labInc)
        (fun z hz y hzy => labInc_variant L x w (hlab z hz) hzy) hys
      rw [List.map_id] at this
      exact this
    show (⟨F.hist, D4.project (D4.project F.recd.base ys).base
      ((D4.rows (D4.project F.recd.base ys)).map labInc)⟩ : D4.Frame d x.t) = F
    rw [rows_project, hmap]
    change (⟨F.hist, D4.project F.recd.base (D4.rows F.recd)⟩ : D4.Frame d x.t) = F
    rw [← hform]

/-- Rebuilding the label tuple of a wired tuple with its own rows gives the tuple back. -/
theorem rebW_lab {hs : List (Replay d x.t)} {W : List (D4.Frame d x.t)} (hW : Gen L p x w hs W) :
    rebW (W.map labF) (W.map fun F => D4.rows F.recd) = W := by
  have hp := gen_props L p x w hW
  clear hW
  induction W with
  | nil => rfl
  | cons F W ih =>
    rw [List.map_cons, List.map_cons, rebW_cons,
      ih (fun F' hF' => hp F' (List.mem_cons_of_mem _ hF'))]
    congr 1
    have hform := (hp F List.mem_cons_self).2
    change (⟨F.hist, D4.project F.recd.base (D4.rows F.recd)⟩ : D4.Frame d x.t) = F
    rw [← hform]

theorem unemit_emit (ms : List (D4.Inc d)) (F : D4.Frame d x.t)
    (h : F.recd.base.sgn = F.hist.src.sign) : unemit (D4.emit L x w ms F) = F := by
  obtain ⟨hist, ⟨base, rx⟩⟩ := F
  simp only at h
  unfold unemit D4.emit D4.signed
  simp only
  rw [← h]

theorem unemit_place {W : List (D4.Frame d x.t)}
    (hW : ∀ F ∈ W, F.recd.base.sgn = F.hist.src.sign) : (place L x w W).map unemit = W := by
  unfold place
  rw [List.map_map]
  conv_rhs => rw [← List.map_id W]
  exact List.map_congr_left fun F hF => unemit_emit L x w _ F (hW F hF)

theorem place_inj {W W' : List (D4.Frame d x.t)}
    (hW : ∀ F ∈ W, F.recd.base.sgn = F.hist.src.sign)
    (hW' : ∀ F ∈ W', F.recd.base.sgn = F.hist.src.sign)
    (he : place L x w W = place L x w W') : W = W' := by
  rw [← unemit_place L x w hW, ← unemit_place L x w hW', he]

end Lift

end MP

end CritFPTAS.CA1V2J.P7K.S6
end
