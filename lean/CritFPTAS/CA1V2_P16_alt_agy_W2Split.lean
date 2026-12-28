import CritFPTAS.CA1V2_P16_alt_agy_W2Blocks
import CritFPTAS.CA1V2_P16_alt_agy_W2_Sites
import CritFPTAS.CA1V2_P12_Group

/-!
# CA-1 v2, P16 (`altAgy`). `(W2)` Two-Way Placement Split Bijection on `Occurrence.placed`

Combines `W2Decor`, `W2Valid`, `W2Blocks`, and `W2_Sites` to prove the master two-way `(W2)`
split bijection `placed_split_equiv`: for any `W2.PartEquiv`-invariant predicate
`Sel : Part d x.t → Bool`, splittable placements (disjoint `Fibre.footprint` between `Sel` and
`!Sel`, with all `!Sel` parts non-wall) biject onto mergeable pairs `(z₁, z₂) ∈ Placed × Placed`,
preserving `altAgy.PartEquiv`, `Fibre.footprint`, and `matDarts`.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.altAgy.W2

open Finset MeasureTheory AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words D4 P21 P16
open P21.Path P21.Slice P21.Transport P21.Occurrence
open CritFPTAS.CA1V2J.P16.altAgy
open private P12.restrict_inj from CritFPTAS.CA1V2_P12_Group

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

/-! ## 1. `PartEquiv` bridge, `Fibre.footprint` helpers, and `Layout` uniqueness -/

section Helpers
variable {d m t : ℕ}

lemma forall2_mem_left {α β : Type*} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) {a : α} (ha : a ∈ l₁) : ∃ b ∈ l₂, R a b := by
  induction h with
  | nil => cases ha
  | @cons x y xs ys hxy _ ih =>
    rcases List.mem_cons.mp ha with rfl | ha'
    · exact ⟨y, List.mem_cons_self, hxy⟩
    · obtain ⟨b, hb, hab⟩ := ih ha'
      exact ⟨b, List.mem_cons_of_mem _ hb, hab⟩

lemma forall2_mem_right {α β : Type*} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) {b : β} (hb : b ∈ l₂) : ∃ a ∈ l₁, R a b := by
  induction h with
  | nil => cases hb
  | @cons x y xs ys hxy _ ih =>
    rcases List.mem_cons.mp hb with rfl | hb'
    · exact ⟨x, List.mem_cons_self, hxy⟩
    · obtain ⟨a, ha, hab⟩ := ih hb'
      exact ⟨a, List.mem_cons_of_mem _ ha, hab⟩

lemma forall2_symm {α : Type*} {R : α → α → Prop} {l₁ l₂ : List α}
    (h : List.Forall₂ R l₁ l₂) (hsym : ∀ a b, R a b → R b a) : List.Forall₂ R l₂ l₁ := by
  induction h with
  | nil => exact .nil
  | cons hxy _ ih => exact .cons (hsym _ _ hxy) ih

lemma PartEquiv.toSites {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
    {I J : Part d x.t} (h : W2.PartEquiv L p I J) :
    altAgy.PartEquiv L p x w I J where
  recd := h.recd
  intrinsic := h.intrinsic
  cost := h.cost
  src := h.hist.src
  spans := h.hist.spans
  cover := fun η => h.coverFactor_eq η
  replay := fun η => h.replay_eq η false

lemma PartEquiv.of_changeTape {L : Plan d} {p : Par} {a b : Replay d t} {B : D4.Block d}
    {I : Part d t} (hI : I.hist = D4.restrictTo L.block.g p.R a B)
    (hct : Transport.changeTape b (D4.restrictTo L.block.g p.R a B) =
      D4.restrictTo L.block.g p.R b B)
    (heq : HistEquiv L p (D4.restrictTo L.block.g p.R a B) (D4.restrictTo L.block.g p.R b B)) :
    W2.PartEquiv L p I (Transport.part b I) := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  change HistEquiv L p I.hist (Transport.changeTape b I.hist)
  rw [hI, hct]
  exact heq

lemma sites_nonempty (L : Plan d) (I : Part d t) : (Fibre.sites L I).Nonempty :=
  ⟨⟨min t I.recd.base.term.s, Nat.lt_succ_of_le (min_le_left ..)⟩, mem_insert_self ..⟩

lemma footprint_nil (L : Plan d) : Fibre.footprint L ([] : List (Part d t)) = ∅ := rfl

lemma footprint_cons (L : Plan d) (I : Part d t) (c : List (Part d t)) :
    Fibre.footprint L (I :: c) = Fibre.sites L I ∪ Fibre.footprint L c := rfl

lemma footprint_append (L : Plan d) (c₁ c₂ : List (Part d t)) :
    Fibre.footprint L (c₁ ++ c₂) = Fibre.footprint L c₁ ∪ Fibre.footprint L c₂ := by
  induction c₁ with
  | nil => simp [footprint_nil]
  | cons I c₁ ih => simp [footprint_cons, ih, union_assoc]

lemma mem_footprint_iff (L : Plan d) (c : List (Part d t)) (s : Fin (t + 1)) :
    s ∈ Fibre.footprint L c ↔ ∃ I ∈ c, s ∈ Fibre.sites L I := by
  induction c with
  | nil => simp [footprint_nil]
  | cons I c ih =>
    simp only [footprint_cons, mem_union, ih, List.mem_cons, exists_eq_or_imp]

lemma footprint_subset_iff (L : Plan d) (c : List (Part d t)) (S : Finset (Fin (t + 1))) :
    Fibre.footprint L c ⊆ S ↔ ∀ I ∈ c, Fibre.sites L I ⊆ S := by
  constructor
  · intro h I hI s hs
    exact h ((mem_footprint_iff L c s).mpr ⟨I, hI, hs⟩)
  · intro h s hs
    obtain ⟨I, hI, hsI⟩ := (mem_footprint_iff L c s).mp hs
    exact h I hI hsI

lemma footprint_perm (L : Plan d) {c₁ c₂ : List (Part d t)} (hp : c₁.Perm c₂) :
    Fibre.footprint L c₁ = Fibre.footprint L c₂ := by
  ext s
  simp only [mem_footprint_iff]
  exact ⟨fun ⟨I, hI, hs⟩ => ⟨I, hp.subset hI, hs⟩, fun ⟨I, hI, hs⟩ => ⟨I, hp.symm.subset hI, hs⟩⟩

lemma footprint_of_forall2_sites {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
    {c₁ c₂ : List (Part d x.t)} (h : List.Forall₂ (altAgy.PartEquiv L p x w) c₁ c₂) :
    Fibre.footprint L c₁ = Fibre.footprint L c₂ := by
  induction h with
  | nil => rfl
  | cons hI _ ih =>
    simp only [footprint_cons, ih]
    congr 1
    simp only [Fibre.sites, hI.recd]

lemma matDarts_of_forall2_sites {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
    {c₁ c₂ : List (Part d x.t)} (h : List.Forall₂ (altAgy.PartEquiv L p x w) c₁ c₂) :
    matDarts x c₁ = matDarts x c₂ := by
  unfold matDarts
  rw [listForall2_matrixRows h]

lemma matDarts_perm (x : Instc d) {c₁ c₂ : List (Part d x.t)} (hp : c₁.Perm c₂) :
    matDarts x c₁ = matDarts x c₂ := by
  induction hp with
  | nil => rfl
  | cons I _ ih => simp [matDarts_cons, ih]
  | swap I J l => simp [matDarts_cons]; ac_rfl
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

lemma footprint_map_part (L : Plan d) (a : Replay d t) (c : List (Part d t)) :
    Fibre.footprint L (c.map (Transport.part a)) = Fibre.footprint L c := by
  induction c with
  | nil => rfl
  | cons I c ih =>
    simp only [List.map_cons, footprint_cons, ih]
    rfl

lemma footprint_nonempty_iff (L : Plan d) (c : List (Part d t)) :
    (Fibre.footprint L c).Nonempty ↔ c ≠ [] := by
  cases c with
  | nil => simp [footprint_nil]
  | cons I c =>
    refine iff_of_true ?_ (List.cons_ne_nil I c)
    obtain ⟨s, hs⟩ := sites_nonempty L I
    exact ⟨s, mem_union_left _ hs⟩

lemma isOpt_of_forall2_sites {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
    {c₁ c₂ : List (Part d x.t)} (h : List.Forall₂ (altAgy.PartEquiv L p x w) c₁ c₂) :
    isOpt L p x c₁ ↔ isOpt L p x c₂ := by
  induction h with
  | nil => simp [isOpt_nil]
  | cons hI _ ih =>
    unfold isOpt at ih ⊢
    simp only [List.mem_cons, forall_eq_or_imp, hI.isOptPart_iff, ih]

lemma layout_unique {L : Plan d} {p : Par} {a : Replay d t}
    {bs₁ bs₂ : List (D4.Block d)} {c : List (Part d t)}
    (h₁ : Layout L p a bs₁ c) (h₂ : Layout L p a bs₂ c) : bs₁ = bs₂ :=
  List.map_injective_iff.mpr (P12.restrict_inj L.block.g p.R a) (h₁.symm.trans h₂)

/-- Blocks paired with parts satisfying `Q` along a zip of `c` and `bs`. -/
def blocksOf (Q : Part d t → Bool) (c : List (Part d t)) (bs : List (D4.Block d)) :
    List (D4.Block d) :=
  (c.zip bs).filterMap fun p => if Q p.1 then some p.2 else none

lemma layout_blocksOf {L : Plan d} {p : Par} {a : Replay d t}
    {bs : List (D4.Block d)} {c : List (Part d t)}
    (Q : Part d t → Bool) (hlay : Layout L p a bs c) :
    Layout L p a (blocksOf Q c bs) (c.filter Q) := by
  induction c generalizing bs with
  | nil =>
    cases bs with
    | nil => rfl
    | cons _ _ => simp [Layout] at hlay
  | cons I c ih =>
    cases bs with
    | nil => simp [Layout] at hlay
    | cons B bs =>
      unfold Layout at hlay
      simp only [List.map_cons, List.cons.injEq] at hlay
      unfold blocksOf Layout
      simp only [List.zip_cons_cons, List.filterMap_cons, List.filter_cons]
      cases hQI : Q I with
      | true =>
        simp only [↓reduceIte, List.map_cons, hlay.1]
        congr 1
        exact ih hlay.2
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact ih hlay.2

lemma blocksOf_mem_of_mem {Q : Part d t → Bool} {c : List (Part d t)} {bs : List (D4.Block d)}
    {B : D4.Block d} (hB : B ∈ blocksOf Q c bs) : B ∈ bs := by
  obtain ⟨⟨I, B'⟩, hmem, hsome⟩ := List.mem_filterMap.mp hB
  split_ifs at hsome
  cases hsome
  exact (List.of_mem_zip hmem).2

lemma blocksOf_disjoint {Q : Part d t → Bool} {c : List (Part d t)} {bs : List (D4.Block d)}
    (hnd : bs.Nodup) :
    ∀ B ∈ blocksOf Q c bs, B ∉ blocksOf (fun I => !Q I) c bs := by
  induction c generalizing bs with
  | nil => simp [blocksOf]
  | cons I c ih =>
    cases bs with
    | nil => simp [blocksOf]
    | cons B bs =>
      obtain ⟨hB_not, hnd'⟩ := List.nodup_cons.mp hnd
      intro X hX1 hX2
      cases hQI : Q I with
      | true =>
        have h1 : X = B ∨ X ∈ blocksOf Q c bs := by
          simpa [blocksOf, hQI] using hX1
        have h2 : X ∈ blocksOf (fun I => !Q I) c bs := by
          simpa [blocksOf, hQI] using hX2
        rcases h1 with rfl | hX1'
        · exact hB_not (blocksOf_mem_of_mem h2)
        · exact ih hnd' X hX1' h2
      | false =>
        have h1 : X ∈ blocksOf Q c bs := by
          simpa [blocksOf, hQI] using hX1
        have h2 : X = B ∨ X ∈ blocksOf (fun I => !Q I) c bs := by
          simpa [blocksOf, hQI] using hX2
        rcases h2 with rfl | hX2'
        · exact hB_not (blocksOf_mem_of_mem h1)
        · exact ih hnd' X h1 hX2'

open Classical in
lemma blocksOf_filter_eq {Q : Part d t → Bool} {c : List (Part d t)} {bs : List (D4.Block d)}
    (hlen : c.length = bs.length) (hnd : bs.Nodup) :
    bs.filter (fun B => decide (B ∈ blocksOf Q c bs)) = blocksOf Q c bs ∧
    bs.filter (fun B => !decide (B ∈ blocksOf Q c bs)) = blocksOf (fun I => !Q I) c bs := by
  induction c generalizing bs with
  | nil =>
    cases bs with
    | nil => simp [blocksOf]
    | cons _ _ => simp at hlen
  | cons I c ih =>
    cases bs with
    | nil => simp at hlen
    | cons B bs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      obtain ⟨hB_not, hnd'⟩ := List.nodup_cons.mp hnd
      have ⟨ih1, ih2⟩ := ih hlen hnd'
      have hmem_iff : ∀ X ∈ bs,
          (X ∈ blocksOf Q (I :: c) (B :: bs)) ↔ (X ∈ blocksOf Q c bs) := by
        intro X hX
        have hne : X ≠ B := fun h => hB_not (h ▸ hX)
        unfold blocksOf
        simp only [List.zip_cons_cons, List.filterMap_cons]
        cases Q I <;> simp [hne]
      have hcongr1 : bs.filter (fun X => decide (X ∈ blocksOf Q (I :: c) (B :: bs))) =
          bs.filter (fun X => decide (X ∈ blocksOf Q c bs)) :=
        List.filter_congr fun X hX => by simp [hmem_iff X hX]
      have hcongr2 : bs.filter (fun X => !decide (X ∈ blocksOf Q (I :: c) (B :: bs))) =
          bs.filter (fun X => !decide (X ∈ blocksOf Q c bs)) :=
        List.filter_congr fun X hX => by simp [hmem_iff X hX]
      cases hQI : Q I with
      | true =>
        have hB_in : B ∈ blocksOf Q (I :: c) (B :: bs) := by simp [blocksOf, hQI]
        have h1_rhs : blocksOf Q (I :: c) (B :: bs) = B :: blocksOf Q c bs := by
          simp [blocksOf, hQI]
        have h2_rhs : blocksOf (fun I => !Q I) (I :: c) (B :: bs) =
            blocksOf (fun I => !Q I) c bs := by
          simp [blocksOf, hQI]
        rw [List.filter_cons, List.filter_cons, decide_eq_true hB_in, if_pos rfl,
          Bool.not_true, if_neg Bool.false_ne_true, hcongr1, hcongr2, ih1, ih2, h1_rhs, h2_rhs]
        exact ⟨rfl, rfl⟩
      | false =>
        have hB_not_in : B ∉ blocksOf Q (I :: c) (B :: bs) := by
          intro hm
          have hm' : B ∈ blocksOf Q c bs := by simpa [blocksOf, hQI] using hm
          exact hB_not (blocksOf_mem_of_mem hm')
        have h1_rhs : blocksOf Q (I :: c) (B :: bs) = blocksOf Q c bs := by
          simp [blocksOf, hQI]
        have h2_rhs : blocksOf (fun I => !Q I) (I :: c) (B :: bs) =
            B :: blocksOf (fun I => !Q I) c bs := by
          simp [blocksOf, hQI]
        rw [List.filter_cons, List.filter_cons, decide_eq_false hB_not_in,
          if_neg Bool.false_ne_true, Bool.not_false, if_pos rfl, hcongr1, hcongr2, ih1, ih2,
          h1_rhs, h2_rhs]
        exact ⟨rfl, rfl⟩

lemma blocksOf_exists_part {Q : Part d t → Bool} {c : List (Part d t)} {bs : List (D4.Block d)}
    {L : Plan d} {p : Par} {a : Replay d t} (hlay : Layout L p a bs c)
    {B : D4.Block d} (hB : B ∈ blocksOf Q c bs) :
    ∃ I ∈ c, Q I = true ∧ I.hist = D4.restrictTo L.block.g p.R a B := by
  induction c generalizing bs with
  | nil => simp [blocksOf] at hB
  | cons I c ih =>
    cases bs with
    | nil => simp [blocksOf] at hB
    | cons B' bs =>
      unfold Layout at hlay
      simp only [List.map_cons, List.cons.injEq] at hlay
      cases hQI : Q I with
      | true =>
        have hB' : B = B' ∨ B ∈ blocksOf Q c bs := by simpa [blocksOf, hQI] using hB
        rcases hB' with rfl | hB''
        · exact ⟨I, List.mem_cons_self, hQI, hlay.1⟩
        · obtain ⟨J, hJ, hQJ, hJh⟩ := ih hlay.2 hB''
          exact ⟨J, List.mem_cons_of_mem _ hJ, hQJ, hJh⟩
      | false =>
        have hB'' : B ∈ blocksOf Q c bs := by simpa [blocksOf, hQI] using hB
        obtain ⟨J, hJ, hQJ, hJh⟩ := ih hlay.2 hB''
        exact ⟨J, List.mem_cons_of_mem _ hJ, hQJ, hJh⟩

lemma nodup_of_pairwise_lt {g : ℕ} {bs : List (D4.Block d)}
    (hpw : bs.Pairwise fun b₁ b₂ => b₁.span.2 + g < b₂.span.1)
    (hord : ∀ B ∈ bs, B.span.1 ≤ B.span.2) : bs.Nodup := by
  induction bs with
  | nil => exact List.nodup_nil
  | cons B bs ih =>
    obtain ⟨hB, hpw'⟩ := List.pairwise_cons.mp hpw
    refine List.nodup_cons.mpr ⟨fun hmem => ?_, ih hpw' fun X hX => hord X (List.mem_cons_of_mem _ hX)⟩
    have h1 := hB B hmem
    have h2 := hord B List.mem_cons_self
    omega

lemma mergeParts_map_part (a : Replay d t) (c₁ c₂ : List (Part d t)) :
    mergeParts (c₁.map (Transport.part a)) (c₂.map (Transport.part a)) =
      (mergeParts c₁ c₂).map (Transport.part a) := by
  induction c₁ generalizing c₂ with
  | nil => simp
  | cons I c₁ ih₁ =>
    induction c₂ with
    | nil => simp
    | cons J c₂ ih₂ =>
      simp only [List.map_cons]
      unfold mergeParts
      have hI : (Transport.part a I).recd.base.first = I.recd.base.first := rfl
      have hJ : (Transport.part a J).recd.base.first = J.recd.base.first := rfl
      rw [hI, hJ]
      split_ifs
      · simp only [List.map_cons]
        congr 1
        simpa only [List.map_cons] using ih₁ (J :: c₂)
      · exact congrArg (Transport.part a J :: ·) ih₂

lemma mergeParts_eq_of_pairwise (c : List (Part d t)) (Q : Part d t → Bool)
    (hpw : c.Pairwise fun I J => I.recd.base.first < J.recd.base.first) :
    mergeParts (c.filter Q) (c.filter fun I => !Q I) = c := by
  induction c with
  | nil => simp
  | cons I rest ih =>
    obtain ⟨hI, hrest⟩ := List.pairwise_cons.mp hpw
    have hih := ih hrest
    cases hQI : Q I with
    | true =>
      simp only [List.filter_cons, hQI, ↓reduceIte, Bool.not_true, Bool.false_eq_true]
      cases h2 : rest.filter (fun J => !Q J) with
      | nil =>
        have h1 : rest.filter Q = rest := by
          conv_rhs => rw [← hih]
          rw [h2, mergeParts_nil_right]
        simp [h1]
      | cons J c₂ =>
        have hJ_mem : J ∈ rest := (List.mem_filter.mp (h2 ▸ List.mem_cons_self)).1
        have hle : I.recd.base.first ≤ J.recd.base.first := (hI J hJ_mem).le
        simp only [mergeParts, hle, ↓reduceIte]
        rw [← h2, hih]
    | false =>
      simp only [List.filter_cons, hQI, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
      cases h1 : rest.filter Q with
      | nil =>
        have h2 : rest.filter (fun J => !Q J) = rest := by
          conv_rhs => rw [← hih]
          rw [h1, mergeParts_nil_left]
        simp [h2]
      | cons J c₁ =>
        have hJ_mem : J ∈ rest := (List.mem_filter.mp (h1 ▸ List.mem_cons_self)).1
        have hlt : ¬ (J.recd.base.first ≤ I.recd.base.first) := not_le.mpr (hI J hJ_mem)
        simp only [mergeParts, hlt, ↓reduceIte]
        rw [← h1, hih]

lemma map_part_eq_self {L : Plan d} {p : Par} {a : Replay d t} {bs : List (D4.Block d)}
    {c : List (Part d t)} (hlay : Layout L p a bs c) :
    c.map (Transport.part a) = c := by
  induction c generalizing bs with
  | nil => rfl
  | cons I c ih =>
    cases bs with
    | nil => simp [Layout] at hlay
    | cons B bs =>
      unfold Layout at hlay
      simp only [List.map_cons, List.cons.injEq] at hlay
      have hI : Transport.part a I = I := by
        cases I
        simp only [Transport.part]
        congr 1
        dsimp only at hlay
        rw [hlay.1, Transport.change_restrict]
      simp only [List.map_cons, hI, ih hlay.2]

lemma forall2_shape_of_layout {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
    {a : Replay d x.t} {bs : List (D4.Block d)} {c : List (Part d x.t)}
    (hlay : Layout L p a bs c) (hcomp : compatible L p x w c) :
    List.Forall₂ (fun I B => I.recd.base.first = B.span.1 ∧ I.recd.base.last = B.span.2 ∧
      I.recd.base.tkind = D4.kind B.terminal ∧ I.hist = D4.restrictTo L.block.g p.R a B) c bs := by
  rcases hcomp with rfl | ⟨hdec, _⟩
  · have hbs : bs = [] := List.map_eq_nil_iff.mp hlay.symm
    subst hbs
    exact .nil
  · have haux : ∀ (l₁ : List (Part d x.t)) (l₂ : List (D4.Block d)),
        (∀ I ∈ l₁, I ∈ c) → l₁.map Part.hist = l₂.map (D4.restrictTo L.block.g p.R a) →
        List.Forall₂ (fun I B => I.recd.base.first = B.span.1 ∧ I.recd.base.last = B.span.2 ∧
          I.recd.base.tkind = D4.kind B.terminal ∧ I.hist = D4.restrictTo L.block.g p.R a B) l₁ l₂ := by
      intro l₁
      induction l₁ with
      | nil =>
        intro l₂ _ hl
        cases l₂ with
        | nil => exact .nil
        | cons _ _ => simp at hl
      | cons I l₁ ih =>
        intro l₂ hsub hl
        cases l₂ with
        | nil => simp at hl
        | cons B l₂ =>
          simp only [List.map_cons, List.cons.injEq] at hl
          obtain ⟨h1, h2, h3, _, _, _⟩ := P21.Extraction.shape hdec
            (hsub I List.mem_cons_self) hl.1
          exact .cons ⟨h1, h2, h3, hl.1⟩
            (ih l₂ (fun J hJ => hsub J (List.mem_cons_of_mem _ hJ)) hl.2)
    exact haux c bs (fun _ h => h) hlay

lemma forall2_shape_map_part {L : Plan d} {p : Par} {a b : Replay d t}
    {bs : List (D4.Block d)} {c : List (Part d t)}
    (hfa : List.Forall₂ (fun I B => I.recd.base.first = B.span.1 ∧ I.recd.base.last = B.span.2 ∧
      I.recd.base.tkind = D4.kind B.terminal ∧ I.hist = D4.restrictTo L.block.g p.R a B) c bs)
    (hct : ∀ B ∈ bs, Transport.changeTape b (D4.restrictTo L.block.g p.R a B) =
      D4.restrictTo L.block.g p.R b B) :
    List.Forall₂ (fun I B => I.recd.base.first = B.span.1 ∧
      I.hist = D4.restrictTo L.block.g p.R b B) (c.map (Transport.part b)) bs := by
  induction hfa with
  | nil => exact .nil
  | @cons I B c bs hIB _ ih =>
    refine .cons ⟨hIB.1, ?_⟩ (ih fun C hC => hct C (List.mem_cons_of_mem _ hC))
    change Transport.changeTape b I.hist = _
    rw [hIB.2.2.2]
    exact hct B List.mem_cons_self

lemma pairwise_parts_of_layout {g : ℕ} {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
    {a : Replay d x.t} {bs : List (D4.Block d)} {c : List (Part d x.t)}
    (hlay : Layout L p a bs c) (hcomp : compatible L p x w c)
    (hpw : bs.Pairwise fun b₁ b₂ => b₁.span.2 + g < b₂.span.1)
    (hord : ∀ B ∈ bs, B.span.1 ≤ B.span.2) :
    c.Pairwise fun I J => I.recd.base.first < J.recd.base.first := by
  have haux : ∀ {l₁ : List (Part d x.t)} {l₂ : List (D4.Block d)},
      List.Forall₂ (fun I B => I.recd.base.first = B.span.1 ∧ I.recd.base.last = B.span.2 ∧
        I.recd.base.tkind = D4.kind B.terminal ∧ I.hist = D4.restrictTo L.block.g p.R a B) l₁ l₂ →
      l₂.Pairwise (fun b₁ b₂ => b₁.span.2 + g < b₂.span.1) →
      (∀ B ∈ l₂, B.span.1 ≤ B.span.2) →
      l₁.Pairwise fun I J => I.recd.base.first < J.recd.base.first := by
    intro l₁ l₂ hfa
    induction hfa with
    | nil => intro _ _; exact .nil
    | @cons I B c bs hIB hrest ih =>
      intro hpw hord
      obtain ⟨hB, hpw'⟩ := List.pairwise_cons.mp hpw
      refine List.pairwise_cons.mpr ⟨fun J hJ => ?_,
        ih hpw' fun X hX => hord X (List.mem_cons_of_mem _ hX)⟩
      obtain ⟨B', hB', hJB'⟩ := forall2_mem_left hrest hJ
      have hlt := hB B' hB'
      have ho := hord B List.mem_cons_self
      omega
  exact haux (forall2_shape_of_layout hlay hcomp) hpw hord

lemma forall2_partEquiv_map {L : Plan d} {p : Par} {a b : Replay d t}
    {bs : List (D4.Block d)} {c : List (Part d t)}
    (hlay : Layout L p a bs c)
    (hB : ∀ B ∈ bs,
      Transport.changeTape b (D4.restrictTo L.block.g p.R a B) =
        D4.restrictTo L.block.g p.R b B ∧
      HistEquiv L p (D4.restrictTo L.block.g p.R a B) (D4.restrictTo L.block.g p.R b B)) :
    List.Forall₂ (W2.PartEquiv L p) c (c.map (Transport.part b)) ∧
    Layout L p b bs (c.map (Transport.part b)) := by
  induction c generalizing bs with
  | nil =>
    cases bs with
    | nil => exact ⟨.nil, rfl⟩
    | cons _ _ => simp [Layout] at hlay
  | cons I c ih =>
    cases bs with
    | nil => simp [Layout] at hlay
    | cons B bs =>
      unfold Layout at hlay
      simp only [List.map_cons, List.cons.injEq] at hlay
      obtain ⟨hct, heq⟩ := hB B List.mem_cons_self
      obtain ⟨hfa, hlay'⟩ := ih hlay.2 (fun C hC => hB C (List.mem_cons_of_mem _ hC))
      refine ⟨.cons (PartEquiv.of_changeTape hlay.1 hct heq) hfa, ?_⟩
      unfold Layout
      simp only [List.map_cons, List.cons.injEq]
      refine ⟨?_, hlay'⟩
      change Transport.changeTape b I.hist = _
      rw [hlay.1, hct]

lemma perm_filter_append_not {α : Type*} (l : List α) (P : α → Bool) :
    l.Perm (l.filter P ++ l.filter fun x => !P x) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases hPa : P a with
    | true =>
      simp only [List.filter_cons, hPa, ↓reduceIte, Bool.not_true, Bool.false_eq_true,
        List.cons_append]
      exact ih.cons a
    | false =>
      simp only [List.filter_cons, hPa, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
      exact (ih.cons a).trans List.perm_middle.symm

end Helpers

/-! ## 2. Exact two-way `(W2)` split bijection on `Occurrence.placed` -/

section SplitPlaced
variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)

local notation "L₀" => (plan hd Q ε h)
local notation "P₀" => (permanents x.P w)

private def groupedCast' {L : Plan d} {p : Par} {x : Instc d} {P : Finset ℕ}
    {bs₁ bs₂ : List (D4.Block d)} (heq : bs₁ = bs₂) :
    Slice.Grouped L p x P bs₁ ≃ Slice.Grouped L p x P bs₂ :=
  { toFun := fun g => ⟨g.val, g.property.1, heq ▸ g.property.2⟩
    invFun := fun g => ⟨g.val, g.property.1, heq.symm ▸ g.property.2⟩
    left_inv := fun _ => Subtype.ext rfl
    right_inv := fun _ => Subtype.ext rfl }

/-- Tagged placed configurations for `(L₀, p, x, w)`. -/
abbrev Placed := { z : Occurrence.Tag d x.t // z ∈ Occurrence.placed L₀ p x w }

noncomputable instance placedFintype : Fintype (Placed hd Q ε h p x w) := by
  classical
  exact Fintype.ofFinset (Occurrence.placed L₀ p x w).toFinset (fun _ => List.mem_toFinset)

/-- Unique block list and `Grouped` index associated to any `z : Placed`. -/
lemma placed_layout (z : Placed hd Q ε h p x w) :
    ∃ bs : List (D4.Block d), ∃ g : Slice.Grouped L₀ p x P₀ bs,
      g.val = z.1.1 ∧ Layout L₀ p (Path.replayAt L₀ p x P₀ z.1.1) bs z.1.2 := by
  obtain ⟨⟨hidx, hsp⟩, _⟩ := (Occurrence.placed_mem L₀ p x w).mp z.2
  obtain ⟨bs, hbs, hlay⟩ := Occurrence.layout_of_split (P3.perm_bound x w) hidx hsp
  exact ⟨bs, ⟨z.1.1, hidx, hbs⟩, rfl, hlay⟩

/-- Predicate for a `Placed` configuration to admit a `(W2)` split along `Sel`. -/
def Splittable (Sel : Part d x.t → Bool) (z : Placed hd Q ε h p x w) : Prop :=
  Disjoint (Fibre.footprint L₀ (z.1.2.filter Sel))
    (Fibre.footprint L₀ (z.1.2.filter fun I => !Sel I)) ∧
  ∀ I ∈ z.1.2, Sel I = false → I.recd.base.tkind ≠ .wall

/-- Predicate for a pair `(z₁, z₂)` of `Placed` configurations to admit a `(W2)` merge along `Sel`. -/
def Mergeable (Sel : Part d x.t → Bool) (z₁ z₂ : Placed hd Q ε h p x w) : Prop :=
  Disjoint (Fibre.footprint L₀ z₁.1.2) (Fibre.footprint L₀ z₂.1.2) ∧
  (∀ I ∈ z₁.1.2, Sel I = true) ∧
  (∀ I ∈ z₂.1.2, Sel I = false ∧ I.recd.base.tkind ≠ .wall)

/-- Canonical `Grouped` split equivalence indexed solely by the two ordered block lists `(bs₁, bs₂)`
(so forward and backward maps share the exact same `Equiv` up to proof irrelevance). -/
private noncomputable def groupedMergeEquiv
    (hx : OK (L₀).K ε p x) (hw : x.P.live w) (θ : Fin x.t → Fin m)
    (bs₁ bs₂ : List (D4.Block d))
    (hpw : (mergeBlocks bs₁ bs₂).Pairwise fun b₁ b₂ => b₁.span.2 + (L₀).block.g < b₂.span.1)
    (hdisj : ∀ B ∈ bs₁, B ∉ bs₂)
    (hfree₂ : ∀ B ∈ bs₂, D4.kind B.terminal ≠ .wall ∧
      ∀ n ∈ P₀, n + (L₀).block.g < B.span.1 ∨ B.span.2 + (L₀).block.g < n) :
    { e : Slice.Grouped L₀ p x P₀ (mergeBlocks bs₁ bs₂) ≃
          Slice.Grouped L₀ p x P₀ bs₁ × Slice.Grouped L₀ p x P₀ bs₂ //
      ∀ gi,
        let a := Path.replayAt L₀ p x P₀ gi.val
        let a₁ := Path.replayAt L₀ p x P₀ (e gi).1.val
        let a₂ := Path.replayAt L₀ p x P₀ (e gi).2.val
        (∀ C ∈ bs₁,
          Transport.changeTape a₁ (D4.restrictTo (L₀).block.g p.R a C) =
            D4.restrictTo (L₀).block.g p.R a₁ C ∧
          Transport.changeTape a (D4.restrictTo (L₀).block.g p.R a₁ C) =
            D4.restrictTo (L₀).block.g p.R a C ∧
          HistEquiv L₀ p (D4.restrictTo (L₀).block.g p.R a C)
            (D4.restrictTo (L₀).block.g p.R a₁ C)) ∧
        (∀ B ∈ bs₂,
          Transport.changeTape a₂ (D4.restrictTo (L₀).block.g p.R a B) =
            D4.restrictTo (L₀).block.g p.R a₂ B ∧
          Transport.changeTape a (D4.restrictTo (L₀).block.g p.R a₂ B) =
            D4.restrictTo (L₀).block.g p.R a B ∧
          HistEquiv L₀ p (D4.restrictTo (L₀).block.g p.R a B)
            (D4.restrictTo (L₀).block.g p.R a₂ B)) } := by
  classical
  let bs := mergeBlocks bs₁ bs₂
  let P_in : D4.Block d → Bool := fun B => decide (B ∈ bs₁)
  have hf := mergeBlocks_filter P_in bs₁ bs₂
    (fun B hB => decide_eq_true hB)
    (fun B hB => decide_eq_false (fun h1 => hdisj B h1 hB))
  have hfree : ∀ B ∈ bs, P_in B = false → D4.kind B.terminal ≠ .wall ∧
      ∀ n ∈ P₀, n + (L₀).block.g < B.span.1 ∨ B.span.2 + (L₀).block.g < n := by
    intro B hB hP
    have hB2 : B ∈ bs₂ := by
      rcases (mergeBlocks_mem_iff bs₁ bs₂ B).mp hB with h1 | h2
      · simp [P_in, h1] at hP
      · exact h2
    exact hfree₂ B hB2
  have hex := grouped_split_equiv hd Q ε h p x hx w hw θ bs P_in hpw hfree
  let e0 := hex.choose
  have he0 := hex.choose_spec
  let e : Slice.Grouped L₀ p x P₀ bs ≃ Slice.Grouped L₀ p x P₀ bs₁ × Slice.Grouped L₀ p x P₀ bs₂ :=
    e0.trans ((groupedCast' hf.1).prodCongr (groupedCast' hf.2))
  refine ⟨e, fun gi => ?_⟩
  have hspec := he0 gi
  have h1 : (e gi).1.val = (e0 gi).1.val := rfl
  have h2 : (e gi).2.val = (e0 gi).2.val := rfl
  refine ⟨fun C hC => ?_, fun B hB => ?_⟩
  · rw [h1]; exact hspec.1 C (hf.1.symm ▸ hC)
  · rw [h2]; exact hspec.2 B (hf.2.symm ▸ hB)

private lemma groupedMergeEquiv_left_val
    (hx : OK (L₀).K ε p x) (hw : x.P.live w) (θ : Fin x.t → Fin m)
    {bs₁ bs₂ bs₁' bs₂' : List (D4.Block d)} (h1 : bs₁' = bs₁) (h2 : bs₂' = bs₂)
    {hpw hdisj hfree₂ hpw' hdisj' hfree₂'}
    (g : Slice.Grouped L₀ p x P₀ (mergeBlocks bs₁ bs₂))
    (g₁' : Slice.Grouped L₀ p x P₀ bs₁') (g₂' : Slice.Grouped L₀ p x P₀ bs₂')
    (hg1 : g₁'.val = ((groupedMergeEquiv hd Q ε h p x w hx hw θ bs₁ bs₂ hpw hdisj hfree₂).1 g).1.val)
    (hg2 : g₂'.val = ((groupedMergeEquiv hd Q ε h p x w hx hw θ bs₁ bs₂ hpw hdisj hfree₂).1 g).2.val) :
    ((groupedMergeEquiv hd Q ε h p x w hx hw θ bs₁' bs₂' hpw' hdisj' hfree₂').1.symm (g₁', g₂')).val =
      g.val := by
  subst h1; subst h2
  have heq : (g₁', g₂') =
      (groupedMergeEquiv hd Q ε h p x w hx hw θ bs₁' bs₂' hpw hdisj hfree₂).1 g :=
    Prod.ext (Subtype.ext hg1) (Subtype.ext hg2)
  rw [heq, Equiv.symm_apply_apply]

private lemma groupedMergeEquiv_right_val
    (hx : OK (L₀).K ε p x) (hw : x.P.live w) (θ : Fin x.t → Fin m)
    {bs₁ bs₂ bs₁' bs₂' : List (D4.Block d)} (h1 : bs₁' = bs₁) (h2 : bs₂' = bs₂)
    {hpw hdisj hfree₂ hpw' hdisj' hfree₂'}
    (g₁ : Slice.Grouped L₀ p x P₀ bs₁) (g₂ : Slice.Grouped L₀ p x P₀ bs₂)
    (g' : Slice.Grouped L₀ p x P₀ (mergeBlocks bs₁' bs₂'))
    (hg : g'.val = ((groupedMergeEquiv hd Q ε h p x w hx hw θ bs₁ bs₂ hpw hdisj hfree₂).1.symm (g₁, g₂)).val) :
    ((groupedMergeEquiv hd Q ε h p x w hx hw θ bs₁' bs₂' hpw' hdisj' hfree₂').1 g').1.val = g₁.val ∧
    ((groupedMergeEquiv hd Q ε h p x w hx hw θ bs₁' bs₂' hpw' hdisj' hfree₂').1 g').2.val = g₂.val := by
  subst h1; subst h2
  have heq : g' =
      (groupedMergeEquiv hd Q ε h p x w hx hw θ bs₁' bs₂' hpw hdisj hfree₂).1.symm (g₁, g₂) :=
    Subtype.ext hg
  rw [heq, Equiv.apply_symm_apply]
  exact ⟨rfl, rfl⟩

/-- **Master two-way `(W2)` split bijection on `Occurrence.placed`**:
for any `W2.PartEquiv`-invariant predicate `Sel : Part d x.t → Bool`, splittable placements
biject onto mergeable pairs `(z₁, z₂) : Placed × Placed`, with exact `PartEquiv` on both halves. -/
theorem placed_split_equiv (hx : OK (L₀).K ε p x) (hw : x.P.live w) (θ : Fin x.t → Fin m)
    (Sel : Part d x.t → Bool) (hSel : ∀ I J, W2.PartEquiv L₀ p I J → Sel I = Sel J) :
    ∃ e : { z : Placed hd Q ε h p x w // Splittable hd Q ε h p x w Sel z } ≃
          { pr : Placed hd Q ε h p x w × Placed hd Q ε h p x w //
            Mergeable hd Q ε h p x w Sel pr.1 pr.2 },
      ∀ z,
        let z₁ := (e z).1.1
        let z₂ := (e z).1.2
        z.1.1.2.Perm (z.1.1.2.filter Sel ++ z.1.1.2.filter fun I => !Sel I) ∧
        List.Forall₂ (altAgy.PartEquiv L₀ p x w) (z.1.1.2.filter Sel) z₁.1.2 ∧
        List.Forall₂ (altAgy.PartEquiv L₀ p x w) (z.1.1.2.filter fun I => !Sel I) z₂.1.2 ∧
        Fibre.footprint L₀ z.1.1.2 = Fibre.footprint L₀ z₁.1.2 ∪ Fibre.footprint L₀ z₂.1.2 ∧
        matDarts x z.1.1.2 = matDarts x z₁.1.2 ∪ matDarts x z₂.1.2 := by
  classical
  have hr : 1 ≤ p.R := hx.1
  have hg : 2 ≤ (L₀).block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  have hg1 : 1 ≤ (L₀).block.g := by omega
  let getBlocks (z : Placed hd Q ε h p x w) : List (D4.Block d) :=
    (placed_layout hd Q ε h p x w z).choose
  have hgetBlocks (z : Placed hd Q ε h p x w) :
      ∃ g : Slice.Grouped L₀ p x P₀ (getBlocks z),
        g.val = z.1.1 ∧ Layout L₀ p (Path.replayAt L₀ p x P₀ z.1.1) (getBlocks z) z.1.2 :=
    (placed_layout hd Q ε h p x w z).choose_spec
  have hgetBlocks_eq (z : Placed hd Q ε h p x w) (bs : List (D4.Block d))
      (hlay : Layout L₀ p (Path.replayAt L₀ p x P₀ z.1.1) bs z.1.2) :
      getBlocks z = bs := by
    obtain ⟨_, _, hlay0⟩ := hgetBlocks z
    exact layout_unique hlay0 hlay
  have hclear_of_placed : ∀ (z : Placed hd Q ε h p x w) (B : D4.Block d) (I : Part d x.t),
      I ∈ z.1.2 → I.hist = D4.restrictTo (L₀).block.g p.R (Path.replayAt L₀ p x P₀ z.1.1) B →
      I.recd.base.tkind ≠ .wall →
      D4.kind B.terminal ≠ .wall ∧
      ∀ n ∈ P₀, n + (L₀).block.g < B.span.1 ∨ B.span.2 + (L₀).block.g < n := by
    intro z B I hI hIh hnw
    obtain ⟨_, hcomp⟩ := (Occurrence.placed_mem L₀ p x w).mp z.2
    have hne : z.1.2 ≠ [] := fun he => by simp [he] at hI
    obtain ⟨hdec, hval⟩ := hcomp.resolve_left hne
    obtain ⟨hf, hl, hk, _, _, _⟩ := P21.Extraction.shape hdec hI hIh
    have ⟨hwf, hob⟩ := hval.1 I hI
    exact ⟨hk ▸ hnw, clear_of_ne_wall hg hf hl hnw hwf hob⟩
  -- Forward split map bundled with its proof payload
  let fwdData : ∀ (z : { z : Placed hd Q ε h p x w // Splittable hd Q ε h p x w Sel z }),
      { pr : { pr : Placed hd Q ε h p x w × Placed hd Q ε h p x w //
          Mergeable hd Q ε h p x w Sel pr.1 pr.2 } //
        let z₁ := pr.1.1
        let z₂ := pr.1.2
        let bs := getBlocks z.1
        let bs₁ := blocksOf Sel z.1.1.2 bs
        let bs₂ := blocksOf (fun I => !Sel I) z.1.1.2 bs
        getBlocks z₁ = bs₁ ∧ getBlocks z₂ = bs₂ ∧
        List.Forall₂ (W2.PartEquiv L₀ p) (z.1.1.2.filter Sel) z₁.1.2 ∧
        List.Forall₂ (W2.PartEquiv L₀ p) (z.1.1.2.filter fun I => !Sel I) z₂.1.2 ∧
        z₁.1.2 = (z.1.1.2.filter Sel).map (Transport.part (Path.replayAt L₀ p x P₀ z₁.1.1)) ∧
        z₂.1.2 = (z.1.1.2.filter fun I => !Sel I).map (Transport.part (Path.replayAt L₀ p x P₀ z₂.1.1)) ∧
        ∃ (hpw : (mergeBlocks bs₁ bs₂).Pairwise fun b₁ b₂ => b₁.span.2 + (L₀).block.g < b₂.span.1)
          (hdisj : ∀ B ∈ bs₁, B ∉ bs₂)
          (hfree₂ : ∀ B ∈ bs₂, D4.kind B.terminal ≠ .wall ∧
            ∀ n ∈ P₀, n + (L₀).block.g < B.span.1 ∨ B.span.2 + (L₀).block.g < n)
          (g_cast : Slice.Grouped L₀ p x P₀ (mergeBlocks bs₁ bs₂)),
          g_cast.val = z.1.1.1 ∧
          z₁.1.1 = ((groupedMergeEquiv hd Q ε h p x w hx hw θ bs₁ bs₂ hpw hdisj hfree₂).1 g_cast).1.val ∧
          z₂.1.1 = ((groupedMergeEquiv hd Q ε h p x w hx hw θ bs₁ bs₂ hpw hdisj hfree₂).1 g_cast).2.val } :=
    fun ⟨z, hsp⟩ => by
      let bs := getBlocks z
      have hgb := hgetBlocks z
      let g : Slice.Grouped L₀ p x P₀ bs := hgb.choose
      have hgval : g.val = z.1.1 := hgb.choose_spec.1
      have hlay : Layout L₀ p (Path.replayAt L₀ p x P₀ g.val) bs z.1.2 := hgval.symm ▸ hgb.choose_spec.2
      have ⟨hpw, hord⟩ := pairwise_of_grouped hd L₀ p x hr hg w g
      have hnd := nodup_of_pairwise_lt hpw hord
      let bs₁ := blocksOf Sel z.1.2 bs
      let bs₂ := blocksOf (fun I => !Sel I) z.1.2 bs
      have hlen : z.1.2.length = bs.length := by
        have := congrArg List.length hlay
        simp only [List.length_map] at this; exact this
      have hflt := blocksOf_filter_eq (Q := Sel) hlen hnd
      have hmerge_bs : mergeBlocks bs₁ bs₂ = bs := by
        dsimp only [bs₁, bs₂]
        rw [← hflt.1, ← hflt.2]
        exact mergeBlocks_eq_of_pairwise (L₀).block.g bs (fun B => decide (B ∈ bs₁)) hpw hord
      have hdisj_bs : ∀ B ∈ bs₁, B ∉ bs₂ := blocksOf_disjoint hnd
      have hfree₂ : ∀ B ∈ bs₂, D4.kind B.terminal ≠ .wall ∧
          ∀ n ∈ P₀, n + (L₀).block.g < B.span.1 ∨ B.span.2 + (L₀).block.g < n := by
        intro B hB
        obtain ⟨I, hI, hSelI, hIh⟩ := blocksOf_exists_part hlay hB
        have hSelF : Sel I = false := by simpa using hSelI
        exact hclear_of_placed z B I hI (hgval ▸ hIh) (hsp.2 I hI hSelF)
      let ge := groupedMergeEquiv hd Q ε h p x w hx hw θ bs₁ bs₂ (hmerge_bs.symm ▸ hpw) hdisj_bs hfree₂
      let g_cast : Slice.Grouped L₀ p x P₀ (mergeBlocks bs₁ bs₂) := groupedCast' hmerge_bs.symm g
      let g₁ := (ge.1 g_cast).1
      let g₂ := (ge.1 g_cast).2
      let a := Path.replayAt L₀ p x P₀ g_cast.val
      let a₁ := Path.replayAt L₀ p x P₀ g₁.val
      let a₂ := Path.replayAt L₀ p x P₀ g₂.val
      have hge := ge.2 g_cast
      have hlay₁' : Layout L₀ p a bs₁ (z.1.2.filter Sel) := layout_blocksOf Sel hlay
      have hlay₂' : Layout L₀ p a bs₂ (z.1.2.filter fun I => !Sel I) :=
        layout_blocksOf (fun I => !Sel I) hlay
      have ⟨hpe₁, hlay₁⟩ := forall2_partEquiv_map hlay₁' (fun C hC =>
        ⟨(hge.1 C hC).1, (hge.1 C hC).2.2⟩)
      have ⟨hpe₂, hlay₂⟩ := forall2_partEquiv_map hlay₂' (fun B hB =>
        ⟨(hge.2 B hB).1, (hge.2 B hB).2.2⟩)
      let c₁ := (z.1.2.filter Sel).map (Transport.part a₁)
      let c₂ := (z.1.2.filter fun I => !Sel I).map (Transport.part a₂)
      have hcomp_z : compatible L₀ p x w z.1.2 := ((Occurrence.placed_mem L₀ p x w).mp z.2).2
      have hIp_z : ∀ I ∈ z.1.2, InPad L₀ I := fun I hI => inPad_of_placed hr hg z.2 hI
      have ⟨hcomp₁', hcomp₂'⟩ := (compatible_split_iff hg1 z.1.2 Sel hsp.1 hIp_z).mp hcomp_z
      have hcomp₁ : compatible L₀ p x w c₁ := Transport.compatible_map L₀ p x w a₁ hcomp₁'
      have hcomp₂ : compatible L₀ p x w c₂ := Transport.compatible_map L₀ p x w a₂ hcomp₂'
      have hz₁_mem : (g₁.val, c₁) ∈ Occurrence.placed L₀ p x w :=
        (Occurrence.placed_mem L₀ p x w).mpr
          ⟨⟨g₁.property.1, Occurrence.split_of_compatible hd hr hg g₁ hlay₁ hcomp₁⟩, hcomp₁⟩
      have hz₂_mem : (g₂.val, c₂) ∈ Occurrence.placed L₀ p x w :=
        (Occurrence.placed_mem L₀ p x w).mpr
          ⟨⟨g₂.property.1, Occurrence.split_of_compatible hd hr hg g₂ hlay₂ hcomp₂⟩, hcomp₂⟩
      let z₁ : Placed hd Q ε h p x w := ⟨(g₁.val, c₁), hz₁_mem⟩
      let z₂ : Placed hd Q ε h p x w := ⟨(g₂.val, c₂), hz₂_mem⟩
      have hmg : Mergeable hd Q ε h p x w Sel z₁ z₂ := by
        refine ⟨?_, ?_, ?_⟩
        · rw [footprint_map_part, footprint_map_part]; exact hsp.1
        · intro J hJ
          obtain ⟨I, hI, hIJ⟩ := forall2_mem_right hpe₁ hJ
          rw [← hSel I J hIJ]; exact (List.mem_filter.mp hI).2
        · intro J hJ
          obtain ⟨I, hI, hIJ⟩ := forall2_mem_right hpe₂ hJ
          obtain ⟨hIm, hSelI⟩ := List.mem_filter.mp hI
          have hSelF : Sel I = false := by simpa using hSelI
          exact ⟨(hSel I J hIJ).symm.trans hSelF, hIJ.recd ▸ hsp.2 I hIm hSelF⟩
      exact ⟨⟨(z₁, z₂), hmg⟩,
        hgetBlocks_eq z₁ bs₁ hlay₁, hgetBlocks_eq z₂ bs₂ hlay₂,
        hpe₁, hpe₂, rfl, rfl,
        hmerge_bs.symm ▸ hpw, hdisj_bs, hfree₂, g_cast, hgval, rfl, rfl⟩
  -- Inverse merge map bundled with its proof payload
  let invData : ∀ (pr : { pr : Placed hd Q ε h p x w × Placed hd Q ε h p x w //
        Mergeable hd Q ε h p x w Sel pr.1 pr.2 }),
      { z : { z : Placed hd Q ε h p x w // Splittable hd Q ε h p x w Sel z } //
        let z₁ := pr.1.1
        let z₂ := pr.1.2
        let bs₁ := getBlocks z₁
        let bs₂ := getBlocks z₂
        getBlocks z.1 = mergeBlocks bs₁ bs₂ ∧
        z.1.1.2 = (mergeParts z₁.1.2 z₂.1.2).map (Transport.part (Path.replayAt L₀ p x P₀ z.1.1.1)) ∧
        z.1.1.2.filter Sel = z₁.1.2.map (Transport.part (Path.replayAt L₀ p x P₀ z.1.1.1)) ∧
        z.1.1.2.filter (fun I => !Sel I) = z₂.1.2.map (Transport.part (Path.replayAt L₀ p x P₀ z.1.1.1)) ∧
        blocksOf Sel z.1.1.2 (getBlocks z.1) = bs₁ ∧
        blocksOf (fun I => !Sel I) z.1.1.2 (getBlocks z.1) = bs₂ ∧
        ∃ (hpw : (mergeBlocks bs₁ bs₂).Pairwise fun b₁ b₂ => b₁.span.2 + (L₀).block.g < b₂.span.1)
          (hdisj : ∀ B ∈ bs₁, B ∉ bs₂)
          (hfree₂ : ∀ B ∈ bs₂, D4.kind B.terminal ≠ .wall ∧
            ∀ n ∈ P₀, n + (L₀).block.g < B.span.1 ∨ B.span.2 + (L₀).block.g < n)
          (g₁ : Slice.Grouped L₀ p x P₀ bs₁) (g₂ : Slice.Grouped L₀ p x P₀ bs₂),
          g₁.val = z₁.1.1 ∧ g₂.val = z₂.1.1 ∧
          z.1.1.1 = ((groupedMergeEquiv hd Q ε h p x w hx hw θ bs₁ bs₂ hpw hdisj hfree₂).1.symm
            (g₁, g₂)).val } :=
    fun ⟨⟨z₁, z₂⟩, hmg⟩ => by
      let bs₁ := getBlocks z₁
      let bs₂ := getBlocks z₂
      have hgb₁ := hgetBlocks z₁
      have hgb₂ := hgetBlocks z₂
      let g₁ : Slice.Grouped L₀ p x P₀ bs₁ := hgb₁.choose
      let g₂ : Slice.Grouped L₀ p x P₀ bs₂ := hgb₂.choose
      have hg1val : g₁.val = z₁.1.1 := hgb₁.choose_spec.1
      have hg2val : g₂.val = z₂.1.1 := hgb₂.choose_spec.1
      have hlay₁ : Layout L₀ p (Path.replayAt L₀ p x P₀ g₁.val) bs₁ z₁.1.2 :=
        hg1val.symm ▸ hgb₁.choose_spec.2
      have hlay₂ : Layout L₀ p (Path.replayAt L₀ p x P₀ g₂.val) bs₂ z₂.1.2 :=
        hg2val.symm ▸ hgb₂.choose_spec.2
      have ⟨hpw₁, hord₁⟩ := pairwise_of_grouped hd L₀ p x hr hg w g₁
      have ⟨hpw₂, hord₂⟩ := pairwise_of_grouped hd L₀ p x hr hg w g₂
      have hcomp₁ : compatible L₀ p x w z₁.1.2 := ((Occurrence.placed_mem L₀ p x w).mp z₁.2).2
      have hcomp₂ : compatible L₀ p x w z₂.1.2 := ((Occurrence.placed_mem L₀ p x w).mp z₂.2).2
      have hfa₁ := forall2_shape_of_layout hlay₁ hcomp₁
      have hfa₂ := forall2_shape_of_layout hlay₂ hcomp₂
      have hsep : ∀ B₁ ∈ bs₁, ∀ B₂ ∈ bs₂,
          B₁.span.2 + (L₀).block.g < B₂.span.1 ∨ B₂.span.2 + (L₀).block.g < B₁.span.1 := by
        intro B₁ hB₁ B₂ hB₂
        obtain ⟨I₁, hI₁, hIB₁⟩ := forall2_mem_right hfa₁ hB₁
        obtain ⟨I₂, hI₂, hIB₂⟩ := forall2_mem_right hfa₂ hB₂
        have hs_dj := sites_disjoint_of_footprint hmg.1 hI₁ hI₂
        have hne₁ : z₁.1.2 ≠ [] := fun he => by simp [he] at hI₁
        have hne₂ : z₂.1.2 ≠ [] := fun he => by simp [he] at hI₂
        have hwf₁ := ((hcomp₁.resolve_left hne₁).2.1 I₁ hI₁).1
        have hwf₂ := ((hcomp₂.resolve_left hne₂).2.1 I₂ hI₂).1
        have hpad_dj := pad_disjoint_of_sites hg1 hwf₁ hwf₂ hs_dj
        have hf₂ : 1 ≤ B₂.span.1 := by
          rw [← hIB₂.1]
          exact hwf₂.2.1.resolve_right (hmg.2.2 I₂ hI₂).2
        have hpd : Disjoint (padIv (L₀).block.g B₁.span.1 B₁.span.2)
            (padIv (L₀).block.g B₂.span.1 B₂.span.2) := by
          rw [← hIB₁.1, ← hIB₁.2.1, ← hIB₂.1, ← hIB₂.2.1]
          exact hpad_dj
        exact gap_of_pad_disjoint hg1 (hord₁ B₁ hB₁) (hord₂ B₂ hB₂) hf₂ hpd
      have hpw := mergeBlocks_pairwise (L₀).block.g bs₁ bs₂ hpw₁ hpw₂ hord₁ hord₂ hsep
      have hdisj_bs : ∀ B ∈ bs₁, B ∉ bs₂ := by
        intro B h1 h2
        have ho := hord₁ B h1
        rcases hsep B h1 B h2 with h | h <;> omega
      have hfree₂ : ∀ B ∈ bs₂, D4.kind B.terminal ≠ .wall ∧
          ∀ n ∈ P₀, n + (L₀).block.g < B.span.1 ∨ B.span.2 + (L₀).block.g < n := by
        intro B hB
        obtain ⟨I, hI, hIB⟩ := forall2_mem_right hfa₂ hB
        exact hclear_of_placed z₂ B I hI (hg2val ▸ hIB.2.2.2) (hmg.2.2 I hI).2
      let bs := mergeBlocks bs₁ bs₂
      let ge := groupedMergeEquiv hd Q ε h p x w hx hw θ bs₁ bs₂ hpw hdisj_bs hfree₂
      let g := ge.1.symm (g₁, g₂)
      let a := Path.replayAt L₀ p x P₀ g.val
      have hge_sym := ge.2 g
      rw [ge.1.apply_symm_apply] at hge_sym
      have ⟨hpe₁, hlay₁_a⟩ := forall2_partEquiv_map hlay₁ (fun C hC =>
        ⟨(hge_sym.1 C hC).2.1, (hge_sym.1 C hC).2.2.symm⟩)
      have ⟨hpe₂, hlay₂_a⟩ := forall2_partEquiv_map hlay₂ (fun B hB =>
        ⟨(hge_sym.2 B hB).2.1, (hge_sym.2 B hB).2.2.symm⟩)
      let c := (mergeParts z₁.1.2 z₂.1.2).map (Transport.part a)
      have hlay_c : Layout L₀ p a bs c := by
        rw [show c = mergeParts (z₁.1.2.map (Transport.part a)) (z₂.1.2.map (Transport.part a)) from
          (mergeParts_map_part a z₁.1.2 z₂.1.2).symm]
        exact mergeParts_map_hist (L := L₀) (p := p) (a := a) _ _ bs₁ bs₂
          (forall2_shape_map_part hfa₁ fun C hC => (hge_sym.1 C hC).2.1)
          (forall2_shape_map_part hfa₂ fun B hB => (hge_sym.2 B hB).2.1)
      have hflt_c : c.filter Sel = z₁.1.2.map (Transport.part a) ∧
          c.filter (fun I => !Sel I) = z₂.1.2.map (Transport.part a) := by
        rw [show c = mergeParts (z₁.1.2.map (Transport.part a)) (z₂.1.2.map (Transport.part a)) from
          (mergeParts_map_part a z₁.1.2 z₂.1.2).symm]
        refine mergeParts_filter Sel _ _ ?_ ?_
        · intro J hJ
          obtain ⟨I, hI, hIJ⟩ := forall2_mem_right hpe₁ hJ
          rw [← hSel I J hIJ]; exact hmg.2.1 I hI
        · intro J hJ
          obtain ⟨I, hI, hIJ⟩ := forall2_mem_right hpe₂ hJ
          rw [← hSel I J hIJ]; exact (hmg.2.2 I hI).1
      have hdj_c : Disjoint (Fibre.footprint L₀ (c.filter Sel))
          (Fibre.footprint L₀ (c.filter fun I => !Sel I)) := by
        rw [hflt_c.1, hflt_c.2, footprint_map_part, footprint_map_part]
        exact hmg.1
      have hIp_c : ∀ I ∈ c, InPad L₀ I := by
        intro I hI
        obtain ⟨J, hJ, rfl⟩ := List.mem_map.mp hI
        have hJ_or : J ∈ z₁.1.2 ∨ J ∈ z₂.1.2 :=
          List.mem_append.mp ((mergeParts_perm z₁.1.2 z₂.1.2).subset hJ)
        have hIpJ : InPad L₀ J := by
          rcases hJ_or with h1 | h2
          · exact inPad_of_placed hr hg z₁.2 h1
          · exact inPad_of_placed hr hg z₂.2 h2
        exact ⟨hIpJ.marks_sub, hIpJ.pos_sub, hIpJ.rid_div, hIpJ.words_sub⟩
      have hcomp_c : compatible L₀ p x w c :=
        (compatible_split_iff hg1 c Sel hdj_c hIp_c).mpr
          ⟨hflt_c.1 ▸ Transport.compatible_map L₀ p x w a hcomp₁,
           hflt_c.2 ▸ Transport.compatible_map L₀ p x w a hcomp₂⟩
      have hz_mem : (g.val, c) ∈ Occurrence.placed L₀ p x w :=
        (Occurrence.placed_mem L₀ p x w).mpr
          ⟨⟨g.property.1, Occurrence.split_of_compatible hd hr hg g hlay_c hcomp_c⟩, hcomp_c⟩
      let z : Placed hd Q ε h p x w := ⟨(g.val, c), hz_mem⟩
      have hsp_z : Splittable hd Q ε h p x w Sel z := by
        refine ⟨hdj_c, fun I hI hSelF => ?_⟩
        have hI2 : I ∈ c.filter (fun J => !Sel J) := List.mem_filter.mpr ⟨hI, by simp [hSelF]⟩
        rw [hflt_c.2] at hI2
        obtain ⟨J, hJ, rfl⟩ := List.mem_map.mp hI2
        exact (hmg.2.2 J hJ).2
      have hbs_eq : getBlocks z = bs := hgetBlocks_eq z bs hlay_c
      have hbo1 : blocksOf Sel c (getBlocks z) = bs₁ := by
        rw [hbs_eq]
        have hl := layout_blocksOf Sel hlay_c
        rw [hflt_c.1] at hl
        exact layout_unique hl hlay₁_a
      have hbo2 : blocksOf (fun I => !Sel I) c (getBlocks z) = bs₂ := by
        rw [hbs_eq]
        have hl := layout_blocksOf (fun I => !Sel I) hlay_c
        rw [hflt_c.2] at hl
        exact layout_unique hl hlay₂_a
      exact ⟨⟨z, hsp_z⟩, hbs_eq, rfl, hflt_c.1, hflt_c.2, hbo1, hbo2,
        hpw, hdisj_bs, hfree₂, g₁, g₂, hg1val, hg2val, rfl⟩
  let e : { z : Placed hd Q ε h p x w // Splittable hd Q ε h p x w Sel z } ≃
          { pr : Placed hd Q ε h p x w × Placed hd Q ε h p x w //
            Mergeable hd Q ε h p x w Sel pr.1 pr.2 } :=
    { toFun := fun z => (fwdData z).1
      invFun := fun pr => (invData pr).1
      left_inv := fun z => by
        let pr := (fwdData z).1
        obtain ⟨hbs1, hbs2, _, _, hc1, hc2, hpw, hdisj, hfree₂, g_cast, hg_cast, hz1, hz2⟩ :=
          (fwdData z).2
        let z' := (invData pr).1
        obtain ⟨_, hc', _, _, _, _, hpw', hdisj', hfree₂', g₁', g₂', hg1', hg2', hz'⟩ :=
          (invData pr).2
        have hidx_eq : z'.1.1.1 = z.1.1.1 := by
          rw [hz', ← hg_cast]
          exact groupedMergeEquiv_left_val hd Q ε h p x w hx hw θ hbs1 hbs2
            g_cast g₁' g₂' (hg1'.trans hz1) (hg2'.trans hz2)
        have hc_eq : z'.1.1.2 = z.1.1.2 := by
          rw [hc', hidx_eq, hc1, hc2]
          have hmp : ∀ (a₁ a₂ a : Replay d x.t) (l₁ l₂ : List (Part d x.t)),
              (mergeParts (l₁.map (Transport.part a₁)) (l₂.map (Transport.part a₂))).map (Transport.part a) =
              (mergeParts l₁ l₂).map (Transport.part a) := by
            intro a₁ a₂ a l₁
            induction l₁ with
            | nil => intro l₂; simp [List.map_map, Function.comp_def]
            | cons I l₁ ih₁ =>
              intro l₂
              induction l₂ with
              | nil => simp [List.map_map, Function.comp_def]
              | cons J l₂ ih₂ =>
                simp only [List.map_cons]
                unfold mergeParts
                have hI : (Transport.part a₁ I).recd.base.first = I.recd.base.first := rfl
                have hJ : (Transport.part a₂ J).recd.base.first = J.recd.base.first := rfl
                rw [hI, hJ]
                split_ifs
                · simp only [List.map_cons, Transport.twice_part]
                  congr 1
                  simpa only [List.map_cons] using ih₁ (J :: l₂)
                · simp only [List.map_cons, Transport.twice_part]
                  exact congrArg (Transport.part a J :: ·) ih₂
          rw [hmp]
          obtain ⟨g0, hg0, hlay0⟩ := hgetBlocks z.1
          have ⟨hpw0, hord0⟩ := pairwise_of_grouped hd L₀ p x hr hg w g0
          have hcomp0 : compatible L₀ p x w z.1.1.2 := ((Occurrence.placed_mem L₀ p x w).mp z.1.2).2
          have hpw_c := pairwise_parts_of_layout (hg0.symm ▸ hlay0) hcomp0 hpw0 hord0
          rw [mergeParts_eq_of_pairwise z.1.1.2 Sel hpw_c, map_part_eq_self hlay0]
        exact Subtype.ext (Subtype.ext (Prod.ext hidx_eq hc_eq))
      right_inv := fun pr => by
        let z := (invData pr).1
        obtain ⟨hbs_z, _, hflt1, hflt2, hbo1, hbo2, hpw, hdisj, hfree₂, g₁, g₂, hg1, hg2, hz⟩ :=
          (invData pr).2
        let pr' := (fwdData z).1
        obtain ⟨_, _, _, _, hc1', hc2', hpw', hdisj', hfree₂', g_cast', hg_cast', hz1', hz2'⟩ :=
          (fwdData z).2
        have ⟨hidx1, hidx2⟩ := groupedMergeEquiv_right_val hd Q ε h p x w hx hw θ hbo1 hbo2
          (hpw' := hpw') (hdisj' := hdisj') (hfree₂' := hfree₂')
          g₁ g₂ g_cast' (hg_cast'.trans hz)
        have h1_idx : pr'.1.1.1.1 = pr.1.1.1.1 := hz1'.trans (hidx1.trans hg1)
        have h2_idx : pr'.1.2.1.1 = pr.1.2.1.1 := hz2'.trans (hidx2.trans hg2)
        obtain ⟨_, _, hlay1⟩ := hgetBlocks pr.1.1
        obtain ⟨_, _, hlay2⟩ := hgetBlocks pr.1.2
        have h1_c : pr'.1.1.1.2 = pr.1.1.1.2 := by
          rw [hc1', h1_idx, hflt1, List.map_map]
          have hcomp : Transport.part (Path.replayAt L₀ p x P₀ pr.1.1.1.1) ∘
              Transport.part (Path.replayAt L₀ p x P₀ z.1.1.1) =
              Transport.part (Path.replayAt L₀ p x P₀ pr.1.1.1.1) := funext fun I => rfl
          rw [hcomp, map_part_eq_self hlay1]
        have h2_c : pr'.1.2.1.2 = pr.1.2.1.2 := by
          rw [hc2', h2_idx, hflt2, List.map_map]
          have hcomp : Transport.part (Path.replayAt L₀ p x P₀ pr.1.2.1.1) ∘
              Transport.part (Path.replayAt L₀ p x P₀ z.1.1.1) =
              Transport.part (Path.replayAt L₀ p x P₀ pr.1.2.1.1) := funext fun I => rfl
          rw [hcomp, map_part_eq_self hlay2]
        exact Subtype.ext (Prod.ext (Subtype.ext (Prod.ext h1_idx h1_c))
          (Subtype.ext (Prod.ext h2_idx h2_c))) }
  refine ⟨e, fun z => ?_⟩
  obtain ⟨_, _, hpe1, hpe2, _, _, _, _, _, _, _, _, _⟩ := (fwdData z).2
  have hp := perm_filter_append_not z.1.1.2 Sel
  have hs1 : List.Forall₂ (altAgy.PartEquiv L₀ p x w) (z.1.1.2.filter Sel) (e z).1.1.1.2 :=
    hpe1.imp fun _ _ h => h.toSites
  have hs2 : List.Forall₂ (altAgy.PartEquiv L₀ p x w) (z.1.1.2.filter fun I => !Sel I) (e z).1.2.1.2 :=
    hpe2.imp fun _ _ h => h.toSites
  refine ⟨hp, hs1, hs2, ?_, ?_⟩
  · rw [footprint_perm L₀ hp, footprint_append,
      footprint_of_forall2_sites hs1, footprint_of_forall2_sites hs2]
  · rw [matDarts_perm x hp, matDarts_append,
      matDarts_of_forall2_sites hs1, matDarts_of_forall2_sites hs2]

end SplitPlaced

end CritFPTAS.CA1V2J.P16.altAgy.W2
end
