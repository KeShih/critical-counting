import CritFPTAS.CA1V2_P7K_S1_Linear

/-!
# CA-1 v2, P7K, Step 1. Sub-interface: the filters are harmless (cover.md:52–62)

`Step1` (CA1V2_P7K_I.lean) says that removing the geometric filter `D4.filterPair` from the
menus of a residual history adds only placements of total zero. This module splits it into
four pieces, each an exact `Prop` on the concrete objects, and proves the assembly
`step1_of_pieces` (piece 1e, sorry-free).

* `Piece1a` (filter skeleton): `D4.filterPair` reads its two records only through their row
  labels (`S1.erRec`: rows with term, face, cap and query erased, no read requests).
* `Piece1b` (matrix contact, cover.md:56, projection.md:173): a matrix match failing
  `D4.unshifted` gives a row whose class sum vanishes (`S1.Vanishes`).
* `Piece1c` (scalar shifted, cover.md:60): a scalar arrow failing `D4.scalarTest` other than on an
  unshifted face of a free terminal gives a vanishing row class. This includes the arrows on a
  wall, on a preceding stretch and on a shifted (star) face, failing `D4.shifted`; and the
  malformed arrows (no witness, a face index out of range, an output that is not a scalar
  destination), which a decorated placement does not have.
* `Piece1d` (scalar unshifted and (G9), cover.md:56–62, shortening.md:32–34): a scalar arrow on
  an unshifted face of a free terminal (`S1.FreeFace`) failing `D4.unshifted` or
  `FGeom.FG9s` gives a vanishing row class.

The vanishing row need not be the row whose filter fails: for an unshifted contact it is the
earlier of the two issuers (cover.md:56, "irrespective of the arrow orientation"), for (G9) the
receiving trajectory (shortening.md:32).

**Assembly (1e).** A placement of `placedNF` that fails a filter is in the class of its first
row with vanishing class sum; the class is the term and (B22) face menu of that row,
restricted to the windows allowed in the placement (`S1.winOK`). The class is a fibre of
the placements failing a filter (`decorate_swap`, `validNF_swap`, `C5_swap`, `row_self`), and
its total is zero by product linearity (`class_sum_zero`).
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P7K
open Finset MeasureTheory AH ReadoutAsm CA2 SC.Phi SC.Words
open S1

set_option maxHeartbeats 3200000
set_option maxRecDepth 4096

variable {d m : ℕ}

/-! ## The pieces -/

/-- **Piece 1a (filter skeleton).** `D4.filterPair` reads its records only through their
row labels: term, (B22) face, cap and query of every row, the read requests and the auxiliary
grade are not read. -/
def Piece1a (d : ℕ) : Prop :=
  ∀ (L : Plan d) (x : Instc d) (w : Word d x.t) (I I' J J' : IRec2 d),
    erRec I = erRec I' → erRec J = erRec J' →
      (D4.filterPair L x w I J ↔ D4.filterPair L x w I' J')

section Pieces
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)

/-- A placement of the unfiltered menu of a grouping of a residual final on a live path. -/
def Placed (w : Word d x.t) (c : List (Part d x.t)) : Prop :=
  x.P.live w ∧ ∃ r ∈ P7.residual L₀ p x w, ∃ bs ∈ D4.group (L₀).block.g r r.work [],
    c ∈ placedNF L₀ p x w (bs.map (D4.restrictTo (L₀).block.g p.R r))

/-- **Piece 1b (matrix contact, cover.md:56, projection.md:173).** A matrix match whose
issuers fail `D4.unshifted` gives a row of the placement with vanishing class sum. -/
def Piece1b : Prop :=
  OK (L₀).K ε p x → ∀ (w : Word d x.t) (c : List (Part d x.t)), Placed hd Q ε h p x w c →
    ∀ i j : Fin c.length, ∀ q ∈ D4.rows (D4.placed c i),
      q.1.tgt = some (D4.placed c j).base.tmark → q.1.ch = .mat →
      ¬ (∃ y ∈ D4.rows (D4.placed c j), q.2.rcv = some y.2.rid ∧
          D4.unshifted (L₀).block x w q.1.pos y.1.pos (D4.testLeg q.1) (D4.mainLeg y.1)) →
      ∃ a k, Vanishes L₀ p x w c a k

/-- **Piece 1c (scalar shifted, cover.md:60).** A scalar arrow failing `D4.scalarTest`, other
than on an unshifted face of a free terminal, gives a row with vanishing class sum. -/
def Piece1c : Prop :=
  OK (L₀).K ε p x → ∀ (w : Word d x.t) (c : List (Part d x.t)), Placed hd Q ε h p x w c →
    ∀ i j : Fin c.length, ∀ q ∈ D4.rows (D4.placed c i),
      q.1.tgt = some (D4.placed c j).base.tmark → q.1.ch ≠ .mat →
      ¬ FreeFace L₀ x w (D4.placed c j) q →
      ¬ D4.scalarTest L₀ x w (D4.placed c i) (D4.placed c j) q →
      ∃ a k, Vanishes L₀ p x w c a k

/-- **Piece 1d (scalar unshifted and (G9), cover.md:56–62, shortening.md:32–34).** A scalar
arrow on an unshifted face of a free terminal failing `D4.scalarTest` (`D4.unshifted` or
`FGeom.FG9s`) gives a row with vanishing class sum. -/
def Piece1d : Prop :=
  OK (L₀).K ε p x → ∀ (w : Word d x.t) (c : List (Part d x.t)), Placed hd Q ε h p x w c →
    ∀ i j : Fin c.length, ∀ q ∈ D4.rows (D4.placed c i),
      q.1.tgt = some (D4.placed c j).base.tmark → q.1.ch ≠ .mat →
      FreeFace L₀ x w (D4.placed c j) q →
      ¬ D4.scalarTest L₀ x w (D4.placed c i) (D4.placed c j) q →
      ∃ a k, Vanishes L₀ p x w c a k

end Pieces

/-! ## Assembly -/

namespace S1

open Classical in
/-- The least witness of a predicate on `ℕ` (`0` if there is none). -/
def least (P : ℕ → Prop) : ℕ := if hv : ∃ n, P n then Nat.find hv else 0

theorem least_spec {P : ℕ → Prop} (h : ∃ n, P n) : P (least P) := by
  classical
  unfold least
  rw [dif_pos h]
  exact Nat.find_spec h

/-- The row at position `k` of part `a`. -/
def rowAt {x : Instc d} (c : List (Part d x.t)) (a k : ℕ) : Option (D4.Inc d) :=
  (c[a]?).bind fun P => (D4.rows P.recd)[k]?

section Classes
variable (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)

/-- The code of the first vanishing row. -/
def firstV (c : List (Part d x.t)) : ℕ :=
  least fun n => Vanishes L p x w c n.unpair.1 n.unpair.2

/-- The placement with the label of row `k` of part `a` in place of the row. -/
def eraseAt (c : List (Part d x.t)) (a k : ℕ) : List (Part d x.t) :=
  match rowAt c a k with
  | some q => swap L x c a k (er q.1)
  | none => c

/-- The class key: the first vanishing row and the placement with that row erased. -/
def key (c : List (Part d x.t)) : ℕ × List (Part d x.t) :=
  (firstV L p x w c, eraseAt L x c (firstV L p x w c).unpair.1 (firstV L p x w c).unpair.2)

theorem rowAt_swap (c : List (Part d x.t)) (a k : ℕ) (t : RowD) :
    rowAt (swap L x c a k t) a k = (rowAt c a k).map (swapInc · t) := by
  unfold rowAt
  rw [getElem?_swap, if_pos rfl]
  cases c[a]? with
  | none => rfl
  | some P =>
    simp only [Option.map_some, Option.bind_some]
    show (D4.rows (swapRec P.recd k t))[k]? = _
    rw [rows_swapRec, List.getElem?_modify]
    have h1 : ∀ y : D4.Inc d, (if k = k then swapInc y t else y) = swapInc y t := fun y => if_pos rfl
    simp only [h1]
    cases (D4.rows P.recd)[k]? <;> rfl

open Classical in
theorem vanishes_iff (c : List (Part d x.t)) (a k : ℕ) :
    Vanishes L p x w c a k ↔ ∃ P q, c[a]? = some P ∧ (D4.rows P.recd)[k]? = some q ∧
      D4.short q.1 = true ∧ ∀ s : Fin d, q.1.slot = some s.val → ∀ η : Ω L p x,
        ((rowMenu L x w s q.2.nm.isNone q.1).map fun t =>
          if winOK x w c t then P7.averagedRow L p x w η (P.recd, swapInc q t) (P7.deliveries x w c)
          else 0).sum = 0 := by
  unfold Vanishes
  simp only [Option.mem_def]
  constructor
  · rintro ⟨P, hP, q, hq, h⟩; exact ⟨P, q, hP, hq, h⟩
  · rintro ⟨P, q, hP, hq, h⟩; exact ⟨P, hP, q, hq, h⟩

theorem winOK_swap (c : List (Part d x.t)) (a k : ℕ) (t u : RowD) :
    winOK x w (swap L x c a k t) u ↔ winOK x w c u := by
  unfold winOK
  have hm := marks_swap L x c a k t
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun P hP => ?_, h2⟩
    have : P.recd.base.marks ∈ (swap L x c a k t).map fun P => P.recd.base.marks := by
      rw [hm]; exact List.mem_map.mpr ⟨P, hP, rfl⟩
    obtain ⟨P', hP', he⟩ := List.mem_map.mp this
    rw [← he]; exact h1 P' hP'
  · rintro ⟨h1, h2⟩
    refine ⟨fun P hP => ?_, h2⟩
    have : P.recd.base.marks ∈ c.map fun P => P.recd.base.marks := by
      rw [← hm]; exact List.mem_map.mpr ⟨P, hP, rfl⟩
    obtain ⟨P', hP', he⟩ := List.mem_map.mp this
    rw [← he]; exact h1 P' hP'

open Classical in
/-- **The vanishing rows are the same along a class.** -/
theorem vanishes_swap {c : List (Part d x.t)} {a k : ℕ} {P : Part d x.t} {q : D4.Inc d}
    (hP : c[a]? = some P) (hq : (D4.rows P.recd)[k]? = some q) {t : RowD} (he : er t = er q.1)
    (a' k' : ℕ) : Vanishes L p x w (swap L x c a k t) a' k' ↔ Vanishes L p x w c a' k' := by
  have hpos : t.pos = q.1.pos := (er_fields he).1
  have hD := deliveries_swap L x w hP hq hpos
  have hW : ∀ u, winOK x w (swap L x c a k t) u ↔ winOK x w c u := winOK_swap L x w c a k t
  have hrow : ∀ q' : D4.Inc d, ∀ D, ∀ η : Ω L p x,
      P7.averagedRow L p x w η ((swapPart L x P k t).recd, q') D = P7.averagedRow L p x w η (P.recd, q') D :=
    fun q' D η => averagedRow_swapRec η P.recd k t (fun hk => by
      have := List.getElem?_eq_getElem hk
      rw [hq] at this; rw [← Option.some.inj this]; exact hpos) q' D
  rw [vanishes_iff, vanishes_iff]
  simp only [hD, hW]
  rw [getElem?_swap]
  by_cases haa : a = a'
  · subst haa
    rw [if_pos rfl, hP]
    simp only [Option.map_some, Option.some.injEq, exists_and_left, exists_eq_left']
    show (∃ q', (D4.rows (swapRec P.recd k t))[k']? = some q' ∧ _) ↔ ∃ q', (D4.rows P.recd)[k']? = some q' ∧ _
    rw [rows_swapRec, List.getElem?_modify]
    by_cases hkk : k = k'
    · subst hkk
      have h1 : ∀ y : D4.Inc d, (if k = k then swapInc y t else y) = swapInc y t := fun y => if_pos rfl
      simp only [h1]
      rw [hq]
      simp only [Option.map_eq_map, Option.map_some, Option.some.injEq, exists_eq_left']
      have hsh : D4.short t = D4.short q.1 := short_of_er he
      have hsl : t.slot = q.1.slot := (er_fields he).2.2.1
      have hmenu : ∀ s dir, rowMenu L x w s dir t = rowMenu L x w s dir q.1 := fun s dir =>
        rowMenu_congr L x w s dir he
      show (D4.short t = true ∧ ∀ s : Fin d, t.slot = some s.val → ∀ η : Ω L p x,
          ((rowMenu L x w s (setRd t q.2).nm.isNone t).map fun t' =>
            if winOK x w c t' then P7.averagedRow L p x w η ((swapPart L x P k t).recd,
              swapInc (swapInc q t) t') (P7.deliveries x w c) else 0).sum = 0) ↔ _
      simp only [hsh, hsl, hmenu, swapInc_swapInc, hrow]
      rfl
    · have h2 : ∀ y : D4.Inc d, (if k = k' then swapInc y t else y) = y := fun y => if_neg hkk
      simp only [h2, id_map']
      simp only [hrow]
  · rw [if_neg haa]

theorem firstV_swap {c : List (Part d x.t)} {a k : ℕ} {P : Part d x.t} {q : D4.Inc d}
    (hP : c[a]? = some P) (hq : (D4.rows P.recd)[k]? = some q) {t : RowD} (he : er t = er q.1) :
    firstV L p x w (swap L x c a k t) = firstV L p x w c := by
  unfold firstV
  have hfun : (fun n : ℕ => Vanishes L p x w (swap L x c a k t) n.unpair.1 n.unpair.2) =
      fun n : ℕ => Vanishes L p x w c n.unpair.1 n.unpair.2 :=
    funext fun n => propext (vanishes_swap L p x w hP hq he _ _)
  rw [hfun]

theorem eraseAt_swap {c : List (Part d x.t)} {a k : ℕ} {P : Part d x.t} {q : D4.Inc d}
    (hP : c[a]? = some P) (hq : (D4.rows P.recd)[k]? = some q) {t : RowD} (he : er t = er q.1) :
    eraseAt L x (swap L x c a k t) a k = eraseAt L x c a k := by
  have hr : rowAt c a k = some q := by unfold rowAt; rw [hP]; exact hq
  unfold eraseAt
  rw [rowAt_swap, hr]
  simp only [Option.map_some]
  show swap L x (swap L x c a k t) a k (er t) = swap L x c a k (er q.1)
  rw [swap_swap, he]

end Classes

theorem placedNF_iff (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)
    (hs : List (Replay d x.t)) (c : List (Part d x.t)) :
    c ∈ placedNF L p x w hs ↔ c ∈ D4.decorate L p x w hs ∧ c ≠ [] ∧ validNF L x w c := by
  classical
  unfold placedNF
  simp only [List.mem_filter, mem_toList, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    decide_eq_true_eq]
  constructor
  · rintro ⟨⟨hm, hn⟩, hd, hv⟩
    rw [P7.Stretch.menu_hist L p x hm] at hd
    exact ⟨hd, hn, hv⟩
  · rintro ⟨hd, hn, hv⟩
    have hm : c ∈ D4.menus L p x hs :=
      mem_biUnion.mpr ⟨w, mem_univ _, List.mem_toFinset.mpr hd⟩
    exact ⟨⟨hm, hn⟩, by rw [P7.Stretch.menu_hist L p x hm]; exact hd, hv⟩

theorem placedNF_nodup (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)
    (hs : List (Replay d x.t)) : (placedNF L p x w hs).Nodup := by
  classical
  unfold placedNF
  exact ((nodup_toList _).filter _).filter _

open Classical in
theorem placedMenu_eq (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)
    (hs : List (Replay d x.t)) : P7.Stretch.placedMenu L p x w hs =
      (placedNF L p x w hs).filter fun c => decide (D4.valid L x w c) := by
  classical
  unfold P7.Stretch.placedMenu placedNF
  simp only [List.filter_filter]
  refine List.filter_congr fun c _ => ?_
  by_cases hn : c = []
  · subst hn; simp
  · have hcomp : compatible L p x w c ↔
        c ∈ D4.decorate L p x w (c.map Part.hist) ∧ D4.valid L x w c := by
      unfold compatible
      simp [hn]
    have he : c.isEmpty = false := by simpa using hn
    rw [he]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_false, and_true]
    rw [hcomp]
    constructor
    · rintro ⟨hd, hv⟩
      exact ⟨hv, hd, ((valid_iff c).mp hv).1⟩
    · rintro ⟨hv, hd, -⟩
      exact ⟨hd, hv⟩

end S1

/-! ## The assembly -/


namespace S1

section Fibre
variable (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t) (Q : Quadrature d m)
  (ρ : Fin x.t → Fin m)

open Classical in
/-- The placements of the unfiltered menu that fail a filter. -/
def failing (hs : List (Replay d x.t)) : Finset (List (Part d x.t)) :=
  ((placedNF L p x w hs).filter fun c => !decide (D4.valid L x w c)).toFinset

open Classical in
theorem mem_failing {hs : List (Replay d x.t)} {c : List (Part d x.t)} :
    c ∈ failing L p x w hs ↔
      c ∈ D4.decorate L p x w hs ∧ c ≠ [] ∧ validNF L x w c ∧ ¬ D4.valid L x w c := by
  unfold failing
  rw [List.mem_toFinset, List.mem_filter, placedNF_iff]
  simp only [Bool.not_eq_true', decide_eq_false_iff_not, and_assoc]

theorem sum_filter_eq {α : Type} (l : List α) (P : α → Bool) (f : α → ℂ) :
    (l.map f).sum = ((l.filter P).map f).sum + ((l.filter fun a => !P a).map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih => cases hp : P a <;> simp [hp, ih] <;> ring

theorem list_sum_ite {α : Type} (l : List α) (P : α → Prop) [DecidablePred P] (g : α → ℂ) :
    (l.map fun a => if P a then g a else 0).sum = ((l.filter fun a => decide (P a)).map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih => by_cases hp : P a <;> simp [hp, ih]

open Classical in
/-- **The fibres of the failing placements have total zero.** -/
theorem fibre_zero (hC : 1 ≤ L.block.Caux) (hh : ContDiff ℝ 2 (D6.Grid L p x).hProm) (hd : 2 ≤ d)
    (hL : 1 ≤ L.block.Lblk) (hb : 2 ≤ L.block.bblk) (hk : (D6.Grid L p x).Ok) (h1a : Piece1a d)
    (hs : List (Replay d x.t))
    (hex : ∀ c ∈ failing L p x w hs, ∃ a k, Vanishes L p x w c a k) :
    ∑ c ∈ failing L p x w hs, P7.averagedTarget L p x Q w ρ c = 0 := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := key L p x w)
    (t := (failing L p x w hs).image (key L p x w)) (fun c hc => Finset.mem_image_of_mem _ hc)]
  refine Finset.sum_eq_zero fun y hy => ?_
  obtain ⟨c₀, hc₀, rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨hdec₀, hne₀, hv₀, hnv₀⟩ := (mem_failing L p x w).mp hc₀
  have hspec : ∀ c ∈ failing L p x w hs,
      Vanishes L p x w c (firstV L p x w c).unpair.1 (firstV L p x w c).unpair.2 := by
    intro c hc
    obtain ⟨a, k, hak⟩ := hex c hc
    exact least_spec (P := fun n : ℕ => Vanishes L p x w c n.unpair.1 n.unpair.2)
      ⟨Nat.pair a k, by simpa using hak⟩
  have hV₀ := hspec c₀ hc₀
  obtain ⟨P₀, q₀, hP₀, hq₀, hsh₀, hvan₀⟩ := (vanishes_iff L p x w c₀ _ _).mp hV₀
  obtain ⟨⟨s₀, hsl₀, -⟩, -, -⟩ := row_self hdec₀ hP₀ hq₀ hsh₀
  set a := (firstV L p x w c₀).unpair.1 with ha
  set k := (firstV L p x w c₀).unpair.2 with hk'
  have hr₀ : rowAt c₀ a k = some q₀ := by unfold rowAt; rw [hP₀]; exact hq₀
  let T := (rowMenu L x w s₀ q₀.2.nm.isNone q₀.1).filter fun t => decide (winOK x w c₀ t)
  have hTnd : T.Nodup := (rowMenu_nodup s₀ _ _).filter _
  have hTer : ∀ t ∈ T, er t = er q₀.1 := fun t ht => er_of_mem (List.mem_filter.mp ht).1
  have hkey₀ : key L p x w c₀ = (firstV L p x w c₀, eraseAt L x c₀ a k) := rfl
  have hfib : (failing L p x w hs).filter (fun c => key L p x w c = key L p x w c₀) =
      T.toFinset.image (swap L x c₀ a k) := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_image, List.mem_toFinset]
    constructor
    · rintro ⟨hc, hkc⟩
      obtain ⟨hdec, hne, hv, hnv⟩ := (mem_failing L p x w).mp hc
      rw [hkey₀] at hkc
      have hf : firstV L p x w c = firstV L p x w c₀ := congrArg Prod.fst hkc
      have hE : eraseAt L x c a k = eraseAt L x c₀ a k := by
        have := congrArg Prod.snd hkc
        simp only [key] at this
        rw [hf] at this
        exact this
      have hVc := hspec c hc
      rw [hf] at hVc
      obtain ⟨P₁, q₁, hP₁, hq₁, hsh₁, -⟩ := (vanishes_iff L p x w c _ _).mp hVc
      obtain ⟨⟨s₁, hsl₁, hmem₁⟩, -, hid₁⟩ := row_self hdec hP₁ hq₁ hsh₁
      have hr₁ : rowAt c a k = some q₁ := by unfold rowAt; rw [hP₁]; exact hq₁
      have hE' : swap L x c a k (er q₁.1) = swap L x c₀ a k (er q₀.1) := by
        unfold eraseAt at hE; rw [hr₁, hr₀] at hE; exact hE
      have hrow := congrArg (fun c' => rowAt c' a k) hE'
      simp only [rowAt_swap, hr₁, hr₀, Option.map_some, Option.some.injEq] at hrow
      have hER : er q₁.1 = er q₀.1 := by
        have := congrArg Prod.fst hrow; simpa [swapInc, er_er] using this
      have hnm : q₁.2.nm = q₀.2.nm := by
        have := congrArg (fun z : D4.Inc d => z.2.nm) hrow; exact this
      have hc' : c = swap L x c₀ a k q₁.1 := by
        calc c = swap L x c a k q₁.1 := hid₁.symm
          _ = swap L x (swap L x c a k (er q₁.1)) a k q₁.1 := (swap_swap L x c a k _ _).symm
          _ = swap L x (swap L x c₀ a k (er q₀.1)) a k q₁.1 := by rw [hE']
          _ = swap L x c₀ a k q₁.1 := swap_swap L x c₀ a k _ _
      have hss : s₁ = s₀ := by
        apply Fin.ext
        have h1 : q₁.1.slot = q₀.1.slot := (er_fields hER).2.2.1
        rw [hsl₁, hsl₀] at h1
        exact Option.some.inj h1
      subst hss
      refine ⟨q₁.1, List.mem_filter.mpr ⟨?_, ?_⟩, hc'.symm⟩
      · rw [← rowMenu_congr L x w s₁ _ hER, ← hnm]; exact hmem₁
      · have hw1 := winOK_self hv hP₁ hq₁
        rw [hc', winOK_swap] at hw1
        exact decide_eq_true hw1
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨htm, htw⟩ := List.mem_filter.mp ht
      have hwin : winOK x w c₀ t := of_decide_eq_true htw
      have he : er t = er q₀.1 := er_of_mem htm
      refine ⟨(mem_failing L p x w).mpr ⟨decorate_swap hdec₀ hP₀ hq₀ hsh₀ hsl₀ htm, ?_,
        validNF_swap hC hv₀ hP₀ hq₀ hsh₀ htm hwin, ?_⟩, ?_⟩
      · intro hnil
        have := congrArg List.length hnil
        rw [length_swap] at this
        exact hne₀ (List.length_eq_zero_iff.mp this)
      · intro hval
        have h5 := ((valid_iff _).mp hval).2
        rw [C5_swap (h1a L x w) hP₀ hq₀ he] at h5
        exact hnv₀ ((valid_iff c₀).mpr ⟨hv₀, h5⟩)
      · show (firstV L p x w (swap L x c₀ a k t),
            eraseAt L x (swap L x c₀ a k t) (firstV L p x w (swap L x c₀ a k t)).unpair.1
              (firstV L p x w (swap L x c₀ a k t)).unpair.2) = key L p x w c₀
        rw [firstV_swap L p x w hP₀ hq₀ he, hkey₀, ← ha, ← hk', eraseAt_swap L x hP₀ hq₀ he]
  rw [hfib, Finset.sum_image, List.sum_toFinset _ hTnd]
  · refine class_sum_zero L p x w Q ρ hh hd hL hb hk hP₀ hq₀ T hTer fun η => ?_
    rw [← list_sum_ite]
    exact hvan₀ s₀ hsl₀ η
  · intro t₁ _ t₂ _ h12
    have hrow := congrArg (fun c' => rowAt c' a k) h12
    simp only [rowAt_swap, hr₀, Option.map_some, Option.some.injEq] at hrow
    exact congrArg Prod.fst hrow

end Fibre

end S1

section Assembly
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)

/-- **Step 1 from its pieces (piece 1e, the assembly).** -/
theorem step1_of_pieces (h1a : Piece1a d) (h1b : Piece1b hd Q ε h p x)
    (h1c : Piece1c hd Q ε h p x) (h1d : Piece1d hd Q ε h p x) : Step1 hd Q ε h p x := by
  classical
  intro hx w hw ρ r hr
  have hk := (P6.grid hd Q ε h p x).2.1
  have hh : ContDiff ℝ 2 (D6.Grid L₀ p x).hProm := hk.2.2.2.2.2.2.1 2
  have hL : 1 ≤ (L₀).block.Lblk := le_trans (by decide : 1 ≤ 8) (le_max_left _ _)
  have hb : 2 ≤ (L₀).block.bblk := (ConcreteCA1.L.blocks_pos d (D0.small hd ε)).2
  have hC : 1 ≤ (L₀).block.Caux := by
    show 1 ≤ D0.auxPrice d (D0.small hd ε)
    unfold D0.auxPrice
    omega
  rw [P7.Stretch.accepted_eq L₀ p x w hr, List.flatMap_def, List.map_flatten, List.sum_flatten,
    List.map_map, List.map_map]
  congr 1
  refine List.map_congr_left fun bs hbs => ?_
  let F := P7.averagedTarget L₀ p x Q w ρ
  show ((P7.Stretch.placedMenu L₀ p x w (bs.map (D4.restrictTo (L₀).block.g p.R r))).map F).sum =
    ((placedNF L₀ p x w (bs.map (D4.restrictTo (L₀).block.g p.R r))).map F).sum
  rw [S1.placedMenu_eq, S1.sum_filter_eq (placedNF L₀ p x w _) (fun c => decide (D4.valid L₀ x w c)) F]
  have hS : (((placedNF L₀ p x w (bs.map (D4.restrictTo (L₀).block.g p.R r))).filter
      fun c => !decide (D4.valid L₀ x w c)).map F).sum =
      ∑ c ∈ S1.failing L₀ p x w (bs.map (D4.restrictTo (L₀).block.g p.R r)), F c :=
    (List.sum_toFinset _ ((S1.placedNF_nodup L₀ p x w _).filter _)).symm
  rw [hS, S1.fibre_zero L₀ p x w Q ρ hC hh hd hL hb hk h1a, add_zero]
  intro c hc
  obtain ⟨hdec, hne, hv, hnv⟩ := (S1.mem_failing L₀ p x w).mp hc
  have hPl : Placed hd Q ε h p x w c :=
    ⟨hw, r, hr, bs, hbs, (S1.placedNF_iff L₀ p x w _ c).mpr ⟨hdec, hne, hv⟩⟩
  have hnC5 : ¬ S1.C5 L₀ x w c := fun h5 => hnv ((S1.valid_iff c).mpr ⟨hv, h5⟩)
  unfold S1.C5 at hnC5
  simp only [not_forall, exists_prop] at hnC5
  obtain ⟨i, -, j, -, -, hfp⟩ := hnC5
  unfold D4.filterPair at hfp
  obtain ⟨q, hq⟩ := not_forall.mp hfp
  obtain ⟨hq, hq'⟩ := Classical.not_imp.mp hq
  obtain ⟨htg, hif⟩ := Classical.not_imp.mp hq'
  by_cases hmat : q.1.ch = .mat
  · rw [if_pos hmat] at hif
    exact h1b hx w c hPl i j q hq htg hmat hif
  · rw [if_neg hmat] at hif
    by_cases hff : S1.FreeFace L₀ x w (D4.placed c j) q
    · exact h1d hx w c hPl i j q hq htg hmat hff hif
    · exact h1c hx w c hPl i j q hq htg hmat hff hif

end Assembly

end CritFPTAS.CA1V2J.P7K
end
