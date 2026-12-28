import CritFPTAS.CA1V2_P22K_B2
import CritFPTAS.CA1V2_P22K_B2_Lists

/-!
# CA-1 v2, P22K B2. Descriptor-wise projection of a schedule

`Run.cells` is a product over descriptors of `Run.contract`, and the contraction at a
descriptor `j` reads an event only through its kind, its site and its writes at `j`
(`Run.change j` ignores the other writes). The phase test and write validity are also
descriptor-wise. This file records the projection `loc j` and proves

* `contract_loc`: `Run.contract j es c = lcontract j (es.map (loc j)) c`;
* `untr_factor`: `untr T es = Ind es * ∏ j, Hj j (es.map (loc j)) * setE1 (∏ pol)`, where `Ind`
  is the identifier and sign test, and `Hj j` the phase test, validity and contraction at `j`.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P22.K.B2
open Finset AH AH.N ReadoutAsm CA2 SC.Phi
open D11 (Write Early Cell Des)
set_option maxHeartbeats 600000
set_option maxRecDepth 4096

variable {d m : ℕ} {L : Plan d} {p : Par} {x : Instc d}

/-- What the contraction at one descriptor reads from an event. -/
structure Loc (L : Plan d) (p : Par) (x : Instc d) where
  kind : ReqKind
  site : x.V
  ws : List (Write (Des L p x))
  opens : ℕ
  full : ℕ

/-- The projection of an event at descriptor `j`. -/
def loc (j : Des L p x) (a : Run.Event L p x) : Loc L p x :=
  ⟨trialKind a.trial, a.site, a.writes.filter (fun z => decide (z.addr = j)),
    a.term.opens.count j, a.term.full.count j⟩

namespace Loc

def before (j : Des L p x) (y : Loc L p x) (c : Cell) : Cell :=
  if y.kind = .f13 ∧ j.1 = y.site then (D11.freeze c.1, c.2) else c

def factor (j : Des L p x) (y : Loc L p x) (c : Cell) : ℂ :=
  match y.kind with
  | .f13 => if j.1 ≠ y.site ∧ c.1 = .opened then D11.factor L p x j y.site else 1
  | .r14 => if y.ws = [] ∧ c.2 then D11.factor L p x j y.site else 1
  | _ => 1

def effect (j : Des L p x) (y : Loc L p x) (c : Cell) : Option Cell :=
  y.ws.foldlM (Run.change j) (y.before j c)

end Loc

/-- The contraction at one descriptor of a projected schedule. -/
def lcontract (j : Des L p x) : List (Loc L p x) → Cell → ℂ
  | [], c => if c = (.empty, false) then 1 else 0
  | y :: ys, c =>
    match y.effect j c with
    | none => 0
    | some c' => y.factor j c * lcontract j ys c'

/-- Writes at other descriptors do not change the cell at `j`. -/
theorem change_filter (j : Des L p x) (ws : List (Write (Des L p x))) (c : Cell) :
    ws.foldlM (Run.change j) c = (ws.filter fun z => decide (z.addr = j)).foldlM (Run.change j) c := by
  induction ws generalizing c with
  | nil => rfl
  | cons a ws ih =>
    by_cases ha : a.addr = j
    · rw [List.filter_cons_of_pos (by simpa using ha), List.foldlM_cons, List.foldlM_cons]
      cases Run.change j c a with
      | none => rfl
      | some c' => exact ih c'
    · rw [List.filter_cons_of_neg (by simpa using ha), List.foldlM_cons]
      have hc : Run.change j c a = some c := by
        cases a with
        | early i e f =>
          have hi : j ≠ i := fun h => ha (h ▸ rfl)
          simp [Run.change, hi]
        | late i e f =>
          have hi : j ≠ i := fun h => ha (h ▸ rfl)
          simp [Run.change, hi]
      rw [hc]
      exact ih c

theorem effect_loc (j : Des L p x) (a : Run.Event L p x) (c : Cell) :
    a.effect j c = (loc j a).effect j c := by
  unfold Run.Event.effect Loc.effect
  rw [change_filter]
  rfl

theorem factor_loc (j : Des L p x) (a : Run.Event L p x) (c : Cell) :
    a.factor j c = (loc j a).factor j c := by
  unfold Run.Event.factor Loc.factor loc
  dsimp only
  cases trialKind a.trial
  · rfl
  · rfl
  · have he : (j ∉ a.writes.map Write.addr) ↔ (a.writes.filter fun z => decide (z.addr = j)) = [] := by
      rw [List.filter_eq_nil_iff]
      constructor
      · intro h z hz hz'
        exact h (List.mem_map.mpr ⟨z, hz, by simpa using hz'⟩)
      · intro h hm
        obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hm
        exact h z hz (by simp)
    simp only [he]
  · rfl

theorem contract_loc (j : Des L p x) (es : List (Run.Event L p x)) (c : Cell) :
    Run.contract j es c = lcontract j (es.map (loc j)) c := by
  induction es generalizing c with
  | nil => rfl
  | cons a es ih =>
    simp only [Run.contract, List.map_cons, lcontract]
    rw [effect_loc, factor_loc]
    cases (loc j a).effect j c with
    | none => rfl
    | some c' => dsimp only; rw [ih]

theorem cells_loc (es : List (Run.Event L p x)) (B : D11.Bank L p x) :
    Run.cells es B = ∏ j, lcontract j (es.map (loc j)) (B j) := by
  unfold Run.cells
  exact Finset.prod_congr rfl fun j _ => contract_loc j es (B j)

/-! ## The phase test and validity, descriptor by descriptor -/

/-- Phase test and write validity at one descriptor. -/
def Good (ys : List (Loc L p x)) : Prop :=
  ((ys.map Loc.opens).sum ≤ 1 ∧ (1 ≤ (ys.map Loc.opens).sum → 1 ≤ (ys.map Loc.full).sum)) ∧
    ∀ y ∈ ys, y.ws.length ≤ 1

open Classical in
/-- The factor of `untr` at one descriptor. -/
def Hj (j : Des L p x) (ys : List (Loc L p x)) : RPol :=
  if Good ys then MvPolynomial.C (lcontract j ys (.empty, false)) else 0

open Classical in
/-- The identifier and sign part of `Run.survives`. -/
def Ind (T : D11.Signs L p x) (es : List (Run.Event L p x)) : RPol :=
  if (es.flatMap fun a => a.term.ids).Nodup ∧ (es.flatMap fun a => a.term.neg).toFinset = T
  then 1 else 0

theorem count_flatMap {α : Type} [DecidableEq α] (es : List (Run.Event L p x))
    (f : Run.Event L p x → List α) (j : α) :
    (es.flatMap f).count j = (es.map fun a => (f a).count j).sum := by
  induction es with
  | nil => rfl
  | cons a es ih => simp [List.flatMap_cons, List.count_append, ih]

theorem opens_sum (j : Des L p x) (es : List (Run.Event L p x)) :
    ((es.map (loc j)).map Loc.opens).sum = (es.flatMap fun a => a.term.opens).count j := by
  induction es with
  | nil => rfl
  | cons a es ih =>
    simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.count_append, ih]
    rfl

theorem full_sum (j : Des L p x) (es : List (Run.Event L p x)) :
    ((es.map (loc j)).map Loc.full).sum = (es.flatMap fun a => a.term.full).count j := by
  induction es with
  | nil => rfl
  | cons a es ih =>
    simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.count_append, ih]
    rfl

theorem phase_iff (es : List (Run.Event L p x)) :
    ((es.flatMap fun a => a.term.opens).Nodup ∧
      (es.flatMap fun a => a.term.opens).toFinset ⊆ (es.flatMap fun a => a.term.full).toFinset) ↔
    ∀ j : Des L p x, ((es.map (loc j)).map Loc.opens).sum ≤ 1 ∧
      (1 ≤ ((es.map (loc j)).map Loc.opens).sum → 1 ≤ ((es.map (loc j)).map Loc.full).sum) := by
  simp only [opens_sum, full_sum]
  constructor
  · rintro ⟨hn, hs⟩ j
    refine ⟨List.nodup_iff_count_le_one.mp hn j, fun h => ?_⟩
    have hm : j ∈ (es.flatMap fun a => a.term.opens).toFinset :=
      List.mem_toFinset.mpr (List.count_pos_iff.mp h)
    exact List.count_pos_iff.mpr (List.mem_toFinset.mp (hs hm))
  · intro h
    refine ⟨List.nodup_iff_count_le_one.mpr fun j => (h j).1, fun j hj => ?_⟩
    have hp := (h j).2 (List.count_pos_iff.mpr (List.mem_toFinset.mp hj))
    exact List.mem_toFinset.mpr (List.count_pos_iff.mp hp)

theorem valid_iff (es : List (Run.Event L p x)) :
    (∀ a ∈ es, a.Valid) ↔ ∀ j : Des L p x, ∀ y ∈ es.map (loc j), y.ws.length ≤ 1 := by
  have hc : ∀ (a : Run.Event L p x) (j : Des L p x),
      (a.writes.map Write.addr).count j = (a.writes.filter fun z => decide (z.addr = j)).length := by
    intro a j
    rw [List.count_eq_length_filter, List.filter_map, List.length_map]
    congr 1
    apply List.filter_congr
    intro z _
    by_cases h : z.addr = j <;> simp [h]
  constructor
  · intro h j y hy
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy
    have := List.nodup_iff_count_le_one.mp (h a ha) j
    rw [hc] at this
    exact this
  · intro h a ha
    apply List.nodup_iff_count_le_one.mpr
    intro j
    rw [hc]
    exact h j (loc j a) (List.mem_map.mpr ⟨a, ha, rfl⟩)

/-- **Descriptor-wise form of the untruncated schedule value.** -/
theorem untr_factor (T : D11.Signs L p x) (es : List (Run.Event L p x)) :
    untr T es = Ind T es * (∏ j, Hj j (es.map (loc j))) *
      AH.setE1 (es.map fun a => a.term.pol).prod := by
  classical
  have hsurv : Run.survives es T ∧ (∀ a ∈ es, a.Valid) ↔
      ((es.flatMap fun a => a.term.ids).Nodup ∧ (es.flatMap fun a => a.term.neg).toFinset = T) ∧
        ∀ j : Des L p x, Good (es.map (loc j)) := by
    unfold Run.survives Good
    rw [valid_iff]
    have hp := phase_iff es
    constructor
    · rintro ⟨⟨h1, h2, h3, h4⟩, hv⟩
      exact ⟨⟨h1, h4⟩, fun j => ⟨(hp.mp ⟨h2, h3⟩) j, hv j⟩⟩
    · rintro ⟨⟨h1, h4⟩, hg⟩
      have h23 := hp.mpr fun j => (hg j).1
      exact ⟨⟨h1, h23.1, h23.2, h4⟩, fun j => (hg j).2⟩
  have hcells := cells_loc es (D11.blank L p x)
  unfold untr Ind
  by_cases hA : ((es.flatMap fun a => a.term.ids).Nodup ∧
      (es.flatMap fun a => a.term.neg).toFinset = T)
  · by_cases hB : ∀ j : Des L p x, Good (es.map (loc j))
    · rw [if_pos (hsurv.mpr ⟨hA, hB⟩), if_pos hA, one_mul, hcells, map_prod]
      congr 1
      apply Finset.prod_congr rfl
      intro j _
      unfold Hj
      rw [if_pos (hB j)]
      rfl
    · rw [if_neg (fun h => hB (hsurv.mp h).2), if_pos hA, one_mul]
      push Not at hB
      obtain ⟨j, hj⟩ := hB
      rw [Finset.prod_eq_zero (mem_univ j) (by unfold Hj; rw [if_neg hj]), zero_mul]
  · rw [if_neg (fun h => hA (hsurv.mp h).1), if_neg hA, zero_mul, zero_mul]

#print axioms contract_loc
#print axioms cells_loc
#print axioms untr_factor

end CritFPTAS.CA1V2J.P22.K.B2
end
