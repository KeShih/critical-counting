import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Interval
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.Module.BigOperators

/-!
# APPROXHYP FT-7 (node RD1): the schedule identity (R16)

Design: `formalization/reports/APPROXHYP-design.md` §2.8 RD1, §3 FT-7.

Source: `proof/readout.md:11–15`:

> At every **time** independently put a start with probability `ξ` and if present sample length
> `m ≥ 1` with probability `ξ(1-ξ)^{m-1}`, a uniform offset among `m` choices, and one of the two
> classes with probability `1/2`. Use the offset to prescribe the terminal directional pivot in class
> `D`. For the other class `S` … fix the last offset, discarding proposals with any other offset.
> Retain an admissible time interval if no other start lies in its remaining `m-1` positions. …
> Retained intervals are disjoint. Any disjoint admissible list with specified lengths, offsets and
> classes occurs with probability the product over it of `p_m = ξ²(1-ξ)^{2m-2}/(2m)` (R16) …
> For each retained interval sum the weights … and divide by `p_m`. Average the product of one plus
> these increments. Expansion gives the unrestricted placement sum …

## Formal model

Times are `Fin t'`.  Lengths are capped at `H` (`readout.md:7`, "Exclude single intervals longer
than `H`"): at each time the draw (`Draw H`) is
* `none` (no start), mass `1 − ξ`;
* `start s` with `s = (m, o, cls)`, `1 ≤ m ≤ H`, `o < m`, `cls ∈ {D = true, S = false}`, mass
  `ξ · ξ(1−ξ)^{m−1} · (1/m) · (1/2)`;
* `long` (a start of length `m > H`), mass `ξ (1−ξ)^H` (the total of the lengths `> H`).

A start of class `S` with `o ≠ m − 1`, and a long start, are never retained but still count as
starts.  A start `s` at time `i` gives the interval `[i, i + m − 1]`; it is **retained** if the
interval fits in `Fin t'`, its class is `D` or its offset is `m − 1`, and no other start lies in
`(i, i + m − 1]`.  The identity holds in any commutative `ℝ`-algebra (e.g. complex numbers, or
polynomials in the cost and degree variables, so that it holds coefficientwise).

Main statements (frozen): `drawLaw_sum_eq_one`, `drawLaw_nonneg`, `schedule_identity`.
-/

namespace CritFPTAS.AH

open Finset

/-- The data of a start: length `m ∈ [1, H]`, offset `o < m`, class (`true` = `D`,
`false` = `S`). -/
def StartData (H : ℕ) := {x : Fin (H + 1) × Fin (H + 1) × Bool // 1 ≤ (x.1 : ℕ) ∧ (x.2.1 : ℕ) < x.1}

instance (H : ℕ) : Fintype (StartData H) := by unfold StartData; infer_instance
instance (H : ℕ) : DecidableEq (StartData H) := by unfold StartData; infer_instance

namespace StartData

variable {H : ℕ}

/-- The length `m`. -/
def len (s : StartData H) : ℕ := s.1.1
/-- The offset `o < m`. -/
def off (s : StartData H) : ℕ := s.1.2.1
/-- The class: `true` = `D`, `false` = `S`. -/
def cls (s : StartData H) : Bool := s.1.2.2

end StartData

/-- The schedule draw at one time. -/
inductive Draw (H : ℕ) where
  /-- no start -/
  | none : Draw H
  /-- a start of length `m ≤ H` with an offset and a class -/
  | start (s : StartData H) : Draw H
  /-- a start of length `m > H` (never retained) -/
  | long : Draw H
  deriving DecidableEq, Fintype

/-- The law of the draw at one time (`readout.md:11`). -/
noncomputable def drawLaw (ξ : ℝ) (H : ℕ) : Draw H → ℝ
  | .none => 1 - ξ
  | .start s => ξ * (ξ * (1 - ξ) ^ (s.len - 1)) * (1 / (s.len : ℝ)) * (1 / 2)
  | .long => ξ * (1 - ξ) ^ H

/-- A scheduled interval `[i, i + m − 1]` inside `Fin t'`, with its start data. -/
def SchedInterval (t' H : ℕ) := {x : Fin t' × StartData H // (x.1 : ℕ) + x.2.len ≤ t'}

instance (t' H : ℕ) : Fintype (SchedInterval t' H) := by unfold SchedInterval; infer_instance
instance (t' H : ℕ) : DecidableEq (SchedInterval t' H) := by unfold SchedInterval; infer_instance

namespace SchedInterval

variable {t' H : ℕ}

/-- The start time `i`. -/
def start (a : SchedInterval t' H) : Fin t' := a.1.1
/-- The start data. -/
def data (a : SchedInterval t' H) : StartData H := a.1.2
/-- The length `m`. -/
def len (a : SchedInterval t' H) : ℕ := a.data.len
/-- The offset. -/
def off (a : SchedInterval t' H) : ℕ := a.data.off
/-- The class (`true` = `D`). -/
def cls (a : SchedInterval t' H) : Bool := a.data.cls
/-- The times `[i, i + m − 1]` of the interval. -/
def times (a : SchedInterval t' H) : Finset ℕ := Finset.Ico (a.start : ℕ) (a.start + a.len)

end SchedInterval

/-- The probability of a retained interval of length `m` (R16): `p_m = ξ²(1−ξ)^{2m−2}/(2m)`. -/
noncomputable def pm (ξ : ℝ) (m : ℕ) : ℝ := ξ ^ 2 * (1 - ξ) ^ (2 * m - 2) / (2 * m)

/-- The intervals retained by a schedule `s` (`readout.md:11`): the start at `i` is drawn, its
class is `D` or its offset is the last one, and no other start lies in `(i, i + m − 1]`. -/
def retained {t' H : ℕ} (s : Fin t' → Draw H) : Finset (SchedInterval t' H) :=
  Finset.univ.filter fun a =>
    s a.start = Draw.start a.data ∧ (a.cls = true ∨ a.off + 1 = a.len) ∧
      ∀ j : Fin t', (a.start : ℕ) < j → (j : ℕ) < a.start + a.len → s j = Draw.none

/-- An admissible disjoint list (`readout.md:11`): every member of class `S` has the last offset,
and the time intervals are pairwise disjoint. -/
def AdmissibleDisjoint {t' H : ℕ} (F : Finset (SchedInterval t' H)) : Prop :=
  (∀ a ∈ F, a.cls = true ∨ a.off + 1 = a.len) ∧
    (F : Set (SchedInterval t' H)).Pairwise fun a b => Disjoint a.times b.times


/-! ### Helpers: sums over draws and start data -/

/-- `Draw H ≃ Option (Option (StartData H))`. -/
def drawEquiv (H : ℕ) : Option (Option (StartData H)) ≃ Draw H where
  toFun := fun x => match x with
    | none => Draw.none
    | some none => Draw.long
    | some (some s) => Draw.start s
  invFun := fun x => match x with
    | Draw.none => none
    | Draw.long => some none
    | Draw.start s => some (some s)
  left_inv := by intro x; rcases x with _ | _ | _ <;> rfl
  right_inv := by intro x; cases x <;> rfl

theorem sum_draw {M : Type*} [AddCommMonoid M] (H : ℕ) (f : Draw H → M) :
    ∑ x : Draw H, f x = f Draw.none + (∑ s : StartData H, f (Draw.start s) + f Draw.long) := by
  rw [← (drawEquiv H).sum_comp, Fintype.sum_option, Fintype.sum_option]
  show f Draw.none + (f Draw.long + ∑ s, f (Draw.start s)) = _
  rw [add_comm (f Draw.long)]

/-- A sum over start data of a function of the length: `∑_s g(m_s) = ∑_{1≤m≤H} 2m g(m)`. -/
theorem sum_startData_len {M : Type*} [AddCommMonoid M] (H : ℕ) (g : ℕ → M) :
    ∑ s : StartData H, g s.len = ∑ m ∈ Finset.Icc 1 H, (2 * m) • g m := by
  classical
  have hsub := Finset.sum_subtype (F := (inferInstance : Fintype (StartData H)))
    (p := fun x : Fin (H + 1) × Fin (H + 1) × Bool => 1 ≤ (x.1 : ℕ) ∧ (x.2.1 : ℕ) < x.1)
    (Finset.univ.filter fun x : Fin (H + 1) × Fin (H + 1) × Bool =>
      1 ≤ (x.1 : ℕ) ∧ (x.2.1 : ℕ) < x.1) (by simp) (fun x => g x.1)
  have h2 : (∑ s : StartData H, g s.len) = ∑ a ∈ (Finset.univ.filter
      fun x : Fin (H + 1) × Fin (H + 1) × Bool => 1 ≤ (x.1 : ℕ) ∧ (x.2.1 : ℕ) < x.1), g a.1 :=
    hsub.symm
  rw [h2]
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  have hm : ∀ m : Fin (H + 1), ∑ y : Fin (H + 1) × Bool,
      (if 1 ≤ ((m, y).1 : ℕ) ∧ ((m, y).2.1 : ℕ) < (m, y).1 then g (m, y).1 else 0) =
      if 1 ≤ (m : ℕ) then (2 * (m : ℕ)) • g m else 0 := by
    intro m
    dsimp only
    rw [← Finset.sum_filter, Finset.sum_const]
    have hcard : (Finset.univ.filter fun y : Fin (H + 1) × Bool =>
        1 ≤ (m : ℕ) ∧ (y.1 : ℕ) < m).card =
        if 1 ≤ (m : ℕ) then 2 * (m : ℕ) else 0 := by
      have e : (Finset.univ.filter fun y : Fin (H + 1) × Bool =>
          1 ≤ (m : ℕ) ∧ (y.1 : ℕ) < m) =
          (Finset.univ.filter fun o : Fin (H + 1) => 1 ≤ (m : ℕ) ∧ (o : ℕ) < m) ×ˢ
            (Finset.univ : Finset Bool) := by
        ext y; simp
      rw [e, Finset.card_product, Finset.card_univ, Fintype.card_bool]
      split_ifs with h1
      · have e2 : (Finset.univ.filter fun o : Fin (H + 1) => 1 ≤ (m : ℕ) ∧ (o : ℕ) < m) =
            Finset.Iio m := by
          ext o
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio, Fin.lt_def]
          exact ⟨fun h => h.2, fun h => ⟨h1, h⟩⟩
        rw [e2, Fin.card_Iio, mul_comm]
      · have e2 : (Finset.univ.filter fun o : Fin (H + 1) => 1 ≤ (m : ℕ) ∧ (o : ℕ) < m) = ∅ := by
          ext o; simp [h1]
        rw [e2]; rfl
    rw [hcard]
    split_ifs <;> simp
  simp_rw [hm]
  rw [Fin.sum_univ_eq_sum_range (fun m => if 1 ≤ m then (2 * m) • g m else 0) (H + 1),
    ← Finset.sum_filter]
  congr 1
  ext m; simp; omega

/-- **The draw law is a probability law** (`readout.md:11`): the masses of no start, the starts
of length `≤ H` with their offsets and classes, and the long starts sum to one. -/
theorem drawLaw_sum_eq_one (ξ : ℝ) (H : ℕ) : ∑ x : Draw H, drawLaw ξ H x = 1 := by
  rw [sum_draw]
  simp only [drawLaw]
  rw [sum_startData_len H (fun m => ξ * (ξ * (1 - ξ) ^ (m - 1)) * (1 / (m : ℝ)) * (1 / 2))]
  have e : ∀ m ∈ Finset.Icc 1 H, (2 * m) • (ξ * (ξ * (1 - ξ) ^ (m - 1)) * (1 / (m : ℝ)) * (1 / 2)) =
      ξ * (ξ * (1 - ξ) ^ (m - 1)) := by
    intro m hm
    have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by have := (Finset.mem_Icc.1 hm).1; omega)
    rw [nsmul_eq_mul]
    push_cast
    field_simp
  rw [Finset.sum_congr rfl e]
  -- geometric sum
  have hg : ∑ m ∈ Finset.Icc 1 H, ξ * (ξ * (1 - ξ) ^ (m - 1)) = ξ * (1 - (1 - ξ) ^ H) := by
    have e1 : ∑ m ∈ Finset.Icc 1 H, ξ * (ξ * (1 - ξ) ^ (m - 1)) =
        ξ * (ξ * ∑ j ∈ Finset.range H, (1 - ξ) ^ j) := by
      rw [show Finset.Icc 1 H = Finset.Ico 1 (H + 1) by ext; simp,
        Finset.sum_Ico_eq_sum_range, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp
    rw [e1]
    have h' : (∑ j ∈ Finset.range H, (1 - ξ) ^ j) * (1 - ξ - 1) = (1 - ξ) ^ H - 1 :=
      geom_sum_mul (1 - ξ) H
    linear_combination (-ξ) * h'
  rw [hg]
  ring

/-- The draw law (`proof/readout.md:11`) is nonnegative for `0 ≤ ξ ≤ 1`. -/
theorem drawLaw_nonneg {ξ : ℝ} (h0 : 0 ≤ ξ) (h1 : ξ ≤ 1) (H : ℕ) (x : Draw H) :
    0 ≤ drawLaw ξ H x := by
  have h1 : 0 ≤ 1 - ξ := by linarith
  cases x with
  | none => exact h1
  | start s => simp only [drawLaw]; positivity
  | long => simp only [drawLaw]; positivity


/-! ### Helpers for the schedule identity -/

section SchedProof

variable {t' H : ℕ}

theorem SchedInterval.ext' {a b : SchedInterval t' H} (h1 : a.start = b.start)
    (h2 : a.data = b.data) : a = b :=
  Subtype.ext (Prod.ext h1 h2)

theorem SchedInterval.len_pos (a : SchedInterval t' H) : 1 ≤ a.len := a.data.2.1

theorem SchedInterval.fits (a : SchedInterval t' H) : (a.start : ℕ) + a.len ≤ t' := a.2

/-- Retained intervals form an admissible disjoint list. -/
theorem admissibleDisjoint_of_subset_retained {s : Fin t' → Draw H}
    {F : Finset (SchedInterval t' H)} (hF : F ⊆ retained s) : AdmissibleDisjoint F := by
  have hret : ∀ a ∈ F, s a.start = Draw.start a.data ∧ (a.cls = true ∨ a.off + 1 = a.len) ∧
      ∀ j : Fin t', (a.start : ℕ) < j → (j : ℕ) < a.start + a.len → s j = Draw.none :=
    fun a ha => (Finset.mem_filter.1 (hF ha)).2
  refine ⟨fun a ha => (hret a ha).2.1, ?_⟩
  have key : ∀ a ∈ F, ∀ b ∈ F, (a.start : ℕ) < b.start → (b.start : ℕ) < a.start + a.len →
      False := by
    intro a ha b hb h1 h2
    have := (hret a ha).2.2 b.start h1 h2
    rw [(hret b hb).1] at this
    cases this
  intro a ha b hb hab
  rw [Finset.disjoint_left]
  intro x hxa hxb
  simp only [SchedInterval.times, Finset.mem_Ico] at hxa hxb
  rcases lt_trichotomy (a.start : ℕ) b.start with h | h | h
  · exact key a ha b hb h (by omega)
  · have hs : a.start = b.start := Fin.ext h
    have := (hret a ha).1
    rw [hs, (hret b hb).1] at this
    exact hab (SchedInterval.ext' hs (Draw.start.inj this).symm)
  · exact key b hb a ha h (by omega)

open Classical in
/-- The constraint set at time `i` of the event `F ⊆ retained`. -/
noncomputable def consSet (F : Finset (SchedInterval t' H)) (i : Fin t') : Finset (Draw H) :=
  Finset.univ.filter fun x => ∀ a ∈ F, (a.start = i → x = Draw.start a.data) ∧
    ((a.start : ℕ) < i → (i : ℕ) < a.start + a.len → x = Draw.none)

theorem subset_retained_iff {s : Fin t' → Draw H} {F : Finset (SchedInterval t' H)}
    (hadm : ∀ a ∈ F, a.cls = true ∨ a.off + 1 = a.len) :
    F ⊆ retained s ↔ ∀ i, s i ∈ consSet F i := by
  constructor
  · intro hF i
    simp only [consSet, Finset.mem_filter, Finset.mem_univ, true_and]
    intro a ha
    have hr := (Finset.mem_filter.1 (hF ha)).2
    refine ⟨fun h => h ▸ hr.1, fun h1 h2 => hr.2.2 i h1 h2⟩
  · intro h a ha
    simp only [retained, Finset.mem_filter, Finset.mem_univ, true_and]
    have hc : ∀ i, ∀ b ∈ F, (b.start = i → s i = Draw.start b.data) ∧
        ((b.start : ℕ) < i → (i : ℕ) < b.start + b.len → s i = Draw.none) := by
      intro i
      have := h i
      simp only [consSet, Finset.mem_filter, Finset.mem_univ, true_and] at this
      exact this
    exact ⟨(hc a.start a ha).1 rfl, hadm a ha, fun j h1 h2 => (hc j a ha).2 h1 h2⟩

/-- The local factor of an interval at a time. -/
noncomputable def wFac (ξ : ℝ) (a : SchedInterval t' H) (i : Fin t') : ℝ :=
  (if a.start = i then drawLaw ξ H (Draw.start a.data) else 1) *
    (if (a.start : ℕ) < i ∧ (i : ℕ) < a.start + a.len then 1 - ξ else 1)

theorem not_mem_two {F : Finset (SchedInterval t' H)} (hF : AdmissibleDisjoint F)
    {a b : SchedInterval t' H} (ha : a ∈ F) (hb : b ∈ F) (hab : b ≠ a) {i : ℕ}
    (hia : (a.start : ℕ) ≤ i ∧ i < a.start + a.len) :
    ¬ ((b.start : ℕ) ≤ i ∧ i < b.start + b.len) := by
  intro hib
  have : Disjoint b.times a.times := hF.2 hb ha hab
  rw [Finset.disjoint_left] at this
  exact this (by simp only [SchedInterval.times, Finset.mem_Ico]; exact hib)
    (by simp only [SchedInterval.times, Finset.mem_Ico]; exact hia)

theorem sum_consSet {ξ : ℝ} {F : Finset (SchedInterval t' H)} (hF : AdmissibleDisjoint F)
    (i : Fin t') : ∑ x ∈ consSet F i, drawLaw ξ H x = ∏ a ∈ F, wFac ξ a i := by
  classical
  by_cases h1 : ∃ a ∈ F, a.start = i
  · obtain ⟨a, ha, hai⟩ := h1
    have hother : ∀ b ∈ F, b ≠ a → wFac ξ b i = 1 := by
      intro b hb hba
      have hn := not_mem_two hF ha hb hba (i := i) (by rw [← hai]; have := a.len_pos; omega)
      unfold wFac
      rw [if_neg (fun h => hn (by rw [← h]; have := b.len_pos; omega)),
        if_neg (fun h => hn ⟨h.1.le, h.2⟩)]
      ring
    rw [Finset.prod_eq_single_of_mem a ha hother]
    have hcons : consSet F i = {Draw.start a.data} := by
      ext x
      simp only [consSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hx; exact (hx a ha).1 hai
      · rintro rfl b hb
        by_cases hba : b = a
        · subst hba
          exact ⟨fun _ => rfl, fun h _ => absurd h (by rw [hai]; exact lt_irrefl _)⟩
        · have hn := not_mem_two hF ha hb hba (i := i) (by rw [← hai]; have := a.len_pos; omega)
          exact ⟨fun h => absurd (by rw [← h]; have := b.len_pos; omega) hn,
            fun h1 h2 => absurd ⟨h1.le, h2⟩ hn⟩
    rw [hcons, Finset.sum_singleton]
    unfold wFac
    rw [if_pos hai, if_neg (by rw [hai]; omega), mul_one]
  · simp only [not_exists, not_and] at h1
    by_cases h2 : ∃ a ∈ F, (a.start : ℕ) < i ∧ (i : ℕ) < a.start + a.len
    · obtain ⟨a, ha, hai⟩ := h2
      have hother : ∀ b ∈ F, b ≠ a → wFac ξ b i = 1 := by
        intro b hb hba
        have hn := not_mem_two hF ha hb hba (i := i) ⟨hai.1.le, hai.2⟩
        unfold wFac
        rw [if_neg (h1 b hb), if_neg (fun h => hn ⟨h.1.le, h.2⟩)]
        ring
      rw [Finset.prod_eq_single_of_mem a ha hother]
      have hcons : consSet F i = {Draw.none} := by
        ext x
        simp only [consSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro hx; exact (hx a ha).2 hai.1 hai.2
        · rintro rfl b hb
          exact ⟨fun h => absurd h (h1 b hb), fun _ _ => rfl⟩
      rw [hcons, Finset.sum_singleton]
      unfold wFac
      rw [if_neg (h1 a ha), if_pos hai, one_mul]
      rfl
    · simp only [not_exists, not_and, not_lt] at h2
      have hcons : consSet F i = Finset.univ := by
        ext x
        simp only [consSet, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        intro b hb
        exact ⟨fun h => absurd h (h1 b hb), fun h h' => absurd h' (not_lt.2 (h2 b hb h))⟩
      rw [hcons, drawLaw_sum_eq_one]
      refine (Finset.prod_eq_one fun b hb => ?_).symm
      unfold wFac
      rw [if_neg (h1 b hb), if_neg (fun h => absurd h.2 (not_lt.2 (h2 b hb h.1)))]
      ring

theorem card_interior (a : SchedInterval t' H) :
    (Finset.univ.filter fun i : Fin t' => (a.start : ℕ) < i ∧ (i : ℕ) < a.start + a.len).card =
      a.len - 1 := by
  have hfit := a.fits
  have e : (Finset.univ.filter fun i : Fin t' => (a.start : ℕ) < i ∧ (i : ℕ) < a.start + a.len).map
      Fin.valEmbedding = Finset.Ioo (a.start : ℕ) (a.start + a.len) := by
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply,
      Finset.mem_Ioo]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact hi
    · intro hx; exact ⟨⟨x, by omega⟩, hx, rfl⟩
  rw [← Finset.card_map, e, Nat.card_Ioo]
  omega

theorem prod_wFac (ξ : ℝ) (a : SchedInterval t' H) :
    ∏ i : Fin t', wFac ξ a i = drawLaw ξ H (Draw.start a.data) * (1 - ξ) ^ (a.len - 1) := by
  classical
  unfold wFac
  rw [Finset.prod_mul_distrib, Finset.prod_ite_eq (Finset.univ) a.start, if_pos (Finset.mem_univ _),
    Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, card_interior]

theorem drawLaw_start_mul (ξ : ℝ) (a : SchedInterval t' H) :
    drawLaw ξ H (Draw.start a.data) * (1 - ξ) ^ (a.len - 1) = pm ξ a.len := by
  have h1 := a.len_pos
  have hm : (a.len : ℝ) ≠ 0 := by exact_mod_cast (show a.len ≠ 0 by omega)
  simp only [drawLaw, pm]
  rw [show 2 * a.len - 2 = (a.len - 1) + (a.len - 1) by omega, pow_add]
  change ξ * (ξ * (1 - ξ) ^ (a.len - 1)) * (1 / (a.len : ℝ)) * (1 / 2) * (1 - ξ) ^ (a.len - 1) =
    ξ ^ 2 * ((1 - ξ) ^ (a.len - 1) * (1 - ξ) ^ (a.len - 1)) / (2 * (a.len : ℝ))
  field_simp

open Classical in
/-- **The probability of `F ⊆ retained`** (`readout.md:11`, (R16)). -/
theorem prob_subset_retained (ξ : ℝ) (F : Finset (SchedInterval t' H)) :
    ∑ s : Fin t' → Draw H, (if F ⊆ retained s then ∏ i, drawLaw ξ H (s i) else 0) =
      if AdmissibleDisjoint F then ∏ a ∈ F, pm ξ a.len else 0 := by
  classical
  split_ifs with hF
  · have e : ∀ s : Fin t' → Draw H, (if F ⊆ retained s then ∏ i, drawLaw ξ H (s i) else 0) =
        if s ∈ Fintype.piFinset (consSet F) then ∏ i, drawLaw ξ H (s i) else 0 := by
      intro s
      exact if_congr ((subset_retained_iff hF.1).trans Fintype.mem_piFinset.symm) rfl rfl
    simp_rw [e]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      ← Finset.prod_univ_sum]
    simp_rw [sum_consSet hF]
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [prod_wFac, drawLaw_start_mul]
  · refine Finset.sum_eq_zero fun s _ => ?_
    rw [if_neg (fun h => hF (admissibleDisjoint_of_subset_retained h))]

end SchedProof

open Classical in
/-- **The schedule identity (R16)** (`proof/readout.md:11–15`; design §2.8 RD1, §3 FT-7): for
`0 < ξ < 1` and any weights `X` on the scheduled intervals with values in a commutative
`ℝ`-algebra (independent of the schedule), averaging over the schedule the product over the
retained intervals of `1 + X_a / p_{m_a}` gives the sum over the admissible disjoint lists `F` of
`∏_{a ∈ F} X_a`. -/
theorem schedule_identity {A : Type*} [CommRing A] [Algebra ℝ A] {ξ : ℝ} (hξ : 0 < ξ ∧ ξ < 1)
    (t' H : ℕ) (X : SchedInterval t' H → A) :
    ∑ s : Fin t' → Draw H, (∏ i, drawLaw ξ H (s i)) •
        ∏ a ∈ retained s, (1 + (pm ξ a.len)⁻¹ • X a) =
      ∑ F ∈ (Finset.univ : Finset (Finset (SchedInterval t' H))).filter AdmissibleDisjoint,
        ∏ a ∈ F, X a := by
  have hpm : ∀ a : SchedInterval t' H, pm ξ a.len ≠ 0 := by
    intro a
    have h1 := a.len_pos
    have hm : (a.len : ℝ) ≠ 0 := by exact_mod_cast (show a.len ≠ 0 by omega)
    unfold pm
    have : 0 < 1 - ξ := by linarith
    exact div_ne_zero (mul_ne_zero (pow_ne_zero _ hξ.1.ne') (pow_ne_zero _ this.ne'))
      (mul_ne_zero two_ne_zero hm)
  -- expand the product over the retained intervals
  have hexp : ∀ s : Fin t' → Draw H, ∏ a ∈ retained s, (1 + (pm ξ a.len)⁻¹ • X a) =
      ∑ F : Finset (SchedInterval t' H),
        if F ⊆ retained s then ∏ a ∈ F, (pm ξ a.len)⁻¹ • X a else 0 := by
    intro s
    rw [Finset.prod_one_add, ← Finset.sum_filter]
    congr 1
    ext F; simp
  simp_rw [hexp, Finset.smul_sum]
  rw [Finset.sum_comm, Finset.sum_filter]
  refine Finset.sum_congr rfl fun F _ => ?_
  have e : ∀ s : Fin t' → Draw H, (∏ i, drawLaw ξ H (s i)) •
      (if F ⊆ retained s then ∏ a ∈ F, (pm ξ a.len)⁻¹ • X a else 0) =
      (if F ⊆ retained s then ∏ i, drawLaw ξ H (s i) else 0) • ∏ a ∈ F, (pm ξ a.len)⁻¹ • X a := by
    intro s
    split_ifs <;> simp
  simp_rw [e]
  rw [← Finset.sum_smul, prob_subset_retained]
  split_ifs with hF
  · simp_rw [Algebra.smul_def]
    rw [Finset.prod_mul_distrib, ← map_prod, ← mul_assoc, ← map_mul, ← Finset.prod_mul_distrib]
    rw [Finset.prod_congr rfl fun a _ => mul_inv_cancel₀ (hpm a), Finset.prod_const_one, map_one,
      one_mul]
  · exact zero_smul _ _

end CritFPTAS.AH
