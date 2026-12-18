import CriticalCounting.HardCore.Geometry.Statements
import CriticalCounting.HardCore.Walk.Visits.Kraft

/-!
# The raw nonreversing walk as a tree: one-step recursion, Markov split, prefix events

Paper (§5, Lemma 5.1): "For a raw nonreversing walk stopped before death or the first repeat
[...]"; (§3) "The nominal chain chooses a uniform nonreverse slot [...] A missing slot goes to a
dummy." Lemma 5.2: "except on raw mass `e^{-L⁴}` at each length".

## The law

The raw walk stopped before death or the first repeat is the old **bare run**
(`Geometry/Defs.lean`): from a simple start `q₀ ∈ SP G` (head first; `[x]` is a loose start with
`d + 1` slots, `[x, u]` a start on the incoming dart `u → x`, the predecessor `u` being taboo), at a
state `l` each of the `slots d l` slots is chosen with probability `1/slots`; a slot leading to a
neighbour not on `l` extends the state, a missing slot (death) or a slot leading back onto `l`
(repeat) stops the walk. Since a vertex of degree `≤ d + 1` has at most `slots` admissible
neighbours, the probability that the walk follows the simple extension `l` of `q₀` is
`runW d q₀ l`, and its final word is `l` with probability `stopW G d q₀ l`. The walk's positions
are `X_0, …, X_t` = `word q₀ l` (`t = depth q₀ l = |l| - |q₀|`).

## Results (generic tools used by the rest of the lane)

* `runW_trans`: `runW q l = runW q r · runW r l` along `q → r → l`.
* `runExp_step`: the one-step recursion
  `E_q F = (1 - #fresh(q)/slots q) F(q) + slots(q)⁻¹ Σ_{r child} E_r F`.
* `runExp_split`: the Markov property at a deterministic depth `a`.
* `runProb_prefix`: the stopped mass of "the state at depth `a` exists and satisfies `Q`" equals the
  raw mass `Σ_{l ∈ ext a q} 1[Q l] runW q l` of `Q` at length `a`; `rawMass_le_runProb`: the raw
  mass at any length of an event inherited by all extensions is at most its stopped probability.
* `runProb_mono`, `runProb_union`, `runProb_finset_union`, `runProb_le_runExp` (Markov's
  inequality), `runExp_const`, `runExp_congr`, `runExp_mono`.

No deviation from the paper: these are bookkeeping facts about the walk.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset Real

namespace CriticalCounting.Walks.Prop31.Geom

open CriticalCounting.HardCore.Walk CriticalCounting.HardCore.Geometry

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ}

/-- The depth `t = |l| - |q|` of a state `l` of the walk from `q`. -/
def depth (q l : List V) : ℕ := l.length - q.length

lemma mem_SP_of_mem_ext {q l : List V} (hq : q ∈ SP G) {t : ℕ} (hl : l ∈ ext G t q) :
    l ∈ SP G := by
  obtain ⟨hne, hnd, hc⟩ := mem_SP.1 hq
  obtain ⟨hlen, -, hlnd, hlc⟩ := (mem_ext hne hnd hc).1 hl
  exact mem_SP.2 ⟨ne_nil_of_mem_ext hne hl, hlnd, hlc⟩

lemma depth_of_mem_ext {q l : List V} {t : ℕ} (hl : l ∈ ext G t q) : depth q l = t := by
  unfold depth; have := length_of_mem_ext hl; omega

lemma ext_trans {q r l : List V} {a t : ℕ} (hr : r ∈ ext G a q) (hl : l ∈ ext G t r) :
    l ∈ ext G (a + t) q := by
  rw [ext_add, mem_biUnion]; exact ⟨r, hr, hl⟩

/-- No simple extension is longer than `|V|`. -/
lemma ext_eq_empty {q : List V} (hq : q ∈ SP G) {t : ℕ} (ht : Fintype.card V < t + q.length) :
    ext G t q = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro l hl
  have h1 := length_of_mem_ext hl
  have h2 := (mem_SP.1 (mem_SP_of_mem_ext hq hl)).2.1.length_le_card
  omega

lemma slot_capacity (hdeg : ∀ v, G.degree v ≤ d + 1) {l : List V} (hl : l ∈ SP G) :
    ((step G l).card : ℝ) ≤ slots d l := by
  rw [slots]
  split_ifs with h
  · cases l with
    | nil => exact (ne_nil_of_mem_SP hl rfl).elim
    | cons v p => exact_mod_cast (card_step_le_degree (G := G) v p).trans (hdeg v)
  · exact_mod_cast card_step_le_of_two_le hdeg (by omega : 2 ≤ l.length) (mem_SP.1 hl).2.2

lemma stopFactor_nonneg (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {l : List V}
    (hl : l ∈ SP G) : 0 ≤ 1 - ((step G l).card : ℝ) / slots d l :=
  sub_nonneg.2 ((div_le_one (slots_pos hd l)).2 (slot_capacity hdeg hl))

lemma stopW_nonneg' (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (q : List V) {l : List V}
    (hl : l ∈ SP G) : 0 ≤ stopW G d q l :=
  mul_nonneg (runW_nonneg hd q l) (stopFactor_nonneg hd hdeg hl)

/-- Multiplicativity of the path weights along `q → r → l`. -/
lemma runW_trans {q r l : List V} {a t : ℕ} (hr : r ∈ ext G a q) (hl : l ∈ ext G t r) :
    runW d q l = runW d q r * runW d r l := by
  induction t generalizing l with
  | zero =>
    rw [ext_zero, mem_singleton] at hl; subst hl; rw [runW_self, mul_one]
  | succ t ih =>
    rw [ext_succ, mem_biUnion] at hl
    obtain ⟨p, hp, hlp⟩ := hl
    obtain ⟨v, p', w, rfl, -, -, rfl⟩ := mem_step.1 hlp
    have hpq : q.length ≤ (v :: p').length := by
      have := length_of_mem_ext hp; have := length_of_mem_ext hr; omega
    have hpr : r.length ≤ (v :: p').length := by have := length_of_mem_ext hp; omega
    rw [runW_cons hpq, runW_cons hpr, ih hp, mul_assoc]

lemma runW_child {q r : List V} (hr : r ∈ step G q) : runW d q r = (slots d q)⁻¹ := by
  obtain ⟨v, p, w, rfl, -, -, rfl⟩ := mem_step.1 hr
  rw [runW_cons le_rfl, runW_self, one_mul]

lemma stopW_trans {q r l : List V} {a t : ℕ} (hr : r ∈ ext G a q) (hl : l ∈ ext G t r) :
    stopW G d q l = runW d q r * stopW G d r l := by
  rw [stopW, stopW, runW_trans hr hl, mul_assoc]

/-! ### The one-step recursion and the Markov split -/

/-- **One-step recursion** of the stopped expectation. -/
theorem runExp_step {q : List V} (hq : q ∈ SP G) (F : List V → ℝ) :
    runExp G d q F = (1 - ((step G q).card : ℝ) / slots d q) * F q +
      (slots d q)⁻¹ * ∑ r ∈ step G q, runExp G d r F := by
  have hn : 1 ≤ Fintype.card V := by
    obtain ⟨x, _, _⟩ := List.exists_cons_of_ne_nil (ne_nil_of_mem_SP hq)
    exact Fintype.card_pos_iff.2 ⟨x⟩
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card V = m + 1 := ⟨Fintype.card V - 1, by omega⟩
  have hqlen : 1 ≤ q.length := List.length_pos_of_ne_nil (ne_nil_of_mem_SP hq)
  unfold runExp
  rw [hm, sum_range_succ']
  have h0 : ∑ l ∈ ext G 0 q, stopW G d q l * F l =
      (1 - ((step G q).card : ℝ) / slots d q) * F q := by
    rw [ext_zero, sum_singleton, stopW, runW_self, one_mul]
  have hchild : ∀ r ∈ step G q, ∀ t, ∑ l ∈ ext G t r, stopW G d q l * F l =
      (slots d q)⁻¹ * ∑ l ∈ ext G t r, stopW G d r l * F l := by
    intro r hr t
    have hr1 : r ∈ ext G 1 q := by rw [Visits.ext_one]; exact hr
    rw [mul_sum]
    refine sum_congr rfl fun l hl => ?_
    rw [stopW_trans hr1 hl, runW_child hr, mul_assoc]
  have hlast : ∀ r ∈ step G q, ext G m r = ∅ := by
    intro r hr
    refine ext_eq_empty (mem_SP_of_mem_ext hq (by rw [Visits.ext_one]; exact hr)) ?_
    obtain ⟨v, p, w, rfl, -, -, rfl⟩ := mem_step.1 hr
    simp only [List.length_cons] at hqlen ⊢; omega
  rw [h0, add_comm]
  congr 1
  calc ∑ t ∈ range m, ∑ l ∈ ext G (t + 1) q, stopW G d q l * F l
      = ∑ t ∈ range m, ∑ r ∈ step G q, ∑ l ∈ ext G t r, stopW G d q l * F l := by
        refine sum_congr rfl fun t _ => ?_
        rw [show t + 1 = 1 + t by omega, ext_add, Visits.ext_one,
          sum_biUnion (ext_pairwiseDisjoint t _)]
    _ = ∑ r ∈ step G q, ∑ t ∈ range m, (slots d q)⁻¹ * ∑ l ∈ ext G t r, stopW G d r l * F l := by
        rw [sum_comm]
        exact sum_congr rfl fun r hr => sum_congr rfl fun t _ => hchild r hr t
    _ = (slots d q)⁻¹ * ∑ r ∈ step G q, ∑ t ∈ range (m + 1),
          ∑ l ∈ ext G t r, stopW G d r l * F l := by
        rw [mul_sum]
        refine sum_congr rfl fun r hr => ?_
        rw [sum_range_succ, hlast r hr, sum_empty, add_zero, mul_sum]

/-- **The Markov split at depth `a`**: the walk either stops before depth `a`, or reaches a state
`l` at depth `a` (raw weight `runW q l`) and continues as a walk from `l`. -/
theorem runExp_split {q : List V} (hq : q ∈ SP G) (F : List V → ℝ) (a : ℕ) :
    runExp G d q F = ∑ t ∈ range a, ∑ l ∈ ext G t q, stopW G d q l * F l +
      ∑ l ∈ ext G a q, runW d q l * runExp G d l F := by
  induction a with
  | zero => simp [ext_zero, runW_self]
  | succ a ih =>
    rw [ih, sum_range_succ, add_assoc]
    congr 1
    have hstep : ∀ l ∈ ext G a q, runW d q l * runExp G d l F =
        stopW G d q l * F l + ∑ r ∈ step G l, runW d q r * runExp G d r F := by
      intro l hl
      rw [runExp_step (mem_SP_of_mem_ext hq hl), mul_add, stopW]
      congr 1
      · ring
      · rw [mul_sum, mul_sum]
        refine sum_congr rfl fun r hr => ?_
        obtain ⟨v, p, w, rfl, -, -, rfl⟩ := mem_step.1 hr
        rw [runW_cons (length_le_of_mem_ext hl)]; ring
    rw [sum_congr rfl hstep, sum_add_distrib, ext_succ, sum_biUnion (step_pairwiseDisjoint _)]

/-! ### Basic properties of the stopped expectation -/

theorem runExp_const {q : List V} (hq : q ∈ SP G) (c : ℝ) : runExp G d q (fun _ => c) = c := by
  unfold runExp
  have h : ∀ t ∈ range (Fintype.card V), ∑ l ∈ ext G t q, stopW G d q l * c =
      (∑ l ∈ ext G t q, stopW G d q l) * c := fun t _ => (sum_mul _ _ _).symm
  rw [sum_congr rfl h, ← sum_mul, stopW_total hq, one_mul]

theorem runExp_congr {q : List V} {F F' : List V → ℝ}
    (h : ∀ t, ∀ l ∈ ext G t q, F l = F' l) : runExp G d q F = runExp G d q F' := by
  unfold runExp
  exact sum_congr rfl fun t _ => sum_congr rfl fun l hl => by rw [h t l hl]

theorem runExp_mono (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {q : List V} (hq : q ∈ SP G)
    {F F' : List V → ℝ} (h : ∀ t, ∀ l ∈ ext G t q, F l ≤ F' l) :
    runExp G d q F ≤ runExp G d q F' := by
  unfold runExp
  exact sum_le_sum fun t _ => sum_le_sum fun l hl =>
    mul_le_mul_of_nonneg_left (h t l hl) (stopW_nonneg' hd hdeg q (mem_SP_of_mem_ext hq hl))

theorem runExp_nonneg (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {q : List V} (hq : q ∈ SP G)
    {F : List V → ℝ} (h : ∀ t, ∀ l ∈ ext G t q, 0 ≤ F l) : 0 ≤ runExp G d q F := by
  have := runExp_mono hd hdeg hq (F := fun _ => 0) h
  rwa [runExp_const hq] at this

lemma runProb_eq_runExp (q : List V) (A : List V → Prop) [DecidablePred A] :
    runProb G d q A = runExp G d q (fun l => if A l then 1 else 0) := by
  unfold runProb runExp
  exact sum_congr rfl fun t _ => sum_congr rfl fun l _ => by by_cases h : A l <;> simp [h]

/-- **Markov's inequality** for the stopped law. -/
theorem runProb_le_runExp (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {q : List V}
    (hq : q ∈ SP G) (A : List V → Prop) [DecidablePred A] {F : List V → ℝ}
    (hF0 : ∀ t, ∀ l ∈ ext G t q, 0 ≤ F l) (hF1 : ∀ t, ∀ l ∈ ext G t q, A l → 1 ≤ F l) :
    runProb G d q A ≤ runExp G d q F := by
  rw [runProb_eq_runExp]
  refine runExp_mono hd hdeg hq fun t l hl => ?_
  split_ifs with h
  · exact hF1 t l hl h
  · exact hF0 t l hl

theorem runProb_mono (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {q : List V} (hq : q ∈ SP G)
    {A B : List V → Prop} [DecidablePred A] [DecidablePred B]
    (h : ∀ t, ∀ l ∈ ext G t q, A l → B l) : runProb G d q A ≤ runProb G d q B := by
  rw [runProb_eq_runExp, runProb_eq_runExp]
  refine runExp_mono hd hdeg hq fun t l hl => ?_
  by_cases ha : A l
  · rw [if_pos ha, if_pos (h t l hl ha)]
  · rw [if_neg ha]; split_ifs <;> norm_num

theorem runProb_nonneg (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {q : List V}
    (hq : q ∈ SP G) (A : List V → Prop) [DecidablePred A] : 0 ≤ runProb G d q A := by
  rw [runProb_eq_runExp]
  exact runExp_nonneg hd hdeg hq fun _ _ _ => by split_ifs <;> norm_num

/-- Union bound over a finite family of events. -/
theorem runProb_finset_union (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {q : List V}
    (hq : q ∈ SP G) {ι : Type*} (s : Finset ι) (E : ι → List V → Prop)
    [∀ i, DecidablePred (E i)] (A : List V → Prop) [DecidablePred A]
    (h : ∀ t, ∀ l ∈ ext G t q, A l → ∃ i ∈ s, E i l) :
    runProb G d q A ≤ ∑ i ∈ s, runProb G d q (E i) := by
  simp_rw [runProb_eq_runExp]
  unfold runExp
  calc ∑ t ∈ range (Fintype.card V), ∑ l ∈ ext G t q, stopW G d q l * (if A l then 1 else 0)
      ≤ ∑ t ∈ range (Fintype.card V), ∑ l ∈ ext G t q,
          ∑ i ∈ s, stopW G d q l * (if E i l then 1 else 0) := by
        refine sum_le_sum fun t _ => sum_le_sum fun l hl => ?_
        have hw := stopW_nonneg' hd hdeg q (mem_SP_of_mem_ext hq hl)
        rw [← mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ hw
        split_ifs with ha
        · obtain ⟨i, hi, he⟩ := h t l hl ha
          have := single_le_sum (f := fun i => if E i l then (1 : ℝ) else 0)
            (fun _ _ => by split_ifs <;> norm_num) hi
          simpa [he] using this
        · exact sum_nonneg fun _ _ => by split_ifs <;> norm_num
    _ = _ := by
        rw [sum_comm]
        refine sum_congr rfl fun i _ => ?_
        rw [sum_comm]

theorem runProb_union (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {q : List V}
    (hq : q ∈ SP G) (A B C : List V → Prop) [DecidablePred A] [DecidablePred B]
    [DecidablePred C] (h : ∀ t, ∀ l ∈ ext G t q, C l → A l ∨ B l) :
    runProb G d q C ≤ runProb G d q A + runProb G d q B := by
  rw [runProb_eq_runExp, runProb_eq_runExp, runProb_eq_runExp]
  unfold runExp
  rw [← sum_add_distrib]
  refine sum_le_sum fun t _ => ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun l hl => ?_
  have hw := stopW_nonneg' hd hdeg q (mem_SP_of_mem_ext hq hl)
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ hw
  dsimp only
  by_cases hc : C l
  · rw [if_pos hc]
    rcases h t l hl hc with ha | hb
    · rw [if_pos ha]; split_ifs <;> norm_num
    · rw [if_pos hb]; split_ifs <;> norm_num
  · rw [if_neg hc]; split_ifs <;> norm_num

/-! ### Prefix events: stopped mass versus raw mass at a given length -/

/-- The raw mass at length `a` of an event `Q` on states: `Σ_{l ∈ ext a q} 1[Q l] runW q l`. -/
def rawMass (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (q : List V) (a : ℕ)
    (Q : List V → Prop) [DecidablePred Q] : ℝ :=
  ∑ l ∈ ext G a q, if Q l then runW d q l else 0

/-- **Prefix events.** The stopped probability that the walk reaches depth `a` in a state
satisfying `Q` equals the raw mass of `Q` at length `a`. -/
theorem runProb_prefix {q : List V} (hq : q ∈ SP G) (a : ℕ) (Q : List V → Prop)
    [DecidablePred Q] :
    runProb G d q (fun l => a ≤ depth q l ∧ Q (l.drop (depth q l - a))) =
      rawMass G d q a Q := by
  rw [runProb_eq_runExp, runExp_split hq _ a]
  have h1 : ∑ t ∈ range a, ∑ l ∈ ext G t q,
      stopW G d q l * (if a ≤ depth q l ∧ Q (l.drop (depth q l - a)) then (1 : ℝ) else 0) = 0 := by
    refine sum_eq_zero fun t ht => sum_eq_zero fun l hl => ?_
    have := mem_range.1 ht
    rw [depth_of_mem_ext hl, if_neg (by omega), mul_zero]
  rw [h1, zero_add, rawMass]
  refine sum_congr rfl fun l₁ hl₁ => ?_
  have hc : runExp G d l₁
      (fun l => if a ≤ depth q l ∧ Q (l.drop (depth q l - a)) then (1 : ℝ) else 0) =
      runExp G d l₁ (fun _ => if Q l₁ then (1 : ℝ) else 0) := by
    refine runExp_congr fun s l hl => ?_
    have hl' := ext_trans hl₁ hl
    rw [depth_of_mem_ext hl', show a + s - a = s by omega, drop_of_mem_ext hl]
    simp
  rw [hc, runExp_const (mem_SP_of_mem_ext hq hl₁)]
  by_cases hQ : Q l₁ <;> simp [hQ]

/-- The raw mass at length `a` of an event inherited by all extensions is at most the stopped
probability of the inherited event. -/
theorem rawMass_le_runProb (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {q : List V}
    (hq : q ∈ SP G) (a : ℕ) (Q : List V → Prop) [DecidablePred Q] (B : List V → Prop)
    [DecidablePred B] (h : ∀ l₁ ∈ ext G a q, Q l₁ → ∀ s, ∀ l ∈ ext G s l₁, B l) :
    rawMass G d q a Q ≤ runProb G d q B := by
  classical
  rw [← runProb_prefix hq a Q]
  refine runProb_mono hd hdeg hq fun t l hl hA => ?_
  obtain ⟨ha, hQ⟩ := hA
  have ht := depth_of_mem_ext hl
  -- the state at depth `a`
  have hsplit : l ∈ ext G (a + (t - a)) q := by rw [show a + (t - a) = t by omega]; exact hl
  rw [ext_add, mem_biUnion] at hsplit
  obtain ⟨l₁, hl₁, hl₁l⟩ := hsplit
  have hdrop : l.drop (depth q l - a) = l₁ := by rw [ht]; exact drop_of_mem_ext hl₁l
  rw [hdrop] at hQ
  exact h l₁ hl₁ hQ (t - a) l hl₁l

lemma rawMass_nonneg (hd : 1 ≤ d) (q : List V) (a : ℕ) (Q : List V → Prop) [DecidablePred Q] :
    0 ≤ rawMass G d q a Q :=
  sum_nonneg fun l _ => by split_ifs; exact runW_nonneg hd q l; exact le_rfl

end CriticalCounting.Walks.Prop31.Geom
