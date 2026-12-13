import Mathlib.Data.List.Nodup
import Mathlib.Data.List.TakeDrop
import Mathlib.Tactic.Linarith

/-!
# Jump intervals and the orientation coupling (list combinatorics)

The combinatorial core of step (iv) of the proof of the walk-norm estimate (3) (Section 1.3 of
*Critical Ising and Hard-Core Counting: compact self-contained proof*):

> Otherwise, number the positions in the raw walk and write `J(i)` for the final index of the
> longest simple word starting at `i`. A jump occurs at `i` exactly when the first repeat starting
> there returns to its initial label. Intervals from a jump to the next jump are disjoint. After
> following the cycle, couple the two opposite orientations by forcing the reverse of the old
> incoming dart `a`, then use the same continuation. [...] The next-jump offsets in the two
> orientations add to at least the cycle length: a hit on a cycle site gives complementary
> offsets, and a repeat outside gives a larger offset. The first old-prefix contact offsets add to
> at most the cycle length. In at least one orientation the jump interval therefore contains the
> actual first global repeat index minus one. A realized walk has at most one such interval.

Everything here is about a list `X` of labels (the vertex sequence of a raw walk).

* `frep S ys`: the first element of `ys` that lies in `S` or repeats an earlier element of `ys`.
* `Jump Y`: the first repeat of the list `Y` returns to its first label (`frep [y] ys = some y`
  for `Y = y :: ys`); a jump occurs at position `i` of `X` iff `Jump (X.drop i)`.
* `Good X t`: `t` is before the first repeat of `X` (`(X.take (t+1)).Nodup`), a jump occurs at
  `t`, and no jump occurs at a later position before the first repeat; i.e. the jump interval
  starting at `t` contains the first global repeat index minus one.

## Main results

* `good_unique`: a realized walk has at most one such `t` (the intervals are disjoint).
* `coupling`: for a prefix `P₀ ++ [x]`, a simple loop `x, D, x` whose inner vertices `D` meet the
  older prefix `P₀`, and any continuation `ζ`, the walk `P₀ ++ [x] ++ D ++ [x] ++ ζ` or the walk
  with the reversed loop `P₀ ++ [x] ++ reverse D ++ [x] ++ ζ` satisfies `Good` at `t = |P₀|`.

## Deviation

The paper's offsets argument is replaced by: a jump at the `k`-th loop site forces the first hit
of the loop's vertex set by the continuation to be among the first `k` loop sites
(`frep_of_bad`); if both orientations failed, the two ranges of fresh loop sites would cover the
whole loop (`cover`), contradicting the contact with the older prefix.
-/

namespace CriticalCounting.Ising.WalkNorm

variable {α : Type*} [DecidableEq α]

/-- The first element of `ys` lying in `S` or repeating an earlier element of `ys`. -/
def frep : List α → List α → Option α
  | _, [] => none
  | S, y :: ys => if y ∈ S then some y else frep (y :: S) ys

/-- The first repeat of the list returns to its first label. -/
def Jump : List α → Prop
  | [] => False
  | y :: ys => frep [y] ys = some y

/-- `t` lies before the first repeat of `X`, a jump occurs at `t`, and no jump occurs at a later
position before the first repeat. -/
def Good (X : List α) (t : ℕ) : Prop :=
  (X.take (t + 1)).Nodup ∧ Jump (X.drop t) ∧
    ∀ i, t < i → (X.take (i + 1)).Nodup → ¬ Jump (X.drop i)

/-- **A realized walk has at most one charged jump interval.** -/
theorem good_unique {X : List α} {t t' : ℕ} (h : Good X t) (h' : Good X t') : t = t' := by
  rcases lt_trichotomy t t' with hlt | heq | hgt
  · exact absurd h'.2.1 (h.2.2 t' hlt h'.1)
  · exact heq
  · exact absurd h.2.1 (h'.2.2 t hgt h.1)

lemma frep_congr {S S' : List α} (hS : ∀ v, v ∈ S ↔ v ∈ S') (ys : List α) :
    frep S ys = frep S' ys := by
  induction ys generalizing S S' with
  | nil => rfl
  | cons y ys ih =>
    simp only [frep, hS y]
    split_ifs
    · rfl
    · exact ih fun v => by simp [hS v]

lemma frep_append {S B : List α} (hB : B.Nodup) (hBS : ∀ b ∈ B, b ∉ S) (ys : List α) :
    frep S (B ++ ys) = frep (B.reverse ++ S) ys := by
  induction B generalizing S with
  | nil => simp
  | cons b B ih =>
    rw [List.nodup_cons] at hB
    simp only [List.cons_append, frep, if_neg (hBS b List.mem_cons_self)]
    rw [ih hB.2]
    · simp
    · intro c hc hcS
      rcases List.mem_cons.mp hcS with h | h
      · exact hB.1 (h ▸ hc)
      · exact hBS c (List.mem_cons_of_mem _ hc) h

/-- Enlarging the target set can only make the first hit earlier, at a new element. -/
lemma frep_mono {S S' : List α} (hS : ∀ v ∈ S, v ∈ S') {ys : List α} {y : α}
    (h : frep S ys = some y) :
    ∃ y', frep S' ys = some y' ∧ (y' = y ∨ (y' ∈ S' ∧ y' ∉ S)) := by
  induction ys generalizing S S' with
  | nil => simp [frep] at h
  | cons z zs ih =>
    simp only [frep] at h ⊢
    by_cases hz' : z ∈ S'
    · rw [if_pos hz']
      by_cases hz : z ∈ S
      · rw [if_pos hz] at h
        exact ⟨z, rfl, Or.inl (Option.some.inj h)⟩
      · exact ⟨z, rfl, Or.inr ⟨hz', hz⟩⟩
    · have hz : z ∉ S := fun hz => hz' (hS z hz)
      rw [if_neg hz] at h
      rw [if_neg hz']
      obtain ⟨y', h1, h2⟩ := ih (S := z :: S) (S' := z :: S')
        (fun v hv => by
          rcases List.mem_cons.mp hv with rfl | hv
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hS v hv)) h
      refine ⟨y', h1, ?_⟩
      rcases h2 with h2 | ⟨h2, h3⟩
      · exact Or.inl h2
      · rcases List.mem_cons.mp h2 with rfl | h2
        · exact absurd List.mem_cons_self h3
        · exact Or.inr ⟨h2, fun h => h3 (List.mem_cons_of_mem _ h)⟩

omit [DecidableEq α] in
/-- If an element of a duplicate-free list lies in its first `k` and in its last `k'` entries,
these two ranges cover the list. -/
lemma cover {D : List α} (hD : D.Nodup) {k k' : ℕ} {y : α} (hy : y ∈ D.take k)
    (hy' : y ∈ D.reverse.take k') : ∀ z ∈ D, z ∈ D.take k ∨ z ∈ D.reverse.take k' := by
  intro z hz
  rw [List.take_reverse] at hy' ⊢
  rw [List.mem_reverse] at hy' ⊢
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_of_mem_take hy)
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hz
  have hik : i < k := by
    obtain ⟨i', hi', he⟩ := List.getElem_of_mem hy
    rw [List.getElem_take] at he
    have := (hD.getElem_inj_iff).mp he
    rw [List.length_take] at hi'
    omega
  have hik' : D.length - k' ≤ i := by
    obtain ⟨i', hi', he⟩ := List.getElem_of_mem hy'
    rw [List.getElem_drop] at he
    have := (hD.getElem_inj_iff).mp he
    omega
  by_cases hjk : j < k
  · left
    exact List.mem_iff_getElem.mpr ⟨j, by rw [List.length_take]; omega, by rw [List.getElem_take]⟩
  · right
    refine List.mem_iff_getElem.mpr ⟨j - (D.length - k'), ?_, ?_⟩
    · rw [List.length_drop]; omega
    · rw [List.getElem_drop]; congr 1; omega

/-- **A bad orientation.** In the walk `P₀ ++ x :: (E ++ x :: ζ)` (loop `x, E, x` with `E`
duplicate-free and `x ∉ E`), a jump at a position after `|P₀|` and before the first repeat forces
a prefix `E.take k` of fresh loop sites (avoiding `P₀`) containing the first hit of the loop's
vertex set by the continuation. -/
lemma frep_of_bad {P₀ E ζ : List α} {x : α} (hE : (E ++ [x]).Nodup)
    {i : ℕ} (hi : P₀.length < i) (hnd : ((P₀ ++ x :: (E ++ x :: ζ)).take (i + 1)).Nodup)
    (hj : Jump ((P₀ ++ x :: (E ++ x :: ζ)).drop i)) :
    ∃ k, (∀ v ∈ E.take k, v ∉ P₀) ∧ ∃ y ∈ E.take k, frep (x :: E) ζ = some y := by
  have hxE : x ∉ E := by
    intro h
    rw [List.nodup_append] at hE
    exact hE.2.2 x h x (List.mem_singleton_self x) rfl
  have hEnd : E.Nodup := (List.nodup_append.mp hE).1
  obtain ⟨k, rfl⟩ : ∃ k, i = P₀.length + 1 + k := ⟨i - P₀.length - 1, by omega⟩
  -- the prefix before the first repeat
  have htake : (P₀ ++ x :: (E ++ x :: ζ)).take (P₀.length + 1 + k + 1) =
      P₀ ++ x :: (E ++ x :: ζ).take (k + 1) := by
    rw [List.take_append, List.take_of_length_le (by omega)]
    simp only [show P₀.length + 1 + k + 1 - P₀.length = k + 1 + 1 by omega, List.take_succ_cons]
  rw [htake] at hnd
  -- the loop is not closed yet: `k + 1 ≤ |E|`
  have hk : k + 1 ≤ E.length := by
    by_contra hlt
    push Not at hlt
    have : x ∈ (E ++ x :: ζ).take (k + 1) := by
      rw [List.take_append, List.take_of_length_le (by omega)]
      exact List.mem_append_right _ (by
        rw [show k + 1 - E.length = (k - E.length) + 1 by omega, List.take_succ_cons]
        exact List.mem_cons_self)
    rw [List.nodup_append] at hnd
    exact (List.nodup_cons.mp hnd.2.1).1 this
  have htk : (E ++ x :: ζ).take (k + 1) = E.take (k + 1) := by
    rw [List.take_append, show k + 1 - E.length = 0 by omega, List.take_zero, List.append_nil]
  rw [htk] at hnd
  refine ⟨k + 1, fun v hv hvP => ?_, ?_⟩
  · rw [List.nodup_append] at hnd
    exact hnd.2.2 v hvP v (List.mem_cons_of_mem _ hv) rfl
  · -- the suffix from the jump position
    have hdrop : (P₀ ++ x :: (E ++ x :: ζ)).drop (P₀.length + 1 + k) = E.drop k ++ x :: ζ := by
      rw [show P₀.length + 1 + k = P₀.length + (k + 1) by omega, ← List.drop_drop,
        List.drop_append_length, List.drop_succ_cons, List.drop_append_of_le_length (by omega)]
    rw [hdrop] at hj
    obtain ⟨b, B', hbB⟩ : ∃ b B', E.drop k = b :: B' :=
      List.exists_cons_of_ne_nil (by rw [Ne, List.drop_eq_nil_iff]; omega)
    rw [hbB] at hj
    simp only [List.cons_append, Jump] at hj
    -- `B' ++ [x]` is fresh with respect to `[b]`
    have hbnd : (b :: (B' ++ [x])).Nodup := by
      have : (E.drop k ++ [x]).Nodup := by
        have := hE
        rw [← List.take_append_drop k E, List.append_assoc] at this
        exact (List.nodup_append.mp this).2.1
      rwa [hbB] at this
    rw [show B' ++ x :: ζ = (B' ++ [x]) ++ ζ by simp,
      frep_append (List.nodup_cons.mp hbnd).2 (fun c hc hcb => (List.nodup_cons.mp hbnd).1
        (by rw [List.mem_singleton.mp hcb] at hc; exact hc))] at hj
    have hmemS : ∀ v, v ∈ (B' ++ [x]).reverse ++ [b] ↔ v ∈ b :: B' ∨ v = x := by
      intro v
      simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.mem_append, List.mem_cons, List.mem_reverse, List.not_mem_nil, or_false]
      tauto
    obtain ⟨y', hy', hy'c⟩ := frep_mono (S' := x :: E) (fun v hv => by
      rcases (hmemS v).mp hv with h | rfl
      · exact List.mem_cons_of_mem _ (List.mem_of_mem_drop (hbB ▸ h))
      · exact List.mem_cons_self) hj
    refine ⟨y', ?_, hy'⟩
    have hbE : b = E[k]'(by omega) := by
      have := congrArg List.head? hbB
      rw [List.head?_drop, List.head?_cons] at this
      rw [List.getElem?_eq_getElem (by omega)] at this
      exact (Option.some.inj this).symm
    rcases hy'c with rfl | ⟨h1, h2⟩
    · rw [hbE]
      exact List.mem_iff_getElem.mpr ⟨k, by rw [List.length_take]; omega,
        by rw [List.getElem_take]⟩
    · rcases List.mem_cons.mp h1 with rfl | h1
      · exact absurd ((hmemS _).mpr (Or.inr rfl)) h2
      · rw [← List.take_append_drop k E, hbB] at h1
        rcases List.mem_append.mp h1 with h1 | h1
        · exact List.take_subset_take_left _ (by omega) h1
        · exact absurd ((hmemS _).mpr (Or.inl h1)) h2

/-- The jump at the loop's root and the alive prefix. -/
lemma good_root {P₀ E ζ : List α} {x : α} (hP : (P₀ ++ [x]).Nodup) (hE : (E ++ [x]).Nodup) :
    ((P₀ ++ x :: (E ++ x :: ζ)).take (P₀.length + 1)).Nodup ∧
      Jump ((P₀ ++ x :: (E ++ x :: ζ)).drop P₀.length) := by
  have hxE : x ∉ E := by
    intro h
    rw [List.nodup_append] at hE
    exact hE.2.2 x h x (List.mem_singleton_self x) rfl
  constructor
  · rw [List.take_append, List.take_of_length_le (by omega),
      show P₀.length + 1 - P₀.length = 0 + 1 by omega, List.take_succ_cons, List.take_zero]
    exact hP
  · rw [List.drop_append, List.drop_of_length_le le_rfl, List.nil_append, Nat.sub_self,
      List.drop_zero]
    show frep [x] (E ++ x :: ζ) = some x
    rw [show E ++ x :: ζ = E ++ ([x] ++ ζ) by simp,
      frep_append (List.nodup_append.mp hE).1 (fun b hb hbx => hxE (by
        rw [List.mem_singleton.mp hbx] at hb; exact hb))]
    simp [frep]

/-- **Orientation coupling.** Let `P₀ ++ [x]` be a simple prefix and `x, D, x` a simple loop
whose inner vertices `D` meet the older prefix `P₀`.  For every continuation `ζ`, at least one of
the two orientations of the loop makes the jump interval starting at `x` contain the first global
repeat index minus one. -/
theorem coupling {P₀ D ζ : List α} {x : α} (hP : (P₀ ++ [x]).Nodup) (hD : (D ++ [x]).Nodup)
    (hmeet : ∃ v ∈ D, v ∈ P₀) :
    Good (P₀ ++ x :: (D ++ x :: ζ)) P₀.length ∨
      Good (P₀ ++ x :: (D.reverse ++ x :: ζ)) P₀.length := by
  have hDr : (D.reverse ++ [x]).Nodup := by
    rw [List.nodup_append] at hD ⊢
    exact ⟨List.nodup_reverse.mpr hD.1, hD.2.1, fun a ha b hb => hD.2.2 a (List.mem_reverse.mp ha) b hb⟩
  obtain ⟨r1, r2⟩ := good_root (ζ := ζ) hP hD
  obtain ⟨r1', r2'⟩ := good_root (ζ := ζ) hP hDr
  by_contra hbad
  push Not at hbad
  obtain ⟨hb1, hb2⟩ := hbad
  have bad1 : ∃ i, P₀.length < i ∧ ((P₀ ++ x :: (D ++ x :: ζ)).take (i + 1)).Nodup ∧
      Jump ((P₀ ++ x :: (D ++ x :: ζ)).drop i) := by
    by_contra h
    push Not at h
    exact hb1 ⟨r1, r2, fun i hi hn hj => h i hi hn hj⟩
  have bad2 : ∃ i, P₀.length < i ∧ ((P₀ ++ x :: (D.reverse ++ x :: ζ)).take (i + 1)).Nodup ∧
      Jump ((P₀ ++ x :: (D.reverse ++ x :: ζ)).drop i) := by
    by_contra h
    push Not at h
    exact hb2 ⟨r1', r2', fun i hi hn hj => h i hi hn hj⟩
  obtain ⟨i, hi, hn, hj⟩ := bad1
  obtain ⟨i', hi', hn', hj'⟩ := bad2
  obtain ⟨k, hk, y, hy, hfy⟩ := frep_of_bad hD hi hn hj
  obtain ⟨k', hk', y', hy', hfy'⟩ := frep_of_bad hDr hi' hn' hj'
  have hsame : frep (x :: D.reverse) ζ = frep (x :: D) ζ :=
    frep_congr (fun v => by simp) ζ
  rw [hsame, hfy] at hfy'
  cases hfy'
  have hDnd : D.Nodup := (List.nodup_append.mp hD).1
  obtain ⟨v, hvD, hvP⟩ := hmeet
  rcases cover hDnd hy hy' v hvD with h | h
  · exact hk v h hvP
  · exact hk' v h hvP

end CriticalCounting.Ising.WalkNorm
