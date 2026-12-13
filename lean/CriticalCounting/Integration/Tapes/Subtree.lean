import CriticalCounting.Integration.Tapes.Messages

/-!
# Subtrees and processed tops in a Markov forest

Combinatorial support for the upward sweep of Appendix A ("Fixed-arity Markov integral") of
*Critical Ising and Hard-Core Counting: compact self-contained proof*:

> Sweep upward, representing each processed subtree by a leaf with at most `M` complete
> assignments per parent state.

Nodes are processed in decreasing index order. At stage `t` the nodes `≥ t` are processed; a
processed node `w` belongs to the processed subtree of `top t w`, the highest ancestor of `w` with
index `≥ t` (`top t w ∈ front t`, the processed nodes whose parent is unprocessed).

* `anc t w`: `w` lies in the subtree of `t` (`t` is an ancestor of `w`, or `w = t`).
* `top t w`, characterized by `top_mem_front`, `anc_top` and `top_unique`.
* `top_of_anc`, `top_succ_of_not_anc`, `par_top_succ_of_anc`: how tops change when node `t` is
  processed.

No deviations: these are the tree notions used implicitly by the paper.
-/

open Finset Function

set_option linter.unusedSectionVars false

namespace CriticalCounting.Integration.Tapes

namespace MarkovForest

variable {N : ℕ} {σ : Type*} [Fintype σ] (T : MarkovForest N σ)

theorem pidx_of_par {u p : Fin N} (hp : T.par u = some p) : T.pidx u = p.val + 1 := by
  unfold pidx; rw [hp]

set_option linter.unusedVariables false in
/-- `anc t w = true` iff `w` lies in the subtree rooted at `t`. -/
def anc (t : Fin N) (w : Fin N) : Bool :=
  if w = t then true else
    match h : T.par w with
    | none => false
    | some p => anc t p
termination_by w.val
decreasing_by exact T.par_lt w p h

theorem anc_self (t : Fin N) : T.anc t t = true := by
  rw [anc]; simp

theorem anc_root_iff {t w : Fin N} (hw : T.par w = none) : T.anc t w = true ↔ w = t := by
  rw [anc]
  split_ifs with h
  · simp [h]
  · split
    · simp [h]
    · next p hp => rw [hw] at hp; cases hp

theorem anc_par_iff {t w p : Fin N} (hw : T.par w = some p) :
    T.anc t w = true ↔ (w = t ∨ T.anc t p = true) := by
  rw [anc]
  split_ifs with h
  · simp [h]
  · split
    · next hp => rw [hw] at hp; cases hp
    · next p' hp => rw [hw] at hp; cases hp; simp [h]

theorem anc_of_par {t w : Fin N} (hw : T.par w = some t) : T.anc t w = true :=
  (T.anc_par_iff hw).2 (Or.inr (T.anc_self t))

theorem anc_le {t : Fin N} : ∀ w : Fin N, T.anc t w = true → t.val ≤ w.val := by
  suffices H : ∀ n, ∀ w : Fin N, w.val = n → T.anc t w = true → t.val ≤ w.val from
    fun w => H w.val w rfl
  intro n
  refine Nat.strong_induction_on n ?_
  intro n ih w hn h
  cases hp : T.par w with
  | none =>
    rw [T.anc_root_iff hp] at h
    subst h; omega
  | some p =>
    rcases (T.anc_par_iff hp).1 h with h | h
    · subst h; omega
    · have := T.par_val_lt hp
      have := ih p.val (by omega) p rfl h
      omega

theorem anc_trans {a b : Fin N} (hab : T.anc a b = true) :
    ∀ c : Fin N, T.anc b c = true → T.anc a c = true := by
  suffices H : ∀ n, ∀ c : Fin N, c.val = n → T.anc b c = true → T.anc a c = true from
    fun c => H c.val c rfl
  intro n
  refine Nat.strong_induction_on n ?_
  intro n ih c hn h
  cases hp : T.par c with
  | none =>
    rw [T.anc_root_iff hp] at h
    subst h; exact hab
  | some p =>
    rcases (T.anc_par_iff hp).1 h with h | h
    · subst h; exact hab
    · have := T.par_val_lt hp
      exact (T.anc_par_iff hp).2 (Or.inr (ih p.val (by omega) p rfl h))

set_option linter.unusedVariables false in
/-- The highest ancestor of `w` (or `w` itself) whose parent is `< t`, or which is a root. -/
def top (t : ℕ) (w : Fin N) : Fin N :=
  match h : T.par w with
  | none => w
  | some p => if p.val < t then w else top t p
termination_by w.val
decreasing_by exact T.par_lt w p h

theorem top_root {t : ℕ} {w : Fin N} (hw : T.par w = none) : T.top t w = w := by
  rw [top]
  split
  · rfl
  · next p hp => rw [hw] at hp; cases hp

theorem top_par {t : ℕ} {w p : Fin N} (hw : T.par w = some p) :
    T.top t w = if p.val < t then w else T.top t p := by
  rw [top]
  split
  · next hp => rw [hw] at hp; cases hp
  · next p' hp => rw [hw] at hp; cases hp; rfl

theorem mem_front {t : ℕ} {u : Fin N} : u ∈ T.front t ↔ t ≤ u.val ∧ T.pidx u ≤ t := by
  simp [front]

/-- `top t w` is a processed node with unprocessed parent, and `w` lies in its subtree. -/
theorem top_spec (t : ℕ) : ∀ w : Fin N, t ≤ w.val →
    T.top t w ∈ T.front t ∧ T.anc (T.top t w) w = true := by
  suffices H : ∀ n, ∀ w : Fin N, w.val = n → t ≤ w.val →
      T.top t w ∈ T.front t ∧ T.anc (T.top t w) w = true from fun w => H w.val w rfl
  intro n
  refine Nat.strong_induction_on n ?_
  intro n ih w hn hw
  cases hp : T.par w with
  | none =>
    rw [T.top_root hp]
    refine ⟨T.mem_front.2 ⟨by omega, ?_⟩, T.anc_self w⟩
    rw [(T.pidx_eq_zero_iff w).2 hp]; exact Nat.zero_le _
  | some p =>
    rw [T.top_par hp]
    split_ifs with hpt
    · refine ⟨T.mem_front.2 ⟨by omega, ?_⟩, T.anc_self w⟩
      rw [T.pidx_of_par hp]; omega
    · have hlt := T.par_val_lt hp
      obtain ⟨h1, h2⟩ := ih p.val (by omega) p rfl (by omega)
      exact ⟨h1, T.anc_trans h2 w (T.anc_of_par hp)⟩

theorem top_mem_front {t : ℕ} {w : Fin N} (hw : t ≤ w.val) : T.top t w ∈ T.front t :=
  (T.top_spec t w hw).1

theorem anc_top {t : ℕ} {w : Fin N} (hw : t ≤ w.val) : T.anc (T.top t w) w = true :=
  (T.top_spec t w hw).2

theorem le_top {t : ℕ} {w : Fin N} (hw : t ≤ w.val) : t ≤ (T.top t w).val :=
  (T.mem_front.1 (T.top_mem_front hw)).1

/-- Uniqueness of the top: if `u ∈ front t` and `w` is in the subtree of `u`, then
`top t w = u`. -/
theorem top_unique {t : ℕ} {u : Fin N} (hu : u ∈ T.front t) :
    ∀ w : Fin N, T.anc u w = true → T.top t w = u := by
  suffices H : ∀ n, ∀ w : Fin N, w.val = n → T.anc u w = true → T.top t w = u from
    fun w => H w.val w rfl
  intro n
  refine Nat.strong_induction_on n ?_
  intro n ih w hn h
  obtain ⟨hu1, hu2⟩ := T.mem_front.1 hu
  by_cases hwu : w = u
  · subst hwu
    cases hp : T.par w with
    | none => exact T.top_root hp
    | some p =>
      rw [T.top_par hp]
      have : p.val < t := by rw [T.pidx_of_par hp] at hu2; omega
      simp [this]
  · cases hp : T.par w with
    | none => rw [T.anc_root_iff hp] at h; exact absurd h hwu
    | some p =>
      rcases (T.anc_par_iff hp).1 h with h' | h'
      · exact absurd h' hwu
      · have hlt := T.par_val_lt hp
        have hup := T.anc_le p h'
        rw [T.top_par hp, if_neg (by omega)]
        exact ih p.val (by omega) p rfl h'

theorem mem_front_self (t : Fin N) : t ∈ T.front t.val :=
  T.mem_front.2 ⟨le_rfl, T.pidx_le t⟩

theorem top_of_anc {t w : Fin N} (h : T.anc t w = true) : T.top t.val w = t :=
  T.top_unique (T.mem_front_self t) w h

theorem succ_le_of_anc_ne {t w : Fin N} (h : T.anc t w = true) (hne : w ≠ t) :
    t.val + 1 ≤ w.val := by
  have := T.anc_le w h
  have : w.val ≠ t.val := fun e => hne (Fin.ext e)
  omega

theorem top_succ_of_not_anc {t w : Fin N} (hw : t.val + 1 ≤ w.val) (h : T.anc t w = false) :
    T.top (t.val + 1) w = T.top t.val w := by
  obtain ⟨h1, h2⟩ := T.mem_front.1 (T.top_mem_front hw)
  have hanc := T.anc_top hw
  have hu : T.top (t.val + 1) w ∈ T.front t.val := by
    refine T.mem_front.2 ⟨by omega, ?_⟩
    by_contra hcon
    have hp : T.par (T.top (t.val + 1) w) = some t := (T.pidx_eq_succ_iff _ t).1 (by omega)
    have := T.anc_trans (T.anc_of_par hp) w hanc
    rw [h] at this; cases this
  exact (T.top_unique hu w hanc).symm

theorem par_top_succ_of_anc {t w : Fin N} (h : T.anc t w = true) (hne : w ≠ t) :
    T.par (T.top (t.val + 1) w) = some t := by
  have hw := T.succ_le_of_anc_ne h hne
  obtain ⟨h1, h2⟩ := T.mem_front.1 (T.top_mem_front hw)
  have hanc := T.anc_top hw
  by_cases hpu : T.pidx (T.top (t.val + 1) w) ≤ t.val
  · have hu : T.top (t.val + 1) w ∈ T.front t.val := T.mem_front.2 ⟨by omega, hpu⟩
    have e1 := T.top_unique hu w hanc
    have e2 := T.top_of_anc h
    have e3 : (T.top (t.val + 1) w).val = t.val := congrArg Fin.val (e1.symm.trans e2)
    omega
  · exact (T.pidx_eq_succ_iff _ t).1 (by omega)

theorem anc_top_succ_of_anc {t w : Fin N} (h : T.anc t w = true) (hne : w ≠ t) :
    T.anc t (T.top (t.val + 1) w) = true :=
  T.anc_of_par (T.par_top_succ_of_anc h hne)

theorem not_anc_top_succ {t w : Fin N} (hw : t.val + 1 ≤ w.val) (h : T.anc t w = false) :
    T.anc t (T.top (t.val + 1) w) = false := by
  by_contra hcon
  have := T.anc_trans (Bool.not_eq_false _ ▸ hcon) w (T.anc_top hw)
  rw [h] at this; cases this

/-- The parent of a top at stage `t` is `< t`. -/
theorem par_top_lt {t : ℕ} {w p : Fin N} (hw : t ≤ w.val) (hp : T.par (T.top t w) = some p) :
    p.val < t := by
  have h2 := (T.mem_front.1 (T.top_mem_front hw)).2
  rw [T.pidx_of_par hp] at h2; omega

end MarkovForest

end CriticalCounting.Integration.Tapes
