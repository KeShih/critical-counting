import CriticalCounting.Ising.SpineMoves

/-!
# A finite product for the ordered batch/bit path

The final dart is the return to the entry vertex: it receives a copy-only mark.
No slot, birth, or Bernoulli trial occurs on this position. Failed graph letters
also use copy-only marks, so both kinds of row remain exactly stochastic.

Integration notes (review). Scope (review 2026-12-13). This module puts SpineMoves' recursive `walk` on a fixed ordered index set Fin (n+1). The weight is a product of one-step rows `tick`. `tick none` is the copy-only idle mark, used at the final return position and at killed letters. `tick (some v)` is `Moves.kernel (z v)`, and the mark stores its incoming state. It is stochastic under `Batch.Valid` (`tick_nonneg`, `tick_sum`). `before` recovers the predecessor state. `counts` and `labels` drop the last (return) position, so the root port and the return get no batch, as in the spine route. `payoff` reads `terminal` at the stored state of the last mark. `sum_marks` is an exact algebraic identity: Σ_a weight·terminal·g(counts) = walk (labels y) q g, for every signed g and with no Valid premise. It shows that `walk` is a linear functional of g, which closes SpineMoves' 'linearity of walk in g' item in substance, although no separate linearity lemma is stated. `sum_total` and `sum_paid` are `walk_proposal` and `walk_paid` transported to this index set. `sum_table` is entrywise linearity of `sum_paid` over a finite indexed family. Not stated here: the summed identity Σ_rs paid = proposal (SpineMoves open item). It follows in a few lines from `sum_table` with the index set Fin n → Fin (m+1) and `sum_total`, but it is not proved. Also not stated: any `Batch.omitted` identity, the composite with `Retain.fixed_allocation` (the batch/bit part of the spine route's identity (1)), and any representation of allocation indicators as pair factors. This file has no raw walk, graph or MarkovForest. Those come in SpinePhysical (`Lift`). As in SpineMoves, the counter is the Bernoulli bit of Proposal.Batch, not the paper's §1.4 rounded-logarithm counter. The file makes no cost, size or runtime statement, and the project has no cost model.

Contributed through the Dot helper handoff resumed-forecast-20261213/ising-spine-pathmarks (sha256 4936a0fa...); rechecked here.
-/
noncomputable section
open Finset
set_option linter.unusedSectionVars false

namespace CriticalCounting.Ising.Spine.PathMarks

open Proposal Batch Retain Moves

variable {V A : Type*} {m B n : ℕ}

def tick (z : V → ℕ → ℝ) : Option V → State m B → Mark m B → ℝ
  | none, q, a => if a = idle q then 1 else 0
  | some v, q, a => kernel (z v) q a

theorem tick_nonneg (z : V → ℕ → ℝ) (t : V → ℝ) (hv : ∀ v, Valid (z v) (t v))
    (v : Option V) (q : State m B) (a : Mark m B) :
    0 ≤ tick z v q a := by
  cases v with
  | none => rw [tick]; split_ifs <;> norm_num
  | some v => exact kernel_nonneg (hv v) q a

theorem tick_sum (z : V → ℕ → ℝ) (t : V → ℝ) (hv : ∀ v, Valid (z v) (t v))
    (v : Option V) (q : State m B) : ∑ a, tick z v q a = 1 := by
  cases v with
  | none => simp [tick]
  | some v => exact kernel_sum (hv v) q

def before (q : State m B) (a : Fin (n+1) → Mark m B) (i : Fin (n+1)) : State m B :=
  Fin.cases (motive := fun _ => State m B) q (fun j => advance (a j.castSucc)) i

def weight (z : V → ℕ → ℝ) (y : Fin (n+1) → V) (q : State m B)
    (a : Fin (n+1) → Mark m B) : ℝ :=
  ∏ i, tick z (if i.val = n then none else some (y i)) (before q a i) (a i)

def counts (a : Fin (n+1) → Mark m B) : List ℕ :=
  List.ofFn fun j : Fin n => (a j.castSucc).2.1.val

def labels (y : Fin (n+1) → V) : List V :=
  List.ofFn fun j : Fin n => y j.castSucc

theorem labels_drop (y : Fin (n+1) → V) : labels y = (List.ofFn y).dropLast := by
  rw [List.ofFn_succ', List.concat_eq_append, List.dropLast_concat]
  rfl

def payoff (a : Fin (n+1) → Mark m B) (g : List ℕ → ℝ) : ℝ :=
  terminal (a (Fin.last n)).1 * g (counts a)

def join (u : A) (a : Fin n → A) : Fin (n+1) → A :=
  Fin.cons (α := fun _ => A) u a

theorem sum_join [Fintype A] (f : (Fin (n+1) → A) → ℝ) :
    (∑ a, f a) = ∑ u : A, ∑ a : Fin n → A, f (join u a) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (n := n) (fun _ => A)) f, Fintype.sum_prod_type]
  rfl

theorem before_succ (q : State m B) (u : Mark m B) (a : Fin (n+1) → Mark m B)
    (i : Fin (n+1)) :
    before q (join u a) i.succ = before (advance u) a i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [before, join, Fin.cases_succ, Fin.cases_zero, Fin.castSucc_zero, Fin.cons_zero]
  · simp only [before, join, Fin.cases_succ, Fin.castSucc_succ, Fin.cons_succ]

theorem weight_succ (z : V → ℕ → ℝ) (y : Fin (n+2) → V) (q : State m B)
    (u : Mark m B) (a : Fin (n+1) → Mark m B) :
    weight z y q (join u a) =
      kernel (z (y 0)) q u * weight z (fun i : Fin (n+1) => y i.succ) (advance u) a := by
  rw [weight, Fin.prod_univ_succ, weight]
  apply congrArg₂ (· * ·)
  · simp [before, join, tick]
  · refine prod_congr rfl fun i _ => ?_
    rw [before_succ]
    simp only [Fin.val_succ, Nat.succ.injEq, join, Fin.cons_succ]

theorem counts_succ (u : Mark m B) (a : Fin (n+1) → Mark m B) :
    counts (join u a) = u.2.1.val :: counts a := by
  rw [counts, List.ofFn_succ, counts]
  simp only [join, Fin.castSucc_zero, Fin.castSucc_succ, Fin.cons_zero, Fin.cons_succ]

theorem labels_succ (y : Fin (n+2) → V) :
    labels y = y 0 :: labels (fun i : Fin (n+1) => y i.succ) := by
  rw [labels, List.ofFn_succ, labels]
  simp only [Fin.castSucc_zero, Fin.castSucc_succ]

theorem payoff_succ (u : Mark m B) (a : Fin (n+1) → Mark m B) (g : List ℕ → ℝ) :
    payoff (join u a) g = payoff a (fun rs => g (u.2.1.val :: rs)) := by
  rw [payoff, counts_succ, payoff, ← Fin.succ_last]
  simp only [join, Fin.cons_succ]

/-- Integrating the joint finite alphabet, including its return mark, yields the
ordered walk with any signed vector observable (no positivity assumption). -/
theorem sum_marks (z : V → ℕ → ℝ) (y : Fin (n+1) → V) (q : State m B)
    (g : List ℕ → ℝ) :
    (∑ a, weight z y q a * payoff a g) = walk m B z (labels y) q g := by
  induction n generalizing q g with
  | zero =>
    rw [sum_join]
    simp [weight, tick, before, join, payoff, counts,
      labels, walk, ite_mul, idle]
  | succ n ih =>
    rw [sum_join, labels_succ, walk]
    refine sum_congr rfl fun u _ => ?_
    rw [← ih (fun i => y i.succ) (advance u) (fun rs => g (u.2.1.val :: rs)), mul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [weight_succ, payoff_succ, mul_assoc]

theorem sum_total (m B : ℕ) (z : V → ℕ → ℝ) (y : Fin (n+1) → V) :
    (∑ a, weight z y (encode m B 0 0) a * payoff a (fun _ => 1)) =
      Batch.proposal m B z (doneCount m) (labels y) := by
  rw [sum_marks, walk_proposal]

theorem sum_paid (m B : ℕ) (z : V → ℕ → ℝ) (y : Fin (n+1) → V) (rs : List ℕ)
    (hlen : rs.length = (labels y).length) :
    (∑ a, weight z y (encode m B 0 0) a * payoff a (fun u => if u = rs then 1 else 0)) =
      paid m B z (labels y) rs 0 0 := by
  rw [sum_marks, walk_paid m B z (labels y) rs 0 0 (Nat.zero_le _) hlen]

/-- A finite signed table indexed by allocations is integrated entrywise. Equal
vectors may occur in many entries, each counted once. -/
theorem sum_table (m B : ℕ) (z : V → ℕ → ℝ) (y : Fin (n+1) → V)
    (s : Finset A) (rs : A → List ℕ) (f : A → ℝ)
    (hlen : ∀ x ∈ s, (rs x).length = (labels y).length) :
    (∑ a, weight z y (encode m B 0 0) a * payoff a
      (fun u => ∑ x ∈ s, (if u = rs x then 1 else 0) * f x)) =
    ∑ x ∈ s, paid m B z (labels y) (rs x) 0 0 * f x := by
  simp only [payoff, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x hx => ?_
  rw [← sum_paid m B z y (rs x) (hlen x hx), sum_mul]
  refine sum_congr rfl fun a _ => ?_
  simp only [payoff, mul_assoc]

end CriticalCounting.Ising.Spine.PathMarks

