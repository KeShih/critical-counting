import CriticalCounting.Ising.SpineBatch

/-!
# The joint finite-state batch transition and its accepted fibers

The mark stores the *incoming* consumed count and bit counter, the batch size, and
the Bernoulli increment. This exposes each site's direct-child interval uniformly
to the station reader. A dead state deterministically uses the idle mark.

The accepted mass at a fixed batch vector is exactly Retain.paid, including cap
overflow. Forgetting the batch vector recovers Batch.proposal. No normalization by
the probability of a specific launch vector is performed.

Integration notes (review). Scope (review 2026-12-13). `kernel` is a row-stochastic kernel from `State m B` to `Mark m B` only under `Batch.Valid (z v) t` (kernel_nonneg, kernel_sum). The dead state is absorbing through its idle mark, and cap overflow is killed deterministically by `advance`. `walk` is still a step-by-step recursive integral over a fixed site list `vs`, the site order of one cycle. It is not yet realized as an Appendix A `MarkovForest` with root `encode 0 0`, `terminal` and allocation indicators as unary factors, and an integral equality. Two identities are proved: `walk_proposal` (g ≡ 1 gives `Batch.proposal`) and `walk_paid` (the indicator of one allocation gives `Retain.paid`). The summed identity Σ_rs paid = proposal, linearity of `walk` in g, any statement about `Batch.omitted`, and the composite with `Retain.fixed_allocation` that gives the batch/bit part of the spine route's identity (1) are not stated. Still open: augmenting the state with the raw walk (dart/site choice, uniform length, return/simple/canonical checks, factors 3d and 1/(d h(last)), Reject/Close/Pad records), the child micro-slots, interleaving with the walk tape, bit bounds on the rational entries, and deriving the `Valid` premises (assumed in SpineBatch). Like Proposal.Batch, this uses one Bernoulli counter bit per site in place of the paper's §1.4 rounded-logarithm counter.
The counter is the Bernoulli bit of `Proposal.Batch` (a simplified variant of the paper's rounded-logarithm counter).

Contributed through the Dot helper handoff resumed-forecast-20261213/ising-spine-moves (sha256 de5a9197...; #print lines removed); rechecked here.
-/
noncomputable section
open Finset
set_option linter.unusedSectionVars false

namespace CriticalCounting.Ising.Spine.Moves

open Proposal Batch Retain
variable {V : Type*} {m B : ℕ}

abbrev Move (m : ℕ) := Fin (m+1) × Bool
abbrev Mark (m B : ℕ) := State m B × Move m

theorem mark_card (m B : ℕ) :
    Fintype.card (Mark m B) = ((m+1)*(B+1)+1) * ((m+1)*2) := by
  rw [Fintype.card_prod, state_card]
  simp [Move, Fintype.card_prod]

def idle (q : State m B) : Mark m B := (q, 0, false)

def advance : Mark m B → State m B
  | (none, _) => none
  | (some (i,h), r, u) => encode m B (i.val + r.val) (h.val + if u then 1 else 0)

theorem advance_idle (q : State m B) : advance (idle q) = q := by
  rcases q with _ | ⟨i,h⟩
  · rfl
  · simp [idle, advance, encode, Nat.le_of_lt_succ i.isLt, Nat.le_of_lt_succ h.isLt]

def draw (w : ℕ → ℝ) : State m B → Move m → ℝ
  | none, a => if a = (0,false) then 1 else 0
  | some (i,_), (r,u) =>
    if i.val + r.val ≤ m then
      offer m w i.val r.val * (if u then row m w i.val - 1 else 2 - row m w i.val)
    else 0

def kernel (w : ℕ → ℝ) (q : State m B) (a : Mark m B) : ℝ :=
  if a.1 = q then draw w q a.2 else 0

theorem kernel_nonneg {w : ℕ → ℝ} {t : ℝ} (hw : Valid w t) (q : State m B) (a : Mark m B) :
    0 ≤ kernel w q a := by
  rw [kernel]
  split_ifs
  · rcases q with _ | ⟨i,h⟩
    · rw [draw]; split_ifs <;> norm_num
    · obtain ⟨_,r,u⟩ := a
      change 0 ≤ draw w (some (i,h)) (r,u)
      rw [draw]
      have hp := (joint_law hw m i.val).1 r.val
      split_ifs <;> first | exact hp.1 | exact hp.2 | exact le_rfl
  · exact le_rfl

private theorem narrow (i : Fin (m+1)) (f : ℕ → ℝ) :
    (∑ r : Fin (m+1), if i.val + r.val ≤ m then f r.val else 0) =
      ∑ r ∈ range (m-i.val+1), f r := by
  rw [Fin.sum_univ_eq_sum_range (fun r => if i.val+r ≤ m then f r else 0), ← sum_filter]
  refine sum_congr ?_ (fun _ _ => rfl)
  ext r
  simp only [mem_filter, mem_range]
  omega

theorem kernel_apply (w : ℕ → ℝ) (q : State m B) (g : Mark m B → ℝ) :
    (∑ a, kernel w q a * g a) = ∑ y, draw w q y * g (q,y) := by
  rw [Fintype.sum_prod_type, sum_eq_single q]
  · simp [kernel]
  · intro a _ ha
    simp [kernel, ha]
  · simp

theorem kernel_dead (w : ℕ → ℝ) (g : Mark m B → ℝ) :
    (∑ a, kernel w none a * g a) = g (idle none) := by
  rw [kernel_apply]
  simp [draw, ite_mul, idle]

theorem kernel_live (w : ℕ → ℝ) (i : Fin (m+1)) (h : Fin (B+1)) (g : ℕ → State m B → ℝ) :
    (∑ a, kernel w (some (i,h)) a * g a.2.1.val (advance a)) =
      ∑ r ∈ range (m-i.val+1), offer m w i.val r *
        blend (row m w i.val)
         (g r (encode m B (i.val+r) h.val))
         (g r (encode m B (i.val+r) (h.val+1))) := by
  rw [kernel_apply w (some (i,h)) (fun a => g a.2.1.val (advance a)),
    Fintype.sum_prod_type, ← narrow i]
  refine sum_congr rfl fun r _ => ?_
  rw [Fintype.sum_bool]
  by_cases hr : i.val + r.val ≤ m
  · simp only [draw, hr, if_true, Bool.false_eq_true, if_false, advance, Nat.add_zero, blend]
    ring
  · simp [draw, hr]

theorem kernel_sum {w : ℕ → ℝ} {t : ℝ} (hw : Valid w t) (q : State m B) :
    ∑ a, kernel w q a = 1 := by
  rcases q with _ | ⟨i,h⟩
  · simpa using kernel_dead w (fun _ : Mark m B => 1)
  · have hblend : blend (row m w i.val) 1 1 = 1 := by rw [blend]; ring
    simpa only [hblend, mul_one, (offer_law hw.nn m i.val).2] using
      kernel_live w i h (fun _ _ => 1)

def terminal : State m B → ℝ
  | none => 0
  | some (i,h) => (2 : ℝ)^h.val / 2^B * doneCount m i.val

theorem terminal_encode {i h : ℕ} (hi : i ≤ m) :
    terminal (encode m B i h) = accept B (doneCount m) i h := by
  by_cases hh : h ≤ B <;> simp [terminal, encode, accept, hi, hh]

theorem terminal_bound (q : State m B) : 0 ≤ terminal q ∧ terminal q ≤ 1 := by
  rcases q with _ | ⟨i,h⟩
  · simp [terminal]
  · have hh := Nat.le_of_lt_succ h.isLt
    simpa only [terminal, accept, if_pos hh] using
      (accept_bounds B (f := doneCount m) (fun j => by
        rw [doneCount]; split_ifs <;> norm_num) i.val h.val)

def walk (m B : ℕ) (z : V → ℕ → ℝ) :
    List V → State m B → (List ℕ → ℝ) → ℝ
  | [], q, g => terminal q * g []
  | v :: vs, q, g =>
    ∑ a, kernel (z v) q a * walk m B z vs (advance a) (fun rs => g (a.2.1.val :: rs))

theorem walk_dead (z : V → ℕ → ℝ) (vs : List V) (g : List ℕ → ℝ) :
    walk m B z vs none g = 0 := by
  induction vs generalizing g with
  | nil => simp [walk, terminal]
  | cons v vs ih =>
    rw [walk, kernel_dead (z v) (fun a : Mark m B =>
      walk m B z vs (advance a) (fun rs => g (a.2.1.val :: rs))), advance_idle, ih]

theorem walk_zero (z : V → ℕ → ℝ) (vs : List V) (q : State m B) :
    walk m B z vs q (fun _ => 0) = 0 := by
  induction vs generalizing q with
  | nil => simp [walk]
  | cons v vs ih => simp [walk, ih]

theorem walk_total (z : V → ℕ → ℝ) (vs : List V) (q : State m B) :
    walk m B z vs q (fun _ => 1) = Batch.run m B z (doneCount m) vs q := by
  induction vs generalizing q with
  | nil => rcases q with _ | ⟨i,h⟩ <;> simp [walk, terminal, Batch.run]
  | cons v vs ih =>
    rcases q with _ | ⟨i,h⟩
    · rw [walk_dead, Batch.run]
    · rw [walk, Batch.run]
      simp_rw [ih]
      exact kernel_live (z v) i h (fun _ q => Batch.run m B z (doneCount m) vs q)

theorem walk_proposal (m B : ℕ) (z : V → ℕ → ℝ) (vs : List V) :
    walk m B z vs (encode m B 0 0) (fun _ => 1) = Batch.proposal m B z (doneCount m) vs :=
  walk_total _ _ _

theorem walk_live (z : V → ℕ → ℝ) (v : V) (vs : List V) (i : Fin (m+1)) (h : Fin (B+1))
    (g : List ℕ → ℝ) :
    walk m B z (v :: vs) (some (i,h)) g =
      ∑ r ∈ range (m-i.val+1), offer m (z v) i.val r *
        blend (row m (z v) i.val)
          (walk m B z vs (encode m B (i.val+r) h.val) (fun u => g (r :: u)))
          (walk m B z vs (encode m B (i.val+r) (h.val+1)) (fun u => g (r :: u))) := by
  rw [walk]
  exact kernel_live (z v) i h (fun r q => walk m B z vs q (fun u => g (r :: u)))

/-- A fixed allocation reads only batch sizes; its bits are summed over by the
stochastic kernel. The allocation may overshoot m or eventually exceed the cap. -/
theorem walk_paid (m B : ℕ) (z : V → ℕ → ℝ) (vs : List V) (rs : List ℕ) (i h : ℕ)
    (hi : i ≤ m) (hlen : rs.length = vs.length) :
    walk m B z vs (encode m B i h) (fun u => if u = rs then 1 else 0) =
      paid m B z vs rs i h := by
  induction vs generalizing rs i h with
  | nil =>
    have hr : rs = [] := List.eq_nil_of_length_eq_zero hlen
    subst rs
    rw [walk, terminal_encode hi, if_pos rfl, mul_one, paid]
  | cons v vs ih =>
    cases rs with
    | nil => simp at hlen
    | cons r rs =>
      rw [List.length_cons, List.length_cons, Nat.succ.injEq] at hlen
      by_cases hh : h ≤ B
      · rw [encode, dif_pos hi, dif_pos hh, walk_live, paid]
        dsimp only
        have hz : ∀ a, a ≠ r → ∀ q,
            walk m B z vs q (fun u => if a :: u = r :: rs then 1 else 0) = 0 := by
          intro a hne q
          simp only [List.cons.injEq, hne, false_and, if_false]
          exact walk_zero _ _ _
        by_cases hr : i+r ≤ m
        · have hm : r ∈ range (m-i+1) := by rw [mem_range]; omega
          rw [if_pos ⟨hh,hr⟩, sum_eq_single_of_mem r hm]
          · simp only [List.cons.injEq, true_and]
            rw [ih rs (i+r) h hr hlen, ih rs (i+r) (h+1) hr hlen]
          · intro a _ hne
            rw [hz a hne, hz a hne]
            simp [blend]
        · rw [if_neg (fun h => hr h.2)]
          refine sum_eq_zero fun a ha => ?_
          have hne : a ≠ r := by rw [mem_range] at ha; omega
          rw [hz a hne, hz a hne]
          simp [blend]
      · rw [encode, dif_pos hi, dif_neg hh, walk_dead, paid, if_neg (fun h => hh h.1)]

end CriticalCounting.Ising.Spine.Moves

