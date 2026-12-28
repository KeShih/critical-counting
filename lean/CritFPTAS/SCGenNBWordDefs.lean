import CritFPTAS.InterWalk

/-!
# SCGEN: NB-WORD definitions and proved helpers (sorry-free; v1 split)

Obligation `sngen`, generic shared node **NB-WORD** = merge M-22. Design log:
`reports/SCGEN-design.md` (§11 statement review, §12 parallel plan).

This module holds the definitions of NB-WORD (`nbw`, `nbExt`, `wtW`, `nbRed`, `nbJoin`, `nbKappa`)
and its proved helpers and nodes (`wtW_append_single`, `wtW_snoc`, `wtW_reverse`,
`wtW_append_reverse`, `wtW_nonneg`, `nbKappa_nonneg`).  All lines are moved **verbatim** from the
round-0 module `SCGenNBWord.lean` (pre-v1 copy `frozen/sngen-v0/pre-v1/SCGenNBWord.lean`); no
definition body or statement changed.  The open nodes and the targets stay in the template
`SCGenNBWord.lean`, which imports this module.  Sources and the generic form: see the docstring of
`SCGenNBWord.lean`.

Reused: `CritFPTAS.IntersectionBound.IsNBW` (`InterWalk`, main line).
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CritFPTAS.SCGen

open Finset CritFPTAS.IntersectionBound

section Defs

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

open Classical in
/-- Non-backtracking walks with `l` steps (vertex lists of length `l+1`). -/
def nbw (l : ℕ) : Finset (List V) :=
  ((Finset.univ : Finset (Fin (l + 1) → V)).image List.ofFn).filter (IsNBW G)

open Classical in
/-- Non-backtracking walks with `j` steps starting at `o = some x` (the reinsertion candidates;
empty for `o = none`). -/
def nbExt (o : Option V) (j : ℕ) : Finset (List V) := (nbw G j).filter (fun c => c.head? = o)

/-- Edge-weight product `∏ s(v_i, v_{i+1})` along a walk. -/
def wtW (s : V → V → ℝ) : List V → ℝ
  | a :: b :: l => s a b * wtW s (b :: l)
  | _ => 1

/-- Cancellation at the joint. Input `r = w₁.reverse` and `t = w₂`, both starting at the joint;
output (reduced walk, number of cancelled pairs). -/
def nbRed : List V → List V → List V × ℕ
  | x :: y :: r, _ :: y' :: t =>
      if y = y' then ((nbRed (y :: r) (y' :: t)).1, (nbRed (y :: r) (y' :: t)).2 + 1)
      else ((x :: y :: r).reverse ++ (y' :: t), 0)
  | r, t => (r.reverse ++ t.tail, 0)

/-- The reduced concatenation of `w₁` (ending at the joint) and `w₂` (starting there), with the
number of cancelled pairs. -/
def nbJoin (w₁ w₂ : List V) : List V × ℕ := nbRed w₁.reverse w₂

/-- The reinsertion factor `κ_0 = 1`, `κ_{j+1} = (d+1) d^j σ^{2(j+1)}`. -/
def nbKappa (d : ℕ) (σ : ℝ) : ℕ → ℝ
  | 0 => 1
  | j + 1 => ((d : ℝ) + 1) * (d : ℝ) ^ j * σ ^ (2 * (j + 1))

end Defs

/-! ## Proved helpers and nodes (moved verbatim from `SCGenNBWord`) -/

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem wtW_append_single (s : V → V → ℝ) (x : V) (c : List V) :
    ∀ a : List V, wtW s (a ++ x :: c) = wtW s (a ++ [x]) * wtW s (x :: c)
  | [] => by simp [wtW]
  | [a₀] => by simp [wtW]
  | a₀ :: a₁ :: a => by
      simp only [List.cons_append, wtW]
      rw [← List.cons_append, wtW_append_single s x c (a₁ :: a), List.cons_append]
      ring

theorem wtW_snoc (s : V → V → ℝ) (y z : V) :
    ∀ L : List V, wtW s (L ++ [y, z]) = wtW s (L ++ [y]) * s y z
  | [] => by simp [wtW]
  | [a] => by simp [wtW]
  | a :: b :: L => by
      simp only [List.cons_append, wtW]
      rw [← List.cons_append, wtW_snoc s y z (b :: L), List.cons_append]
      ring

theorem wtW_reverse (s : V → V → ℝ) (hsym : ∀ x y, s x y = s y x) :
    ∀ l : List V, wtW s l.reverse = wtW s l
  | [] => rfl
  | [_] => rfl
  | a :: b :: l => by
      have h := wtW_reverse s hsym (b :: l)
      rw [List.reverse_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
        wtW_snoc, ← List.reverse_cons, h, hsym b a]
      simp only [wtW]; ring

/-- **NB-WT** weights multiply at a joint and are invariant under reversal (symmetric `s`). -/
theorem wtW_append_reverse (s : V → V → ℝ) (hsym : ∀ x y, s x y = s y x) (a b c : List V)
    (x : V) :
    wtW s (a ++ x :: c) * wtW s (c.reverse ++ x :: b) =
      wtW s (a ++ x :: b) * wtW s (x :: c) ^ 2 := by
  have h1 := wtW_append_single s x c a
  have h2 := wtW_append_single s x b c.reverse
  have h3 := wtW_append_single s x b a
  have h4 : wtW s (c.reverse ++ [x]) = wtW s (x :: c) := by
    rw [← List.reverse_cons, wtW_reverse s hsym]
  rw [h1, h2, h3, h4]
  ring

/-- Walk weights are nonnegative. -/
theorem wtW_nonneg (s : V → V → ℝ) (hs0 : ∀ x y, 0 ≤ s x y) : ∀ ρ : List V, 0 ≤ wtW s ρ
  | [] => by simp [wtW]
  | [_] => by simp [wtW]
  | a :: b :: l => by simp only [wtW]; exact mul_nonneg (hs0 a b) (wtW_nonneg s hs0 (b :: l))

/-- `κ_j ≥ 0`. -/
theorem nbKappa_nonneg (d : ℕ) (σ : ℝ) (j : ℕ) : 0 ≤ nbKappa d σ j := by
  cases j with
  | zero => simp [nbKappa]
  | succ j =>
    simp only [nbKappa]
    have : (0 : ℝ) ≤ σ ^ (2 * (j + 1)) := by rw [pow_mul]; positivity
    positivity

end CritFPTAS.SCGen
