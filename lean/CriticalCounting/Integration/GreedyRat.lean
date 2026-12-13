import CriticalCounting.Integration.Greedy
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.List.FinRange

/-!
# A computable version of the greedy averaging algorithm (Appendix A, (Tape 1))

This file complements `CriticalCounting.Integration.Greedy`, which formalizes the paragraph
"Averaging finite vectors" of Appendix A of *Critical Ising and Hard-Core Counting: compact
self-contained proof*:

> … the Gram matrix is known within `ζ` entrywise. … Greedily choose `M` representatives,
> with repetition, minimizing the next squared norm of the centered sum … Consequently
> `‖M⁻¹ ∑_{i=1}^M g_{c_i} − ḡ‖ = O_C(M^{-1/2} + √ζ)`.   (Tape 1)

In the paper all inputs are rational ("rational bit lengths … are bounded"). Here the law
`α` and the approximate Gram `K` are rational, the index type is `Fin (n+1)`, and the greedy
rule is an executable Lean function `qSeq K α : ℕ → Fin (n+1)` (ties are broken towards the
first minimizer). No classical choice is used in the algorithm.

## Main results

* `qSeq_isGreedy`: the computable sequence follows the greedy rule `IsGreedy` of `Greedy.lean`
  for the real casts of `K` and `α`.
* `qSeq_norm_mean_sub_le`: (Tape 1) for the computable sequence: if the vectors satisfy
  `‖g c‖ ≤ C` and `|K a b − ⟪g a, g b⟫| ≤ ζ`, then for `M ≥ 1`
  `‖M⁻¹ ∑_{i<M} g (qSeq K α i) − ḡ‖ ≤ C / √M + √(6 ζ)`.
-/

open Finset
open scoped InnerProductSpace

namespace CriticalCounting.Integration

/-- The step of a left fold keeping a current minimizer of `F` (first minimizer wins). -/
def argminStep {β : Type*} (F : β → ℚ) (best x : β) : β := if F x < F best then x else best

theorem foldl_argminStep_spec {β : Type*} (F : β → ℚ) (L : List β) (init : β) :
    F (L.foldl (argminStep F) init) ≤ F init ∧
      ∀ x ∈ L, F (L.foldl (argminStep F) init) ≤ F x := by
  induction L generalizing init with
  | nil => simp
  | cons a L ih =>
    rw [List.foldl_cons]
    obtain ⟨h1, h2⟩ := ih (argminStep F init a)
    have hb1 : F (argminStep F init a) ≤ F init := by
      unfold argminStep
      split_ifs with h
      · exact h.le
      · exact le_rfl
    have hb2 : F (argminStep F init a) ≤ F a := by
      unfold argminStep
      split_ifs with h
      · exact le_rfl
      · exact not_lt.1 h
    refine ⟨h1.trans hb1, fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h1.trans hb2
    · exact h2 x hx

/-- A computable minimizer of a rational-valued function on `Fin (n+1)`. -/
def argminFin {n : ℕ} (F : Fin (n + 1) → ℚ) : Fin (n + 1) :=
  (List.finRange (n + 1)).foldl (argminStep F) 0

theorem argminFin_le {n : ℕ} (F : Fin (n + 1) → ℚ) (x : Fin (n + 1)) :
    F (argminFin F) ≤ F x :=
  (foldl_argminStep_spec F _ 0).2 x (List.mem_finRange x)

variable {n : ℕ}

/-- The rational comparison quantity, given the list of previous choices. -/
def qPhi (K : Fin (n + 1) → Fin (n + 1) → ℚ) (α : Fin (n + 1) → ℚ) (L : List (Fin (n + 1)))
    (x : Fin (n + 1)) : ℚ :=
  2 * (L.map fun y => K y x).sum - 2 * ((L.length : ℚ) + 1) * ∑ b, α b * K b x + K x x

/-- One computable greedy step. -/
def qChoice (K : Fin (n + 1) → Fin (n + 1) → ℚ) (α : Fin (n + 1) → ℚ)
    (L : List (Fin (n + 1))) : Fin (n + 1) :=
  argminFin (qPhi K α L)

/-- The first `j` computable greedy choices. -/
def qPrefix (K : Fin (n + 1) → Fin (n + 1) → ℚ) (α : Fin (n + 1) → ℚ) :
    ℕ → List (Fin (n + 1))
  | 0 => []
  | j + 1 => qPrefix K α j ++ [qChoice K α (qPrefix K α j)]

/-- The computable greedy sequence (choices indexed from `0`). It reads only `K` and `α`. -/
def qSeq (K : Fin (n + 1) → Fin (n + 1) → ℚ) (α : Fin (n + 1) → ℚ) (j : ℕ) : Fin (n + 1) :=
  qChoice K α (qPrefix K α j)

theorem qPrefix_eq (K : Fin (n + 1) → Fin (n + 1) → ℚ) (α : Fin (n + 1) → ℚ) (j : ℕ) :
    qPrefix K α j = (List.range j).map (qSeq K α) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [qPrefix, List.range_succ, List.map_append, ← ih]
    rfl

theorem cast_qPhi (K : Fin (n + 1) → Fin (n + 1) → ℚ) (α : Fin (n + 1) → ℚ)
    (L : List (Fin (n + 1))) (x : Fin (n + 1)) :
    ((qPhi K α L x : ℚ) : ℝ) =
      listPhi (fun a b => (K a b : ℝ)) (fun b => (α b : ℝ)) L x := by
  simp only [qPhi, listPhi]
  push_cast [Rat.cast_list_sum, List.map_map]
  rfl

/-- The computable sequence follows the greedy rule for the real casts of `K` and `α`. -/
theorem qSeq_isGreedy (K : Fin (n + 1) → Fin (n + 1) → ℚ) (α : Fin (n + 1) → ℚ) :
    IsGreedy (fun a b => (K a b : ℝ)) (fun b => (α b : ℝ)) (qSeq K α) := by
  intro j x
  show approxPhi _ _ (qSeq K α) j (qChoice K α (qPrefix K α j)) ≤ _
  rw [← listPhi_map_range, ← listPhi_map_range, ← qPrefix_eq, ← cast_qPhi, ← cast_qPhi,
    Rat.cast_le]
  exact argminFin_le _ x

/-- **(Tape 1)** for the computable greedy algorithm with rational inputs. -/
theorem qSeq_norm_mean_sub_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (K : Fin (n + 1) → Fin (n + 1) → ℚ) (α : Fin (n + 1) → ℚ) (g : Fin (n + 1) → H)
    {C ζ : ℝ} (hα0 : ∀ c, 0 ≤ α c) (hα1 : ∑ c, α c = 1) (hg : ∀ c, ‖g c‖ ≤ C)
    (hK : ∀ a b, |(K a b : ℝ) - ⟪g a, g b⟫_ℝ| ≤ ζ) {M : ℕ} (hM : 1 ≤ M) :
    ‖(M : ℝ)⁻¹ • ∑ i ∈ range M, g (qSeq K α i) - wmean (fun b => (α b : ℝ)) g‖ ≤
      C / √(M : ℝ) + √(6 * ζ) := by
  have hα0' : ∀ c, (0 : ℝ) ≤ (α c : ℝ) := fun c => Rat.cast_nonneg.2 (hα0 c)
  have hα1' : ∑ c, (α c : ℝ) = 1 := by exact_mod_cast hα1
  exact (qSeq_isGreedy K α).norm_mean_sub_le hα0' hα1' hg hK hM

/-! A small sanity check: the algorithm runs (checked by kernel evaluation via `decide +kernel`).
Three orthonormal vectors (exact Gram matrix the identity) with law `(1/2, 1/4, 1/4)`: the
first four greedy choices are `0, 1, 2, 0`. -/

example :
    (List.range 4).map
        (qSeq (fun a b => if a = b then (1 : ℚ) else 0) ![1/2, 1/4, 1/4]) = [0, 1, 2, 0] := by
  decide +kernel

end CriticalCounting.Integration
