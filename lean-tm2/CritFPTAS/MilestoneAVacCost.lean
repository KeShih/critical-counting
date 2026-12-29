import CritFPTAS.MilestoneA

/-!
# Milestone A, cost lens: Lean exhibits for the second independent statement audit (2026-12-23)

Audit: `formalization/reports/milestoneA-audit/audit-2.md`. This file holds **definitions and
proved elementary lemmas only**, and proves no part of the FPTAS. The root does not import it.

What it shows about `MilestoneA` / `MilestoneAConsts` (`MilestoneA.lean`):

* **Brute force satisfies the predicate at constant charged time.** `zBrute` is the exact `Z`, an
  ordinary computable definition that enumerates every subset (exponential time).
  - Each of `bruteGetL`, `bruteReadF` and `bruteMap` is built from **one whitelisted priced
    primitive or combinator**, and charges `1`.
  - `brute_milestoneA`: `MilestoneA Δ (zBrute Δ) (bruteGetL Δ) 1`, with `P = 1`.
  - `brute_milestoneAConsts`: the recommended headline shape holds with `κ = Unit`, a computable
    core and a computable mirror.
  - So review items H1 (computability) and `[Countable κ]` give no guard on cost, and neither does
    a whitelist of primitive **names**. The leak is in the *arguments* (`getL [e] 0 0`,
    `readF (fun _ => e)`), in `Functor.map`, in `mapL` with a `pure` body (`bruteMapL`), and in
    `for`/`let mut` (`bruteFor`: a loop over all `2^n` subsets charged `1`).
* **No Lean predicate on a shallow mirror expresses honest charging.**
  - `mirror_eta`: every mirror is definitionally the one-`charge` mirror with the same value and
    time.
  - `shallow_indistinguishable`: every `Φ` holds of the one iff it holds of the other.
  - `every_time_function`: every time function is realized by some mirror.

  So honesty is a property of the definition's **text**, never of the function. Only a syntactic
  check (a linter, or review) or a first-order deep embedding with one reviewed interpreter
  (MS-A′/CPROG) can enforce it.
* **Δ outside `[3, ∞)`.** These results are proved: the headline must assume `3 ≤ Δ`, and
  `∀ Δ, MilestoneAConsts …` is false.
  - `not_accuracy_le_one`: for `Δ ≤ 1` the accuracy clause is unsatisfiable, because
    `lamc 0 = −1` and an isolated vertex has `Z = 0`.
  - `milestoneA_two_trivial`: for `Δ = 2`, `lamc 1 = 0` by `x/0 = 0`, so `Z = 1` and the honest
    mirror `pure 1` satisfies Milestone A.
-/

namespace CritFPTAS
namespace MilestoneAVacCost

open CriticalCounting.Ising.Cost
open CriticalCounting.Ising.Cost.TimeM

/-- `λ_c(d)` as a rational. -/
def lamcQ (d : ℕ) : ℚ := (d : ℚ) ^ d / ((d : ℚ) - 1) ^ (d + 1)

theorem lamcQ_cast (d : ℕ) : ((lamcQ d : ℚ) : ℝ) = lamc d := by
  simp [lamcQ, lamc]

/-- Brute force: the exact `Z`, by enumerating every subset of `Fin n`. Exponential time, and an
ordinary computable definition. -/
def zBrute (Δ : ℕ) (x : FPTASInput) : ℚ :=
  ∑ I ∈ indepSets x.graph Finset.univ, lamcQ (Δ - 1) ^ I.card

theorem zBrute_cast (Δ : ℕ) (x : FPTASInput) :
    ((zBrute Δ x : ℚ) : ℝ) = Z x.graph (lamc (Δ - 1)) Finset.univ := by
  simp [zBrute, Z, lamcQ_cast]

/-- Exact accuracy for `Δ ≥ 3`. -/
theorem zBrute_accuracy {Δ : ℕ} (hΔ : 3 ≤ Δ) (x : FPTASInput) (_ : x.Admissible Δ)
    (hm : 1 ≤ x.m) :
    |((zBrute Δ x : ℚ) : ℝ) / Z x.graph (lamc (Δ - 1)) Finset.univ - 1| ≤ 1 / (x.m : ℝ) := by
  have hZ : 0 < Z x.graph (lamc (Δ - 1)) Finset.univ := Z_pos (lamc_pos (by omega)).le _
  rw [zBrute_cast, div_self hZ.ne', sub_self, abs_zero]
  positivity

/-! Mirrors built from one whitelisted primitive or combinator. -/

/-- `getL` on a one-element list: cost `1`. -/
def bruteGetL (Δ : ℕ) (x : FPTASInput) : TimeM ℚ := getL [zBrute Δ x] 0 0

/-- `getL` on the empty list, with the answer as the *default* argument: cost `1`. -/
def bruteDefault (Δ : ℕ) (x : FPTASInput) : TimeM ℚ := getL [] 0 (zBrute Δ x)

/-- `readF` on a closure: cost `1`. -/
def bruteReadF (Δ : ℕ) (x : FPTASInput) : TimeM ℚ := readF (fun _ : Fin 1 => zBrute Δ x) 0

/-- `Functor.map` after `lengthL []`: cost `1`. -/
def bruteMap (Δ : ℕ) (x : FPTASInput) : TimeM ℚ :=
  (fun _ => zBrute Δ x) <$> lengthL ([] : List Unit)

/-- `mapL` with a `pure` body, then `getL`: cost `3`. -/
def bruteMapL (Δ : ℕ) (x : FPTASInput) : TimeM ℚ := do
  let l ← mapL (fun _ : Unit => pure (zBrute Δ x)) [()]
  getL l 0 0

/-- `let mut` and `for` in `do` notation: a loop over all `2^n` vertex subsets is free. -/
def bruteFor (Δ : ℕ) (x : FPTASInput) : TimeM ℚ := do
  let t ← lengthL ([] : List Unit)
  let mut acc : ℚ := 0
  for I in (List.finRange x.n).sublists do
    if I.all (fun a => I.all (fun b => !(decide (x.graph.Adj a b)))) then
      acc := acc + lamcQ (Δ - 1) ^ I.length
  return acc + t

/-- A `for` loop whose body charges nothing costs nothing, whatever the list. -/
theorem forIn_time_zero {α σ : Type} (l : List α) (init : σ)
    (g : α → σ → TimeM (ForInStep σ)) (hg : ∀ a s, (g a s).time = 0) :
    (forIn l init g).time = 0 := by
  induction l generalizing init with
  | nil => rfl
  | cons a l ih =>
    simp only [List.forIn_cons, time_bind, hg, zero_add]
    split
    · rfl
    · exact ih _

theorem bruteGetL_time (Δ : ℕ) (x : FPTASInput) : (bruteGetL Δ x).time = 1 := rfl
theorem bruteDefault_time (Δ : ℕ) (x : FPTASInput) : (bruteDefault Δ x).time = 1 := rfl
theorem bruteDefault_val (Δ : ℕ) (x : FPTASInput) : (bruteDefault Δ x).val = zBrute Δ x := rfl
theorem bruteReadF_time (Δ : ℕ) (x : FPTASInput) : (bruteReadF Δ x).time = 1 := rfl
theorem bruteMap_time (Δ : ℕ) (x : FPTASInput) : (bruteMap Δ x).time = 1 := rfl
theorem bruteMapL_time (Δ : ℕ) (x : FPTASInput) : (bruteMapL Δ x).time = 3 := rfl
theorem bruteFor_time (Δ : ℕ) (x : FPTASInput) : (bruteFor Δ x).time = 1 := by
  simp only [bruteFor, time_bind, lengthL, time_charge, List.length_nil, time_pure]
  rw [forIn_time_zero _ _ _ (fun a s => by split <;> rfl)]

/-- **The predicate holds for exponential brute force** at constant charged time, with
`P = 1`, a computable `alg`, and a mirror made of one whitelisted primitive. -/
theorem brute_milestoneA {Δ : ℕ} (hΔ : 3 ≤ Δ) : MilestoneA Δ (zBrute Δ) (bruteGetL Δ) 1 :=
  ⟨fun _ => rfl, fun x hx hm => zBrute_accuracy hΔ x hx hm, fun x => by
    rw [bruteGetL_time]; simp⟩

theorem brute_milestoneA_readF {Δ : ℕ} (hΔ : 3 ≤ Δ) : MilestoneA Δ (zBrute Δ) (bruteReadF Δ) 1 :=
  ⟨fun _ => rfl, fun x hx hm => zBrute_accuracy hΔ x hx hm, fun x => by
    rw [bruteReadF_time]; simp⟩

theorem brute_milestoneA_map {Δ : ℕ} (hΔ : 3 ≤ Δ) : MilestoneA Δ (zBrute Δ) (bruteMap Δ) 1 :=
  ⟨fun _ => rfl, fun x hx hm => zBrute_accuracy hΔ x hx hm, fun x => by
    rw [bruteMap_time]; simp⟩

/-- **The headline shape is satisfied too**: `κ = Unit` (countable), computable core and mirror. -/
theorem brute_milestoneAConsts {Δ : ℕ} (hΔ : 3 ≤ Δ) :
    MilestoneAConsts Δ Unit (fun _ => zBrute Δ) (fun _ => bruteGetL Δ) :=
  ⟨(), 1, brute_milestoneA hΔ⟩

/-! ## No predicate on a shallow mirror can express honest charging -/

/-- Every mirror is, definitionally, the one-`charge` mirror with the same value and time. -/
theorem mirror_eta (algM : FPTASInput → TimeM ℚ) :
    algM = fun x => TimeM.charge (algM x).val (algM x).time := rfl

/-- So any Lean predicate `Φ` on mirrors holds of an "honest" mirror iff it holds of the
one-`charge` mirror with the same value and time functions. -/
theorem shallow_indistinguishable (Φ : (FPTASInput → TimeM ℚ) → Prop)
    (algM : FPTASInput → TimeM ℚ) :
    Φ algM ↔ Φ (fun x => TimeM.charge (algM x).val (algM x).time) := Iff.rfl

/-- Every time function is realized by some mirror with the given value. -/
theorem every_time_function (alg : FPTASInput → ℚ) (t : FPTASInput → ℕ) :
    ∃ algM : FPTASInput → TimeM ℚ, (∀ x, (algM x).val = alg x) ∧ ∀ x, (algM x).time = t x :=
  ⟨fun x => TimeM.charge (alg x) (t x), fun _ => rfl, fun _ => rfl⟩

/-! ## Δ outside `[3, ∞)`: unsatisfiable (Δ ≤ 1) or trivial (Δ = 2) -/

theorem Z_zero_activity {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) : Z G 0 S = 1 := by
  unfold Z
  rw [Finset.sum_eq_single (∅ : Finset V)]
  · simp
  · intro b _ hb
    rw [zero_pow (Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hb))]
  · intro h
    exfalso; apply h
    unfold indepSets
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.empty_subset, true_and]
    intro a ha; simp at ha

/-- `Δ = 2`: `lamc 1 = 0` by Lean's `x/0 = 0`, so `Z = 1` and the honest constant mirror
`pure 1` (time `0`) satisfies Milestone A. -/
theorem milestoneA_two_trivial : MilestoneA 2 (fun _ => 1) (fun _ => pure 1) 0 := by
  refine ⟨fun _ => rfl, fun x _ hm => ?_, fun _ => by simp⟩
  have hl : lamc (2 - 1) = 0 := by simp [lamc]
  rw [hl, Z_zero_activity]
  simp only [Rat.cast_one, div_one, sub_self, abs_zero]
  positivity

/-- `Δ ≤ 1`: `lamc 0 = −1`, one isolated vertex has `Z = 0`, and `|q/0 − 1| = 1 > 1/2`. No
algorithm satisfies the accuracy clause. -/
theorem not_accuracy_le_one {Δ : ℕ} (hΔ : Δ ≤ 1) (alg : FPTASInput → ℚ) :
    ¬ ∀ x : FPTASInput, x.Admissible Δ → 1 ≤ x.m →
      |((alg x : ℚ) : ℝ) / Z x.graph (lamc (Δ - 1)) Finset.univ - 1| ≤ 1 / (x.m : ℝ) := by
  intro h
  have hl : lamc (Δ - 1) = -1 := by
    have : Δ - 1 = 0 := by omega
    rw [this]; simp [lamc]
  have hadm : (MilestoneA.vertexInput 2).Admissible Δ := by
    intro v
    have : (Finset.univ.filter ((MilestoneA.vertexInput 2).graph.Adj v)) = ∅ := by
      ext w
      simp [FPTASInput.graph_adj]
    rw [this]; simp
  have e := h (MilestoneA.vertexInput 2) hadm (by decide)
  rw [MilestoneA.Z_vertexInput, hl] at e
  norm_num at e

end MilestoneAVacCost
end CritFPTAS
