import CriticalCounting.HardCore.Geometry.Paths
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Log

/-!
# Cycle scores `c_j`, `c` and the additive score claim (Appendix C.2, "An additive score")

Paper, Appendix C.2:

> An additive score. Let `c_j(x)` sum `d^{−|C|}` over unoriented simple cycles `C ∋ x` of length
> in `[j, 2j)`. We claim `E Σ_{t<b∗} c_j(X_t) ≤ C` from every start. [...]
> Put `c(x) = Σ_{j dyadic} c_j(x)`, so `c(x) ≤ C` and `sup_x (Gc)(x) ≤ C log(2n)`.

## Definitions

* `cycCond G j x l`: `l` (head first, ending at `x`) is a simple path of `ℓ = |l| ≥ 3` vertices
  whose head is adjacent to `x`, with `j ≤ ℓ < 2j`: an *oriented* simple cycle through `x` of
  length `ℓ`, read from `x`.
* `cj G d j x = ½ Σ_{oriented cycles} d^{−ℓ}`: every unoriented simple cycle through `x` of
  length `ℓ ≥ 3` is read from `x` in exactly two orientations, so this is the paper's `c_j(x)`.
* `cs G d x = Σ_{k < n} c_{2^k}(x)`: the paper's `c(x) = Σ_{j dyadic} c_j(x)` (dyadic `j > n`
  contribute nothing: a simple cycle has at most `n` vertices).
* `AdditiveScore G d C`: the additive score claim in Green form,
  `Σ_z G(x, z) c_j(z) ≤ C` for all `j`, `x` (Prop). The paper states the run form `E Σ_{t<b∗} c_j(X_t) ≤ C`
  (`AdditiveScoreRun`/`AdditiveScoreClaim` in `Statements.lean`); the step from the run form to this
  Green form (factor `(d+1)/d`, from the loose start `[x]`) is not yet formalized.

## Main results

* `cs_le`: **`c(x) ≤ (d + 1)²/(2d²)`**, unconditionally (a cycle through `x` is a simple path
  from `x` to a neighbour of `x`; the first-visit bound `G(x, y) ≤ (d + 1)/d`).
* `cj_le_cs`: `c_j ≤ c` for dyadic `j = 2^k`, `k < n`.
* `green_cs_le`: **`sup_x (Gc)(x) ≤ 2 C log(2n)`** from the additive score claim.

## Deviations

* Unoriented cycles are counted through their two orientations (factor `½`); no separate type of
  unoriented cycles is introduced.
* The additive score claim itself (jump intervals and orientation coupling) is not proved here; it
  is the Prop `AdditiveScore`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset Real

namespace CriticalCounting.HardCore.Geometry

open CriticalCounting.HardCore.Walk

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (d : ℕ)

/-- The head of `l` is adjacent to `x` (the closing edge of a cycle read from `x`). -/
def Closes (x : V) (l : List V) : Prop := ∀ y ∈ l.head?, G.Adj y x

instance (x : V) : DecidablePred (Closes G x) := fun l => by
  unfold Closes
  cases l.head? with
  | none => exact isTrue (by simp)
  | some y => exact decidable_of_iff (G.Adj y x) (by simp)

/-- `l` is an oriented simple cycle through `x` of length `ℓ = |l| ∈ [j, 2j)`, `ℓ ≥ 3`, read
from `x` (head first: `l = [v_{ℓ−1}, …, v_1, x]`, closing edge `v_{ℓ−1} x`). -/
def cycCond (j : ℕ) (x : V) (l : List V) : Prop :=
  l.getLast? = some x ∧ 3 ≤ l.length ∧ j ≤ l.length ∧ l.length < 2 * j ∧ Closes G x l

instance (j : ℕ) (x : V) : DecidablePred (cycCond G j x) :=
  fun _ => by unfold cycCond; infer_instance

/-- `c_j(x)`: the sum of `d^{−|C|}` over unoriented simple cycles `C ∋ x` of length in `[j, 2j)`
(each counted through its two orientations, hence the factor `½`). -/
def cj (j : ℕ) (x : V) : ℝ :=
  (1 / 2) * ∑ l ∈ SP G, if cycCond G j x l then ((d : ℝ) ^ l.length)⁻¹ else 0

/-- `c(x) = Σ_{j dyadic} c_j(x)` (dyadic `j = 2^k`, `k < n`; larger `j` contribute nothing). -/
def cs (x : V) : ℝ := ∑ k ∈ range (Fintype.card V), cj G d (2 ^ k) x

/-- **The additive score claim** (Green form): `Σ_z G(x, z) c_j(z) ≤ C` for every `j` and `x`. -/
def AdditiveScore (C : ℝ) : Prop := ∀ (j : ℕ) (x : V), ∑ z, green G d x z * cj G d j z ≤ C

variable {G d}

lemma cj_nonneg (j : ℕ) (x : V) : 0 ≤ cj G d j x :=
  mul_nonneg (by norm_num) (sum_nonneg fun _ _ => by split_ifs <;> positivity)

lemma cs_nonneg (x : V) : 0 ≤ cs G d x := sum_nonneg fun _ _ => cj_nonneg _ _

/-- At most one dyadic block contains a given length. -/
lemma dyadic_unique {m k k' : ℕ} (h : 2 ^ k ≤ m ∧ m < 2 * 2 ^ k)
    (h' : 2 ^ k' ≤ m ∧ m < 2 * 2 ^ k') : k = k' := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · have : 2 ^ (k + 1) ≤ 2 ^ k' := Nat.pow_le_pow_right (by norm_num) hlt
    rw [pow_succ] at this; omega
  · have : 2 ^ (k' + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hlt
    rw [pow_succ] at this; omega

/-- `c(x)` is at most half the weight of all oriented cycles through `x`. -/
lemma cs_le_sum (x : V) :
    cs G d x ≤ (1 / 2) * ∑ l ∈ SP G,
      if l.getLast? = some x ∧ Closes G x l then ((d : ℝ) ^ l.length)⁻¹ else 0 := by
  rw [cs]
  simp_rw [cj, ← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [sum_comm]
  refine sum_le_sum fun l _ => ?_
  by_cases hl : l.getLast? = some x ∧ Closes G x l
  · rw [if_pos hl]
    -- at most one `k` contributes
    rcases (range (Fintype.card V)).eq_empty_or_nonempty with h0 | _
    · rw [h0, sum_empty]; positivity
    by_cases hex : ∃ k ∈ range (Fintype.card V), cycCond G (2 ^ k) x l
    · obtain ⟨k, hk, hck⟩ := hex
      rw [sum_eq_single k]
      · rw [if_pos hck]
      · intro k' _ hk'
        rw [if_neg]
        intro hc'
        exact hk' (dyadic_unique ⟨hc'.2.2.1, hc'.2.2.2.1⟩ ⟨hck.2.2.1, hck.2.2.2.1⟩)
      · intro h; exact absurd hk h
    · push Not at hex
      rw [sum_eq_zero fun k hk => if_neg (hex k hk)]; positivity
  · refine le_of_eq (sum_eq_zero fun k _ => if_neg ?_) |>.trans (by split_ifs; all_goals positivity)
    intro hc; exact hl ⟨hc.1, hc.2.2.2.2⟩

/-- **`c(x) ≤ (d + 1)²/(2d²)`.** -/
theorem cs_le (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (x : V) :
    cs G d x ≤ ((d : ℝ) + 1) ^ 2 / (2 * (d : ℝ) ^ 2) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  refine (cs_le_sum x).trans ?_
  have key : ∑ l ∈ SP G, (if l.getLast? = some x ∧ Closes G x l then ((d : ℝ) ^ l.length)⁻¹
      else 0) ≤ (d : ℝ)⁻¹ * ∑ y ∈ G.neighborFinset x, green G d x y := by
    simp_rw [green_eq_sum_SP]
    rw [sum_comm, mul_sum]
    refine sum_le_sum fun l hl => ?_
    obtain ⟨v, l', rfl⟩ := List.exists_cons_of_ne_nil (ne_nil_of_mem_SP hl)
    by_cases h : (v :: l').getLast? = some x ∧ Closes G x (v :: l')
    · rw [if_pos h]
      have hv : v ∈ G.neighborFinset x := by
        rw [SimpleGraph.mem_neighborFinset]
        exact (h.2 v (by simp)).symm
      calc ((d : ℝ) ^ (v :: l').length)⁻¹ = (d : ℝ)⁻¹ * wt d (v :: l') := by
            simp only [wt, List.length_cons, Nat.add_sub_cancel, pow_succ', mul_inv]
        _ = (d : ℝ)⁻¹ * (if (v :: l').getLast? = some x ∧ (v :: l').head? = some v then
              wt d (v :: l') else 0) := by rw [if_pos ⟨h.1, rfl⟩]
        _ ≤ (d : ℝ)⁻¹ * ∑ y ∈ G.neighborFinset x, (if (v :: l').getLast? = some x ∧
              (v :: l').head? = some y then wt d (v :: l') else 0) :=
            mul_le_mul_of_nonneg_left (single_le_sum (f := fun y => if (v :: l').getLast? = some x ∧
              (v :: l').head? = some y then wt d (v :: l') else 0)
              (fun y _ => by split_ifs <;> first | exact wt_nonneg _ _ | exact le_rfl) hv)
              (by positivity)
    · rw [if_neg h]
      exact mul_nonneg (by positivity) (sum_nonneg fun y _ => by
        split_ifs <;> first | exact wt_nonneg _ _ | exact le_rfl)
  have hsum : ∑ y ∈ G.neighborFinset x, green G d x y ≤ ((d : ℝ) + 1) * (((d : ℝ) + 1) / d) := by
    calc ∑ y ∈ G.neighborFinset x, green G d x y
        ≤ ∑ _y ∈ G.neighborFinset x, ((d : ℝ) + 1) / d :=
          sum_le_sum fun y _ => green_le hd hdeg x y
      _ = (G.neighborFinset x).card * (((d : ℝ) + 1) / d) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ((d : ℝ) + 1) * (((d : ℝ) + 1) / d) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [G.card_neighborFinset_eq_degree]; exact_mod_cast hdeg x
  calc (1 / 2) * ∑ l ∈ SP G, (if l.getLast? = some x ∧ Closes G x l then
        ((d : ℝ) ^ l.length)⁻¹ else 0)
      ≤ (1 / 2) * ((d : ℝ)⁻¹ * (((d : ℝ) + 1) * (((d : ℝ) + 1) / d))) :=
        mul_le_mul_of_nonneg_left (key.trans (mul_le_mul_of_nonneg_left hsum (by positivity)))
          (by norm_num)
    _ = ((d : ℝ) + 1) ^ 2 / (2 * (d : ℝ) ^ 2) := by field_simp

/-- No cycle has more than `n` vertices: `c_j = 0` for `j > n`. -/
lemma cj_eq_zero {j : ℕ} (hj : Fintype.card V < j) (x : V) : cj G d j x = 0 := by
  rw [cj]
  refine mul_eq_zero_of_right _ (sum_eq_zero fun l hl => if_neg ?_)
  rintro ⟨-, -, hjl, -, -⟩
  have := (mem_SP.1 hl).2.1.length_le_card
  omega

/-- `(⌊log₂ n⌋ + 1) ≤ 2 log(2n)` for `n ≥ 1`. -/
lemma natLog_succ_le (n : ℕ) (hn : 1 ≤ n) : ((Nat.log 2 n : ℕ) : ℝ) + 1 ≤ 2 * log (2 * n) := by
  have h1 : 2 ^ (Nat.log 2 n + 1) ≤ 2 * n := by
    rw [pow_succ, mul_comm]
    exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))
  have h2 : ((Nat.log 2 n : ℕ) + 1 : ℝ) * log 2 ≤ log (2 * n) := by
    have := Real.log_le_log (by positivity) (show ((2 : ℝ) ^ (Nat.log 2 n + 1)) ≤ 2 * n by
      exact_mod_cast h1)
    rw [Real.log_pow] at this
    push_cast at this
    exact this
  have hl2 : (1 / 2 : ℝ) ≤ log 2 := by
    have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
    norm_num at this ⊢; linarith
  have h0 : (0 : ℝ) ≤ (Nat.log 2 n : ℕ) + 1 := by positivity
  nlinarith

/-- **`sup_x (Gc)(x) ≤ 2 C log(2n)`** from the additive score claim with constant `C ≥ 0`. -/
theorem green_cs_le {C : ℝ} (hC : 0 ≤ C) (h : AdditiveScore G d C) (x : V) :
    ∑ z, green G d x z * cs G d z ≤ 2 * C * log (2 * Fintype.card V) := by
  have hn : 1 ≤ Fintype.card V := Fintype.card_pos_iff.2 ⟨x⟩
  simp_rw [cs, mul_sum]
  rw [sum_comm]
  -- only `k ≤ log₂ n` contribute
  have hsplit : ∑ k ∈ range (Fintype.card V), ∑ z, green G d x z * cj G d (2 ^ k) z =
      ∑ k ∈ range (Nat.log 2 (Fintype.card V) + 1), ∑ z, green G d x z * cj G d (2 ^ k) z := by
    have hsub : range (Nat.log 2 (Fintype.card V) + 1) ⊆ range (Fintype.card V) := by
      refine range_subset_range.2 ?_
      have := Nat.log_lt_self 2 (by omega : Fintype.card V ≠ 0)
      omega
    rw [← sum_subset hsub]
    intro k hk hk'
    rw [mem_range, not_lt] at hk'
    refine sum_eq_zero fun z _ => ?_
    rw [cj_eq_zero, mul_zero]
    have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (Fintype.card V)
    exact lt_of_lt_of_le this (Nat.pow_le_pow_right (by norm_num) hk')
  rw [hsplit]
  calc ∑ k ∈ range (Nat.log 2 (Fintype.card V) + 1), ∑ z, green G d x z * cj G d (2 ^ k) z
      ≤ ∑ _k ∈ range (Nat.log 2 (Fintype.card V) + 1), C := sum_le_sum fun k _ => h _ x
    _ = ((Nat.log 2 (Fintype.card V) : ℕ) + 1 : ℝ) * C := by
        rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
    _ ≤ 2 * log (2 * Fintype.card V) * C :=
        mul_le_mul_of_nonneg_right (natLog_succ_le _ hn) hC
    _ = 2 * C * log (2 * Fintype.card V) := by ring

end CriticalCounting.HardCore.Geometry
