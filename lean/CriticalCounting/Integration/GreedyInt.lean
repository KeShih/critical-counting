import CriticalCounting.Integration.GreedyRat
import Mathlib.Data.Nat.Size

/-!
# Tape 1 with integer comparisons

Clear the two rational tables separately. Every comparison at step `j` is between
integers of at most `size (4*j+3) + size B + the input denominator bits` magnitude
bits, where `B` bounds the input Gram numerators. The choice, including ties, is
unchanged. This bounds operand sizes, not the running time of the entire algorithm.

Integration notes (review). `run_eq` is a hypothesis-free equality with `qSeq`, ties included.
Scaling uses products of all entry denominators (not an lcm), so `score_bits` sums all input
denominator bits; it bounds the compared scores only, not intermediate operands or the cost of
the preprocessing.

Contributed through the Dot helper handoff budget-and-cost-20261213; rechecked here.
-/

open Finset
open scoped InnerProductSpace

namespace CriticalCounting.Integration.TapeInt

variable {ι : Type*} [Fintype ι]

/-- Product denominators suffice; there is no need to compute an lcm. -/
def den (r : ι → ℚ) : ℕ := ∏ i, (r i).den

def numer (d : ℕ) (r : ℚ) : ℤ := r.num * ↑(d / r.den)

theorem den_pos (r : ι → ℚ) : 0 < den r :=
  Finset.prod_pos fun i _ => (r i).den_pos

theorem cast_numer (r : ι → ℚ) (i : ι) :
    (numer (den r) (r i) : ℚ) = r i * den r := by
  have h : (r i).den ∣ den r := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  have hd : ((r i).den : ℚ) ≠ 0 := by exact_mod_cast (r i).den_ne_zero
  rw [numer, Int.cast_mul, Int.cast_natCast]
  calc
    _ = ((r i).num / ((r i).den : ℚ)) * ((r i).den * (↑(den r / (r i).den) : ℚ)) := by
      field_simp
    _ = _ := by rw [Rat.num_div_den, ← Nat.cast_mul, Nat.mul_div_cancel' h]

theorem den_le (r : ι → ℚ) : den r ≤ 2 ^ (∑ i, (r i).den.size) := by
  rw [← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod (fun _ _ => Nat.zero_le _) fun i _ => (Nat.lt_size_self _).le

variable {n : ℕ}

/-- The scaled comparison quantity. `A` is the weight denominator. -/
def score (A : ℕ) (w : Fin (n + 1) → ℤ) (G : Fin (n + 1) → Fin (n + 1) → ℤ)
    (L : List (Fin (n + 1))) (x : Fin (n + 1)) : ℤ :=
  2 * (A : ℤ) * (L.map fun y => G y x).sum - 2 * ((L.length : ℤ) + 1) * ∑ b, w b * G b x +
    A * G x x

def choice (A : ℕ) (w : Fin (n + 1) → ℤ) (G : Fin (n + 1) → Fin (n + 1) → ℤ)
    (L : List (Fin (n + 1))) : Fin (n + 1) :=
  let s := score A w G L
  (List.finRange (n + 1)).foldl (fun b x => if s x < s b then x else b) 0

def zPrefix (A : ℕ) (w : Fin (n + 1) → ℤ) (G : Fin (n + 1) → Fin (n + 1) → ℤ) :
    ℕ → List (Fin (n + 1))
  | 0 => []
  | j + 1 => let L := zPrefix A w G j; L ++ [choice A w G L]

variable (K : Fin (n + 1) → Fin (n + 1) → ℚ) (α : Fin (n + 1) → ℚ)

/-- A common-denominator integer implementation, for arbitrary rational input. -/
def run (M : ℕ) : List (Fin (n + 1)) :=
  let A := den α
  let D := den (Function.uncurry K)
  zPrefix A (fun b => numer A (α b)) (fun b x => numer D (K b x)) M

theorem cast_score {A D : ℕ} {w : Fin (n + 1) → ℤ} {G : Fin (n + 1) → Fin (n + 1) → ℤ}
    (hw : ∀ b, (w b : ℚ) = α b * A) (hG : ∀ b x, (G b x : ℚ) = K b x * D)
    (L : List (Fin (n + 1))) (x : Fin (n + 1)) :
    (score A w G L x : ℚ) = qPhi K α L x * ((A : ℚ) * D) := by
  have hl : (((L.map fun y => G y x).sum : ℤ) : ℚ) = (L.map fun y => K y x).sum * D := by
    induction L with
    | nil => simp
    | cons y L ih => rw [List.map_cons, List.sum_cons, Int.cast_add, hG, ih,
        List.map_cons, List.sum_cons, add_mul]
  have hs : ((∑ b, w b * G b x : ℤ) : ℚ) = (∑ b, α b * K b x) * ((A : ℚ) * D) := by
    rw [Int.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Int.cast_mul, hw, hG]
    ring
  simp only [score, qPhi, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast,
    Int.cast_ofNat, hl, hs, hG]
  ring

/-- Scaling preserves the strict comparison, so it even preserves the first-minimizer rule. -/
theorem prefix_eq {A D : ℕ} {w : Fin (n + 1) → ℤ} {G : Fin (n + 1) → Fin (n + 1) → ℤ}
    (hA : 0 < A) (hD : 0 < D)
    (hw : ∀ b, (w b : ℚ) = α b * A) (hG : ∀ b x, (G b x : ℚ) = K b x * D)
    (M : ℕ) : zPrefix A w G M = qPrefix K α M := by
  have hc (L : List (Fin (n + 1))) : choice A w G L = qChoice K α L := by
    have he : (fun b x => if score A w G L x < score A w G L b then x else b) =
        argminStep (qPhi K α L) := by
      funext b x
      have hlt : score A w G L x < score A w G L b ↔ qPhi K α L x < qPhi K α L b := by
        rw [← Int.cast_lt (R := ℚ), cast_score K α hw hG, cast_score K α hw hG,
          mul_lt_mul_iff_left₀ (show (0 : ℚ) < A * (D : ℚ) by positivity)]
      simp only [hlt, argminStep]
    simp only [choice, he, qChoice, argminFin]
  induction M with
  | zero => rfl
  | succ M ih => simp only [zPrefix, ih, hc, qPrefix]

theorem run_eq (M : ℕ) : run K α M = (List.range M).map (qSeq K α) := by
  rw [← qPrefix_eq]
  exact prefix_eq K α (den_pos α) (den_pos (Function.uncurry K)) (cast_numer α)
    (fun b x => cast_numer (Function.uncurry K) (b, x)) M

/-- Tape 1 for the integer implementation, with no extra rounding loss. -/
theorem run_norm_mean_sub_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (g : Fin (n + 1) → H) {C ζ : ℝ} (hα0 : ∀ b, 0 ≤ α b) (hα1 : ∑ b, α b = 1)
    (hg : ∀ b, ‖g b‖ ≤ C) (hK : ∀ b x, |(K b x : ℝ) - ⟪g b, g x⟫_ℝ| ≤ ζ)
    {M : ℕ} (hM : 1 ≤ M) :
    ‖(M : ℝ)⁻¹ • ((run K α M).map g).sum - wmean (fun b => (α b : ℝ)) g‖ ≤
      C / √(M : ℝ) + √(6 * ζ) := by
  have hsum (j : ℕ) : ((run K α j).map g).sum = ∑ i ∈ range j, g (qSeq K α i) := by
    rw [run_eq]
    induction j with
    | zero => simp
    | succ j ih =>
      rw [List.range_succ, List.map_append, List.map_append, List.sum_append, ih,
        Finset.sum_range_succ]
      simp
  rw [hsum]
  exact qSeq_norm_mean_sub_le K α g hα0 hα1 hg hK hM

/-- Magnitude bound before taking binary lengths, valid for *any* history. -/
theorem score_bound {A B : ℕ} {w : Fin (n + 1) → ℤ} {G : Fin (n + 1) → Fin (n + 1) → ℤ}
    (hw : ∀ b, 0 ≤ w b) (hA : ∑ b, w b = (A : ℤ)) (hG : ∀ b x, |G b x| ≤ (B : ℤ))
    (L : List (Fin (n + 1))) (x : Fin (n + 1)) :
    (score A w G L x).natAbs ≤ (4 * L.length + 3) * A * B := by
  have hl : |(L.map fun y => G y x).sum| ≤ (L.length : ℤ) * B := by
    induction L with
    | nil => simp
    | cons y L ih =>
      rw [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      exact (abs_add_le _ _).trans ((add_le_add (hG y x) ih).trans_eq (by ring))
  have hs : |∑ b, w b * G b x| ≤ (A : ℤ) * B := by
    calc
      _ ≤ ∑ b, |w b * G b x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ b, w b * B := by
        refine Finset.sum_le_sum fun b _ => ?_
        rw [abs_mul, abs_of_nonneg (hw b)]
        exact mul_le_mul_of_nonneg_left (hG b x) (hw b)
      _ = _ := by rw [← Finset.sum_mul, hA]
  rw [← Nat.cast_le (α := ℤ), Int.natCast_natAbs, score, sub_eq_add_neg]
  apply (abs_add_three _ _ _).trans
  rw [abs_neg, abs_mul, abs_mul (2 * ((L.length : ℤ) + 1)), abs_mul (A : ℤ),
    abs_of_nonneg (show 0 ≤ 2 * (A : ℤ) by positivity),
    abs_of_nonneg (show 0 ≤ 2 * ((L.length : ℤ) + 1) by positivity),
    abs_of_nonneg (Int.natCast_nonneg A)]
  refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hl (by positivity))
      (mul_le_mul_of_nonneg_left hs (by positivity)))
      (mul_le_mul_of_nonneg_left (hG x x) (by positivity))).trans_eq ?_
  push_cast
  ring

/-- Binary magnitude bits per compared integer (add one bit for a sign).
No factor in the precision grows linearly with the number of prior choices. -/
theorem score_bits {B : ℕ} (hα : ∀ b, 0 ≤ α b) (h1 : ∑ b, α b = 1)
    (hK : ∀ b x, (K b x).num.natAbs ≤ B) (L : List (Fin (n + 1))) (x : Fin (n + 1)) :
    let A := den α
    let D := den (Function.uncurry K)
    (score A (fun b => numer A (α b)) (fun b y => numer D (K b y)) L x).natAbs.size ≤
      ((4 * L.length + 3).size + ∑ b, (α b).den.size) +
      (B.size + ∑ i : Fin (n + 1) × Fin (n + 1), (K i.1 i.2).den.size) := by
  intro A D
  have hw (b : Fin (n + 1)) : 0 ≤ numer A (α b) := by
    rw [← Int.cast_nonneg_iff (R := ℚ), cast_numer α]
    exact mul_nonneg (hα b) (Nat.cast_nonneg _)
  have ha : ∑ b, numer A (α b) = (A : ℤ) := by
    apply Int.cast_injective (α := ℚ)
    rw [Int.cast_sum, Int.cast_natCast]
    calc
      _ = ∑ b, α b * (A : ℚ) := Finset.sum_congr rfl fun b _ => cast_numer α b
      _ = _ := by rw [← Finset.sum_mul, h1, one_mul]
  have hg (b y : Fin (n + 1)) : |numer D (K b y)| ≤ ((B * D : ℕ) : ℤ) := by
    rw [← Int.natCast_natAbs, Nat.cast_le, numer, Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.mul_le_mul (hK b y) (Nat.div_le_self _ _)
  apply Nat.size_le.mpr
  refine lt_of_le_of_lt (score_bound hw ha hg L x) ?_
  rw [pow_add, pow_add, pow_add]
  apply Nat.mul_lt_mul_of_lt_of_lt
  · exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (den_le α))
      (Nat.mul_lt_mul_of_pos_right (Nat.lt_size_self _) (by positivity))
  · exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (den_le (Function.uncurry K)))
      (Nat.mul_lt_mul_of_pos_right (Nat.lt_size_self _) (by positivity))

end CriticalCounting.Integration.TapeInt
