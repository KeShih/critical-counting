import CriticalCounting.HardCore.Forecast.AngularLoss

/-!
# Appendix D, (A1) to (U6) with raw (unkilled) slot weights

A node may include its whole history. A killed trial has zero row charge;
one must *not* renormalize the slot probabilities at the parent. Hypothetical
children of a masked parent are charged if the row reads them. Static
exhaustion may instead be padded by zero costs. The trial at a root of a
subtree includes the last layer of children reached by charged rows.

This is a deterministic reindexing lemma. It applies for a single fixed
input vector at a time; it does not prove (A1) for the physical observables.

Integration notes (review). Scope. This module proves only the combinatorial reindexing step from (A1) to (U6) in Appendix D, for one fixed vector and one root at a time, with uniform raw slot weights d^{-t} (the paper's P(v) on the d-ary static tree, with missing or exhausted slots padded by zero cost). The functions f j (one per chart and sign), r and r' are abstract. The paper's (A1) is the special case f j v = ‖(Ỹ_v−Y_v)u‖² + ‖(J̃_v−J_v)u‖² with cap j = β0²‖u‖², and r is D_v(u)² cut off at σ. Neither identification is made in Lean, and (A1) itself is not proved here. u6_of_a1 gives the summed half of (U6) with β² = (d+1)·|k|·β0² + extra (4(d+1)β0² for two charts and two signs). It needs the trials to run n+1 layers deep, so that the children read by the last rows are covered. root_bound gives the pointwise half at a node v, provided the bound was obtained from trials started at v and running n+2 layers deep. Nothing is proved for path-adapted vectors, for the operator estimates (U7)/(A3c), or for physical (A1).

Contributed through the Dot helper handoff resumed-forecast-20261213/U5-U6; rechecked here.
-/

noncomputable section

namespace CriticalCounting.RawRowTrial

open Finset AngularLoss

variable {d : ℕ} {S : Type*} (child : S → Fin d → S)

/-- Unconditional sum through the first n layers, with weight d⁻ᵗ per
word of length t. A zero horizon has no layers. -/
def raw (f : S → ℝ) : ℕ → S → ℝ
  | 0, _ => 0
  | n + 1, s => f s + slotAvg (fun i => raw f n (child s i))

lemma raw_mono {f g : S → ℝ} (h : ∀ s, f s ≤ g s) (n : ℕ) (s : S) :
    raw child f n s ≤ raw child g n s := by
  induction n generalizing s with
  | zero => exact le_rfl
  | succ n ih =>
    rw [raw, raw]
    exact add_le_add (h s) (slotAvg_mono fun i => ih _)

lemma raw_nonneg {f : S → ℝ} (hf : ∀ s, 0 ≤ f s) (n : ℕ) (s : S) :
    0 ≤ raw child f n s := by
  induction n generalizing s with
  | zero => exact le_rfl
  | succ n ih =>
    rw [raw]
    exact add_nonneg (hf s)
      (div_nonneg (sum_nonneg fun i _ => ih _) (Nat.cast_nonneg _))

lemma raw_step {f : S → ℝ} (hf : ∀ s, 0 ≤ f s) (n : ℕ) (s : S) :
    raw child f n s ≤ raw child f (n + 1) s := by
  induction n generalizing s with
  | zero => exact raw_nonneg child hf 1 s
  | succ n ih =>
    rw [raw, raw]
    exact add_le_add le_rfl (slotAvg_mono fun i => ih _)

lemma raw_add (f g : S → ℝ) (n : ℕ) (s : S) :
    raw child (fun v => f v + g v) n s = raw child f n s + raw child g n s := by
  induction n generalizing s with
  | zero => simp [raw]
  | succ n ih =>
    simp only [raw, ih, slotAvg_add]
    ring

lemma raw_sum {ι : Type*} (k : Finset ι) (f : ι → S → ℝ) (n : ℕ) (s : S) :
    raw child (fun v => ∑ j ∈ k, f j v) n s = ∑ j ∈ k, raw child (f j) n s := by
  induction n generalizing s with
  | zero => simp [raw]
  | succ n ih =>
    simp only [raw, ih, slotAvg, sum_add_distrib, ← sum_div]
    rw [sum_comm (s := univ) (t := k)]

/-- The sum of unnormalized child charges at every tested parent equals
exactly d times the trial excluding its root. No survival probability enters. -/
theorem raw_children (hd : 2 ≤ d) (f : S → ℝ) (n : ℕ) (s : S) :
    raw child (fun v => ∑ i, f (child v i)) n s =
      (d : ℝ) * (raw child f (n + 1) s - f s) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  induction n generalizing s with
  | zero => simp [raw, slotAvg]
  | succ n ih =>
    rw [raw, raw, add_sub_cancel_left]
    simp_rw [ih]
    rw [slotAvg_mul, slotAvg_sub]
    have he : (d : ℝ) * slotAvg (fun i => f (child s i)) = ∑ i, f (child s i) :=
      mul_div_cancel₀ _ hd0.ne'
    rw [mul_sub, he]
    ring

/-- A row can use any subset of its arguments, with an arbitrary stopping
rule encoded in the state, including a random probe or a killed prefix. -/
theorem row_bound (hd : 2 ≤ d) {f r : S → ℝ} (hf : ∀ v, 0 ≤ f v)
    (hr : ∀ v, r v ≤ f v + ∑ i, f (child v i)) (n : ℕ) (s : S) :
    raw child r n s ≤ ((d : ℝ) + 1) * raw child f (n + 1) s := by
  have h := raw_mono child hr n s
  rw [raw_add, raw_children child hd] at h
  linarith only [h, raw_step child hf n s, mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (hf s)]

/-- Each index j represents one chart and one sign. Take f j to be the
squared angle and mask perturbations on that chart/sign applied to a fixed
w. With two charts, two signs and bound β₀²‖w‖² per trial the resulting
factor is 4(d+1)β₀²‖w‖². A separately paid extra r' is permitted. -/
theorem u6_of_a1 (hd : 2 ≤ d) {ι : Type*} (k : Finset ι)
    (f : ι → S → ℝ) (cap : ι → ℝ) (r r' : S → ℝ) (n : ℕ) (s : S) {extra : ℝ}
    (hf : ∀ j ∈ k, ∀ v, 0 ≤ f j v)
    (hr : ∀ v, r v ≤ ((∑ j ∈ k, f j v) + ∑ i, ∑ j ∈ k, f j (child v i)) + r' v)
    (hA : ∀ j ∈ k, raw child (f j) (n + 1) s ≤ cap j)
    (he : raw child r' n s ≤ extra) :
    raw child r n s ≤ ((d : ℝ) + 1) * (∑ j ∈ k, cap j) + extra := by
  let F := fun v => ∑ j ∈ k, f j v
  have hF : ∀ v, 0 ≤ F v := fun v => sum_nonneg fun j hj => hf j hj v
  have h := raw_mono child hr n s
  rw [raw_add] at h
  refine h.trans (add_le_add ?_ he)
  refine (row_bound child hd (r := fun v => F v + ∑ i, F (child v i)) hF
    (fun _ => le_rfl) n s).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold F
  rw [raw_sum]
  exact sum_le_sum hA

/-- Apply the bound with the tested node itself as the root to get the
pointwise part of (U6). A single trial from the global root does not suffice. -/
theorem root_bound {r : S → ℝ} (hr : ∀ v, 0 ≤ r v) (n : ℕ) (s : S) {C : ℝ}
    (h : raw child r (n + 1) s ≤ C) : r s ≤ C := by
  rw [raw] at h
  exact (le_add_of_nonneg_right (div_nonneg (sum_nonneg fun i _ =>
    raw_nonneg child hr n (child s i)) (Nat.cast_nonneg d))).trans h

end CriticalCounting.RawRowTrial
