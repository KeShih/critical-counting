import CriticalCounting.Walks.Prop31.Transport.Cond

/-!
# Transport/Dyadic: the dyadic bound (eq:dyadic)

Lane L4 of the Prop 3.1 campaign (paper `critical-counting-walks.tex`, §7, proof of Lemma 7.1):

> Let `𝒱(X)` be the supremum over deterministic time partitions of the expected sum of squared
> increments of an adapted vector `X`. Write `J(X) = E ∑_j D_j(X_j)²`. Then
>   `J(X) ≤ C₀ γ² log²(H+2) (‖X_0‖² + 𝒱(X))`                                          (eq:dyadic)
> with an absolute `C₀`. Pad to a power of two. Express `X_j` as `X_0` plus the increments over
> the left halves whose right halves contain `j`. Each increment is fixed at the start of its right
> half, so (eq:car) applies there. Use disjointness within each scale and Cauchy–Schwarz across
> scales.

`dyadic_J`: if `n ≤ 2^K` and every full-partition sum of `X` is at most `M`, then
`J(X) ≤ (K+1)² γ² (‖X_0‖² + M)`.  (With `K = ⌈log₂ n⌉`, `(K+1)² ≤ (log₂(H+2) + 2)²`.)

Proof as in the paper: `dyadic_sq_le` (pathwise), then for each scale `k` the cells
`[m 2^k, (m+1) 2^k)`, `m` odd, are the right halves; `carCond` at time `m 2^k`; the left-half
increments are every other increment of the scale-`k` partition `dyPart n k`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CriticalCounting.Walks.Prop31.Transport

variable {ι : Type*} [Fintype ι] {d : ℕ} [NeZero d]
variable {w : ι → ℝ} {C c γ : ℝ} {stop : Word d → Bool} {R : Word d → Row d ι}
  {Z : Word d → ι → ℂ} {v : Word d} {n : ℕ}

/-- The scale-`k` partition `l ↦ min(l 2^k, n)`. -/
def dyPart (n k : ℕ) : Part n :=
  ⟨fun l => min (l * 2 ^ k) n,
    fun a b hab => min_le_min_right _ (Nat.mul_le_mul_right _ hab),
    by simp,
    by simp only; exact min_eq_right (Nat.le_mul_of_pos_right n (by positivity))⟩

lemma sum_shift_le {g : ℕ → ℝ} (hg : ∀ l, 0 ≤ g l) (n : ℕ) :
    ∑ m ∈ range n, (if 1 ≤ m then g (m - 1) else 0) ≤ ∑ l ∈ range n, g l := by
  cases n with
  | zero => simp
  | succ n =>
    rw [sum_range_succ', sum_range_succ]
    simp only [Nat.le_add_left, if_true, Nat.add_sub_cancel, Nat.one_ne_zero, nonpos_iff_eq_zero,
      if_false, add_zero]
    linarith [hg n]

/-- One scale of the dyadic bound. -/
lemma scale_bound (h : THyp w C c γ stop R Z v n) (X : ℕ → Word d → ι → ℂ) (k : ℕ) :
    tE stop (fun ω => ∑ j ∈ range n, rowPart stop (fun y => (R y).D
      (pv v X (j / 2 ^ k * 2 ^ k) ω - pv v X (j / 2 ^ (k + 1) * 2 ^ (k + 1)) ω) ^ 2) (cut v j ω))
      v n ≤ γ ^ 2 * Vsum w stop v n X (dyPart n k).1 := by
  have hw := h.w_nonneg
  set U : ℕ → Word d → ι → ℂ := fun m y =>
    X (m * 2 ^ k) y - X ((m - 1) * 2 ^ k) (cut v ((m - 1) * 2 ^ k) y) with hU
  set G : ℕ → Word d → ℝ := fun m ω => ∑ j ∈ (range n).filter (fun j => j / 2 ^ k = m),
    rowPart stop (fun y => (R y).D (U m (cut v (m * 2 ^ k) ω)) ^ 2) (cut v j ω) with hG
  set inc : ℕ → ℝ := fun m =>
    tE stop (fun ω => nsq w (pv v X (m * 2 ^ k) ω - pv v X ((m - 1) * 2 ^ k) ω)) v n with hinc
  -- pathwise regrouping by cells
  have hpath : ∀ ω, (∑ j ∈ range n, rowPart stop (fun y => (R y).D
      (pv v X (j / 2 ^ k * 2 ^ k) ω - pv v X (j / 2 ^ (k + 1) * 2 ^ (k + 1)) ω) ^ 2) (cut v j ω)) =
      ∑ m ∈ (range n).filter (fun m => m % 2 = 1), G m ω := by
    intro ω
    rw [← sum_fiberwise_of_maps_to (g := fun j => j / 2 ^ k) (t := range n)
      (fun j hj => by
        rw [mem_range] at hj ⊢
        exact lt_of_le_of_lt (Nat.div_le_self _ _) hj), sum_filter]
    refine sum_congr rfl fun m hm => ?_
    split_ifs with hodd
    · refine sum_congr rfl fun j hj => ?_
      rw [mem_filter] at hj
      rw [dyadic_cell j k, hj.2, hodd]
      congr 2; funext y; congr 2
      simp only [hU, pv]
      rw [cut_cut v (Nat.mul_le_mul_right _ (Nat.sub_le m 1))]
    · refine sum_eq_zero fun j hj => ?_
      rw [mem_filter] at hj
      have : m % 2 = 0 := by omega
      rw [dyadic_cell j k, hj.2, this, Nat.sub_zero, sub_self]
      simp [rowPart]
  simp_rw [hpath]
  rw [tE_sum]
  -- each odd cell
  have hcell : ∀ m ∈ (range n).filter (fun m => m % 2 = 1),
      tE stop (G m) v n ≤ γ ^ 2 * (if 1 ≤ m then
        tE stop (fun ω => nsq w (pv v X ((dyPart n k).1 (m - 1 + 1)) ω -
          pv v X ((dyPart n k).1 (m - 1)) ω)) v n
        else 0) := by
    intro m hm
    rw [mem_filter, mem_range] at hm
    have hm1 : 1 ≤ m := by omega
    rw [if_pos hm1]
    by_cases hle : m * 2 ^ k ≤ n
    · have hcc := carCond h hle ((range n).filter (fun j => j / 2 ^ k = m))
        (fun j hj => by
          rw [mem_filter, mem_range] at hj
          refine ⟨?_, hj.1⟩
          rw [← hj.2]; exact Nat.div_mul_le_self j _) (U m)
      refine hcc.trans (le_of_eq ?_)
      congr 1
      refine tE_congr stop fun x _ _ => ?_
      simp only [hU, dyPart, Nat.sub_add_cancel hm1, pv]
      rw [min_eq_left hle, min_eq_left (le_trans (Nat.mul_le_mul_right _ (Nat.sub_le m 1)) hle),
        cut_cut v (Nat.mul_le_mul_right _ (Nat.sub_le m 1))]
    · have : ∀ ω, G m ω = 0 := by
        intro ω
        refine sum_eq_zero fun j hj => ?_
        rw [mem_filter, mem_range] at hj
        have := Nat.div_mul_le_self j (2 ^ k)
        rw [hj.2] at this; omega
      have h0 : tE stop (G m) v n = 0 := by
        rw [show G m = fun _ => 0 * 0 from funext fun ω => by rw [this]; ring, tE_mul_left]; ring
      rw [h0]
      exact mul_nonneg (sq_nonneg _) (tE_nonneg' stop (fun ω => nsq_nonneg hw _) v n)
  refine (sum_le_sum hcell).trans ?_
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  set g : ℕ → ℝ := fun l =>
    tE stop (fun ω => nsq w (pv v X ((dyPart n k).1 (l + 1)) ω - pv v X ((dyPart n k).1 l) ω)) v n
  have hg : ∀ l, 0 ≤ g l := fun l => tE_nonneg' stop (fun ω => nsq_nonneg hw _) v n
  calc ∑ m ∈ (range n).filter (fun m => m % 2 = 1), (if 1 ≤ m then g (m - 1) else 0)
      ≤ ∑ m ∈ range n, (if 1 ≤ m then g (m - 1) else 0) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun m _ _ => by
          split_ifs; exacts [hg _, le_rfl]
    _ ≤ ∑ l ∈ range n, g l := sum_shift_le hg n
    _ = Vsum w stop v n X (dyPart n k).1 := rfl

/-- **(eq:dyadic)**. If `n ≤ 2^K` and all full-partition sums of `X` are at most `M`, then
`J(X) ≤ (K+1)² γ² (‖X_0‖² + M)`. -/
theorem dyadic_J (h : THyp w C c γ stop R Z v n) {K : ℕ} (hK : n ≤ 2 ^ K)
    (X : ℕ → Word d → ι → ℂ) {M : ℝ} (hM : ∀ π : Part n, Vsum w stop v n X π.1 ≤ M) :
    Jf stop R v n X ≤ ((K : ℝ) + 1) ^ 2 * γ ^ 2 * (nsq w (X 0 v) + M) := by
  have hw := h.w_nonneg
  have hM0 : 0 ≤ M := (Vsum_nonneg hw X _).trans (hM (Classical.arbitrary _))
  set A : Word d → ℝ := fun ω => ∑ j ∈ range n,
    rowPart stop (fun y => (R y).D (X 0 (cut v 0 ω)) ^ 2) (cut v j ω)
  set B : ℕ → Word d → ℝ := fun k ω => ∑ j ∈ range n, rowPart stop (fun y => (R y).D
      (pv v X (j / 2 ^ k * 2 ^ k) ω - pv v X (j / 2 ^ (k + 1) * 2 ^ (k + 1)) ω) ^ 2) (cut v j ω)
  have hpath : ∀ ω, (∑ j ∈ range n, rowPart stop (fun y => (R y).D (X j y) ^ 2) (cut v j ω)) ≤
      ((K : ℝ) + 1) * (A ω + ∑ k ∈ range K, B k ω) := by
    intro ω
    have hj : ∀ j ∈ range n, rowPart stop (fun y => (R y).D (X j y) ^ 2) (cut v j ω) ≤
        ((K : ℝ) + 1) * (rowPart stop (fun y => (R y).D (X 0 (cut v 0 ω)) ^ 2) (cut v j ω) +
          ∑ k ∈ range K, rowPart stop (fun y => (R y).D
            (pv v X (j / 2 ^ k * 2 ^ k) ω - pv v X (j / 2 ^ (k + 1) * 2 ^ (k + 1)) ω) ^ 2)
            (cut v j ω)) := by
      intro j hjn
      rw [mem_range] at hjn
      unfold rowPart
      split_ifs with hs
      · simp
      · exact dyadic_sq_le (R (cut v j ω)).D (fun t => pv v X t ω) K j (by omega)
    refine (sum_le_sum hj).trans (le_of_eq ?_)
    simp only [A, B]
    rw [← mul_sum, sum_add_distrib, sum_comm]
  have step1 : Jf stop R v n X ≤ ((K : ℝ) + 1) * (tE stop A v n + ∑ k ∈ range K, tE stop (B k) v n) := by
    unfold Jf
    refine (tE_mono stop (g' := fun ω => ((K : ℝ) + 1) * (A ω + ∑ k ∈ range K, B k ω))
      fun x _ _ => hpath _).trans (le_of_eq ?_)
    rw [tE_mul_left, tE_add, tE_sum stop (range K) B]
  have hA : tE stop A v n ≤ γ ^ 2 * nsq w (X 0 v) := by
    have := carCond h (Nat.zero_le n) (range n) (fun j hj => ⟨Nat.zero_le j, mem_range.mp hj⟩) (X 0)
    refine this.trans (le_of_eq ?_)
    rw [tE_cut stop (fun y => nsq w (X 0 y)) (Nat.zero_le n), tE_zero]
  have hB : ∀ k ∈ range K, tE stop (B k) v n ≤ γ ^ 2 * M := fun k _ =>
    (scale_bound h X k).trans (mul_le_mul_of_nonneg_left (hM _) (sq_nonneg _))
  have hB' : ∑ k ∈ range K, tE stop (B k) v n ≤ K * (γ ^ 2 * M) := by
    refine (sum_le_sum hB).trans (le_of_eq ?_)
    rw [sum_const, card_range, nsmul_eq_mul]
  have hX0 : 0 ≤ nsq w (X 0 v) := nsq_nonneg hw _
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  calc Jf stop R v n X ≤ ((K : ℝ) + 1) * (γ ^ 2 * nsq w (X 0 v) + K * (γ ^ 2 * M)) := by
        refine step1.trans (mul_le_mul_of_nonneg_left (add_le_add hA hB') (by positivity))
    _ ≤ ((K : ℝ) + 1) ^ 2 * γ ^ 2 * (nsq w (X 0 v) + M) := by
        have h1 : γ ^ 2 * nsq w (X 0 v) ≤ ((K : ℝ) + 1) * (γ ^ 2 * nsq w (X 0 v)) := by
          nlinarith [mul_nonneg (sq_nonneg γ) hX0]
        have h2 : K * (γ ^ 2 * M) ≤ ((K : ℝ) + 1) * (γ ^ 2 * M) := by
          nlinarith [mul_nonneg (sq_nonneg γ) hM0]
        nlinarith [mul_nonneg (sq_nonneg γ) hX0, mul_nonneg (sq_nonneg γ) hM0]

end CriticalCounting.Walks.Prop31.Transport
