import CriticalCounting.HardCore.Regression
import CriticalCounting.HardCore.Assembly

/-!
# The backward ridge-regression algorithm of §2 and its conditional correctness

Paper, §2 ("Backward regression"): "Starting at `p̂_H = 0`, evaluate the response
`r_t = F(C(q̂))` on the records at time `t`, where `q̂` pulls `p̂_{t+1}` and uses zero on failure.
Round responses to dyadics within `δ`. Regress `r_t` on current base tests by squared error under
`ν_t` plus `τ` times squared Euclidean coefficient norm, obtaining `p̂_t`. ... Set
`a_t = ‖p̂_t − p_t‖_{2,μ_t}`. ... `a_t ≤ ‖r_t − p_t‖_{2,ν_t} + O(δ) ≤ ((1/d)Σ_i‖q̂_i − q_i‖²)^{1/2}
+ O(δ^{1/4}) ≤ a_{t+1} + O(δ^{1/4})`. ... Since `a_H = 0`, the deterministic initial prediction has
error `O((H + 1) δ^{1/4})`."

## Model

Records of all times live in one finite type `Ω`; time-`t` laws are weight functions `μ t`
(the true live law) and `ν t` (the constructed finite measure), and `pull ω k` is the record
reached through slot `k` (`none` on failure).  Base tests at time `t` are `φ t : ι → Ω → ℝ`.

A **run** of the algorithm (`RegressionRun`) is a family of coefficient vectors `ĉ t` with
`ĉ H = 0`, rounded responses `r̃ t` within `δr` of `F(C(pull of fit ĉ (t+1)))`, and `ĉ t` an exact
minimiser of the ridge objective under `ν t` (any minimiser: the linear system has a unique
solution, and `exists_ridge_minimizer` shows runs exist).

## Hypotheses (the analytic inputs of the paper, not proved here)

* `gram_cur`, `gram_pull`: entrywise Gram matching within `εG` between `ν t` and `μ t` for the
  current base tests and for the next-time base tests pulled to live slots (constructed in the
  paper by the greedy choice of records and the tape integration of Appendix A);
* the forecast comparator `cF t` (the paper's coarse projection `p_t` of the true angle), with
  `‖cF t‖₁ ≤ BF`;
* `nonlin`: the empirical nonlinear identity `‖p_t − F(C(q))‖_{2,ν_t} ≤ κ` (derived in the paper
  from the forecast estimate and Gram matching by Cauchy contours);
* `push`: the exact pushforward of the live law through the slots, required only for next-time
  span functions (proved for the history tree, for all functions, in `Main.lean`).

## Main results

* `RegressionRun.err_step`: `a_t ≤ a_{t+1} + η` with an explicit `η`.
* `RegressionRun.err_root`: `a_0 ≤ a_H + H η`; with `μ H = 0` (no live history at depth `H`),
  `a_0 ≤ H η`.
-/

noncomputable section

namespace CriticalCounting

open Real Finset

variable {Ω ι : Type*} [Fintype Ω] [Fintype ι] {d : ℕ}

/-- Pull `g` through slot `k`, zero on failure. -/
def pullFn (pull : Ω → Fin d → Option Ω) (g : Ω → ℝ) (k : Fin d) (ω : Ω) : ℝ :=
  match pull ω k with
  | none => 0
  | some ω' => g ω'

/-- The response `F(C(g ∘ pull))` at a record. -/
def response (d : ℕ) (pull : Ω → Fin d → Option Ω) (g : Ω → ℝ) (ω : Ω) : ℝ :=
  angF (lamC d) (fun k => clip02 (pullFn pull g k ω))

/-- The pulled mean square `(1/d) Σ_k ‖g ∘ pull_k‖²_w`. -/
def pullSq (w : Ω → ℝ) (pull : Ω → Fin d → Option Ω) (g : Ω → ℝ) : ℝ :=
  (∑ k, wnorm w (pullFn pull g k) ^ 2) / d

/-- Gram entries of the tests `φ` under the weights `w`. -/
def gram (w : Ω → ℝ) (φ : ι → Ω → ℝ) (a b : ι) : ℝ := ∑ ω, w ω * (φ a ω * φ b ω)

/-- Gram entries of the pulled tests: `(1/d) Σ_k Σ_ω w(ω) φ_a(pull_k ω) φ_b(pull_k ω)`. -/
def pullGram (w : Ω → ℝ) (pull : Ω → Fin d → Option Ω) (φ : ι → Ω → ℝ) (a b : ι) : ℝ :=
  (∑ k, ∑ ω, w ω * (pullFn pull (φ a) k ω * pullFn pull (φ b) k ω)) / d

/-! ### Algebraic identities -/

omit [Fintype Ω] in
lemma pullFn_fit (pull : Ω → Fin d → Option Ω) (φ : ι → Ω → ℝ) (c : ι → ℝ) (k : Fin d)
    (ω : Ω) : pullFn pull (fit φ c) k ω = ∑ a, c a * pullFn pull (φ a) k ω := by
  unfold pullFn
  rcases pull ω k with _ | ω'
  · simp
  · rfl

omit [Fintype Ω] in
lemma pullFn_sub (pull : Ω → Fin d → Option Ω) (f g : Ω → ℝ) (k : Fin d) (ω : Ω) :
    pullFn pull (fun x => f x - g x) k ω = pullFn pull f k ω - pullFn pull g k ω := by
  unfold pullFn
  rcases pull ω k with _ | ω' <;> simp

omit [Fintype Ω] in
lemma fit_sub (φ : ι → Ω → ℝ) (c c' : ι → ℝ) (ω : Ω) :
    fit φ c ω - fit φ c' ω = fit φ (fun a => c a - c' a) ω := by
  simp only [fit, ← Finset.sum_sub_distrib, sub_mul]

lemma sq_sum_eq_quad (c : ι → ℝ) (v : ι → ℝ) :
    (∑ a, c a * v a) ^ 2 = ∑ a, ∑ b, c a * c b * (v a * v b) := by
  rw [sq, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

lemma wnorm_fit_sq {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω) (φ : ι → Ω → ℝ) (c : ι → ℝ) :
    wnorm w (fit φ c) ^ 2 = ∑ a, ∑ b, c a * c b * gram w φ a b := by
  rw [wnorm_sq hw]
  simp only [fit, gram, sq_sum_eq_quad, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  refine Finset.sum_congr rfl fun ω _ => ?_
  ring

lemma pullSq_fit {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω) (pull : Ω → Fin d → Option Ω)
    (φ : ι → Ω → ℝ) (c : ι → ℝ) :
    pullSq w pull (fit φ c) = ∑ a, ∑ b, c a * c b * pullGram w pull φ a b := by
  have hk : ∀ k, wnorm w (pullFn pull (fit φ c) k) ^ 2
      = ∑ a, ∑ b, c a * c b * gram w (fun a => pullFn pull (φ a) k) a b := by
    intro k
    have : pullFn pull (fit φ c) k = fit (fun a => pullFn pull (φ a) k) c := by
      funext ω; exact pullFn_fit pull φ c k ω
    rw [this, wnorm_fit_sq hw]
  unfold pullSq pullGram
  simp_rw [hk]
  conv_lhs => rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  conv_lhs => rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Finset.mul_sum, mul_div_assoc]
  rfl

lemma pullSq_nonneg {w : Ω → ℝ} (pull : Ω → Fin d → Option Ω) (g : Ω → ℝ) :
    0 ≤ pullSq w pull g :=
  div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)

/-- Gram matching transfers norms of span functions with bounded `ℓ¹` coefficients. -/
lemma wnorm_fit_le_of_gram {w w' : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω) (hw' : ∀ ω, 0 ≤ w' ω)
    (φ : ι → Ω → ℝ) {εG : ℝ} (hG : ∀ a b, |gram w φ a b - gram w' φ a b| ≤ εG)
    (c : ι → ℝ) : wnorm w (fit φ c) ≤ wnorm w' (fit φ c) + (∑ a, |c a|) * √εG := by
  have h := abs_sqrt_quad_sub_le (gram w φ) (gram w' φ) hG c
    (by rw [← wnorm_fit_sq hw]; positivity) (by rw [← wnorm_fit_sq hw']; positivity)
  rw [← wnorm_fit_sq hw, ← wnorm_fit_sq hw', sqrt_sq (wnorm_nonneg _ _),
    sqrt_sq (wnorm_nonneg _ _)] at h
  linarith [le_abs_self (wnorm w (fit φ c) - wnorm w' (fit φ c))]

/-- Gram matching of pulled tests transfers pulled mean squares. -/
lemma sqrt_pullSq_fit_le_of_gram {w w' : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω) (hw' : ∀ ω, 0 ≤ w' ω)
    (pull : Ω → Fin d → Option Ω) (φ : ι → Ω → ℝ) {εG : ℝ}
    (hG : ∀ a b, |pullGram w pull φ a b - pullGram w' pull φ a b| ≤ εG) (c : ι → ℝ) :
    √(pullSq w pull (fit φ c)) ≤ √(pullSq w' pull (fit φ c)) + (∑ a, |c a|) * √εG := by
  have h := abs_sqrt_quad_sub_le (pullGram w pull φ) (pullGram w' pull φ) hG c
    (by rw [← pullSq_fit hw]; exact pullSq_nonneg _ _)
    (by rw [← pullSq_fit hw']; exact pullSq_nonneg _ _)
  rw [← pullSq_fit hw, ← pullSq_fit hw'] at h
  linarith [le_abs_self (√(pullSq w pull (fit φ c)) - √(pullSq w' pull (fit φ c)))]

omit [Fintype Ω] in
/-- Responses lie in `[0, 2)`. -/
lemma response_mem {d : ℕ} (hd : 2 ≤ d) (pull : Ω → Fin d → Option Ω) (g : Ω → ℝ) (ω : Ω) :
    0 ≤ response d pull g ω ∧ response d pull g ω < 2 :=
  angF_mem_Ico hd _

/-- Existence of ridge minimisers for `τ > 0` (so runs of the algorithm exist): the objective is
a continuous coercive function on a finite-dimensional space. -/
theorem exists_ridge_minimizer (ν : Ω → ℝ) (hν : ∀ ω, 0 ≤ ν ω) (φ : ι → Ω → ℝ) {τ : ℝ}
    (hτ : 0 < τ) (r : Ω → ℝ) : ∃ c : ι → ℝ, ∀ c', ridgeObj ν φ τ r c ≤ ridgeObj ν φ τ r c' := by
  have hJ0 : ∀ c, τ * ∑ k, c k ^ 2 ≤ ridgeObj ν φ τ r c := fun c => by
    unfold ridgeObj
    have : 0 ≤ ∑ x, ν x * (r x - fit φ c x) ^ 2 :=
      Finset.sum_nonneg fun x _ => mul_nonneg (hν x) (sq_nonneg _)
    linarith
  have hcont : Continuous (ridgeObj ν φ τ r) := by
    unfold ridgeObj fit
    fun_prop
  -- the sublevel set K = {c | τ Σ c² ≤ J(0)} is compact
  set R0 := ridgeObj ν φ τ r 0 with hR0
  set K : Set (ι → ℝ) := {c | τ * ∑ k, c k ^ 2 ≤ R0} with hK
  have hKc : IsCompact K := by
    apply Metric.isCompact_of_isClosed_isBounded
    · exact isClosed_le (by fun_prop) continuous_const
    · rw [Metric.isBounded_iff_subset_closedBall 0]
      refine ⟨√(R0 / τ), fun c hc => ?_⟩
      rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (sqrt_nonneg _)]
      intro k
      rw [Real.norm_eq_abs, ← sqrt_sq_eq_abs]
      apply sqrt_le_sqrt
      rw [le_div_iff₀ hτ]
      have hk : c k ^ 2 ≤ ∑ j, c j ^ 2 :=
        Finset.single_le_sum (f := fun j => c j ^ 2) (fun j _ => sq_nonneg _) (mem_univ k)
      have : τ * ∑ k, c k ^ 2 ≤ R0 := hc
      nlinarith
  have h0K : (0 : ι → ℝ) ∈ K := by
    show τ * ∑ k, (0 : ι → ℝ) k ^ 2 ≤ R0
    have := hJ0 0
    simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero, mul_zero] at this ⊢
    exact this
  obtain ⟨c, -, hcmin⟩ := hKc.exists_isMinOn ⟨0, h0K⟩ hcont.continuousOn
  refine ⟨c, fun c' => ?_⟩
  by_cases hc' : c' ∈ K
  · exact hcmin hc'
  · have : R0 < τ * ∑ k, c' k ^ 2 := lt_of_not_ge hc'
    have h1 : ridgeObj ν φ τ r c ≤ R0 := hcmin h0K
    linarith [hJ0 c']

/-! ### Runs of the algorithm and their error -/

/-- A run of the backward ridge-regression algorithm on the record space `Ω`, together with the
hypotheses of the paper's deduction (see the module docstring). -/
structure RegressionRun (d : ℕ) (Ω ι : Type*) [Fintype Ω] [Fintype ι] where
  /-- horizon -/
  H : ℕ
  /-- true live laws and constructed finite measures -/
  μ : ℕ → Ω → ℝ
  ν : ℕ → Ω → ℝ
  μ_nonneg : ∀ t ω, 0 ≤ μ t ω
  ν_nonneg : ∀ t ω, 0 ≤ ν t ω
  /-- total empirical mass bound -/
  m : ℝ
  ν_mass : ∀ t, ∑ ω, ν t ω ≤ m
  /-- slots -/
  pull : Ω → Fin d → Option Ω
  /-- base tests -/
  φ : ℕ → ι → Ω → ℝ
  /-- ridge penalty and rounding precision -/
  τ : ℝ
  τ_pos : 0 < τ
  δr : ℝ
  /-- the algorithm's coefficients and rounded responses -/
  ĉ : ℕ → ι → ℝ
  ĉ_H : ĉ H = 0
  rr : ℕ → Ω → ℝ
  rr_round : ∀ t < H, ∀ ω, |rr t ω - response d pull (fit (φ (t + 1)) (ĉ (t + 1))) ω| ≤ δr
  ĉ_min : ∀ t < H, ∀ c, ridgeObj (ν t) (φ t) τ (rr t) (ĉ t) ≤ ridgeObj (ν t) (φ t) τ (rr t) c
  /-- forecast comparator: the coarse projections `p_t = fit (φ t) (cF t)` -/
  cF : ℕ → ι → ℝ
  BF : ℝ
  cF_l1 : ∀ t, ∑ a, |cF t a| ≤ BF
  /-- Gram matching (hypothesis) -/
  εG : ℝ
  gram_cur : ∀ t < H, ∀ a b, |gram (μ t) (φ t) a b - gram (ν t) (φ t) a b| ≤ εG
  gram_pull : ∀ t < H, ∀ a b,
    |pullGram (ν t) pull (φ (t + 1)) a b - pullGram (μ t) pull (φ (t + 1)) a b| ≤ εG
  /-- exact pushforward of the live law, for next-time span functions (hypothesis here; proved
  for the history tree, for all functions, in `HardCore/Main.lean`) -/
  push : ∀ t < H, ∀ c : ι → ℝ,
    pullSq (μ t) pull (fit (φ (t + 1)) c) = wnorm (μ (t + 1)) (fit (φ (t + 1)) c) ^ 2
  /-- empirical nonlinear identity (hypothesis) -/
  κ : ℝ
  nonlin : ∀ t < H, wnorm (ν t) (fun ω => response d pull (fit (φ (t + 1)) (cF (t + 1))) ω
      - fit (φ t) (cF t) ω) ≤ κ

namespace RegressionRun

variable {d : ℕ} (R : RegressionRun d Ω ι)

/-- The algorithm's prediction `p̂_t`. -/
def phat (t : ℕ) : Ω → ℝ := fit (R.φ t) (R.ĉ t)

/-- The coarse projection `p_t`. -/
def pF (t : ℕ) : Ω → ℝ := fit (R.φ t) (R.cF t)

/-- The error `a_t = ‖p̂_t − p_t‖_{2,μ_t}`. -/
def err (t : ℕ) : ℝ := wnorm (R.μ t) (fun ω => R.phat t ω - R.pF t ω)

/-- Coefficient bound from comparison with zero: `τ ‖ĉ_t‖² ≤ (2 + δr)² m`. -/
lemma ĉ_sq_le (hd : 2 ≤ d) {t : ℕ} (ht : t < R.H) :
    R.τ * ∑ a, R.ĉ t a ^ 2 ≤ (2 + R.δr) ^ 2 * R.m := by
  have h := R.ĉ_min t ht 0
  have hr : ∀ ω, |R.rr t ω| ≤ 2 + R.δr := fun ω => by
    have h1 := R.rr_round t ht ω
    have h2 := response_mem hd R.pull (fit (R.φ (t + 1)) (R.ĉ (t + 1))) ω
    rw [abs_le] at h1 ⊢; constructor <;> linarith [h2.1, h2.2]
  have hJ0 : ridgeObj (R.ν t) (R.φ t) R.τ (R.rr t) 0 ≤ (2 + R.δr) ^ 2 * R.m := by
    simp only [ridgeObj, fit, Pi.zero_apply, zero_mul, Finset.sum_const_zero, sub_zero,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero]
    calc ∑ x, R.ν t x * R.rr t x ^ 2 ≤ ∑ x, R.ν t x * (2 + R.δr) ^ 2 := by
          refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (R.ν_nonneg t x)
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hr x) 2
      _ = (2 + R.δr) ^ 2 * ∑ x, R.ν t x := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => mul_comm _ _
      _ ≤ (2 + R.δr) ^ 2 * R.m := mul_le_mul_of_nonneg_left (R.ν_mass t) (sq_nonneg _)
  have hJ : R.τ * ∑ a, R.ĉ t a ^ 2 ≤ ridgeObj (R.ν t) (R.φ t) R.τ (R.rr t) (R.ĉ t) := by
    simp only [ridgeObj]
    have : 0 ≤ ∑ x, R.ν t x * (R.rr t x - fit (R.φ t) (R.ĉ t) x) ^ 2 :=
      Finset.sum_nonneg fun x _ => mul_nonneg (R.ν_nonneg t x) (sq_nonneg _)
    linarith
  linarith

/-- `ℓ¹` bound on the algorithm's coefficients: `‖ĉ_t‖₁ ≤ √|ι| (2 + δr) √(m/τ)`. -/
lemma ĉ_l1_le (hd : 2 ≤ d) (hδ : 0 ≤ R.δr) {t : ℕ} (ht : t < R.H) :
    ∑ a, |R.ĉ t a| ≤ √(Fintype.card ι) * ((2 + R.δr) * √(R.m / R.τ)) := by
  have h2 : ∑ a, R.ĉ t a ^ 2 ≤ (2 + R.δr) ^ 2 * R.m / R.τ := by
    rw [le_div_iff₀ R.τ_pos, mul_comm]; exact R.ĉ_sq_le hd ht
  -- Cauchy–Schwarz: (Σ|c|)² ≤ |ι| Σ c²
  have hcs : (∑ a, |R.ĉ t a|) ^ 2 ≤ (Fintype.card ι) * ∑ a, R.ĉ t a ^ 2 := by
    have := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι) (fun _ => (1 : ℝ))
      (fun a => |R.ĉ t a|)
    simpa [sq_abs] using this
  have hm : 0 ≤ (2 + R.δr) ^ 2 * R.m / R.τ := le_trans (Finset.sum_nonneg fun a _ => sq_nonneg _) h2
  have hS : 0 ≤ ∑ a, |R.ĉ t a| := Finset.sum_nonneg fun a _ => abs_nonneg _
  calc ∑ a, |R.ĉ t a| = √((∑ a, |R.ĉ t a|) ^ 2) := (sqrt_sq hS).symm
    _ ≤ √((Fintype.card ι) * ((2 + R.δr) ^ 2 * R.m / R.τ)) :=
        sqrt_le_sqrt (hcs.trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)))
    _ = √(Fintype.card ι) * ((2 + R.δr) * √(R.m / R.τ)) := by
        rw [sqrt_mul (Nat.cast_nonneg _), mul_div_assoc, sqrt_mul (sq_nonneg _),
          sqrt_sq (by linarith)]

/-- The `ℓ¹` bound `B` on `ĉ_t − cF_t` used in the Gram transfers. -/
def Bdiff : ℝ := √(Fintype.card ι) * ((2 + R.δr) * √(R.m / R.τ)) + R.BF

/-- The per-step error `η = 2 B √εG + √τ BF + δr √m + κ`. -/
def eta : ℝ := 2 * R.Bdiff * √R.εG + √R.τ * R.BF + R.δr * √R.m + R.κ

lemma diff_l1_le (hd : 2 ≤ d) (hδ : 0 ≤ R.δr) {t : ℕ} (ht : t < R.H) :
    ∑ a, |R.ĉ t a - R.cF t a| ≤ R.Bdiff := by
  calc ∑ a, |R.ĉ t a - R.cF t a| ≤ ∑ a, (|R.ĉ t a| + |R.cF t a|) :=
        Finset.sum_le_sum fun a _ => abs_sub _ _
    _ = ∑ a, |R.ĉ t a| + ∑ a, |R.cF t a| := Finset.sum_add_distrib
    _ ≤ R.Bdiff := add_le_add (R.ĉ_l1_le hd hδ ht) (R.cF_l1 t)

lemma diff_l1_le_H (hδ : 0 ≤ R.δr) :
    ∑ a, |R.ĉ R.H a - R.cF R.H a| ≤ R.Bdiff := by
  rw [R.ĉ_H]
  simp only [Pi.zero_apply, zero_sub, abs_neg]
  have h1 := R.cF_l1 R.H
  have h2 : 0 ≤ √(Fintype.card ι) * ((2 + R.δr) * √(R.m / R.τ)) := by positivity
  unfold Bdiff; linarith

/-- **One step of the backward chain**: `a_t ≤ a_{t+1} + η`. -/
theorem err_step (hd : 2 ≤ d) (hδ : 0 ≤ R.δr) {t : ℕ} (ht : t < R.H) :
    R.err t ≤ R.err (t + 1) + R.eta := by
  have hνt := R.ν_nonneg t
  have hμt := R.μ_nonneg t
  set ν := R.ν t
  set p : Ω → ℝ := R.pF t
  set ph : Ω → ℝ := R.phat t
  -- (1) Gram transfer of the current error
  have e1 : R.err t ≤ wnorm ν (fun ω => ph ω - p ω) + R.Bdiff * √R.εG := by
    have h := wnorm_fit_le_of_gram hμt hνt (R.φ t) (R.gram_cur t ht)
      (fun a => R.ĉ t a - R.cF t a)
    have hfun : (fun ω => ph ω - p ω) = fit (R.φ t) (fun a => R.ĉ t a - R.cF t a) := by
      funext ω; exact fit_sub _ _ _ ω
    unfold err; rw [show (fun ω => R.phat t ω - R.pF t ω) = fun ω => ph ω - p ω from rfl, hfun]
    rw [hfun] at *
    have hB := mul_le_mul_of_nonneg_right (R.diff_l1_le hd hδ ht) (sqrt_nonneg R.εG)
    linarith
  -- (2) ridge projection with comparator cF t (target p = fit cF t)
  have e2 : wnorm ν (fun ω => ph ω - p ω)
      ≤ wnorm ν (fun ω => R.rr t ω - p ω) + √R.τ * R.BF := by
    have h := ridge_error hνt (R.φ t) R.τ_pos.le (R.rr t) (R.ĉ t) (R.ĉ_min t ht) (R.cF t) p
    have h0 : wnorm ν (fun ω => p ω - fit (R.φ t) (R.cF t) ω) = 0 := by
      simp [p, pF, wnorm]
    have hc2 : √(∑ k, R.cF t k ^ 2) ≤ R.BF := by
      refine le_trans ?_ (R.cF_l1 t)
      rw [sqrt_le_left (Finset.sum_nonneg fun a _ => abs_nonneg _)]
      calc ∑ k, R.cF t k ^ 2 = ∑ k, |R.cF t k| ^ 2 := by simp [sq_abs]
        _ ≤ (∑ k, |R.cF t k|) ^ 2 :=
            Finset.sum_sq_le_sq_sum_of_nonneg fun a _ => abs_nonneg _
    rw [h0, mul_zero, add_zero] at h
    have := mul_le_mul_of_nonneg_left hc2 (sqrt_nonneg R.τ)
    simp only [ph, phat]
    linarith
  -- (3) rounding
  set rt : Ω → ℝ := response d R.pull (R.phat (t + 1))
  have e3 : wnorm ν (fun ω => R.rr t ω - p ω)
      ≤ wnorm ν (fun ω => rt ω - p ω) + R.δr * √R.m := by
    have h := wnorm_sub_le hνt (R.rr t) rt p
    have hround : wnorm ν (fun ω => R.rr t ω - rt ω) ≤ R.δr * √R.m := by
      calc wnorm ν (fun ω => R.rr t ω - rt ω) ≤ wnorm ν (fun _ => R.δr) :=
            wnorm_mono hνt fun ω => by rw [abs_of_nonneg hδ]; exact R.rr_round t ht ω
        _ = R.δr * √(∑ ω, ν ω) := by
            unfold wnorm
            rw [show (∑ x, ν x * R.δr ^ 2) = R.δr ^ 2 * ∑ x, ν x by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => mul_comm _ _,
              sqrt_mul (sq_nonneg _), sqrt_sq hδ]
        _ ≤ R.δr * √R.m := mul_le_mul_of_nonneg_left (sqrt_le_sqrt (R.ν_mass t)) hδ
    linarith
  -- (4) nonlinear identity
  set rF : Ω → ℝ := response d R.pull (R.pF (t + 1))
  have e4 : wnorm ν (fun ω => rt ω - p ω) ≤ wnorm ν (fun ω => rt ω - rF ω) + R.κ := by
    have h := wnorm_sub_le hνt rt rF p
    have hN : wnorm ν (fun x => rF x - p x) ≤ R.κ := R.nonlin t ht
    linarith
  -- (5) contraction with clipping
  have e5 : wnorm ν (fun ω => rt ω - rF ω)
      ≤ √(pullSq ν R.pull (fun ω => R.phat (t + 1) ω - R.pF (t + 1) ω)) := by
    have h := wnorm_angF_clip_le hd hνt (fun k ω => pullFn R.pull (R.phat (t + 1)) k ω)
      (fun k ω => pullFn R.pull (R.pF (t + 1)) k ω)
    refine le_of_le_of_eq h ?_
    unfold pullSq
    congr 2
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 2
    funext ω
    exact (pullFn_sub R.pull _ _ k ω).symm
  -- (6) Gram transfer of the pulled error and exact pushforward
  have e6 : √(pullSq ν R.pull (fun ω => R.phat (t + 1) ω - R.pF (t + 1) ω))
      ≤ R.err (t + 1) + R.Bdiff * √R.εG := by
    have hfun : (fun ω => R.phat (t + 1) ω - R.pF (t + 1) ω)
        = fit (R.φ (t + 1)) (fun a => R.ĉ (t + 1) a - R.cF (t + 1) a) := by
      funext ω; exact fit_sub _ _ _ ω
    rw [hfun]
    have h := sqrt_pullSq_fit_le_of_gram hνt hμt R.pull (R.φ (t + 1)) (R.gram_pull t ht)
      (fun a => R.ĉ (t + 1) a - R.cF (t + 1) a)
    rw [R.push t ht, sqrt_sq (wnorm_nonneg _ _)] at h
    have hB : (∑ a, |R.ĉ (t + 1) a - R.cF (t + 1) a|) ≤ R.Bdiff := by
      rcases Nat.lt_or_ge (t + 1) R.H with h' | h'
      · exact R.diff_l1_le hd hδ h'
      · have : t + 1 = R.H := by omega
        rw [this]; exact R.diff_l1_le_H hδ
    have hB' := mul_le_mul_of_nonneg_right hB (sqrt_nonneg R.εG)
    unfold err; rw [hfun]
    linarith
  unfold eta
  linarith

/-- **Conditional correctness of the backward regression**: `a_0 ≤ a_H + H η`. -/
theorem err_root (hd : 2 ≤ d) (hδ : 0 ≤ R.δr) : R.err 0 ≤ R.err R.H + R.H * R.eta :=
  backward_recursion R.err R.eta R.H fun _ ht => R.err_step hd hδ ht

/-- With no live record at depth `H` (`μ H = 0`), `a_0 ≤ H η`. -/
theorem err_root_of_dead (hd : 2 ≤ d) (hδ : 0 ≤ R.δr) (hH : ∀ ω, R.μ R.H ω = 0) :
    R.err 0 ≤ R.H * R.eta := by
  have h := R.err_root hd hδ
  have : R.err R.H = 0 := by simp [err, wnorm, hH]
  linarith

end RegressionRun

end CriticalCounting
