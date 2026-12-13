import CriticalCounting.HardCore.Product.Estimate
import CriticalCounting.HardCore.Nonlinear.Consistency

/-!
# The hypothesis `nonlin` of `RegressionRun` from the primitive inputs of §2

Paper, §2 ("From Gram matching to a nonlinear identity"): "Write `δ = e^{−L}`, let `p_t` be the
coarse projection of `Y_t`, and let `q_i` be `p_{t+1}` pulled through slot `i` (zero on failure).
... Pulls of next-time estimates cost at most `√d` in true norm by the exact pushforward.
Consequently ... if `fg = k` on a live piece then `‖v_f v_g − v_k‖_{1,ν_{t,b}} ≤ Cδ`. ...
The pulled version gives the same bound for `q_i`. ... For `z` on their product let
`R_i(z, y) = ∏_{j=i}^d (z_j − y_j)^{−1}`, `R_{d+1} = 1`. ... Write `v_i = v_{R_i}`, with
`v_{d+1} = 1` on the piece. Since `(z_i − y_i) R_i = R_{i+1}`, the product estimate and clipping
imply `‖(z_i − C(q_i)) v_i − v_{i+1}‖_{1,ν_t} ≤ C √δ`. Here the clipping error multiplies `v_i`
of bounded empirical `L²` norm. ... This proves `‖p_t − F(C(q))‖_{1,ν_t} ≤ C √δ`,
`‖p_t − F(C(q))‖_{2,ν_t} ≤ C δ^{1/4}`."

and ("The projection `v_f` has coefficient `ℓ¹` norm, hence sup norm, at most `(n+2)^{C(h+1)}` ...
Use the same law at precision `L′` ... for a finer projection `w_f`"; "Finite measures": "On each
piece list all current base tests, all next base tests pulled to live slots, and their formal
pair products ... matching the Gram of this list under `µ_{t,b}` entrywise").

This file discharges the hypotheses `hprod`, `hq`, `hβ` (and also `hV`, `hcont`, `hp`) of
`Nonlinear.nonlin_of_contour` from the paper's primitive inputs at one time step, collected in the
structure `StepInputs`, and concludes the field `nonlin` of `RegressionRun` with an explicit
`κ = kappaStep d m M δ δ' B B' εG`.

## The list of tests

`stepList pull φ φ'` (indexed by `Option (ι ⊕ (Fin d × ι))`): the literal `1`, the current base
tests `φ_a` and the next base tests pulled through each slot `k`, `φ'_b ∘ pull_k` (zero on
failure).  Gram matching is assumed for `pairList (stepList pull φ φ')`, i.e. this list and its
formal pair products.  It implies the hypotheses `gram_cur`, `gram_pull` of `RegressionRun`
(`gram_cur_of_list`, `gram_pull_of_list`).

## `StepInputs` (all fields are hypotheses taken from the paper)

* the true angle `Y` (one function on all records, as in `Main.lean`), `Y ∈ [0, 2]`;
  the readout `s = sAng Y = √(Y(2 − Y))` (the paper's `√(F(y)(2 − F(y)))` on live rows);
* `push`: the exact pushforward `(1/d) Σ_k ‖f ∘ pull_k‖²_{μ} = ‖f‖²_{μ'}` (`μ' = μ_{t+1}`);
* base tests are bounded by one (`test_cur`, `test_next`; indicators);
* coarse projections (precision `δ`): `p = fit φ cp` of `Y` and `fit φ cs` of `s` under `μ`;
  `g = fit φ' cg` of `Y` and `fit φ' cs'` of `s` under `μ'`; the contour readouts
  `v_i(z) = cfit φ (cv i z)` of `R_i(z, y)` under `μ`, `y = Y ∘ pull` (`forecast_*`);
* finer projections (precision `δ'`) of `Y, s` at both times (`fine_*`);
* `ℓ¹` coefficient bounds `B` (coarse, `B ≥ 1`) and `B'` (fine) (`coeff_*`);
* masses `ν(Ω) ≤ m`, `μ(Ω) ≤ M`;
* `gram_list`: Gram matching of the list and its pair products within `εG`;
* `cont_v`, `lin_p`: the readout coefficients are continuous on the contour and the current
  projection is linear: `cp = (2πi)^{−d} ∮⋯∮ F(z) cv_0(z) dz` coefficientwise.

Nonnegativity of `μ` and `ν` is not a field: it is the separate hypothesis `hμ`, `hν` of the
theorems (the fields `μ_nonneg`, `ν_nonneg` of `RegressionRun`).

## Main results

* `slot_estimate` (discharges `hprod`): `‖(z_i − q_i) v_i − v_{i+1}‖_{1,ν} ≤ slotErr` on the
  contour (the product estimate with `f = R_i`, `g = z_i − y_i`, `k = R_{i+1}`, the fine
  projection on `y_i`).
* `clip_current`, `clip_pulled` (discharge `hβ`, `hq`): the clipping estimate for `p` and for
  `q_k` (accuracies `√d δ`, `√d δ'` after the pull).
* `l2_projReadout_le_nu` (discharges `hV`), `continuousOn_projReadout` (`hcont`),
  `fit_eq_iterRect` (`hp`).
* `nonlin_step`: `‖F(C(q)) − p‖_{2,ν} ≤ kappaStep d m M δ δ' B B' εG`, where
  `kappaStep = √(2 nonlinConst d · (slotErr + √(clipBound(√d δ, √d δ')) · readoutBound))
    + √(clipBound(δ, δ'))`.
* `nonlin_of_inputs`: the field `nonlin` of `RegressionRun`, `∀ t < H, …`, from `StepInputs` at
  every time `t < H`; `gram_of_inputs`: the fields `gram_cur`, `gram_pull` follow as well.

Under the paper's parameter relations `kappaStep ≤ kappaConst d · δ^{1/4}` (`Scaling.lean`); the
structure `StepInputs` is inhabited with `κ = 0` by exact information (`Consistency.lean`).

## Deviations

* One piece (see `Estimate.lean`).
* The paper's `C √δ`, `C δ^{1/4}` are replaced by the explicit `kappaStep`; the fine precision
  `δ'` is a separate parameter (`Scaling.lean` assumes `B √d δ' ≤ δ`; the `√d` comes from the
  pushforward).
* The pulled accuracies `√d δ` are derived from `push` and the accuracy at time `t + 1`.
* Projections are given by coefficient vectors; that they are projections is never used, only
  their accuracies (`forecast_*`, `fine_*`), coefficient bounds (`coeff_*`) and the linearity of
  the current projection (`lin_p`, stated coefficientwise).
* `s = √(Y(2 − Y))` is defined from the true angle; on live rows `Y = F(y)` and it is the paper's
  analytic readout `√(F(y)(2 − F(y)))`.  The recursion `Y = F(y)` itself is not used here (it is
  what makes `lin_p` compatible with `forecast_p` and `forecast_v`).  The field `Y` of one step is
  not tied to the field `Y` of the next; the paper justifies `forecast_s`, `forecast_s'` and
  `lin_p` only on live records where `Y = F(y)`, so a discharge of `StepInputs` from the paper's
  forecast estimate must supply that recursion (`trueGibbs` in `Main.lean`, `seedGibbs` in
  `Seeds/Records.lean`).
* Constants: the contour bound `‖z_i‖ ≤ 3`, the bound `|z_i − y_i| ≤ 5`, `|R_i| ≤ (8d)^d`.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CriticalCounting.Product

open Complex Finset Set CriticalCounting.Nonlinear

variable {Ω ι : Type*} [Fintype Ω] [Fintype ι]

/-! ### The list of tests of one step -/

/-- Index of the list: the literal `1`, current tests, pulled next tests. -/
abbrev StepIdx (d : ℕ) (ι : Type*) := Option (ι ⊕ (Fin d × ι))

/-- The list of tests on a piece at time `t`: `1`, `φ_a`, and `φ'_b` pulled through slot `k`. -/
def stepList {d : ℕ} (pull : Ω → Fin d → Option Ω) (φ φ' : ι → Ω → ℝ) : StepIdx d ι → Ω → ℝ
  | none => fun _ => 1
  | some (Sum.inl a) => φ a
  | some (Sum.inr kb) => pullFn pull (φ' kb.2) kb.1

/-- Coefficient vector of a constant (the literal `1`). -/
def embOne {R : Type*} [Zero R] {d : ℕ} (z : R) : StepIdx d ι → R
  | none => z
  | some _ => 0

/-- Coefficient vector of a current combination. -/
def embCur {R : Type*} [Zero R] {d : ℕ} (c : ι → R) : StepIdx d ι → R
  | none => 0
  | some (Sum.inl a) => c a
  | some (Sum.inr _) => 0

/-- Coefficient vector of a next-time combination pulled through slot `k`. -/
def embPull {R : Type*} [Zero R] {d : ℕ} (k : Fin d) (c : ι → R) : StepIdx d ι → R
  | none => 0
  | some (Sum.inl _) => 0
  | some (Sum.inr kb) => if kb.1 = k then c kb.2 else 0

section List

variable {d : ℕ} (pull : Ω → Fin d → Option Ω) (φ φ' : ι → Ω → ℝ)

lemma abs_stepList_le (hφ : ∀ a ω, |φ a ω| ≤ 1) (hφ' : ∀ a ω, |φ' a ω| ≤ 1)
    (A : StepIdx d ι) (ω : Ω) : |stepList pull φ φ' A ω| ≤ 1 := by
  rcases A with _ | a | ⟨k, b⟩
  · simp [stepList]
  · exact hφ a ω
  · simp only [stepList, pullFn]
    rcases pull ω k with _ | ω'
    · simp
    · exact hφ' b ω'

lemma fit_embCur (c : ι → ℝ) (ω : Ω) :
    fit (stepList pull φ φ') (embCur (d := d) c) ω = fit φ c ω := by
  simp [fit, Fintype.sum_option, Fintype.sum_sum_type, embCur, stepList]

lemma fit_embPull (k : Fin d) (c : ι → ℝ) (ω : Ω) :
    fit (stepList pull φ φ') (embPull k c) ω = pullFn pull (fit φ' c) k ω := by
  rw [pullFn_fit]
  simp only [fit, Fintype.sum_option, Fintype.sum_sum_type, embPull, stepList, zero_mul,
    Finset.sum_const_zero, zero_add, Fintype.sum_prod_type_right, ite_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_ite_eq']
  simp

lemma cfit_embCur (c : ι → ℂ) (ω : Ω) :
    cfit (stepList pull φ φ') (embCur (d := d) c) ω = cfit φ c ω := by
  simp [cfit, Fintype.sum_option, Fintype.sum_sum_type, embCur, stepList]

lemma cfit_embOne (z : ℂ) (ω : Ω) : cfit (stepList pull φ φ') (embOne z) ω = z := by
  simp [cfit, Fintype.sum_option, embOne, stepList]

end List

lemma sum_abs_embCur {d : ℕ} (c : ι → ℝ) : ∑ A, |embCur (d := d) c A| = ∑ a, |c a| := by
  simp [Fintype.sum_option, Fintype.sum_sum_type, embCur]

lemma sum_abs_embPull {d : ℕ} (k : Fin d) (c : ι → ℝ) : ∑ A, |embPull k c A| = ∑ b, |c b| := by
  simp only [Fintype.sum_option, Fintype.sum_sum_type, embPull, abs_zero, Finset.sum_const_zero,
    zero_add, Fintype.sum_prod_type_right, apply_ite (fun x : ℝ => |x|)]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_ite_eq']
  simp

lemma cl1_embCur {d : ℕ} (c : ι → ℂ) : cl1 (embCur (d := d) c) = cl1 c := by
  simp [cl1, Fintype.sum_option, Fintype.sum_sum_type, embCur]

lemma cl1_embOne {d : ℕ} (z : ℂ) : cl1 (embOne (ι := ι) (d := d) z) = ‖z‖ := by
  simp [cl1, Fintype.sum_option, embOne]

lemma cl1_ofReal_embPull {d : ℕ} (k : Fin d) (c : ι → ℝ) :
    cl1 (fun A => ((embPull k c A : ℝ) : ℂ)) = ∑ b, |c b| := by
  rw [cl1_ofReal, sum_abs_embPull]

/-! ### Gram matching of the list gives the Gram hypotheses of `RegressionRun` -/

lemma gram_cur_of_list {d : ℕ} {μ ν : Ω → ℝ} {pull : Ω → Fin d → Option Ω} {φ φ' : ι → Ω → ℝ}
    {εG : ℝ}
    (h : ∀ A B, |gram μ (pairList (stepList pull φ φ')) A B
      - gram ν (pairList (stepList pull φ φ')) A B| ≤ εG) (a b : ι) :
    |gram μ φ a b - gram ν φ a b| ≤ εG :=
  h (Sum.inl (some (Sum.inl a))) (Sum.inl (some (Sum.inl b)))

lemma gram_pull_of_list {d : ℕ} (hd : 0 < d) {μ ν : Ω → ℝ} {pull : Ω → Fin d → Option Ω}
    {φ φ' : ι → Ω → ℝ} {εG : ℝ}
    (h : ∀ A B, |gram μ (pairList (stepList pull φ φ')) A B
      - gram ν (pairList (stepList pull φ φ')) A B| ≤ εG) (a b : ι) :
    |pullGram ν pull φ' a b - pullGram μ pull φ' a b| ≤ εG := by
  have hk : ∀ k : Fin d, |∑ ω, ν ω * (pullFn pull (φ' a) k ω * pullFn pull (φ' b) k ω)
      - ∑ ω, μ ω * (pullFn pull (φ' a) k ω * pullFn pull (φ' b) k ω)| ≤ εG := fun k => by
    rw [abs_sub_comm]
    exact h (Sum.inl (some (Sum.inr (k, a)))) (Sum.inl (some (Sum.inr (k, b))))
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  unfold pullGram
  rw [← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos hd', div_le_iff₀ hd']
  calc |∑ k, (∑ ω, ν ω * (pullFn pull (φ' a) k ω * pullFn pull (φ' b) k ω)
        - ∑ ω, μ ω * (pullFn pull (φ' a) k ω * pullFn pull (φ' b) k ω))|
      ≤ ∑ _k : Fin d, εG := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => hk k)
    _ = εG * d := by simp [mul_comm]

/-! ### Angles, readouts and pulls -/

/-- The readout `s = √(Y(2 − Y))` (the paper's `√(F(y)(2 − F(y)))` on live rows). -/
def sAng (Y : Ω → ℝ) (ω : Ω) : ℝ := Real.sqrt (Y ω * (2 - Y ω))

/-- The next angles `y_j = Y ∘ pull_j` (zero on failure). -/
def childAng {d : ℕ} (pull : Ω → Fin d → Option Ω) (Y : Ω → ℝ) (ω : Ω) (j : Fin d) : ℝ :=
  pullFn pull Y j ω

omit [Fintype Ω] in
lemma sAng_sq_add {Y : Ω → ℝ} {ω : Ω} (h : Y ω ∈ Icc (0 : ℝ) 2) :
    sAng Y ω ^ 2 + Y ω ^ 2 = 2 * Y ω := by
  unfold sAng
  rw [Real.sq_sqrt (mul_nonneg h.1 (by linarith [h.2]))]
  ring

omit [Fintype Ω] in
lemma abs_sAng_le (Y : Ω → ℝ) (ω : Ω) : |sAng Y ω| ≤ 1 := by
  unfold sAng
  rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_one]
  nlinarith [sq_nonneg (Y ω - 1)]

omit [Fintype Ω] in
lemma pull_sAng_sq_add {d : ℕ} (pull : Ω → Fin d → Option Ω) {Y : Ω → ℝ}
    (hY : ∀ ω, Y ω ∈ Icc (0 : ℝ) 2) (k : Fin d) (ω : Ω) :
    pullFn pull (sAng Y) k ω ^ 2 + pullFn pull Y k ω ^ 2 = 2 * pullFn pull Y k ω := by
  unfold pullFn
  rcases pull ω k with _ | ω'
  · simp
  · exact sAng_sq_add (hY ω')

omit [Fintype Ω] in
lemma abs_pull_sAng_le {d : ℕ} (pull : Ω → Fin d → Option Ω) (Y : Ω → ℝ) (k : Fin d)
    (ω : Ω) : |pullFn pull (sAng Y) k ω| ≤ 1 := by
  unfold pullFn
  rcases pull ω k with _ | ω'
  · simp
  · exact abs_sAng_le Y ω'

omit [Fintype Ω] in
lemma abs_le_two_of_mem {x : ℝ} (h : x ∈ Icc (0 : ℝ) 2) : |x| ≤ 2 := by
  rw [abs_le]; constructor <;> linarith [h.1, h.2]

/-- "Pulls of next-time estimates cost at most `√d` in true norm by the exact pushforward." -/
lemma wnorm_pullFn_sub_le {d : ℕ} (hd : 0 < d) {μ μ' : Ω → ℝ} {pull : Ω → Fin d → Option Ω}
    (push : ∀ f : Ω → ℝ, pullSq μ pull f = wnorm μ' f ^ 2) (f g : Ω → ℝ) (k : Fin d) :
    wnorm μ (fun ω => pullFn pull f k ω - pullFn pull g k ω)
      ≤ Real.sqrt d * wnorm μ' (fun ω => f ω - g ω) := by
  set h : Ω → ℝ := fun ω => f ω - g ω
  have e : (fun ω => pullFn pull f k ω - pullFn pull g k ω) = pullFn pull h k := by
    funext ω; exact (pullFn_sub pull f g k ω).symm
  rw [e]
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hsum : ∑ k', wnorm μ (pullFn pull h k') ^ 2 = d * wnorm μ' h ^ 2 := by
    have := push h
    unfold pullSq at this
    rw [div_eq_iff hd'.ne'] at this
    linarith
  have h1 : wnorm μ (pullFn pull h k) ^ 2 ≤ d * wnorm μ' h ^ 2 := by
    rw [← hsum]
    exact Finset.single_le_sum (f := fun k' => wnorm μ (pullFn pull h k') ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ k)
  rw [← Real.sqrt_sq (wnorm_nonneg μ _), ← Real.sqrt_sq (wnorm_nonneg μ' h), ← Real.sqrt_mul hd'.le]
  exact Real.sqrt_le_sqrt h1

/-- Points of the contour product have coordinates of norm at most `3`. -/
lemma norm_le_three_of_bdry {d : ℕ} (hd : 2 ≤ d) {x : Fin d → ℂ}
    (hx : x ∈ bdryPi (corner0 d) (corner1 d) d) (j : Fin d) : ‖x j‖ ≤ 3 := by
  have h := rectBdry_subset (hx j (Set.mem_univ j))
  rw [mem_reProdIm] at h
  have hη := etaD_pos hd
  have hη' := etaD_le hd
  obtain ⟨h1, h2⟩ := h
  simp only [corner0, corner1] at h1 h2
  rw [Set.uIcc_of_le (by linarith), Set.mem_Icc] at h1 h2
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have hr : |(x j).re| ≤ 2 + etaD d / 2 := by rw [abs_le]; constructor <;> linarith
  have hi : |(x j).im| ≤ etaD d / 2 := by rw [abs_le]; constructor <;> linarith
  linarith

/-! ### The step inputs -/

/-- The projected contour readouts `v_i(z) = v_{R_i(z, ·)}` for `i < d` and `v_d = 1`. -/
def projReadout (d : ℕ) (φ : ι → Ω → ℝ) (cv : ℕ → (Fin d → ℂ) → ι → ℂ) :
    ℕ → (Fin d → ℂ) → Ω → ℂ :=
  fun i x ω => if i < d then cfit φ (cv i x) ω else 1

/-- The primitive inputs of §2 at one time step (`μ = μ_t`, `μ' = μ_{t+1}`, `ν = ν_t`, current
tests `φ`, next tests `φ'`, forecast coefficients `cp` (time `t`) and `cg` (time `t + 1`)). -/
structure StepInputs (d : ℕ) (μ μ' ν : Ω → ℝ) (pull : Ω → Fin d → Option Ω)
    (φ φ' : ι → Ω → ℝ) (cp cg : ι → ℝ) (δ δ' B B' εG m M : ℝ) where
  /-- the true angle on records (`Y_t` on time-`t` records, `Y_{t+1}` on time-`(t+1)` ones) -/
  Y : Ω → ℝ
  /-- angles lie in `[0, 2]` -/
  Y_mem : ∀ ω, Y ω ∈ Icc (0 : ℝ) 2
  /-- the exact pushforward of the live law through the slots -/
  push : ∀ f : Ω → ℝ, pullSq μ pull f = wnorm μ' f ^ 2
  /-- base tests are indicators -/
  test_cur : ∀ a ω, |φ a ω| ≤ 1
  test_next : ∀ a ω, |φ' a ω| ≤ 1
  /-- coarse projections of the readout `s = √(Y(2 − Y))` at times `t` and `t + 1` -/
  cs : ι → ℝ
  cs' : ι → ℝ
  /-- coefficients of the projected contour readouts `v_i(z) = v_{R_i(z, y)}`, `i < d` -/
  cv : ℕ → (Fin d → ℂ) → ι → ℂ
  /-- finer projections (precision `L′`) of `Y` and `s` at times `t` and `t + 1` -/
  cwY : ι → ℝ
  cws : ι → ℝ
  cwY' : ι → ℝ
  cws' : ι → ℝ
  /-- forecast estimate, coarse precision `δ` -/
  forecast_p : wnorm μ (fun ω => fit φ cp ω - Y ω) ≤ δ
  forecast_s : wnorm μ (fun ω => fit φ cs ω - sAng Y ω) ≤ δ
  forecast_g : wnorm μ' (fun ω => fit φ' cg ω - Y ω) ≤ δ
  forecast_s' : wnorm μ' (fun ω => fit φ' cs' ω - sAng Y ω) ≤ δ
  forecast_v : ∀ x ∈ bdryPi (corner0 d) (corner1 d) d, ∀ i < d,
    l2 μ (fun ω => cfit φ (cv i x) ω - exactReadout (childAng pull Y) i x ω) ≤ δ
  /-- forecast estimate, fine precision `δ'` -/
  fine_Y : wnorm μ (fun ω => fit φ cwY ω - Y ω) ≤ δ'
  fine_s : wnorm μ (fun ω => fit φ cws ω - sAng Y ω) ≤ δ'
  fine_Y' : wnorm μ' (fun ω => fit φ' cwY' ω - Y ω) ≤ δ'
  fine_s' : wnorm μ' (fun ω => fit φ' cws' ω - sAng Y ω) ≤ δ'
  /-- `ℓ¹` coefficient bounds: coarse `B ≥ 1`, fine `B'` -/
  coeff_p : ∑ a, |cp a| ≤ B
  coeff_g : ∑ a, |cg a| ≤ B
  coeff_s : ∑ a, |cs a| ≤ B
  coeff_s' : ∑ a, |cs' a| ≤ B
  coeff_v : ∀ x ∈ bdryPi (corner0 d) (corner1 d) d, ∀ i < d, cl1 (cv i x) ≤ B
  one_le_B : 1 ≤ B
  coeff_wY : ∑ a, |cwY a| ≤ B'
  coeff_ws : ∑ a, |cws a| ≤ B'
  coeff_wY' : ∑ a, |cwY' a| ≤ B'
  coeff_ws' : ∑ a, |cws' a| ≤ B'
  /-- masses -/
  mass_ν : ∑ ω, ν ω ≤ m
  mass_μ : ∑ ω, μ ω ≤ M
  /-- Gram matching of the list (`1`, current tests, pulled next tests) and its pair products -/
  gram_list : ∀ A A', |gram μ (pairList (stepList pull φ φ')) A A'
    - gram ν (pairList (stepList pull φ φ')) A A'| ≤ εG
  /-- the projected readouts depend continuously on the contour point -/
  cont_v : ∀ a, ContinuousOn (fun x => cv 0 x a) (bdryPi (corner0 d) (corner1 d) d)
  /-- linearity of the current projection: `p = (2πi)^{−d} ∮⋯∮ F(z) v_0(z) dz` -/
  lin_p : ∀ a, (cp a : ℂ) = ((2 * Real.pi * I) ^ d)⁻¹ *
    iterRect (corner0 d) (corner1 d) d (fun x => angFc (lamC d) x * cv 0 x a)

/-- The explicit slot error. -/
def slotErr (d : ℕ) (m M δ δ' B B' εG : ℝ) : ℝ :=
  Real.sqrt m * (B * (Real.sqrt d * δ') + 5 * δ + δ + (B * (3 + B') + B) * Real.sqrt εG)
    + ((8 * (d : ℝ)) ^ d * Real.sqrt M + δ + B * Real.sqrt εG)
      * (Real.sqrt d * δ' + Real.sqrt d * δ + (B + B') * Real.sqrt εG)

/-- The bound on the empirical `L²` norm of the projected readouts. -/
def readoutBound (d : ℕ) (M δ B εG : ℝ) : ℝ :=
  (8 * (d : ℝ)) ^ d * Real.sqrt M + δ + B * Real.sqrt εG

/-- The explicit `κ` of the empirical nonlinear identity. -/
def kappaStep (d : ℕ) (m M δ δ' B B' εG : ℝ) : ℝ :=
  Real.sqrt (2 * (nonlinConst d * (slotErr d m M δ δ' B B' εG
      + Real.sqrt (clipBound m M (Real.sqrt d * δ) (Real.sqrt d * δ') B B' εG)
        * readoutBound d M δ B εG)))
    + Real.sqrt (clipBound m M δ δ' B B' εG)

namespace StepInputs

variable {d : ℕ} {μ μ' ν : Ω → ℝ} {pull : Ω → Fin d → Option Ω} {φ φ' : ι → Ω → ℝ}
  {cp cg : ι → ℝ} {δ δ' B B' εG m M : ℝ}
  (inp : StepInputs d μ μ' ν pull φ φ' cp cg δ δ' B B' εG m M)

include inp

lemma δ_nonneg : 0 ≤ δ := (wnorm_nonneg _ _).trans inp.forecast_p

lemma B_nonneg : 0 ≤ B := le_trans zero_le_one inp.one_le_B

lemma childAng_mem (ω : Ω) (j : Fin d) : childAng pull inp.Y ω j ∈ Icc (0 : ℝ) 2 :=
  pullFn_mem pull inp.Y_mem j ω

lemma gram_tests : ∀ A A', |gram μ (stepList pull φ φ') A A' - gram ν (stepList pull φ φ') A A'|
    ≤ εG :=
  gram_of_pairList _ inp.gram_list

/-- `v_i = cfit` on the list, for every `i ≤ d` (`v_d` is the literal `1`). -/
def repCoeff (i : ℕ) (x : Fin d → ℂ) : StepIdx d ι → ℂ :=
  if i < d then embCur (inp.cv i x) else embOne 1

lemma projReadout_eq_cfit (i : ℕ) (x : Fin d → ℂ) (ω : Ω) :
    projReadout d φ inp.cv i x ω = cfit (stepList pull φ φ') (inp.repCoeff i x) ω := by
  unfold projReadout repCoeff
  split_ifs
  · rw [cfit_embCur]
  · rw [cfit_embOne]

lemma cl1_repCoeff_le {x : Fin d → ℂ} (hx : x ∈ bdryPi (corner0 d) (corner1 d) d) (i : ℕ) :
    cl1 (inp.repCoeff i x) ≤ B := by
  unfold repCoeff
  split_ifs with h
  · rw [cl1_embCur]; exact inp.coeff_v x hx i h
  · rw [cl1_embOne, norm_one]; exact inp.one_le_B

lemma forecast_v' {x : Fin d → ℂ} (hx : x ∈ bdryPi (corner0 d) (corner1 d) d) {i : ℕ}
    (hi : i ≤ d) :
    l2 μ (fun ω => projReadout d φ inp.cv i x ω - exactReadout (childAng pull inp.Y) i x ω) ≤ δ := by
  rcases Nat.lt_or_ge i d with h | h
  · simp only [projReadout, if_pos h]
    exact inp.forecast_v x hx i h
  · have : i = d := le_antisymm hi h
    subst this
    simp only [projReadout, lt_irrefl, if_false, exactReadout_last, sub_self]
    simp only [l2, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      Finset.sum_const_zero, Real.sqrt_zero]
    exact inp.δ_nonneg

/-- `‖v_i‖_{2,μ} ≤ (8d)^d √M + δ`. -/
lemma l2_projReadout_le (hd : 2 ≤ d) (hμ : ∀ ω, 0 ≤ μ ω) {x : Fin d → ℂ}
    (hx : x ∈ bdryPi (corner0 d) (corner1 d) d) {i : ℕ} (hi : i ≤ d) :
    l2 μ (projReadout d φ inp.cv i x) ≤ (8 * (d : ℝ)) ^ d * Real.sqrt M + δ := by
  have h1 : l2 μ (projReadout d φ inp.cv i x)
      ≤ l2 μ (fun ω => projReadout d φ inp.cv i x ω - exactReadout (childAng pull inp.Y) i x ω)
        + l2 μ (exactReadout (childAng pull inp.Y) i x) := by
    have := l2_sub_le hμ (projReadout d φ inp.cv i x) (exactReadout (childAng pull inp.Y) i x)
      (fun _ => 0)
    simpa using this
  have h2 : l2 μ (exactReadout (childAng pull inp.Y) i x)
      ≤ (8 * (d : ℝ)) ^ d * Real.sqrt (∑ ω, μ ω) :=
    l2_le_of_bound hμ (by positivity) fun ω _ =>
      norm_exactReadout_le hd _ (fun ω j => inp.childAng_mem ω j) hx i ω
  have h3 := inp.forecast_v' hx hi
  have h4 : (8 * (d : ℝ)) ^ d * Real.sqrt (∑ ω, μ ω) ≤ (8 * (d : ℝ)) ^ d * Real.sqrt M :=
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt inp.mass_μ) (by positivity)
  linarith

/-- The readouts have bounded empirical `L²` norm (hypothesis `hV` of `nonlin_of_contour`). -/
lemma l2_projReadout_le_nu (hd : 2 ≤ d) (hμ : ∀ ω, 0 ≤ μ ω) (hν : ∀ ω, 0 ≤ ν ω)
    {x : Fin d → ℂ} (hx : x ∈ bdryPi (corner0 d) (corner1 d) d) {i : ℕ} (hi : i ≤ d) :
    l2 ν (projReadout d φ inp.cv i x) ≤ readoutBound d M δ B εG := by
  have e : projReadout d φ inp.cv i x = cfit (stepList pull φ φ') (inp.repCoeff i x) :=
    funext (inp.projReadout_eq_cfit i x)
  have h := l2_cfit_le_of_gram hμ hν (stepList pull φ φ') inp.gram_tests (inp.repCoeff i x)
  rw [← e] at h
  have h1 := inp.l2_projReadout_le hd hμ hx hi
  have h2 := mul_le_mul_of_nonneg_right (inp.cl1_repCoeff_le hx i) (Real.sqrt_nonneg εG)
  unfold readoutBound
  linarith

/-- **The slot estimate** ("the product estimate ... implies
`‖(z_i − q_i) v_i − v_{i+1}‖_{1,ν}` small"; before clipping `q_i`). -/
theorem slot_estimate (hd : 2 ≤ d) (hμ : ∀ ω, 0 ≤ μ ω) (hν : ∀ ω, 0 ≤ ν ω)
    {x : Fin d → ℂ} (hx : x ∈ bdryPi (corner0 d) (corner1 d) d) {i : ℕ} (hi : i < d) :
    l1 ν (fun ω => (x ⟨i, hi⟩ - (pullFn pull (fit φ' cg) ⟨i, hi⟩ ω : ℂ))
        * projReadout d φ inp.cv i x ω - projReadout d φ inp.cv (i + 1) x ω)
      ≤ slotErr d m M δ δ' B B' εG := by
  set k : Fin d := ⟨i, hi⟩ with hk
  set ζ : ℂ := x k with hζ
  set c := childAng pull inp.Y with hc
  have hd0 : 0 < d := by omega
  have hψ := abs_stepList_le pull φ φ' inp.test_cur inp.test_next
  have hζ3 : ‖ζ‖ ≤ 3 := norm_le_three_of_bdry hd hx k
  have hPE := product_estimate (J := Unit) hμ hν (stepList pull φ φ') inp.gram_list inp.mass_ν
    (f := fun _ ω => exactReadout c i x ω)
    (g := fun _ ω => ζ - (c ω k : ℂ))
    (k := fun ω => exactReadout c (i + 1) x ω)
    (hident := fun ω _ => by
      have h := exactReadout_slot hd c (fun ω j => inp.childAng_mem ω j) hx hi ω
      simp only [Finset.univ_unique, Finset.sum_singleton]
      linear_combination h)
    (vf := fun _ => projReadout d φ inp.cv i x)
    (vg := fun _ ω => ζ - (pullFn pull (fit φ' cg) k ω : ℂ))
    (wg := fun _ ω => ζ - (pullFn pull (fit φ' inp.cwY') k ω : ℂ))
    (vk := projReadout d φ inp.cv (i + 1) x)
    (cf := fun _ => inp.repCoeff i x)
    (cg := fun _ A => embOne ζ A - ((embPull k cg A : ℝ) : ℂ))
    (cw := fun _ A => embOne ζ A - ((embPull k inp.cwY' A : ℝ) : ℂ))
    (ck := inp.repCoeff (i + 1) x)
    (hvf_rep := fun _ ω => inp.projReadout_eq_cfit i x ω)
    (hvg_rep := fun _ ω => by
      rw [cfit_sub, cfit_embOne, cfit_ofReal, fit_embPull])
    (hwg_rep := fun _ ω => by
      rw [cfit_sub, cfit_embOne, cfit_ofReal, fit_embPull])
    (hvk_rep := fun ω => inp.projReadout_eq_cfit (i + 1) x ω)
    (δf := fun _ => δ) (δg := fun _ => Real.sqrt d * δ) (δw := fun _ => Real.sqrt d * δ')
    (S := fun _ => B) (G := fun _ => 5) (V := fun _ => (8 * (d : ℝ)) ^ d * Real.sqrt M + δ)
    (Bf := fun _ => B) (Bw := fun _ => 3 + B') (Bd := fun _ => B + B') (δk := δ) (Bk := B)
    (hvf := fun _ => inp.forecast_v' hx hi.le)
    (hvg := fun _ => by
      have e : (fun ω => (ζ - (pullFn pull (fit φ' cg) k ω : ℂ)) - (ζ - (c ω k : ℂ)))
          = fun ω => ((pullFn pull inp.Y k ω - pullFn pull (fit φ' cg) k ω : ℝ) : ℂ) := by
        funext ω; simp only [hc, childAng]; push_cast; ring
      rw [e, l2_ofReal, wnorm_comm]
      exact (wnorm_pullFn_sub_le hd0 inp.push _ _ k).trans
        (mul_le_mul_of_nonneg_left inp.forecast_g (Real.sqrt_nonneg _)))
    (hwg := fun _ => by
      have e : (fun ω => (ζ - (pullFn pull (fit φ' inp.cwY') k ω : ℂ)) - (ζ - (c ω k : ℂ)))
          = fun ω => ((pullFn pull inp.Y k ω - pullFn pull (fit φ' inp.cwY') k ω : ℝ) : ℂ) := by
        funext ω; simp only [hc, childAng]; push_cast; ring
      rw [e, l2_ofReal, wnorm_comm]
      exact (wnorm_pullFn_sub_le hd0 inp.push _ _ k).trans
        (mul_le_mul_of_nonneg_left inp.fine_Y' (Real.sqrt_nonneg _)))
    (hvk := inp.forecast_v' hx hi)
    (hS := fun _ => inp.B_nonneg)
    (hsup := fun _ ω _ => by
      rw [inp.projReadout_eq_cfit]
      exact (norm_cfit_le hψ _ ω).trans (inp.cl1_repCoeff_le hx i))
    (hG := fun _ => by norm_num)
    (hgb := fun _ ω _ => by
      have hy := abs_le_two_of_mem (inp.childAng_mem ω k)
      refine (norm_sub_le _ _).trans ?_
      rw [Complex.norm_real, Real.norm_eq_abs]
      linarith)
    (hV := fun _ => inp.l2_projReadout_le hd hμ hx hi.le)
    (hBf := fun _ => inp.cl1_repCoeff_le hx i)
    (hBw := fun _ => by
      refine (cl1_sub_le _ _).trans ?_
      rw [cl1_embOne, cl1_ofReal_embPull]
      linarith [inp.coeff_wY'])
    (hBd := fun _ => by
      have e : (fun A => (embOne ζ A - ((embPull k cg A : ℝ) : ℂ))
          - (embOne ζ A - ((embPull k inp.cwY' A : ℝ) : ℂ)))
          = fun A => ((embPull k inp.cwY' A : ℝ) : ℂ) - ((embPull k cg A : ℝ) : ℂ) := by
        funext A; ring
      simp only [e]
      refine (cl1_sub_le _ _).trans ?_
      rw [cl1_ofReal_embPull, cl1_ofReal_embPull]
      linarith [inp.coeff_wY', inp.coeff_g])
    (hBk := inp.cl1_repCoeff_le hx (i + 1))
  have hL : (fun ω => (x ⟨i, hi⟩ - (pullFn pull (fit φ' cg) ⟨i, hi⟩ ω : ℂ))
        * projReadout d φ inp.cv i x ω - projReadout d φ inp.cv (i + 1) x ω)
      = fun ω => ∑ _j : Unit, projReadout d φ inp.cv i x ω
          * (ζ - (pullFn pull (fit φ' cg) k ω : ℂ)) - projReadout d φ inp.cv (i + 1) x ω := by
    funext ω
    simp only [Finset.univ_unique, Finset.sum_singleton]
    ring
  rw [hL]
  refine hPE.trans (le_of_eq ?_)
  simp only [Finset.univ_unique, Finset.sum_singleton, slotErr]

/-- The clipping bound for the current forecast (hypothesis `hβ` of `nonlin_of_contour`). -/
theorem clip_current (hμ : ∀ ω, 0 ≤ μ ω) (hν : ∀ ω, 0 ≤ ν ω) :
    wnorm ν (fun ω => fit φ cp ω - clip02 (fit φ cp ω))
      ≤ Real.sqrt (clipBound m M δ δ' B B' εG) :=
  clip_estimate hμ hν (stepList pull φ φ') (abs_stepList_le pull φ φ' inp.test_cur inp.test_next)
    inp.gram_list inp.mass_ν inp.mass_μ inp.Y (sAng inp.Y)
    (fun ω _ => abs_le_two_of_mem (inp.Y_mem ω)) (fun ω _ => abs_sAng_le inp.Y ω)
    (fun ω _ => sAng_sq_add (inp.Y_mem ω))
    (fit φ cp) (fit φ inp.cs) (fit φ inp.cwY) (fit φ inp.cws)
    (embCur cp) (embCur inp.cs) (embCur inp.cwY) (embCur inp.cws)
    (fun ω => (fit_embCur pull φ φ' cp ω).symm) (fun ω => (fit_embCur pull φ φ' inp.cs ω).symm)
    (fun ω => (fit_embCur pull φ φ' inp.cwY ω).symm) (fun ω => (fit_embCur pull φ φ' inp.cws ω).symm)
    inp.forecast_p inp.forecast_s inp.fine_Y inp.fine_s
    (by rw [sum_abs_embCur]; exact inp.coeff_p) (by rw [sum_abs_embCur]; exact inp.coeff_s)
    (by rw [sum_abs_embCur]; exact inp.coeff_wY) (by rw [sum_abs_embCur]; exact inp.coeff_ws)

/-- The clipping bound for the pulled forecast `q_k` (hypothesis `hq` of `nonlin_of_contour`;
"the pulled version gives the same bound for `q_i`", with accuracies `√d δ`, `√d δ'`). -/
theorem clip_pulled (hd : 2 ≤ d) (hμ : ∀ ω, 0 ≤ μ ω) (hν : ∀ ω, 0 ≤ ν ω) (k : Fin d) :
    wnorm ν (fun ω => pullFn pull (fit φ' cg) k ω - clip02 (pullFn pull (fit φ' cg) k ω))
      ≤ Real.sqrt (clipBound m M (Real.sqrt d * δ) (Real.sqrt d * δ') B B' εG) := by
  have hd0 : 0 < d := by omega
  have hpull : ∀ (c : ι → ℝ) {ε : ℝ}, wnorm μ' (fun ω => fit φ' c ω - inp.Y ω) ≤ ε →
      wnorm μ (fun ω => pullFn pull (fit φ' c) k ω - pullFn pull inp.Y k ω) ≤ Real.sqrt d * ε :=
    fun c ε h => (wnorm_pullFn_sub_le hd0 inp.push _ _ k).trans
      (mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _))
  have hpulls : ∀ (c : ι → ℝ) {ε : ℝ}, wnorm μ' (fun ω => fit φ' c ω - sAng inp.Y ω) ≤ ε →
      wnorm μ (fun ω => pullFn pull (fit φ' c) k ω - pullFn pull (sAng inp.Y) k ω)
        ≤ Real.sqrt d * ε :=
    fun c ε h => (wnorm_pullFn_sub_le hd0 inp.push _ _ k).trans
      (mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _))
  exact clip_estimate hμ hν (stepList pull φ φ') (abs_stepList_le pull φ φ' inp.test_cur inp.test_next)
    inp.gram_list inp.mass_ν inp.mass_μ (fun ω => pullFn pull inp.Y k ω)
    (fun ω => pullFn pull (sAng inp.Y) k ω)
    (fun ω _ => abs_le_two_of_mem (pullFn_mem pull inp.Y_mem k ω))
    (fun ω _ => abs_pull_sAng_le pull inp.Y k ω)
    (fun ω _ => pull_sAng_sq_add pull inp.Y_mem k ω)
    (fun ω => pullFn pull (fit φ' cg) k ω) (fun ω => pullFn pull (fit φ' inp.cs') k ω)
    (fun ω => pullFn pull (fit φ' inp.cwY') k ω) (fun ω => pullFn pull (fit φ' inp.cws') k ω)
    (embPull k cg) (embPull k inp.cs') (embPull k inp.cwY') (embPull k inp.cws')
    (fun ω => (fit_embPull pull φ φ' k cg ω).symm)
    (fun ω => (fit_embPull pull φ φ' k inp.cs' ω).symm)
    (fun ω => (fit_embPull pull φ φ' k inp.cwY' ω).symm)
    (fun ω => (fit_embPull pull φ φ' k inp.cws' ω).symm)
    (hpull cg inp.forecast_g) (hpulls inp.cs' inp.forecast_s') (hpull inp.cwY' inp.fine_Y')
    (hpulls inp.cws' inp.fine_s')
    (by rw [sum_abs_embPull]; exact inp.coeff_g) (by rw [sum_abs_embPull]; exact inp.coeff_s')
    (by rw [sum_abs_embPull]; exact inp.coeff_wY') (by rw [sum_abs_embPull]; exact inp.coeff_ws')

/-- Continuity of `z ↦ v_0(z, ω)` on the contour product. -/
lemma continuousOn_projReadout (hd : 2 ≤ d) (ω : Ω) :
    ContinuousOn (fun x => projReadout d φ inp.cv 0 x ω) (bdryPi (corner0 d) (corner1 d) d) := by
  have h0 : 0 < d := by omega
  simp only [projReadout, if_pos h0, cfit]
  exact continuousOn_finsetSum _ fun a _ => (inp.cont_v a).mul continuousOn_const

/-- Linearity of the current projection: `p(ω) = (2πi)^{−d} ∮⋯∮ F(z) v_0(z, ω) dz`. -/
lemma fit_eq_iterRect (hd : 2 ≤ d) (ω : Ω) :
    (fit φ cp ω : ℂ) = ((2 * Real.pi * I) ^ d)⁻¹ *
      iterRect (corner0 d) (corner1 d) d (fun x => angFc (lamC d) x * projReadout d φ inp.cv 0 x ω) := by
  have h0 : 0 < d := by omega
  have hF := continuousOn_angFc_bdry hd
  have e : (fun x => angFc (lamC d) x * projReadout d φ inp.cv 0 x ω)
      = fun x => ∑ a, (φ a ω : ℂ) * (angFc (lamC d) x * inp.cv 0 x a) := by
    funext x
    simp only [projReadout, if_pos h0, cfit, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  rw [e, iterRect_sum Finset.univ (fun a x => (φ a ω : ℂ) * (angFc (lamC d) x * inp.cv 0 x a))
    fun a _ => continuousOn_const.fun_mul (hF.fun_mul (inp.cont_v a))]
  simp only [iterRect_const_mul, Finset.mul_sum, fit]
  push_cast
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [inp.lin_p a]
  ring

/-- **The empirical nonlinear identity at one step** from the primitive inputs:
`‖F(C(q)) − p‖_{2,ν} ≤ kappaStep d m M δ δ' B B' εG`. -/
theorem nonlin_step (hd : 2 ≤ d) (hμ : ∀ ω, 0 ≤ μ ω) (hν : ∀ ω, 0 ≤ ν ω) :
    wnorm ν (fun ω => response d pull (fit φ' cg) ω - fit φ cp ω)
      ≤ kappaStep d m M δ δ' B B' εG := by
  have h := nonlin_of_contour hd hν pull (fit φ' cg) (fit φ cp) (projReadout d φ inp.cv)
    (fun x ω => by simp [projReadout]) (inp.continuousOn_projReadout hd)
    (ε₁ := slotErr d m M δ δ' B B' εG)
    (ε₂ := Real.sqrt (clipBound m M (Real.sqrt d * δ) (Real.sqrt d * δ') B B' εG))
    (V := readoutBound d M δ B εG) (β := Real.sqrt (clipBound m M δ δ' B B' εG))
    (fun x hx i hi => inp.slot_estimate hd hμ hν hx hi)
    (fun k => by rw [l2_ofReal]; exact inp.clip_pulled hd hμ hν k)
    (fun x hx i hi => inp.l2_projReadout_le_nu hd hμ hν hx hi.le)
    (inp.fit_eq_iterRect hd) (inp.clip_current hμ hν)
  unfold kappaStep
  exact h

end StepInputs

/-- **The hypothesis `nonlin` of `RegressionRun`** (`HardCore/Algorithm.lean`), in its exact form,
with `κ = kappaStep d m M δ δ' B B' εG`, from the primitive inputs of §2 at every time `t < H`. -/
theorem nonlin_of_inputs {d : ℕ} (hd : 2 ≤ d) (H : ℕ) (μ ν : ℕ → Ω → ℝ)
    (hμ : ∀ t ω, 0 ≤ μ t ω) (hν : ∀ t ω, 0 ≤ ν t ω) (pull : Ω → Fin d → Option Ω)
    (φ : ℕ → ι → Ω → ℝ) (cF : ℕ → ι → ℝ) {δ δ' B B' εG m M : ℝ}
    (inputs : ∀ t < H, StepInputs d (μ t) (μ (t + 1)) (ν t) pull (φ t) (φ (t + 1)) (cF t)
      (cF (t + 1)) δ δ' B B' εG m M) :
    ∀ t < H, wnorm (ν t) (fun ω => response d pull (fit (φ (t + 1)) (cF (t + 1))) ω
      - fit (φ t) (cF t) ω) ≤ kappaStep d m M δ δ' B B' εG :=
  fun t ht => (inputs t ht).nonlin_step hd (hμ t) (hν t)

/-- The Gram hypotheses `gram_cur`, `gram_pull` of `RegressionRun` also follow from the step
inputs (Gram matching of the list). -/
theorem gram_of_inputs {d : ℕ} (hd : 2 ≤ d) (H : ℕ) (μ ν : ℕ → Ω → ℝ)
    (pull : Ω → Fin d → Option Ω) (φ : ℕ → ι → Ω → ℝ) (cF : ℕ → ι → ℝ)
    {δ δ' B B' εG m M : ℝ}
    (inputs : ∀ t < H, StepInputs d (μ t) (μ (t + 1)) (ν t) pull (φ t) (φ (t + 1)) (cF t)
      (cF (t + 1)) δ δ' B B' εG m M) :
    (∀ t < H, ∀ a b, |gram (μ t) (φ t) a b - gram (ν t) (φ t) a b| ≤ εG) ∧
    (∀ t < H, ∀ a b,
      |pullGram (ν t) pull (φ (t + 1)) a b - pullGram (μ t) pull (φ (t + 1)) a b| ≤ εG) :=
  ⟨fun t ht a b => gram_cur_of_list (inputs t ht).gram_list a b,
    fun t ht a b => gram_pull_of_list (by omega) (inputs t ht).gram_list a b⟩

end CriticalCounting.Product
