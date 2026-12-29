import CritFPTAS.SCProbKernel
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# SCPROB: MART, AZUMA-W, OST-L2 and the bounded-difference inequality (kernel model)

Design: `formalization/reports/SCPROB-design.md` §3.2.  Shared node rows: SPINCORE-SIMPLIFIED §3.3
"MART/AZUMA-W", §3.2 M-18 "MART", §3.4 (Mathlib Hoeffding/Azuma: deterministic parameters only).

## Sources (quoted)

* **MART** (`reports/simplify/spincore/G8-readout-B25-B26-D6.md`, S2): "On a finite filtered
  probability space (𝔽_j), let Y_j ≥ 0 be 𝔽_j-measurable and A_j be 𝔽_{j−1}-measurable with
  E[Y_j|𝔽_{j−1}] ≤ e^{A_j}. Then E[∏_j Y_j e^{−A_j}] ≤ 1, by backward induction."
  Consumers: (B29) (`proof/combination.md:82–89`: "conditional centering and the bound B_j give a
  nonnegative supermartingale with final value exp(2p Σ_j Re L_j − 2p² Σ_j B_j²)") and RD9
  (`proof/readout.md:100`: "multiply these bounds with their predictable exponential
  compensators").
* **AZUMA-W** (SPINCORE-SIMPLIFIED §3.3): "a weighted conditional sub-Gaussian bound with
  **predictable** parameters: fibrewise Hoeffding on finite spaces".  Consumers: (B29) (centered
  `Re L_j ∈ [−B_j, B_j]`, `B_j` predictable); (S16) `proof/sparse.md:259` and (R3)
  `proof/chain.md:66` ("martingale differences are bounded by C Σ_k e^{−ηk} C_{l+k} … The
  exponential moments at every fixed real parameter have log O_h(A_ω) by the bounded-difference
  inequality"); (I8) `proof/interpolation.md:161` and (R4) `proof/chain.md:79` ("Apply the
  independent bounded-difference inequality at both signs").
* **OST-L2** (`reports/simplify/spincore/G3-heat-batches-cuts.check.md` §2.2): "E|S_σ|² =
  EΣ_{j<σ}X_j² (optional stopping, which is in Mathlib) gives E D_*² ≤ (K+2)·EΣX_j²".  Consumer:
  (J10) `proof/batches.md:157` ("The maximal squared partial sum of the remaining centered
  increments has expectation at most C_B E Σ C_j").

## The model (see `SCProbKernel`)

`𝔽_j` = the history of length `j`; "`𝔽_j`-measurable" = a function of the history; a step
functional `X v a` (letter `a` after history `v`) is `𝔽_{j+1}`-measurable; a function `A v` of the
history before the step is predictable.  Statements hold **from any starting prefix** `w` for any
horizon `n`, with the hypotheses required only along the extensions of `w` inside the horizon.

## Statements (frozen; status in the design report)

* `hoeffding_step` — fibrewise Hoeffding: `Σ q e^{l x} ≤ e^{l²B²/2}` for a centered `x`, `|x| ≤ B`.
* `mart` — MART (supermartingale form; `mart_root` from the empty history).
* `azumaW` — AZUMA-W with predictable `B`.
* `azuma_det` — deterministic (time-indexed) bounds, exponential-moment output.
* `azuma_doob` — the same for the Doob martingale of a terminal functional (the (S16)/(R3) form).
* `mcdiarmid` — the independent bounded-difference inequality on a finite product space ((I8),
  (R4)).
* `ost_l2`, `ost_l2_stop` — orthogonality of martingale increments, stopped by a predictable
  multiplier in `[0,1]` ((J10)).

Reused: `IsKernel`, `ex`, `ex_congr`, `ex_mono`, `ex_mul_const`, `ex_sub` (old
`HardCore.Walk.Entropy`), `Real.cosh_le_exp_half_sq`, `convexOn_exp` (Mathlib).  Not reused:
`CritFPTAS.Azuma.azuma` (unit increments, uniform alphabet; REFUTED fit, SPINCORE §3.4) and
Mathlib's `HasCondSubgaussianMGF` Azuma (measure-theoretic, deterministic parameters only).
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CritFPTAS.SCProb

open Finset Real
open CriticalCounting.HardCore.Walk.Entropy (IsKernel ex ex_congr ex_mono ex_const ex_mul_const
  ex_sub ex_sum ex_nonneg ex_add)

variable {α : Type*} [Fintype α]

/-! ## Helpers (proved, not frozen) -/

/-- Pointwise convexity bound behind Hoeffding's lemma. -/
theorem exp_mul_le_cosh_sinh (l x : ℝ) (hx : |x| ≤ 1) :
    Real.exp (l * x) ≤ (1 + x) / 2 * Real.exp l + (1 - x) / 2 * Real.exp (-l) := by
  have h := abs_le.mp hx
  have hc := convexOn_exp.2 (Set.mem_univ l) (Set.mem_univ (-l))
    (show (0 : ℝ) ≤ (1 + x) / 2 by linarith) (show (0 : ℝ) ≤ (1 - x) / 2 by linarith)
    (by ring)
  simp only [smul_eq_mul] at hc
  have e : l * x = (1 + x) / 2 * l + (1 - x) / 2 * -l := by ring
  rw [e]
  exact hc

theorem pathSum_sub (X₁ X₂ : List α → α → ℝ) (w : List α) :
    pathSum (fun v a => X₁ v a - X₂ v a) w = pathSum X₁ w - pathSum X₂ w := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w a ih => simp only [pathSum_concat, ih]; ring

theorem pathSum_const_mul (c : ℝ) (X : List α → α → ℝ) (w : List α) :
    pathSum (fun v a => c * X v a) w = c * pathSum X w := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w a ih => simp only [pathSum_concat, ih]; ring

/-- Path sums of a functional of the length only. -/
theorem pathSum_length (d : ℕ → ℝ) (w : List α) :
    pathSum (fun v _ => d v.length) w = ∑ i ∈ range w.length, d i := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w a ih =>
    simp only [pathSum_concat, ih, List.length_append, List.length_cons, List.length_nil,
      sum_range_succ]

/-- Monotonicity of path-sum increments. -/
theorem pathSum_incr_mono (X₁ X₂ : List α → α → ℝ) (h : ∀ v a, X₁ v a ≤ X₂ v a) (w u : List α) :
    pathSum X₁ (w ++ u) - pathSum X₁ w ≤ pathSum X₂ (w ++ u) - pathSum X₂ w := by
  induction u using List.reverseRecOn with
  | nil => simp
  | append_singleton u a ih =>
    rw [← List.append_assoc, pathSum_concat, pathSum_concat]
    linarith [h (w ++ u) a]

/-! ## Frozen statements -/

/-- **AZUMA-W, fibrewise step (Hoeffding's lemma, weighted, symmetric range).**
Source (SPINCORE-SIMPLIFIED §3.3): "fibrewise Hoeffding on finite spaces"; the (B29) instance
(`G8-readout-B25-B26-D6.check.md` S2): "`Y_j = e^{2p Re L_j}`, `A_j = 2p²B_j²` follows from
Hoeffding with `|L_j| ≤ dΣ_x|l_{jx}| = B_j`." -/
theorem hoeffding_step (q : α → ℝ) (hq : ∀ a, 0 ≤ q a) (hq1 : ∑ a, q a = 1) (x : α → ℝ)
    (hx0 : ∑ a, q a * x a = 0) {B : ℝ} (hxB : ∀ a, |x a| ≤ B) (l : ℝ) :
    ∑ a, q a * Real.exp (l * x a) ≤ Real.exp (l ^ 2 * B ^ 2 / 2) := by
  rcases le_or_gt B 0 with hB | hB
  · -- `|x a| ≤ B ≤ 0` forces `x = 0`
    have hx : ∀ a, x a = 0 := fun a => abs_nonpos_iff.mp ((hxB a).trans hB)
    simp only [hx, mul_zero, Real.exp_zero, mul_one, hq1]
    exact Real.one_le_exp (by positivity)
  · have key : ∀ a, Real.exp (l * x a) ≤
        Real.cosh (l * B) + x a / B * Real.sinh (l * B) := by
      intro a
      have hxa : |x a / B| ≤ 1 := by
        rw [abs_div, abs_of_pos hB, div_le_one hB]; exact hxB a
      have h1 := exp_mul_le_cosh_sinh (l * B) (x a / B) hxa
      have e1 : l * B * (x a / B) = l * x a := by field_simp
      rw [e1] at h1
      rw [Real.cosh_eq, Real.sinh_eq]
      linarith
    calc ∑ a, q a * Real.exp (l * x a)
        ≤ ∑ a, q a * (Real.cosh (l * B) + x a / B * Real.sinh (l * B)) :=
          sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (key a) (hq a)
      _ = Real.cosh (l * B) * ∑ a, q a + Real.sinh (l * B) / B * ∑ a, q a * x a := by
          rw [mul_sum, mul_sum, ← sum_add_distrib]
          exact sum_congr rfl fun a _ => by ring
      _ = Real.cosh (l * B) := by rw [hq1, hx0]; ring
      _ ≤ Real.exp ((l * B) ^ 2 / 2) := Real.cosh_le_exp_half_sq _
      _ = Real.exp (l ^ 2 * B ^ 2 / 2) := by ring_nf

variable {κ : List α → α → ℝ}

/-- **MART** (supermartingale form, from any prefix).
Source (`G8-readout-B25-B26-D6.md`, S2): "On a finite filtered probability space (𝔽_j), let
Y_j ≥ 0 be 𝔽_j-measurable and A_j be 𝔽_{j−1}-measurable with E[Y_j|𝔽_{j−1}] ≤ e^{A_j}. Then
E[∏_j Y_j e^{−A_j}] ≤ 1, by backward induction." Here `Y v a` is the factor of the step `a` after
the history `v` and `A v` is predictable. -/
theorem mart (hκ : IsKernel κ) (Y : List α → α → ℝ) (A : List α → ℝ) (hY : ∀ v a, 0 ≤ Y v a)
    (n : ℕ) (w : List α)
    (hmean : ∀ u : List α, u.length < n →
      ∑ a, κ (w ++ u) a * Y (w ++ u) a ≤ Real.exp (A (w ++ u))) :
    ex κ n w (pathProd fun v a => Y v a * Real.exp (-A v)) ≤
      pathProd (fun v a => Y v a * Real.exp (-A v)) w := by
  refine ex_le_of_supermart hκ _ n w fun u hu => ?_
  set v := w ++ u
  have hZ : 0 ≤ pathProd (fun v a => Y v a * Real.exp (-A v)) v :=
    pathProd_nonneg (fun v a => mul_nonneg (hY v a) (Real.exp_pos _).le) v
  simp only [pathProd_concat]
  calc ∑ a, κ v a * (pathProd (fun v a => Y v a * Real.exp (-A v)) v * (Y v a * Real.exp (-A v)))
      = pathProd (fun v a => Y v a * Real.exp (-A v)) v * Real.exp (-A v) *
          ∑ a, κ v a * Y v a := by
        rw [mul_sum]; exact sum_congr rfl fun a _ => by ring
    _ ≤ pathProd (fun v a => Y v a * Real.exp (-A v)) v * Real.exp (-A v) * Real.exp (A v) :=
        mul_le_mul_of_nonneg_left (hmean u hu) (mul_nonneg hZ (Real.exp_pos _).le)
    _ = pathProd (fun v a => Y v a * Real.exp (-A v)) v := by
        rw [mul_assoc, ← Real.exp_add]; simp

/-- MART from the empty history: `E[∏_j Y_j e^{−A_j}] ≤ 1`. -/
theorem mart_root (hκ : IsKernel κ) (Y : List α → α → ℝ) (A : List α → ℝ) (hY : ∀ v a, 0 ≤ Y v a)
    (n : ℕ) (hmean : ∀ v : List α, v.length < n → ∑ a, κ v a * Y v a ≤ Real.exp (A v)) :
    ex κ n [] (pathProd fun v a => Y v a * Real.exp (-A v)) ≤ 1 := by
  simpa using mart hκ Y A hY n [] (by simpa using hmean)

/-- **AZUMA-W** (predictable parameters).
Source (SPINCORE-SIMPLIFIED §3.3): "a weighted conditional sub-Gaussian bound with
**predictable** parameters: fibrewise Hoeffding on finite spaces"; (B29)
(`proof/combination.md:82`): "conditional centering and the bound B_j give a nonnegative
supermartingale with final value exp(2p Σ_j Re L_j − 2p² Σ_j B_j²)". -/
theorem azumaW (hκ : IsKernel κ) (X : List α → α → ℝ) (B : List α → ℝ) (l : ℝ) (n : ℕ)
    (w : List α)
    (hcent : ∀ u : List α, u.length < n → ∑ a, κ (w ++ u) a * X (w ++ u) a = 0)
    (hbd : ∀ u : List α, u.length < n → ∀ a, |X (w ++ u) a| ≤ B (w ++ u)) :
    ex κ n w (fun v => Real.exp (pathSum (fun v a => l * X v a - l ^ 2 * B v ^ 2 / 2) v)) ≤
      Real.exp (pathSum (fun v a => l * X v a - l ^ 2 * B v ^ 2 / 2) w) := by
  have e : ∀ v, Real.exp (pathSum (fun v a => l * X v a - l ^ 2 * B v ^ 2 / 2) v) =
      pathProd (fun v a => Real.exp (l * X v a) * Real.exp (-(l ^ 2 * B v ^ 2 / 2))) v := by
    intro v
    rw [exp_pathSum]
    congr 1; funext v a; rw [← Real.exp_add]; ring_nf
  simp only [e]
  exact mart hκ (fun v a => Real.exp (l * X v a)) (fun v => l ^ 2 * B v ^ 2 / 2)
    (fun v a => (Real.exp_pos _).le) n w fun u hu =>
      hoeffding_step (κ (w ++ u)) (hκ.nonneg _) (hκ.sum_one _) _ (hcent u hu) (hbd u hu) l

/-- **AZUMA-W, deterministic (time-indexed) bounds**, exponential-moment output from any prefix.
Source (`proof/sparse.md:259`, (S16)): "martingale differences are bounded by
C Σ_{k≥0} e^{−ηk} C_{l+k}, with the same square sum bound. The exponential moments at every fixed
real parameter have log O_h(A_ω) by the bounded-difference inequality." -/
theorem azuma_det (hκ : IsKernel κ) (X : List α → α → ℝ) (c : ℕ → ℝ) (l : ℝ) (n : ℕ)
    (w : List α)
    (hcent : ∀ u : List α, u.length < n → ∑ a, κ (w ++ u) a * X (w ++ u) a = 0)
    (hbd : ∀ u : List α, u.length < n → ∀ a, |X (w ++ u) a| ≤ c (w ++ u).length) :
    ex κ n w (fun v => Real.exp (l * (pathSum X v - pathSum X w))) ≤
      Real.exp (l ^ 2 * (∑ i ∈ Ico w.length (w.length + n), c i ^ 2) / 2) := by
  set Ψ : List α → ℝ := pathSum (fun v a => l * X v a - l ^ 2 * c v.length ^ 2 / 2) with hΨ
  have hΨe : ∀ v, Ψ v = l * pathSum X v - l ^ 2 / 2 * ∑ i ∈ range v.length, c i ^ 2 := by
    intro v
    rw [hΨ, pathSum_sub, pathSum_const_mul]
    have := pathSum_length (α := α) (fun i => l ^ 2 * c i ^ 2 / 2) v
    rw [this, mul_sum]
    congr 1; exact sum_congr rfl fun i _ => by ring
  have hA := azumaW hκ X (fun v => c v.length) l n w hcent hbd
  -- rewrite the integrand on the extensions of length `n`
  have hcongr : ex κ n w (fun v => Real.exp (l * (pathSum X v - pathSum X w))) =
      ex κ n w (fun v => Real.exp (l ^ 2 * (∑ i ∈ Ico w.length (w.length + n), c i ^ 2) / 2) *
        Real.exp (-Ψ w) * Real.exp (Ψ v)) := by
    refine ex_congr n w fun u hu => ?_
    rw [← Real.exp_add, ← Real.exp_add, hΨe, hΨe]
    congr 1
    simp only [List.length_append, hu]
    rw [← sum_range_add_sum_Ico _ (Nat.le_add_right w.length n)]
    ring
  rw [hcongr, ex_mul_const]
  calc Real.exp (l ^ 2 * (∑ i ∈ Ico w.length (w.length + n), c i ^ 2) / 2) * Real.exp (-Ψ w) *
        ex κ n w (fun v => Real.exp (Ψ v))
      ≤ Real.exp (l ^ 2 * (∑ i ∈ Ico w.length (w.length + n), c i ^ 2) / 2) * Real.exp (-Ψ w) *
          Real.exp (Ψ w) :=
        mul_le_mul_of_nonneg_left hA (by positivity)
    _ = Real.exp (l ^ 2 * (∑ i ∈ Ico w.length (w.length + n), c i ^ 2) / 2) := by
        rw [mul_assoc, ← Real.exp_add]; simp

/-- **AZUMA-W for a Doob martingale** (the consumer form of (S16)/(R3)): if the increments of the
Doob martingale `M v = E[F | P = v]` of a terminal functional `F` (horizon `N`) are bounded by
time-indexed constants `c`, then `E e^{l(F − E F)} ≤ e^{l² Σ c²/2}` for every real `l`.
Source (`proof/sparse.md:259`): "Expose states in order. … Thus martingale differences are bounded
by C Σ_{k≥0}e^{−ηk} C_{l+k}, with the same square sum bound. The exponential moments at every fixed
real parameter have log O_h(A_ω) by the bounded-difference inequality." -/
theorem azuma_doob (hκ : IsKernel κ) (F : List α → ℝ) (N : ℕ) (c : ℕ → ℝ) (l : ℝ)
    (hinc : ∀ v : List α, v.length < N → ∀ a,
      |ex κ (N - (v.length + 1)) (v ++ [a]) F - ex κ (N - v.length) v F| ≤ c v.length) :
    ex κ N [] (fun v => Real.exp (l * (F v - ex κ N [] F))) ≤
      Real.exp (l ^ 2 * (∑ i ∈ range N, c i ^ 2) / 2) := by
  set M : List α → ℝ := fun v => ex κ (N - v.length) v F with hM
  set X : List α → α → ℝ := fun v a => M (v ++ [a]) - M v with hX
  have htel : ∀ v, pathSum X v = M v - M [] := by
    intro v
    induction v using List.reverseRecOn with
    | nil => simp
    | append_singleton v a ih => rw [pathSum_concat, ih]; simp only [hX]; ring
  have hcent : ∀ u : List α, u.length < N → ∑ a, κ ([] ++ u) a * X ([] ++ u) a = 0 := by
    intro u hu
    simp only [List.nil_append, hX, hM, List.length_append, List.length_cons, List.length_nil]
    have hsucc : N - u.length = (N - (u.length + 0 + 1)) + 1 := by omega
    rw [hsucc, ex_succ']
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hκ.sum_one, one_mul, sub_self]
  have hbd : ∀ u : List α, u.length < N → ∀ a, |X ([] ++ u) a| ≤ c ([] ++ u).length := by
    intro u hu a
    simpa [hX, hM] using hinc u hu a
  have h := azuma_det hκ X c l N [] hcent hbd
  simp only [List.length_nil, zero_add, pathSum_nil, sub_zero] at h
  rw [← range_eq_Ico] at h
  refine le_of_eq_of_le ?_ h
  refine ex_congr N [] fun u hu => ?_
  simp only [List.nil_append, htel, hM, hu, Nat.sub_self, List.length_nil, Nat.sub_zero]
  rfl

/-- **The independent bounded-difference inequality** (McDiarmid, symmetric-range constant), on a
finite product space with arbitrary (real) coordinate laws.
Source (`proof/interpolation.md:161`, (I8)): "Changing a departure changes the sum by at most
C Σ_{i:k(i)=j} k_i^*, with squared sum bounded by C Z by (S6). Apply the independent
bounded-difference inequality at both signs of a sufficiently small exponent."; (R4)
(`proof/chain.md:79`): "The independent bounded-difference estimate and Jensen give the required
estimate of the log average over the bits." -/
theorem mcdiarmid {n : ℕ} (p : Fin n → α → ℝ) (hp : ∀ i a, 0 ≤ p i a) (hp1 : ∀ i, ∑ a, p i a = 1)
    (f : (Fin n → α) → ℝ) (c : Fin n → ℝ)
    (hf : ∀ x i a, |f (Function.update x i a) - f x| ≤ c i) (l : ℝ) :
    ∑ x, (∏ i, p i (x i)) * Real.exp (l * (f x - ∑ y, (∏ i, p i (y i)) * f y)) ≤
      Real.exp (l ^ 2 * (∑ i, c i ^ 2) / 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    -- split the first coordinate
    set p' : Fin n → α → ℝ := fun i => p i.succ
    set W' : (Fin n → α) → ℝ := fun y => ∏ i, p' i (y i)
    have hsplit : ∀ G : (Fin (n + 1) → α) → ℝ,
        ∑ x, (∏ i, p i (x i)) * G x = ∑ a, p 0 a * ∑ y, W' y * G (Fin.cons a y) := by
      intro G
      rw [← (Fin.consEquiv fun _ : Fin (n + 1) => α).sum_comp, Fintype.sum_prod_type]
      refine sum_congr rfl fun a _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun y _ => ?_
      simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
        W', p']
      ring
    set g : α → ℝ := fun a => ∑ y, W' y * f (Fin.cons a y)
    set m : ℝ := ∑ x, (∏ i, p i (x i)) * f x
    have hm : m = ∑ a, p 0 a * g a := hsplit f
    have hg_lip : ∀ a b, |g a - g b| ≤ c 0 := by
      intro a b
      have hW'0 : ∀ y, 0 ≤ W' y := fun y => prod_nonneg fun i _ => hp _ _
      have hW'1 : ∑ y, W' y = 1 := by
        rw [show ∑ y, W' y = ∏ i : Fin n, ∑ a, p' i a from (Fintype.prod_sum _).symm]
        simp [p', hp1]
      calc |g a - g b| = |∑ y, W' y * (f (Fin.cons a y) - f (Fin.cons b y))| := by
            simp only [g, mul_sub, sum_sub_distrib]
        _ ≤ ∑ y, |W' y * (f (Fin.cons a y) - f (Fin.cons b y))| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ y, W' y * c 0 := by
            refine sum_le_sum fun y _ => ?_
            rw [abs_mul, abs_of_nonneg (hW'0 y)]
            refine mul_le_mul_of_nonneg_left ?_ (hW'0 y)
            have := hf (Fin.cons b y) 0 a
            rw [Fin.update_cons_zero] at this
            exact this
        _ = c 0 := by rw [← sum_mul, hW'1, one_mul]
    -- the inner bound from the induction hypothesis
    have hinner : ∀ a, ∑ y, W' y * Real.exp (l * (f (Fin.cons a y) - g a)) ≤
        Real.exp (l ^ 2 * (∑ i : Fin n, c i.succ ^ 2) / 2) := by
      intro a
      have := ih p' (fun i => hp _) (fun i => hp1 _) (fun y => f (Fin.cons a y))
        (fun i => c i.succ) (fun y i b => by
          have := hf (Fin.cons a y) i.succ b
          rwa [← Fin.cons_update] at this)
      exact this
    -- the outer step by Hoeffding
    have houter : ∑ a, p 0 a * Real.exp (l * (g a - m)) ≤ Real.exp (l ^ 2 * c 0 ^ 2 / 2) := by
      refine hoeffding_step (p 0) (hp 0) (hp1 0) (fun a => g a - m) ?_ ?_ l
      · simp only [mul_sub, sum_sub_distrib, ← sum_mul, hp1, one_mul, ← hm, sub_self]
      · intro a
        rw [hm]
        calc |g a - ∑ b, p 0 b * g b| = |∑ b, p 0 b * (g a - g b)| := by
              congr 1
              simp only [mul_sub, sum_sub_distrib, ← sum_mul, hp1, one_mul]
          _ ≤ ∑ b, |p 0 b * (g a - g b)| := abs_sum_le_sum_abs _ _
          _ ≤ ∑ b, p 0 b * c 0 := by
              refine sum_le_sum fun b _ => ?_
              rw [abs_mul, abs_of_nonneg (hp 0 b)]
              exact mul_le_mul_of_nonneg_left (hg_lip a b) (hp 0 b)
          _ = c 0 := by rw [← sum_mul, hp1, one_mul]
    rw [hsplit]
    calc ∑ a, p 0 a * ∑ y, W' y * Real.exp (l * (f (Fin.cons a y) - m))
        = ∑ a, p 0 a * (Real.exp (l * (g a - m)) *
            ∑ y, W' y * Real.exp (l * (f (Fin.cons a y) - g a))) := by
          refine sum_congr rfl fun a _ => ?_
          congr 1
          rw [mul_sum]
          refine sum_congr rfl fun y _ => ?_
          rw [← mul_assoc, mul_comm (Real.exp _) (W' y), mul_assoc, ← Real.exp_add]
          ring_nf
      _ ≤ ∑ a, p 0 a * (Real.exp (l * (g a - m)) *
            Real.exp (l ^ 2 * (∑ i : Fin n, c i.succ ^ 2) / 2)) := by
          refine sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (hp 0 a)
          exact mul_le_mul_of_nonneg_left (hinner a) (Real.exp_pos _).le
      _ = (∑ a, p 0 a * Real.exp (l * (g a - m))) *
            Real.exp (l ^ 2 * (∑ i : Fin n, c i.succ ^ 2) / 2) := by
          rw [sum_mul]; exact sum_congr rfl fun a _ => by ring
      _ ≤ Real.exp (l ^ 2 * c 0 ^ 2 / 2) *
            Real.exp (l ^ 2 * (∑ i : Fin n, c i.succ ^ 2) / 2) :=
          mul_le_mul_of_nonneg_right houter (Real.exp_pos _).le
      _ = Real.exp (l ^ 2 * (∑ i, c i ^ 2) / 2) := by
          rw [← Real.exp_add, Fin.sum_univ_succ]; ring_nf

/-- **OST-L2**: orthogonality of martingale increments from any prefix,
`E[(Σ X)² | P = w] = E[Σ X² | P = w]` (sums over the new steps).
Source (`G3-heat-batches-cuts.check.md` §2.2): "E|S_σ|² = EΣ_{j<σ}X_j² (optional stopping …)". -/
theorem ost_l2 (hκ : IsKernel κ) (X : List α → α → ℝ) (n : ℕ) (w : List α)
    (hcent : ∀ u : List α, u.length < n → ∑ a, κ (w ++ u) a * X (w ++ u) a = 0) :
    ex κ n w (fun v => (pathSum X v - pathSum X w) ^ 2) =
      ex κ n w (fun v => pathSum (fun v a => X v a ^ 2) v - pathSum (fun v a => X v a ^ 2) w) := by
  set Z : List α → ℝ := fun v => (pathSum X v - pathSum X w) ^ 2 -
    (pathSum (fun v a => X v a ^ 2) v - pathSum (fun v a => X v a ^ 2) w) with hZ
  have hmart := ex_eq_of_mart (κ := κ) Z n w fun u hu => by
    simp only [hZ, pathSum_concat]
    have e : ∀ a, κ (w ++ u) a * ((pathSum X (w ++ u) + X (w ++ u) a - pathSum X w) ^ 2 -
        (pathSum (fun v a => X v a ^ 2) (w ++ u) + X (w ++ u) a ^ 2 -
          pathSum (fun v a => X v a ^ 2) w)) =
        κ (w ++ u) a * ((pathSum X (w ++ u) - pathSum X w) ^ 2 -
          (pathSum (fun v a => X v a ^ 2) (w ++ u) - pathSum (fun v a => X v a ^ 2) w)) +
        2 * (pathSum X (w ++ u) - pathSum X w) * (κ (w ++ u) a * X (w ++ u) a) := by
      intro a; ring
    simp only [e, sum_add_distrib, ← sum_mul, ← mul_sum, hκ.sum_one, one_mul, hcent u hu,
      mul_zero, add_zero]
  have hZw : Z w = 0 := by simp [hZ]
  have := ex_sub (κ := κ) n w (fun v => (pathSum X v - pathSum X w) ^ 2)
    (fun v => pathSum (fun v a => X v a ^ 2) v - pathSum (fun v a => X v a ^ 2) w)
  rw [← hZ] at this
  linarith [hmart, hZw]

/-- **OST-L2, stopped form** for (J10): increments multiplied by a predictable `c ∈ [0,1]` (for a
stopping time, `c v = 1` before the stop and `0` after).  Source (`G3-…check.md` §2.2): "D_* is
used only at the K+1 block endpoints, at the stop before the first failed batch, and at the
stopping time 'first product exceeds 2'. All of these are stopping times." -/
theorem ost_l2_stop (hκ : IsKernel κ) (X : List α → α → ℝ) (c : List α → ℝ)
    (hc0 : ∀ v, 0 ≤ c v) (hc1 : ∀ v, c v ≤ 1) (n : ℕ) (w : List α)
    (hcent : ∀ u : List α, u.length < n → ∑ a, κ (w ++ u) a * X (w ++ u) a = 0) :
    ex κ n w (fun v => (pathSum (fun v a => c v * X v a) v -
        pathSum (fun v a => c v * X v a) w) ^ 2) ≤
      ex κ n w (fun v => pathSum (fun v a => X v a ^ 2) v - pathSum (fun v a => X v a ^ 2) w) := by
  rw [ost_l2 hκ (fun v a => c v * X v a) n w fun u hu => by
    have e : ∑ a, κ (w ++ u) a * (c (w ++ u) * X (w ++ u) a) =
        c (w ++ u) * ∑ a, κ (w ++ u) a * X (w ++ u) a := by
      rw [mul_sum]; exact sum_congr rfl fun a _ => by ring
    simpa [hcent u hu] using e]
  refine ex_mono hκ n w fun u _ => ?_
  refine pathSum_incr_mono _ _ (fun v a => ?_) w u
  have h1 : c v ^ 2 ≤ 1 := by nlinarith [hc0 v, hc1 v]
  calc (c v * X v a) ^ 2 = c v ^ 2 * X v a ^ 2 := by ring
    _ ≤ 1 * X v a ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
    _ = X v a ^ 2 := one_mul _

end CritFPTAS.SCProb
