import CritFPTAS.IntegVector
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# (I13): the bilinear exponential moment — proof

Source: `proof/integration.md` §2, (I13): "For the `k`-th moment use the inner product of
`E X^{⊗k}` and `K^{⊗k} E Y^{⊗k}`, and use Cauchy–Schwarz first there and then in the exponential
series."

This file proves `CritFPTAS.bilinear_exp_moment` (stated in `IntegVector.lean`) as
`bilinear_exp_moment_proof`, with the same statement.  The tensor powers are avoided:

1. `I13.moment_le` (the `k`-th moment inequality): for all nonnegative weights `a, b`,
   `∑_{i,j} a_i b_j (x_iᵀ K y_j)^k ≤ κ^k √(∑_{i,i'} a_i a_{i'} ⟨x_i,x_{i'}⟩^k)
   √(∑_{j,j'} b_j b_{j'} ⟨y_j,y_{j'}⟩^k)`.  By induction on `k`, generalising over the weights:
   write `(x_iᵀ K y_j)^{k+1} = (x_iᵀ K y_j)^k ∑_{u,v} x_i(u) K(u,v) y_j(v)`, apply the induction
   hypothesis for each `(u, v)` with weights `a_i x_i(u)`, `b_j y_j(v)`, and then the bilinear
   bound `hκ` for the nonnegative vectors `u ↦ √A(u)`, `v ↦ √B(v)`; finally
   `∑_u A(u) = ∑_{i,i'} a_i a_{i'} ⟨x_i,x_{i'}⟩^{k+1}`.
2. Cauchy–Schwarz in the exponential series: every partial sum
   `∑_{k<N} c'^k/k! · S_k ≤ √(∑_{k<N} c^k/k! A_k) √(∑_{k<N} c^k/k! B_k) ≤ √B √B = B`
   (using `c'κ ≤ c`, the nonnegativity of the Gram entries, and `∑_{k<N} t^k/k! ≤ e^t`), and the
   partial sums converge to the left-hand side (`NormedSpace.expSeries_div_hasSum_exp`).

The sign of `κ` is not assumed: `κ` may be replaced by `max κ 0`.
-/

namespace CritFPTAS

namespace I13

open Finset

/-- The `k`-th moment inequality (the tensor-power Cauchy–Schwarz step of (I13)), uniformly in
nonnegative weights `a`, `b`. -/
theorem moment_le {V : Type*} [Fintype V] {ιX ιY : Type*} [Fintype ιX] [Fintype ιY]
    (vX : ιX → V → ℝ) (vY : ιY → V → ℝ)
    (hvX : ∀ i w, 0 ≤ vX i w) (hvY : ∀ j w, 0 ≤ vY j w)
    (K : V → V → ℝ) (hK : ∀ u v, 0 ≤ K u v) {κ : ℝ} (hκ0 : 0 ≤ κ)
    (hκ : ∀ (x y : V → ℝ), (∀ w, 0 ≤ x w) → (∀ w, 0 ≤ y w) →
      ∑ u, ∑ v, x u * K u v * y v ≤ κ * Real.sqrt (∑ w, x w ^ 2) * Real.sqrt (∑ w, y w ^ 2)) :
    ∀ (k : ℕ) (a : ιX → ℝ) (b : ιY → ℝ), (∀ i, 0 ≤ a i) → (∀ j, 0 ≤ b j) →
      ∑ i, ∑ j, a i * b j * (∑ u, ∑ v, vX i u * K u v * vY j v) ^ k ≤
        κ ^ k * Real.sqrt (∑ i, ∑ i', a i * a i' * (∑ w, vX i w * vX i' w) ^ k) *
          Real.sqrt (∑ j, ∑ j', b j * b j' * (∑ w, vY j w * vY j' w) ^ k) := by
  intro k
  induction k with
  | zero =>
    intro a b ha hb
    simp only [pow_zero, mul_one, one_mul]
    have h1 : ∑ i, ∑ i', a i * a i' = (∑ i, a i) ^ 2 := by
      rw [sq, Finset.sum_mul_sum]
    have h2 : ∑ j, ∑ j', b j * b j' = (∑ j, b j) ^ 2 := by
      rw [sq, Finset.sum_mul_sum]
    rw [h1, h2, Real.sqrt_sq (sum_nonneg fun i _ => ha i),
      Real.sqrt_sq (sum_nonneg fun j _ => hb j), Finset.sum_mul_sum]
  | succ k ih =>
    intro a b ha hb
    set M : ιX → ιY → ℝ := fun i j => ∑ u, ∑ v, vX i u * K u v * vY j v with hM
    set G : ιX → ιX → ℝ := fun i i' => ∑ w, vX i w * vX i' w with hG
    set H : ιY → ιY → ℝ := fun j j' => ∑ w, vY j w * vY j' w with hH
    have hG0 : ∀ i i', 0 ≤ G i i' := fun i i' =>
      sum_nonneg fun w _ => mul_nonneg (hvX i w) (hvX i' w)
    have hH0 : ∀ j j', 0 ≤ H j j' := fun j j' =>
      sum_nonneg fun w _ => mul_nonneg (hvY j w) (hvY j' w)
    set A : V → ℝ := fun u => ∑ i, ∑ i', (a i * vX i u) * (a i' * vX i' u) * G i i' ^ k with hAdef
    set Bv : V → ℝ := fun v => ∑ j, ∑ j', (b j * vY j v) * (b j' * vY j' v) * H j j' ^ k
      with hBdef
    have hA0 : ∀ u, 0 ≤ A u := fun u => sum_nonneg fun i _ => sum_nonneg fun i' _ =>
      mul_nonneg (mul_nonneg (mul_nonneg (ha i) (hvX i u)) (mul_nonneg (ha i') (hvX i' u)))
        (pow_nonneg (hG0 i i') k)
    have hB0 : ∀ v, 0 ≤ Bv v := fun v => sum_nonneg fun j _ => sum_nonneg fun j' _ =>
      mul_nonneg (mul_nonneg (mul_nonneg (hb j) (hvY j v)) (mul_nonneg (hb j') (hvY j' v)))
        (pow_nonneg (hH0 j j') k)
    -- step 1: peel one factor and exchange the sums
    have step1 : ∑ i, ∑ j, a i * b j * M i j ^ (k + 1) =
        ∑ u, ∑ v, K u v * ∑ i, ∑ j, (a i * vX i u) * (b j * vY j v) * M i j ^ k := by
      have e1 : ∀ i j, a i * b j * M i j ^ (k + 1) =
          ∑ u, ∑ v, K u v * ((a i * vX i u) * (b j * vY j v) * M i j ^ k) := by
        intro i j
        calc a i * b j * M i j ^ (k + 1) = (a i * b j * M i j ^ k) * M i j := by ring
          _ = (a i * b j * M i j ^ k) * ∑ u, ∑ v, vX i u * K u v * vY j v := rfl
          _ = ∑ u, ∑ v, K u v * ((a i * vX i u) * (b j * vY j v) * M i j ^ k) := by
            rw [Finset.mul_sum]
            refine sum_congr rfl fun u _ => ?_
            rw [Finset.mul_sum]
            refine sum_congr rfl fun v _ => ?_
            ring
      simp_rw [e1, Finset.mul_sum]
      calc ∑ i, ∑ j, ∑ u, ∑ v, K u v * ((a i * vX i u) * (b j * vY j v) * M i j ^ k)
          = ∑ i, ∑ u, ∑ v, ∑ j, K u v * ((a i * vX i u) * (b j * vY j v) * M i j ^ k) := by
            refine sum_congr rfl fun i _ => ?_
            rw [Finset.sum_comm]
            refine sum_congr rfl fun u _ => ?_
            rw [Finset.sum_comm]
        _ = ∑ u, ∑ i, ∑ v, ∑ j, K u v * ((a i * vX i u) * (b j * vY j v) * M i j ^ k) := by
            rw [Finset.sum_comm]
        _ = ∑ u, ∑ v, ∑ i, ∑ j, K u v * ((a i * vX i u) * (b j * vY j v) * M i j ^ k) := by
            refine sum_congr rfl fun u _ => ?_
            rw [Finset.sum_comm]
    -- the sum of `A` is the next Gram moment
    have hsumA : ∑ u, A u = ∑ i, ∑ i', a i * a i' * G i i' ^ (k + 1) := by
      simp only [hAdef]
      rw [Finset.sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine sum_congr rfl fun i' _ => ?_
      rw [pow_succ, show G i i' = ∑ w, vX i w * vX i' w from rfl, Finset.mul_sum, Finset.mul_sum]
      refine sum_congr rfl fun w _ => ?_
      ring
    have hsumB : ∑ v, Bv v = ∑ j, ∑ j', b j * b j' * H j j' ^ (k + 1) := by
      simp only [hBdef]
      rw [Finset.sum_comm]
      refine sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      refine sum_congr rfl fun j' _ => ?_
      rw [pow_succ, show H j j' = ∑ w, vY j w * vY j' w from rfl, Finset.mul_sum, Finset.mul_sum]
      refine sum_congr rfl fun w _ => ?_
      ring
    have step2 : ∀ u v, ∑ i, ∑ j, (a i * vX i u) * (b j * vY j v) * M i j ^ k ≤
        κ ^ k * Real.sqrt (A u) * Real.sqrt (Bv v) := fun u v =>
      ih (fun i => a i * vX i u) (fun j => b j * vY j v)
        (fun i => mul_nonneg (ha i) (hvX i u)) (fun j => mul_nonneg (hb j) (hvY j v))
    have step3 := hκ (fun u => Real.sqrt (A u)) (fun v => Real.sqrt (Bv v))
      (fun _ => Real.sqrt_nonneg _) (fun _ => Real.sqrt_nonneg _)
    simp only [Real.sq_sqrt (hA0 _), Real.sq_sqrt (hB0 _)] at step3
    rw [step1]
    calc ∑ u, ∑ v, K u v * ∑ i, ∑ j, (a i * vX i u) * (b j * vY j v) * M i j ^ k
        ≤ ∑ u, ∑ v, K u v * (κ ^ k * Real.sqrt (A u) * Real.sqrt (Bv v)) := by
          refine sum_le_sum fun u _ => sum_le_sum fun v _ => ?_
          exact mul_le_mul_of_nonneg_left (step2 u v) (hK u v)
      _ = κ ^ k * ∑ u, ∑ v, Real.sqrt (A u) * K u v * Real.sqrt (Bv v) := by
          rw [Finset.mul_sum]
          refine sum_congr rfl fun u _ => ?_
          rw [Finset.mul_sum]
          refine sum_congr rfl fun v _ => ?_
          ring
      _ ≤ κ ^ k * (κ * Real.sqrt (∑ u, A u) * Real.sqrt (∑ v, Bv v)) :=
          mul_le_mul_of_nonneg_left step3 (pow_nonneg hκ0 k)
      _ = κ ^ (k + 1) * Real.sqrt (∑ i, ∑ i', a i * a i' * G i i' ^ (k + 1)) *
            Real.sqrt (∑ j, ∑ j', b j * b j' * H j j' ^ (k + 1)) := by
          rw [hsumA, hsumB, pow_succ]
          ring

end I13

open Finset in
/-- **(I13)** — proof of `CritFPTAS.bilinear_exp_moment`, with the same statement. -/
theorem bilinear_exp_moment_proof {V : Type*} [Fintype V] [DecidableEq V]
    {ιX ιY : Type*} [Fintype ιX] [Fintype ιY]
    (μX : ιX → ℝ) (vX : ιX → V → ℝ) (μY : ιY → ℝ) (vY : ιY → V → ℝ)
    (hμX : ∀ i, 0 ≤ μX i) (hμY : ∀ j, 0 ≤ μY j)
    (hvX : ∀ i w, 0 ≤ vX i w) (hvY : ∀ j w, 0 ≤ vY j w)
    (K : V → V → ℝ) (hK : ∀ u v, 0 ≤ K u v) {c c' κ B : ℝ} (hc : 0 ≤ c) (hc' : 0 ≤ c')
    (hκ : ∀ (x y : V → ℝ), (∀ w, 0 ≤ x w) → (∀ w, 0 ≤ y w) →
      ∑ u, ∑ v, x u * K u v * y v ≤ κ * Real.sqrt (∑ w, x w ^ 2) * Real.sqrt (∑ w, y w ^ 2))
    (hop : c' * κ ≤ c)
    (hX : ∑ i, ∑ i', μX i * μX i' * Real.exp (c * ∑ w, vX i w * vX i' w) ≤ B)
    (hY : ∑ j, ∑ j', μY j * μY j' * Real.exp (c * ∑ w, vY j w * vY j' w) ≤ B) :
    ∑ i, ∑ j, μX i * μY j *
      Real.exp (c' * ∑ u, ∑ v, vX i u * K u v * vY j v) ≤ B := by
  -- replace `κ` by `κ' = max κ 0 ≥ 0`
  set κ' : ℝ := max κ 0 with hκ'def
  have hκ'0 : 0 ≤ κ' := le_max_right _ _
  have hκ' : ∀ (x y : V → ℝ), (∀ w, 0 ≤ x w) → (∀ w, 0 ≤ y w) →
      ∑ u, ∑ v, x u * K u v * y v ≤ κ' * Real.sqrt (∑ w, x w ^ 2) * Real.sqrt (∑ w, y w ^ 2) := by
    intro x y hx hy
    refine (hκ x y hx hy).trans ?_
    have h1 := Real.sqrt_nonneg (∑ w, x w ^ 2)
    have h2 := Real.sqrt_nonneg (∑ w, y w ^ 2)
    have h3 : κ ≤ κ' := le_max_left _ _
    have := mul_nonneg h1 h2
    nlinarith
  have hop' : c' * κ' ≤ c := by
    rcases le_total κ 0 with h | h
    · rw [hκ'def, max_eq_right h, mul_zero]; exact hc
    · rw [hκ'def, max_eq_left h]; exact hop
  have hcκ0 : 0 ≤ c' * κ' := mul_nonneg hc' hκ'0
  -- notation
  set M : ιX → ιY → ℝ := fun i j => ∑ u, ∑ v, vX i u * K u v * vY j v with hM
  set G : ιX → ιX → ℝ := fun i i' => ∑ w, vX i w * vX i' w with hG
  set H : ιY → ιY → ℝ := fun j j' => ∑ w, vY j w * vY j' w with hH
  have hG0 : ∀ i i', 0 ≤ G i i' := fun i i' =>
    sum_nonneg fun w _ => mul_nonneg (hvX i w) (hvX i' w)
  have hH0 : ∀ j j', 0 ≤ H j j' := fun j j' =>
    sum_nonneg fun w _ => mul_nonneg (hvY j w) (hvY j' w)
  set A : ℕ → ℝ := fun k => ∑ i, ∑ i', μX i * μX i' * G i i' ^ k with hAdef
  set Bk : ℕ → ℝ := fun k => ∑ j, ∑ j', μY j * μY j' * H j j' ^ k with hBdef
  set S : ℕ → ℝ := fun k => ∑ i, ∑ j, μX i * μY j * M i j ^ k with hSdef
  have hA0 : ∀ k, 0 ≤ A k := fun k => sum_nonneg fun i _ => sum_nonneg fun i' _ =>
    mul_nonneg (mul_nonneg (hμX i) (hμX i')) (pow_nonneg (hG0 i i') k)
  have hBk0 : ∀ k, 0 ≤ Bk k := fun k => sum_nonneg fun j _ => sum_nonneg fun j' _ =>
    mul_nonneg (mul_nonneg (hμY j) (hμY j')) (pow_nonneg (hH0 j j') k)
  have hkey : ∀ k, S k ≤ κ' ^ k * Real.sqrt (A k) * Real.sqrt (Bk k) := fun k =>
    I13.moment_le vX vY hvX hvY K hK hκ'0 hκ' k μX μY hμX hμY
  have hBnn : 0 ≤ B := le_trans (sum_nonneg fun i _ => sum_nonneg fun i' _ =>
    mul_nonneg (mul_nonneg (hμX i) (hμX i')) (Real.exp_pos _).le) hX
  -- partial sums of the Gram series are below the exponential moments
  have hXpart : ∀ N, ∑ k ∈ range N, c ^ k / (Nat.factorial k : ℝ) * A k ≤ B := by
    intro N
    refine le_trans (le_of_eq ?_) (le_trans (sum_le_sum fun i _ => sum_le_sum fun i' _ =>
      mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg (mul_nonneg hc (hG0 i i')) N)
        (mul_nonneg (hμX i) (hμX i'))) hX)
    simp only [hAdef, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine sum_congr rfl fun i' _ => ?_
    refine sum_congr rfl fun k _ => ?_
    rw [mul_pow]
    ring
  have hYpart : ∀ N, ∑ k ∈ range N, c ^ k / (Nat.factorial k : ℝ) * Bk k ≤ B := by
    intro N
    refine le_trans (le_of_eq ?_) (le_trans (sum_le_sum fun j _ => sum_le_sum fun j' _ =>
      mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg (mul_nonneg hc (hH0 j j')) N)
        (mul_nonneg (hμY j) (hμY j'))) hY)
    simp only [hBdef, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine sum_congr rfl fun j' _ => ?_
    refine sum_congr rfl fun k _ => ?_
    rw [mul_pow]
    ring
  -- termwise Cauchy–Schwarz input
  have hterm : ∀ k, c' ^ k / (Nat.factorial k : ℝ) * S k ≤
      Real.sqrt (c ^ k / (Nat.factorial k : ℝ) * A k) *
        Real.sqrt (c ^ k / (Nat.factorial k : ℝ) * Bk k) := by
    intro k
    have hf : 0 < (Nat.factorial k : ℝ) := by exact_mod_cast Nat.factorial_pos k
    have hck : 0 ≤ c ^ k / (Nat.factorial k : ℝ) := div_nonneg (pow_nonneg hc k) hf.le
    have hc'k : 0 ≤ c' ^ k / (Nat.factorial k : ℝ) := div_nonneg (pow_nonneg hc' k) hf.le
    have hpow : (c' * κ') ^ k ≤ c ^ k := pow_le_pow_left₀ hcκ0 hop' k
    rw [Real.sqrt_mul hck, Real.sqrt_mul hck]
    calc c' ^ k / (Nat.factorial k : ℝ) * S k
        ≤ c' ^ k / (Nat.factorial k : ℝ) * (κ' ^ k * Real.sqrt (A k) * Real.sqrt (Bk k)) :=
          mul_le_mul_of_nonneg_left (hkey k) hc'k
      _ = (c' * κ') ^ k / (Nat.factorial k : ℝ) * (Real.sqrt (A k) * Real.sqrt (Bk k)) := by
          rw [mul_pow]; ring
      _ ≤ c ^ k / (Nat.factorial k : ℝ) * (Real.sqrt (A k) * Real.sqrt (Bk k)) := by
          gcongr
      _ = (Real.sqrt (c ^ k / (Nat.factorial k : ℝ)) * Real.sqrt (c ^ k / (Nat.factorial k : ℝ))) *
            (Real.sqrt (A k) * Real.sqrt (Bk k)) := by
          rw [Real.mul_self_sqrt hck]
      _ = Real.sqrt (c ^ k / (Nat.factorial k : ℝ)) * Real.sqrt (A k) *
            (Real.sqrt (c ^ k / (Nat.factorial k : ℝ)) * Real.sqrt (Bk k)) := by ring
  -- every partial sum of the bilinear series is `≤ B`
  have hpart : ∀ N, ∑ k ∈ range N, c' ^ k / (Nat.factorial k : ℝ) * S k ≤ B := by
    intro N
    have hck : ∀ k, 0 ≤ c ^ k / (Nat.factorial k : ℝ) := fun k =>
      div_nonneg (pow_nonneg hc k) (by positivity)
    calc ∑ k ∈ range N, c' ^ k / (Nat.factorial k : ℝ) * S k
        ≤ ∑ k ∈ range N, Real.sqrt (c ^ k / (Nat.factorial k : ℝ) * A k) *
            Real.sqrt (c ^ k / (Nat.factorial k : ℝ) * Bk k) := sum_le_sum fun k _ => hterm k
      _ ≤ Real.sqrt (∑ k ∈ range N, c ^ k / (Nat.factorial k : ℝ) * A k) *
            Real.sqrt (∑ k ∈ range N, c ^ k / (Nat.factorial k : ℝ) * Bk k) :=
          Real.sum_sqrt_mul_sqrt_le _ (fun k => mul_nonneg (hck k) (hA0 k))
            (fun k => mul_nonneg (hck k) (hBk0 k))
      _ ≤ Real.sqrt B * Real.sqrt B := by
          gcongr
          · exact hXpart N
          · exact hYpart N
      _ = B := Real.mul_self_sqrt hBnn
  -- the bilinear series sums to the left-hand side
  have hsum : HasSum (fun k => c' ^ k / (Nat.factorial k : ℝ) * S k)
      (∑ i, ∑ j, μX i * μY j * Real.exp (c' * M i j)) := by
    have h1 : ∀ i j, HasSum (fun k => μX i * μY j * ((c' * M i j) ^ k / (Nat.factorial k : ℝ)))
        (μX i * μY j * Real.exp (c' * M i j)) := fun i j => by
      rw [Real.exp_eq_exp_ℝ]
      exact (NormedSpace.expSeries_div_hasSum_exp (c' * M i j)).mul_left _
    have h2 := hasSum_sum fun i (_ : i ∈ (univ : Finset ιX)) =>
      hasSum_sum fun j (_ : j ∈ (univ : Finset ιY)) => h1 i j
    convert h2 using 1
    funext k
    simp only [hSdef, Finset.mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [mul_pow]
    ring
  exact le_of_tendsto' hsum.tendsto_sum_nat hpart

/-- **(I13)** (`proof/integration.md` lines 38–42).  Two independent nonnegative vector families,
each with the self-exponential-moment (I12) bounded by `B`, give for a nonnegative matrix `K` whose
Euclidean operator action is bounded by `κ` (`xᵀKy ≤ κ ‖x‖₂ ‖y‖₂`) and `c' κ ≤ c`:
`E e^{c' XᵀKY} ≤ B`.  Finite-probability form (`μX, μY` are the laws). -/
theorem bilinear_exp_moment {V : Type*} [Fintype V] [DecidableEq V]
    {ιX ιY : Type*} [Fintype ιX] [Fintype ιY]
    (μX : ιX → ℝ) (vX : ιX → V → ℝ) (μY : ιY → ℝ) (vY : ιY → V → ℝ)
    (hμX : ∀ i, 0 ≤ μX i) (hμY : ∀ j, 0 ≤ μY j)
    (hvX : ∀ i w, 0 ≤ vX i w) (hvY : ∀ j w, 0 ≤ vY j w)
    (K : V → V → ℝ) (hK : ∀ u v, 0 ≤ K u v) {c c' κ B : ℝ} (hc : 0 ≤ c) (hc' : 0 ≤ c')
    (hκ : ∀ (x y : V → ℝ), (∀ w, 0 ≤ x w) → (∀ w, 0 ≤ y w) →
      ∑ u, ∑ v, x u * K u v * y v ≤ κ * Real.sqrt (∑ w, x w ^ 2) * Real.sqrt (∑ w, y w ^ 2))
    (hop : c' * κ ≤ c)
    (hX : ∑ i, ∑ i', μX i * μX i' * Real.exp (c * ∑ w, vX i w * vX i' w) ≤ B)
    (hY : ∑ j, ∑ j', μY j * μY j' * Real.exp (c * ∑ w, vY j w * vY j' w) ≤ B) :
    ∑ i, ∑ j, μX i * μY j *
      Real.exp (c' * ∑ u, ∑ v, vX i u * K u v * vY j v) ≤ B :=
  bilinear_exp_moment_proof μX vX μY vY hμX hμY hvX hvY K hK hc hc' hκ hop hX hY

end CritFPTAS
