import CritFPTAS.SCTransportN_res

/-!
# SC-TRANSPORT-A node [WK5T] `wk_step5_trunc`: proof

The statement of `wk_step5_trunc_proof` is verbatim the frozen node `SCTransport.wk_step5_trunc`
(`SCTransportNodes.lean:298`; Prop form `WK5TStmt.{u} d` in `SCTransportStmts`). Source:
`reports/WK-theta.md` §3.1, Step 5: "Since `rs > 1/2` and `log(1+s) ≥ s/2` on `(0,1]`, we get
`P(lifetime > 8r) ≤ (1+s)^{-8r} ≤ e^{-2}`." Imports only the proved, sorry-free
`SCTransportN_res` (and through it `SCTransportDefs`). No hypotheses beyond the frozen ones.
AI work, not human-reviewed.

Proof.
1. `WK5TAux.mthVisit_nonneg`: `0 ≤ mthVisit G d S m t v` (induction on `t`, `holdP0_nonneg`).
2. `WK5TAux.sum_mthVisit_le_one`: `Σ_{t < T} mthVisit G d S m t v ≤ 1` for all `T, m, v`
   (induction on `T`, for all `m, v` at once; the first step `t = 0` is peeled off with
   `Finset.sum_range_succ'`, then `holdP0_rowsum`). This is "the `m`-th visit happens at most once".
3. With `q = (1+s)⁻¹ ∈ [0,1]`, the series `killTail = Σ' t, q^t a_t` (`a_t = mthVisit … t v`) is
   summable (`summable_of_sum_range_le`, then domination `q^t a_t ≤ a_t`). Split it at
   `N = 8·2^k + 1` (`Summable.sum_add_tsum_nat_add`). The head is `≤ Σ_{t<N} a_t` since `q^t ≤ 1`;
   the tail is `≤ q^N Σ_{i} a_{i+N} ≤ q^N` (`Real.tsum_le_of_sum_range_le`, `Finset.sum_range_add`).
4. `q^N ≤ q^{8·2^k} = ((1+s)^{2^k})^{-8} ≤ 2^{-8} ≤ e^{-2}`, using Bernoulli
   `(1+s)^{2^k} ≥ 1 + 2^k s = 2` (`one_add_mul_le_pow`) in place of `log(1+x) ≥ x/2` (same bound,
   no logarithms), and `e^{-2} = (e^{-1/4})^8 ≥ (3/4)^8 ≥ 2^{-8}` (`Real.add_one_le_exp`).
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS
namespace SCTransport

open Finset

namespace WK5TAux

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}

/-- `mthVisit` is a probability, in particular nonnegative. -/
lemma mthVisit_nonneg (hdeg : ∀ v, G.degree v ≤ d + 1) (S : Finset V) :
    ∀ (t m : ℕ) (v : V), 0 ≤ mthVisit G d S m t v := by
  intro t
  induction t with
  | zero =>
    intro m v
    rw [mthVisit]
    split_ifs <;> norm_num
  | succ t ih =>
    intro m v
    rw [mthVisit]
    split_ifs
    · exact Finset.sum_nonneg fun y _ => mul_nonneg (holdP0_nonneg G hdeg v y) (ih _ y)
    · exact le_rfl
    · exact Finset.sum_nonneg fun y _ => mul_nonneg (holdP0_nonneg G hdeg v y) (ih _ y)

/-- One step of the padded walk preserves "partial sums at most one". -/
lemma sum_step_le_one (hdeg : ∀ v, G.degree v ≤ d + 1) (T : ℕ) (v : V) (f : ℕ → V → ℝ)
    (hf : ∀ y, ∑ t ∈ range T, f t y ≤ 1) :
    ∑ t ∈ range T, ∑ y, SCGen.holdP0 G d v y * f t y ≤ 1 := by
  calc ∑ t ∈ range T, ∑ y, SCGen.holdP0 G d v y * f t y
      = ∑ y, SCGen.holdP0 G d v y * ∑ t ∈ range T, f t y := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.mul_sum]
    _ ≤ ∑ y, SCGen.holdP0 G d v y * 1 :=
        Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hf y) (holdP0_nonneg G hdeg v y)
    _ = 1 := by simp only [mul_one]; exact holdP0_rowsum G v

/-- The `m`-th visit happens at most once: `Σ_{t < T} mthVisit G d S m t v ≤ 1`. -/
lemma sum_mthVisit_le_one (hdeg : ∀ v, G.degree v ≤ d + 1) (S : Finset V) :
    ∀ (T m : ℕ) (v : V), ∑ t ∈ range T, mthVisit G d S m t v ≤ 1 := by
  intro T
  induction T with
  | zero => intro m v; simp
  | succ T ih =>
    intro m v
    rw [Finset.sum_range_succ']
    by_cases hv : v ∈ S
    · by_cases hm2 : 2 ≤ m
      · have hm1 : m ≠ 1 := by omega
        have h0 : mthVisit G d S m 0 v = 0 := by
          rw [mthVisit]; simp [hm1]
        have hs : ∀ t, mthVisit G d S m (t + 1) v =
            ∑ y, SCGen.holdP0 G d v y * mthVisit G d S (m - 1) t y := by
          intro t; rw [mthVisit]; simp [hv, hm2]
        simp_rw [hs, h0, add_zero]
        exact sum_step_le_one G hdeg T v (fun t y => mthVisit G d S (m - 1) t y)
          (fun y => ih (m - 1) y)
      · have hs : ∀ t, mthVisit G d S m (t + 1) v = 0 := by
          intro t; rw [mthVisit]; simp [hv, hm2]
        simp_rw [hs, Finset.sum_const_zero, zero_add]
        rw [mthVisit]
        split_ifs <;> norm_num
    · have h0 : mthVisit G d S m 0 v = 0 := by
        rw [mthVisit]; simp [hv]
      have hs : ∀ t, mthVisit G d S m (t + 1) v =
          ∑ y, SCGen.holdP0 G d v y * mthVisit G d S m t y := by
        intro t; rw [mthVisit]; simp [hv]
      simp_rw [hs, h0, add_zero]
      exact sum_step_le_one G hdeg T v (fun t y => mthVisit G d S m t y) (fun y => ih m y)

/-- `(1 + 2^{-k})^{-(8·2^k+1)} ≤ e^{-2}` (W-K Step 5, "`(1+s)^{-8r} ≤ e^{-2}`" at `s = 1/r`,
`r = 2^k`). -/
lemma lifetime_le (k : ℕ) : ((1 + (1 / 2 : ℝ) ^ k)⁻¹) ^ (8 * 2 ^ k + 1) ≤ Real.exp (-2) := by
  set s : ℝ := (1 / 2 : ℝ) ^ k with hs
  have hs0 : 0 < s := by positivity
  set q : ℝ := (1 + s)⁻¹ with hq
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  -- Bernoulli: `(1+s)^{2^k} ≥ 1 + 2^k s = 2`
  have hB : (2 : ℝ) ≤ (1 + s) ^ (2 ^ k) := by
    have h := one_add_mul_le_pow (a := s) (by linarith) (2 ^ k)
    have h1 : ((2 ^ k : ℕ) : ℝ) * s = 1 := by
      rw [hs, Nat.cast_pow, Nat.cast_ofNat, ← mul_pow]; norm_num
    linarith
  have hq2 : q ^ (2 ^ k) ≤ 1 / 2 := by
    rw [hq, inv_pow, one_div]
    exact inv_anti₀ (by norm_num) hB
  have hq8 : q ^ (8 * 2 ^ k) ≤ (1 / 2 : ℝ) ^ 8 := by
    rw [mul_comm, pow_mul]
    exact pow_le_pow_left₀ (by positivity) hq2 8
  have hqN : q ^ (8 * 2 ^ k + 1) ≤ q ^ (8 * 2 ^ k) :=
    pow_le_pow_of_le_one hq0 hq1 (Nat.le_succ _)
  -- `e^{-2} = (e^{-1/4})^8 ≥ (3/4)^8 ≥ 2^{-8}`, from `x + 1 ≤ e^x` at `x = -1/4`
  have he1 : (3 / 4 : ℝ) ≤ Real.exp (-1 / 4) := by
    have := Real.add_one_le_exp (-1 / 4 : ℝ); linarith
  have he2 : Real.exp (-2) = Real.exp (-1 / 4) ^ 8 := by
    rw [← Real.exp_nat_mul]; congr 1; norm_num
  have he3 : (3 / 4 : ℝ) ^ 8 ≤ Real.exp (-1 / 4) ^ 8 := pow_le_pow_left₀ (by norm_num) he1 8
  have h256 : (1 / 2 : ℝ) ^ 8 ≤ (3 / 4 : ℝ) ^ 8 := by norm_num
  linarith

end WK5TAux

set_option linter.unusedVariables false in
open WK5TAux in
/-- **[WK5T] W-K Step 5, the lifetime tail** (`reports/WK-theta.md` §3.1, Step 5): "Since
`rs > 1/2` and `log(1+s) ≥ s/2` on `(0,1]`, we get `P(lifetime > 8r) ≤ (1+s)^{-8r} ≤ e^{-2}`." At
`s = 2^{-k}`, `r = 2^k`: the killed tail `P_v(N_S ≥ m)` (`killTail`) is at most `e^{-2}` plus the
probability that the unkilled padded walk makes its `m`-th visit to `S` by time `8r`
(`Σ_{t ≤ 8r} mthVisit S m t v`). Statement verbatim the frozen `SCTransport.wk_step5_trunc`
(the frozen hypothesis `hd : 2 ≤ d` is kept although this step does not use it). -/
theorem wk_step5_trunc_proof {d : ℕ} (hd : 2 ≤ d) {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v ≤ d + 1) (S : Finset V)
    (k m : ℕ) (v : V) :
    killTail G d ((1 / 2 : ℝ) ^ k) S m v ≤
      Real.exp (-2) + ∑ t ∈ range (8 * 2 ^ k + 1), mthVisit G d S m t v := by
  set s : ℝ := (1 / 2 : ℝ) ^ k with hs
  have hs0 : 0 < s := by positivity
  set q : ℝ := (1 + s)⁻¹ with hq
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  set N : ℕ := 8 * 2 ^ k + 1 with hN
  set a : ℕ → ℝ := fun t => mthVisit G d S m t v with ha
  have ha0 : ∀ t, 0 ≤ a t := fun t => mthVisit_nonneg G hdeg S t m v
  have haS : ∀ n, ∑ t ∈ range n, a t ≤ 1 := fun n => sum_mthVisit_le_one G hdeg S n m v
  have hasum : Summable a := summable_of_sum_range_le ha0 haS
  have hf0 : ∀ t, 0 ≤ q ^ t * a t := fun t => mul_nonneg (pow_nonneg hq0 t) (ha0 t)
  have hfa : ∀ t, q ^ t * a t ≤ a t := fun t => mul_le_of_le_one_left (ha0 t) (pow_le_one₀ hq0 hq1)
  have hfsum : Summable (fun t => q ^ t * a t) := Summable.of_nonneg_of_le hf0 hfa hasum
  have hkill : killTail G d s S m v = ∑' t, q ^ t * a t := rfl
  rw [hkill, ← hfsum.sum_add_tsum_nat_add N]
  have h1 : ∑ t ∈ range N, q ^ t * a t ≤ ∑ t ∈ range N, a t :=
    Finset.sum_le_sum fun t _ => hfa t
  have h2 : ∑' i, q ^ (i + N) * a (i + N) ≤ q ^ N := by
    refine Real.tsum_le_of_sum_range_le (fun i => hf0 (i + N)) fun n => ?_
    have hshift : ∑ i ∈ range n, a (i + N) ≤ 1 := by
      have h := haS (N + n)
      rw [Finset.sum_range_add] at h
      have hN0 : 0 ≤ ∑ t ∈ range N, a t := Finset.sum_nonneg fun t _ => ha0 t
      have hc : ∑ i ∈ range n, a (i + N) = ∑ i ∈ range n, a (N + i) :=
        Finset.sum_congr rfl fun i _ => by rw [add_comm]
      linarith
    calc ∑ i ∈ range n, q ^ (i + N) * a (i + N)
        ≤ ∑ i ∈ range n, q ^ N * a (i + N) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
            (pow_le_pow_of_le_one hq0 hq1 (Nat.le_add_left N i)) (ha0 _)
      _ = q ^ N * ∑ i ∈ range n, a (i + N) := by rw [Finset.mul_sum]
      _ ≤ q ^ N * 1 := mul_le_mul_of_nonneg_left hshift (pow_nonneg hq0 N)
      _ = q ^ N := mul_one _
  have h3 : q ^ N ≤ Real.exp (-2) := lifetime_le k
  linarith

end SCTransport
end CritFPTAS
