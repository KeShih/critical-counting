import CriticalCounting.Ising.Series
import CriticalCounting.Ising.EqualityPort
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The Ising counting algorithm and its conditional correctness

This file formalizes the algorithm of Section 1 of *Critical Ising and Hard-Core Counting: compact
self-contained proof* as a Lean function, and proves its correctness **conditionally** on the
analytic estimates of the paper that are not formalized.  The paper (end of Sections 1.2 and 1.4):

> It justifies truncating at `K = O_Δ(log((n+2)/ε))` at `z = 1`.
> ...
> Finally telescope physical vertex removal on `G̃`. The true ratio is at most 8, and is uniformly
> bounded below even though the gadget uses parameter 1. ... Thus each ratio can be clipped to a
> fixed positive interval; additive error `O_Δ(ε/n)` per ratio suffices for the relative product.

## The algorithm (`runAlg`, `algorithm`)

Input: a list `order` of the vertices, a truncation order `K`, and an oracle
`orc : Finset V → V → ℕ → ℝ`, where `orc U x k` is meant to approximate the coefficient
`[z^k] B_{H[U]}(x)` (the paper computes it by its "numerical device", Sections 1.3–1.4 and
Appendix A, which is **not** formalized: it is an oracle with an accuracy hypothesis).  Starting
from `U = univ`, process `order` left to right; at the vertex `x` multiply the output by
`1 + ∑_{k=1}^{K} orc U x k` and erase `x` from `U`.  The queried pairs `(U, x)` are `queries`.

## Hypotheses (named, not proved here)

* `CoeffTail H A r` (from `Series.lean`): the paper's (2), `|[z^k] B_{H[U]}(x)| ≤ A r^{k−1}`;
* `OracleAccurate H orc K η U x`: `|orc U x k − [z^k] B_{H[U]}(x)| ≤ η` for `1 ≤ k ≤ K`;
* `RatioLB H ρ U x`: `ρ ≤ Z_{H[U]} / Z_{H[U] − x}` (the paper's uniform lower bound on the true
  ratio).  For the port expansion this is **proved** in `CriticalCounting.Ising.RatioBounds`
  (`portExpansion_ratioLB`, with `ρ = ratioConst Δ`), and the final theorem there,
  `portExpansion_algorithm_eps_of_coeffTail`, no longer assumes it.

The last two are required only at the pairs actually queried.

## Main results

* `ZPoly_one_pos`: if `−1 < t_e ≤ 1` for all edges, every residual partition function is positive.
* `step_bound`: one step has additive error at most `e := K η + A r^K / (1 − r)`.
* `algorithm_correct`: if `e ≤ ρ / 2` then the output is positive and
  `|log(output) − log Z_I(H)| ≤ |V| · 2e/ρ`.
* `algorithm_error_le_eps`: the same with the per-step budget `ερ/(4|V|)` for both error terms
  gives `|log(output) − log Z_I(H)| ≤ ε`.
* `tail_le_of_le_K`: for the paper's constants `A = 3d`, `r = 1 − 1/d`, the truncation order
  `K ≥ d log(12 d² N/(ερ))` makes the tail at most `ερ/(4N)`.
* `portExpansion_algorithm_correct`, `portExpansion_algorithm_eps`: the instance of the paper,
  the algorithm run on the equality-port expansion `G̃` of a simple graph `G` (any ordering of the
  ports), approximating `Z_I(G)`; the second with the explicit choices
  `K = ⌈d log(12 d² N/(ερ))⌉₊` and `η = ερ/(4N(K+1))`, `N = nΔ`, `d = Δ − 1`.

Deviations from the paper's wording: the paper clips each ratio to a fixed interval; here the
approximations are not clipped, and instead the hypothesis `e ≤ ρ/2` guarantees that every
approximate factor is at least `ρ/2 > 0`.  The error is stated for `log` of the output (a relative
error `exp(±δ)`).  The ordering of the vertices is arbitrary (any duplicate-free list of all
vertices); the paper removes "physical" vertices of `G̃` one at a time, which is the same thing.
The upper bound `8` on the true ratio is not needed for this error analysis (it is proved in
`CriticalCounting.Ising.RatioBounds`, `portExpansion_ratio_le`).
-/

noncomputable section

open Finset

namespace CriticalCounting.Ising

/-! ### Positivity of the residual partition functions -/

namespace WeightedMultigraph

variable {V E : Type*} (H : WeightedMultigraph V E)

lemma edgeFactor_nonneg {σ : V → Bool} {e : E} (h : |H.t e| ≤ 1) : 0 ≤ H.edgeFactor σ e := by
  have h' := abs_le.1 h
  unfold edgeFactor
  cases σ (H.fst e) <;> cases σ (H.snd e) <;> simp [spin] <;> linarith

/-- If `−1 < t_e ≤ 1` for every edge, the normalized partition function is positive: it is an
average of nonnegative products, and the constant configuration contributes `∏ (1 + t_e) > 0`. -/
theorem Z_pos [Fintype V] [DecidableEq V] [Fintype E] (ht : ∀ e, -1 < H.t e ∧ H.t e ≤ 1) :
    0 < H.Z := by
  unfold Z
  refine mul_pos (by positivity) ?_
  have hnn : ∀ σ, 0 ≤ ∏ e, H.edgeFactor σ e := fun σ =>
    prod_nonneg fun e _ => H.edgeFactor_nonneg (abs_le.2 ⟨(ht e).1.le, (ht e).2⟩)
  have h0 : 0 < ∏ e, H.edgeFactor (fun _ => true) e := prod_pos fun e _ => by
    simp only [edgeFactor, spin, if_true, mul_one]
    linarith [(ht e).1]
  exact h0.trans_le (single_le_sum (fun σ _ => hnn σ) (mem_univ _))

variable [Fintype V] [DecidableEq V] [Fintype E]

/-- **Positivity.** If `−1 < t_e ≤ 1` for every edge, then `Z_{H[U]}(1) > 0` for every `U`. -/
theorem ZPoly_one_pos (ht : ∀ e, -1 < H.t e ∧ H.t e ≤ 1) (U : Finset V) : 0 < H.ZPoly 1 U := by
  rw [ZPoly_one, ← Z_induce]
  exact (H.induce U).Z_pos fun e => ht e.1

/-- The empty residual has partition function `1`. -/
lemma ZPoly_empty (z : ℝ) : H.ZPoly z ∅ = 1 := by
  have h : H.inside ∅ = ∅ := by
    ext e
    simp [mem_inside]
  simp [ZPoly, h, filter_singleton, H.isEven_empty, (H.ncomp_eq_zero_iff).2 rfl]

end WeightedMultigraph

/-! ### The algorithm -/

section Algorithm

variable {V : Type*} [DecidableEq V]

/-- **The algorithm**, from residual `U` along the list `l`: at the vertex `x` the factor
`1 + ∑_{k=1}^{K} orc U x k` is multiplied in and `x` is erased from `U`. -/
def runAlg (orc : Finset V → V → ℕ → ℝ) (K : ℕ) : Finset V → List V → ℝ
  | _, [] => 1
  | U, x :: xs => (1 + ∑ k ∈ range K, orc U x (k + 1)) * runAlg orc K (U.erase x) xs

/-- The pairs `(U, x)` at which `runAlg` queries the oracle. -/
def queries : Finset V → List V → List (Finset V × V)
  | _, [] => []
  | U, x :: xs => (U, x) :: queries (U.erase x) xs

/-- **The algorithm** on the whole vertex set, processing `order` from `U = univ`. -/
def algorithm [Fintype V] (orc : Finset V → V → ℕ → ℝ) (K : ℕ) (order : List V) : ℝ :=
  runAlg orc K univ order

end Algorithm

/-! ### Hypotheses at a query -/

section Hypotheses

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]

/-- **Oracle accuracy at a query `(U, x)`:** `|orc U x k − [z^k] B_{H[U]}(x)| ≤ η` for
`1 ≤ k ≤ K`. -/
def OracleAccurate (H : WeightedMultigraph V E) (orc : Finset V → V → ℕ → ℝ) (K : ℕ) (η : ℝ)
    (U : Finset V) (x : V) : Prop :=
  ∀ k : ℕ, 1 ≤ k → k ≤ K → |orc U x k - PowerSeries.coeff k (H.Bser U x)| ≤ η

/-- **Ratio lower bound at a query `(U, x)`:** `ρ ≤ Z_{H[U]}(1) / Z_{H[U] − x}(1)`. -/
def RatioLB (H : WeightedMultigraph V E) (ρ : ℝ) (U : Finset V) (x : V) : Prop :=
  ρ ≤ H.ZPoly 1 U / H.ZPoly 1 (U.erase x)

end Hypotheses

/-! ### One step -/

/-- A real-analysis step: if `q ≥ ρ > 0` and `|a − q| ≤ e ≤ ρ/2`, then `a > 0` and
`|log a − log q| ≤ 2e/ρ`. -/
lemma abs_log_sub_log_le {a q ρ e : ℝ} (hρ : 0 < ρ) (hq : ρ ≤ q) (hae : |a - q| ≤ e)
    (he : e ≤ ρ / 2) : 0 < a ∧ |Real.log a - Real.log q| ≤ 2 * e / ρ := by
  have hq0 : 0 < q := hρ.trans_le hq
  have h1 := abs_le.1 hae
  have he0 : 0 ≤ e := (abs_nonneg _).trans hae
  have ha : ρ / 2 ≤ a := by linarith
  have ha0 : 0 < a := by linarith
  refine ⟨ha0, abs_le.2 ⟨?_, ?_⟩⟩
  · have hl := Real.log_le_sub_one_of_pos (div_pos hq0 ha0)
    rw [Real.log_div hq0.ne' ha0.ne'] at hl
    have h2 : q / a - 1 ≤ 2 * e / ρ := by
      rw [div_sub_one ha0.ne', div_le_div_iff₀ ha0 hρ]
      nlinarith [mul_le_mul_of_nonneg_right h1.1 hρ.le,
        mul_nonneg he0 (by linarith : 0 ≤ 2 * a - ρ)]
    linarith
  · have hl := Real.log_le_sub_one_of_pos (div_pos ha0 hq0)
    rw [Real.log_div ha0.ne' hq0.ne'] at hl
    have h2 : a / q - 1 ≤ 2 * e / ρ := by
      rw [div_sub_one hq0.ne', div_le_div_iff₀ hq0 hρ]
      nlinarith [mul_le_mul_of_nonneg_right h1.2 hρ.le,
        mul_nonneg he0 (by linarith : 0 ≤ 2 * q - ρ)]
    linarith

namespace WeightedMultigraph

variable {V E : Type*} {H : WeightedMultigraph V E} [Fintype V] [DecidableEq V] [Fintype E]

/-- **One step of the algorithm.** At a query `(U, x)` with `x ∈ U`, under the coefficient bound,
oracle accuracy and the ratio lower bound, the computed factor differs from the true ratio
`Z_{H[U]} / Z_{H[U] − x}` by at most `K η + A r^K / (1 − r)`. -/
theorem step_bound {A r : ℝ} (hT : H.CoeffTail A r) (hr0 : 0 ≤ r) (hr1 : r < 1)
    {orc : Finset V → V → ℕ → ℝ} {K : ℕ} {η ρ : ℝ} (hρ : 0 < ρ) {U : Finset V} {x : V}
    (hx : x ∈ U) (hacc : OracleAccurate H orc K η U x) (hrat : RatioLB H ρ U x) :
    |(1 + ∑ k ∈ range K, orc U x (k + 1)) - H.ZPoly 1 U / H.ZPoly 1 (U.erase x)| ≤
      K * η + A * r ^ K / (1 - r) := by
  have hZx : H.ZPoly 1 (U.erase x) ≠ 0 := by
    intro h
    unfold RatioLB at hrat
    rw [h, div_zero] at hrat
    linarith
  rw [ZPoly_one_eq_mul_tsum hT hr0 hr1 hx, mul_div_cancel_left₀ _ hZx]
  have h1 : |∑ k ∈ range K, (orc U x (k + 1) - PowerSeries.coeff (k + 1) (H.Bser U x))| ≤
      K * η := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ k ∈ range K, |orc U x (k + 1) - PowerSeries.coeff (k + 1) (H.Bser U x)|
        ≤ ∑ _k ∈ range K, η :=
          sum_le_sum fun k hk => hacc (k + 1) (by omega) (by simp only [mem_range] at hk; omega)
      _ = K * η := by simp
  have h2 := abs_tsum_sub_sum_le hT hr0 hr1 hx K
  rw [abs_sub_comm] at h2
  calc _ = |∑ k ∈ range K, (orc U x (k + 1) - PowerSeries.coeff (k + 1) (H.Bser U x)) +
        (∑ k ∈ range K, PowerSeries.coeff (k + 1) (H.Bser U x) -
          ∑' k, PowerSeries.coeff (k + 1) (H.Bser U x))| := by
        rw [sum_sub_distrib]
        congr 1
        ring
    _ ≤ _ := abs_add_le _ _
    _ ≤ _ := add_le_add h1 h2

/-! ### Correctness -/

/-- **Correctness along a list**, by induction: started at residual `U` on a duplicate-free list
`l ⊆ U`, the algorithm returns a positive number whose logarithm is within `|l| · 2e/ρ` of
`log Z_{H[U]} − log Z_{H[U ∖ l]}`. -/
theorem runAlg_spec {A r : ℝ} (hT : H.CoeffTail A r) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (orc : Finset V → V → ℕ → ℝ) (K : ℕ) {η ρ : ℝ} (hρ : 0 < ρ)
    (he : K * η + A * r ^ K / (1 - r) ≤ ρ / 2) :
    ∀ (l : List V) (U : Finset V), l.Nodup → (∀ x ∈ l, x ∈ U) →
      (∀ p ∈ queries U l, OracleAccurate H orc K η p.1 p.2 ∧ RatioLB H ρ p.1 p.2) →
      0 < runAlg orc K U l ∧
        |Real.log (runAlg orc K U l) -
            (Real.log (H.ZPoly 1 U) - Real.log (H.ZPoly 1 (U \ l.toFinset)))| ≤
          l.length * (2 * (K * η + A * r ^ K / (1 - r)) / ρ)
  | [], U, _, _, _ => by simp [runAlg]
  | x :: xs, U, hnd, hsub, hq => by
    obtain ⟨hxxs, hnd'⟩ := List.nodup_cons.1 hnd
    have hx : x ∈ U := hsub x List.mem_cons_self
    simp only [queries, List.mem_cons, forall_eq_or_imp] at hq
    obtain ⟨⟨hacc, hrat⟩, hq'⟩ := hq
    have ih := runAlg_spec hT hr0 hr1 orc K hρ he xs (U.erase x) hnd'
      (fun y hy => mem_erase.2 ⟨fun h => hxxs (h ▸ hy), hsub y (List.mem_cons_of_mem _ hy)⟩) hq'
    have hstep := step_bound hT hr0 hr1 hρ hx hacc hrat
    obtain ⟨ha, hlog⟩ := abs_log_sub_log_le hρ hrat hstep he
    have hZx : H.ZPoly 1 (U.erase x) ≠ 0 := by
      intro h
      unfold RatioLB at hrat
      rw [h, div_zero] at hrat
      linarith
    have hZ : H.ZPoly 1 U ≠ 0 := by
      intro h
      unfold RatioLB at hrat
      rw [h, zero_div] at hrat
      linarith
    have hlq : Real.log (H.ZPoly 1 U / H.ZPoly 1 (U.erase x)) =
        Real.log (H.ZPoly 1 U) - Real.log (H.ZPoly 1 (U.erase x)) := Real.log_div hZ hZx
    have hset : U \ (x :: xs).toFinset = U.erase x \ xs.toFinset := by
      rw [List.toFinset_cons, sdiff_insert, erase_sdiff_comm]
    refine ⟨mul_pos ha ih.1, ?_⟩
    change |Real.log ((1 + ∑ k ∈ range K, orc U x (k + 1)) * runAlg orc K (U.erase x) xs) - _| ≤ _
    rw [Real.log_mul ha.ne' ih.1.ne', hset, List.length_cons, Nat.cast_succ]
    rw [hlq] at hlog
    calc _ = |(Real.log (1 + ∑ k ∈ range K, orc U x (k + 1)) -
            (Real.log (H.ZPoly 1 U) - Real.log (H.ZPoly 1 (U.erase x)))) +
          (Real.log (runAlg orc K (U.erase x) xs) - (Real.log (H.ZPoly 1 (U.erase x)) -
            Real.log (H.ZPoly 1 (U.erase x \ xs.toFinset))))| := by
          congr 1
          ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := add_le_add hlog ih.2
      _ = _ := by ring

/-- **Conditional correctness of the algorithm.** Let `order` be a duplicate-free list of all
vertices.  Assume the coefficient bound `CoeffTail H A r` with `0 ≤ r < 1`, and at every query
`(U, x)` of the run, oracle accuracy `η` and the ratio lower bound `ρ > 0`.  If the per-step error
`e = K η + A r^K / (1 − r)` is at most `ρ / 2`, then the output is positive and
`|log(output) − log Z_I(H)| ≤ |V| · (2e/ρ)`. -/
theorem algorithm_correct {A r : ℝ} (hT : H.CoeffTail A r) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (orc : Finset V → V → ℕ → ℝ) (K : ℕ) {η ρ : ℝ} (hρ : 0 < ρ)
    (he : K * η + A * r ^ K / (1 - r) ≤ ρ / 2)
    (order : List V) (hnd : order.Nodup) (hall : ∀ x, x ∈ order)
    (hq : ∀ p ∈ queries univ order, OracleAccurate H orc K η p.1 p.2 ∧ RatioLB H ρ p.1 p.2) :
    0 < algorithm orc K order ∧
      |Real.log (algorithm orc K order) - Real.log H.Z| ≤
        Fintype.card V * (2 * (K * η + A * r ^ K / (1 - r)) / ρ) := by
  have h := runAlg_spec hT hr0 hr1 orc K hρ he order univ hnd (fun x _ => mem_univ x) hq
  have htf : order.toFinset = univ := eq_univ_of_forall fun x => List.mem_toFinset.2 (hall x)
  have hlen : order.length = Fintype.card V := by
    rw [← List.toFinset_card_of_nodup hnd, htf, card_univ]
  rw [htf, Finset.sdiff_self, ZPoly_empty, Real.log_one, sub_zero, hlen] at h
  rw [Z_eq_ZEven_univ, ← ZPoly_one]
  exact h

/-- **Error at most `ε`.** If both the oracle error `K η` and the truncation tail
`A r^K/(1 − r)` are at most `ερ/(4|V|)`, with `0 < ε ≤ 1`, then
`|log(output) − log Z_I(H)| ≤ ε`. -/
theorem algorithm_error_le_eps {A r : ℝ} (hT : H.CoeffTail A r) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (orc : Finset V → V → ℕ → ℝ) (K : ℕ) {η ρ ε : ℝ} (hρ : 0 < ρ) (hε1 : ε ≤ 1)
    (hV : 0 < Fintype.card V)
    (hK : A * r ^ K / (1 - r) ≤ ε * ρ / (4 * Fintype.card V))
    (hη : K * η ≤ ε * ρ / (4 * Fintype.card V))
    (order : List V) (hnd : order.Nodup) (hall : ∀ x, x ∈ order)
    (hq : ∀ p ∈ queries univ order, OracleAccurate H orc K η p.1 p.2 ∧ RatioLB H ρ p.1 p.2) :
    0 < algorithm orc K order ∧ |Real.log (algorithm orc K order) - Real.log H.Z| ≤ ε := by
  set N : ℝ := (Fintype.card V : ℝ)
  have hN : 1 ≤ N := by
    simp only [N]
    exact_mod_cast hV
  have hN0 : 0 < N := by linarith
  set e := K * η + A * r ^ K / (1 - r)
  have hK' := (le_div_iff₀ (by positivity)).1 hK
  have hη' := (le_div_iff₀ (by positivity)).1 hη
  have he4 : e * (4 * N) ≤ 2 * (ε * ρ) := by
    simp only [e]
    linarith
  have he : e ≤ ρ / 2 := by
    rw [le_div_iff₀ two_pos]
    nlinarith [mul_le_mul_of_nonneg_left hε1 hρ.le]
  obtain ⟨hpos, hbound⟩ := algorithm_correct hT hr0 hr1 orc K hρ he order hnd hall hq
  refine ⟨hpos, hbound.trans ?_⟩
  rw [mul_div_assoc', div_le_iff₀ hρ]
  linarith

end WeightedMultigraph

/-! ### The paper's constants -/

/-- `(1 − 1/d)^K ≤ exp(−K/d)` for `d ≥ 1`. -/
lemma one_sub_inv_pow_le_exp {d : ℝ} (hd : 1 ≤ d) (K : ℕ) :
    (1 - 1 / d) ^ K ≤ Real.exp (-(K / d)) := by
  have hd0 : 0 < d := by linarith
  have hb : 0 ≤ 1 - 1 / d := by
    rw [sub_nonneg, div_le_one hd0]
    exact hd
  have := Real.add_one_le_exp (-(1 / d))
  calc (1 - 1 / d) ^ K ≤ Real.exp (-(1 / d)) ^ K := pow_le_pow_left₀ hb (by linarith) K
    _ = Real.exp (-(K / d)) := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring

/-- **The truncation order of the paper.** For `A = 3d`, `r = 1 − 1/d` (`d ≥ 1`), any
`K ≥ d log(12 d² N/(ερ))` makes the truncation tail `A r^K/(1 − r)` at most `ερ/(4N)`. -/
theorem tail_le_of_le_K {d N ε ρ : ℝ} (hd : 1 ≤ d) (hN : 0 < N) (hε : 0 < ε) (hρ : 0 < ρ)
    {K : ℕ} (hK : d * Real.log (12 * d ^ 2 * N / (ε * ρ)) ≤ K) :
    3 * d * (1 - 1 / d) ^ K / (1 - (1 - 1 / d)) ≤ ε * ρ / (4 * N) := by
  have hd0 : 0 < d := by linarith
  set M := 12 * d ^ 2 * N / (ε * ρ) with hMdef
  have hM : 0 < M := by positivity
  have hlogM : Real.log M ≤ K / d := by
    rw [le_div_iff₀ hd0]
    linarith [mul_comm d (Real.log M)]
  have h2 : Real.exp (-(K / d)) ≤ M⁻¹ := by
    calc Real.exp (-(K / d)) ≤ Real.exp (-Real.log M) := Real.exp_le_exp.2 (by linarith)
      _ = M⁻¹ := by rw [Real.exp_neg, Real.exp_log hM]
  have h12 := (one_sub_inv_pow_le_exp hd K).trans h2
  have hLHS : 3 * d * (1 - 1 / d) ^ K / (1 - (1 - 1 / d)) = 3 * d ^ 2 * (1 - 1 / d) ^ K := by
    field_simp
    ring
  rw [hLHS]
  calc 3 * d ^ 2 * (1 - 1 / d) ^ K ≤ 3 * d ^ 2 * M⁻¹ := by gcongr
    _ = ε * ρ / (4 * N) := by
      rw [hMdef]
      field_simp
      ring

/-- The paper's truncation order `K = ⌈d log(12 d² N/(ερ))⌉₊`. -/
def truncOrder (d N ε ρ : ℝ) : ℕ := ⌈d * Real.log (12 * d ^ 2 * N / (ε * ρ))⌉₊

/-- The oracle tolerance `η = ερ/(4N(K+1))`. -/
def oracleTol (K : ℕ) (N ε ρ : ℝ) : ℝ := ε * ρ / (4 * N * (K + 1))

lemma natCast_mul_oracleTol_le (K : ℕ) {N ε ρ : ℝ} (hN : 0 < N) (hε : 0 < ε) (hρ : 0 < ρ) :
    K * oracleTol K N ε ρ ≤ ε * ρ / (4 * N) := by
  unfold oracleTol
  rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
  have : (0 : ℝ) ≤ ε * ρ * (4 * N) := by positivity
  nlinarith

/-! ### The instance of the paper: the equality-port expansion -/

section PortExpansion

open WeightedMultigraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **Conditional correctness for the paper's instance.** Run the algorithm on the equality-port
expansion `G̃ = portExpansion t P` of a simple graph `G` (any duplicate-free ordering of all
`nΔ` ports), with the paper's coefficient bound (2), `CoeffTail G̃ (3d) (1 − 1/d)` for some
`d ≥ 1` (the paper has `d = Δ − 1`), oracle accuracy `η` and ratio lower bound `ρ > 0` at the
queries.  If `e = Kη + 3d(1 − 1/d)^K/(1/d) ≤ ρ/2`, the output approximates `Z_I(G)`:
`|log(output) − log Z_I(G)| ≤ nΔ · 2e/ρ`. -/
theorem portExpansion_algorithm_correct (t : Sym2 V → ℝ) {Δ : ℕ} (P : PortAssignment G Δ)
    {d : ℝ} (hd : 1 ≤ d) (hT : (portExpansion t P).CoeffTail (3 * d) (1 - 1 / d))
    (orc : Finset (V × Fin Δ) → V × Fin Δ → ℕ → ℝ) (K : ℕ) {η ρ : ℝ} (hρ : 0 < ρ)
    (he : K * η + 3 * d * (1 - 1 / d) ^ K / (1 - (1 - 1 / d)) ≤ ρ / 2)
    (order : List (V × Fin Δ)) (hnd : order.Nodup) (hall : ∀ p, p ∈ order)
    (hq : ∀ p ∈ queries univ order,
      OracleAccurate (portExpansion t P) orc K η p.1 p.2 ∧ RatioLB (portExpansion t P) ρ p.1 p.2) :
    0 < algorithm orc K order ∧
      |Real.log (algorithm orc K order) - Real.log (ZSimple G t)| ≤
        (Fintype.card V * Δ : ℕ) *
          (2 * (K * η + 3 * d * (1 - 1 / d) ^ K / (1 - (1 - 1 / d))) / ρ) := by
  have hd0 : 0 < d := by linarith
  have hr0 : 0 ≤ 1 - 1 / d := by
    rw [sub_nonneg, div_le_one hd0]
    exact hd
  have hr1 : 1 - 1 / d < 1 := by
    have : 0 < 1 / d := by positivity
    linarith
  have h := algorithm_correct hT hr0 hr1 orc K hρ he order hnd hall hq
  rw [Z_portExpansion, card_ports_expand] at h
  exact h

/-- **The paper's instance with explicit parameters.** With `d = Δ − 1 ≥ 1`, `N = nΔ` ports,
`0 < ε ≤ 1`, truncation order `K = truncOrder d N ε ρ = ⌈d log(12 d² N/(ερ))⌉₊` and oracle
tolerance `η = ερ/(4N(K+1))`, the algorithm on `G̃` (any ordering of the ports) satisfies
`|log(output) − log Z_I(G)| ≤ ε`, conditionally on the coefficient bound (2), oracle accuracy and
the ratio lower bound `ρ` at the queries. -/
theorem portExpansion_algorithm_eps [Nonempty V] (t : Sym2 V → ℝ) {Δ : ℕ} (hΔ : 2 ≤ Δ)
    (P : PortAssignment G Δ)
    (hT : (portExpansion t P).CoeffTail (3 * ((Δ : ℝ) - 1)) (1 - 1 / ((Δ : ℝ) - 1)))
    (orc : Finset (V × Fin Δ) → V × Fin Δ → ℕ → ℝ) {ε ρ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hρ : 0 < ρ) (order : List (V × Fin Δ)) (hnd : order.Nodup) (hall : ∀ p, p ∈ order)
    (hq : ∀ p ∈ queries univ order,
      OracleAccurate (portExpansion t P) orc
          (truncOrder ((Δ : ℝ) - 1) (Fintype.card V * Δ : ℕ) ε ρ)
          (oracleTol (truncOrder ((Δ : ℝ) - 1) (Fintype.card V * Δ : ℕ) ε ρ)
            (Fintype.card V * Δ : ℕ) ε ρ) p.1 p.2 ∧
        RatioLB (portExpansion t P) ρ p.1 p.2) :
    0 < algorithm orc (truncOrder ((Δ : ℝ) - 1) (Fintype.card V * Δ : ℕ) ε ρ) order ∧
      |Real.log (algorithm orc (truncOrder ((Δ : ℝ) - 1) (Fintype.card V * Δ : ℕ) ε ρ) order) -
        Real.log (ZSimple G t)| ≤ ε := by
  set d : ℝ := (Δ : ℝ) - 1
  have hd : 1 ≤ d := by
    have : (2 : ℝ) ≤ Δ := by exact_mod_cast hΔ
    simp only [d]
    linarith
  have hd0 : 0 < d := by linarith
  have hr0 : 0 ≤ 1 - 1 / d := by
    rw [sub_nonneg, div_le_one hd0]
    exact hd
  have hr1 : 1 - 1 / d < 1 := by
    have : 0 < 1 / d := by positivity
    linarith
  have hV : 0 < Fintype.card (V × Fin Δ) := by
    rw [card_ports_expand]
    exact Nat.mul_pos Fintype.card_pos (by omega)
  have hVc : ((Fintype.card (V × Fin Δ) : ℕ) : ℝ) = ((Fintype.card V * Δ : ℕ) : ℝ) := by
    rw [card_ports_expand]
  have hN : (0 : ℝ) < ((Fintype.card V * Δ : ℕ) : ℝ) := by
    rw [← hVc]
    exact_mod_cast hV
  set K := truncOrder d (Fintype.card V * Δ : ℕ) ε ρ
  have hK : d * Real.log (12 * d ^ 2 * ((Fintype.card V * Δ : ℕ) : ℝ) / (ε * ρ)) ≤ K :=
    Nat.le_ceil _
  have htail := tail_le_of_le_K hd hN hε hρ hK
  have hη := natCast_mul_oracleTol_le K hN hε hρ
  have htail' : 3 * d * (1 - 1 / d) ^ K / (1 - (1 - 1 / d)) ≤
      ε * ρ / (4 * Fintype.card (V × Fin Δ)) := by
    rw [hVc]
    exact htail
  have hη' : K * oracleTol K (Fintype.card V * Δ : ℕ) ε ρ ≤
      ε * ρ / (4 * Fintype.card (V × Fin Δ)) := by
    rw [hVc]
    exact hη
  have h := algorithm_error_le_eps hT hr0 hr1 orc K hρ hε1 hV htail' hη' order hnd hall hq
  rw [Z_portExpansion] at h
  exact h

end PortExpansion

end CriticalCounting.Ising
