import CritFPTAS.SCClockAPI

/-!
# snclock node `prod_one_add_inv_grid_le` (RIEMANN-LOG, review item 5b)

Node file of the CLOCK-DISCRETE v1 plan (`reports/SCCLOCK-design.md` §10). The frozen statement is
`CritFPTAS.SCClock.prod_one_add_inv_grid_le` (`SCClockNodes.lean`), the discrete form of the
`(T/t)^B` factor of (N10):
`∏_{k<K} (1 + cε/(t + t_k)) ≤ e^{cε/t} ((t + t_K)/t)^c` for `c ≥ 0`, `t > 0`, `0 < ε < 1`.

Node-file convention (§10.2): namespace `CritFPTAS.SCClock.N`, main theorem named
`prod_one_add_inv_grid_le`, the frozen binders and conclusion verbatim, plus one appended hypothesis
`H_riemann_inv_grid` (the frozen statement of `riemann_inv_grid`, all binders quantified), which is
the node's only `may_assume` entry. `prod_one_add_inv_grid_le_proof` is the same theorem under the
name requested by the prover task.

Proof: `1 + x ≤ eˣ` termwise (`Real.prod_one_add_le_exp_sum`, Mathlib), so the product is at most
`exp (c · ∑_{k<K} ε/(t + t_k))`; `H_riemann_inv_grid` and `c ≥ 0` bound the exponent by
`cε/t + c log((t + t_K)/t)`; `Real.exp_add` and `Real.rpow_def_of_pos` (base positive by
`gridT_bounds`) give the right-hand side.

Reused: `Real.prod_one_add_le_exp_sum`, `Real.exp_le_exp`, `Real.exp_add`, `Real.rpow_def_of_pos`,
`Finset.mul_sum`, `mul_div_assoc` (Mathlib); `gridT_bounds` (`SCClockGrid`).
No hypotheses beyond the frozen ones and `H_riemann_inv_grid`; fully proved.
-/

namespace CritFPTAS.SCClock.N

open Finset CritFPTAS.SCClock

/-- The grid times are nonnegative for `ε < 1` (from `gridT_bounds`, `0 ≤ kε`) — used only here. -/
private theorem prod_one_add_inv_grid_le_gridT_nonneg {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (k : ℕ) : 0 ≤ gridT ε k :=
  le_trans (mul_nonneg (Nat.cast_nonneg k) hε0.le) (gridT_bounds hε1 k).1

theorem prod_one_add_inv_grid_le {c t ε : ℝ} (hc : 0 ≤ c) (ht : 0 < t) (hε0 : 0 < ε)
    (hε1 : ε < 1) (K : ℕ)
    (H_riemann_inv_grid : ∀ {t ε : ℝ}, 0 < t → 0 < ε → ε < 1 → ∀ (K : ℕ),
      ∑ k ∈ range K, ε / (t + gridT ε k) ≤ ε / t + Real.log ((t + gridT ε K) / t)) :
    ∏ k ∈ range K, (1 + c * ε / (t + gridT ε k)) ≤
      Real.exp (c * ε / t) * ((t + gridT ε K) / t) ^ c := by
  -- positivity of the denominators `t + t_k`
  have hpos : ∀ k : ℕ, 0 < t + gridT ε k := fun k =>
    add_pos_of_pos_of_nonneg ht (prod_one_add_inv_grid_le_gridT_nonneg hε0 hε1 k)
  -- step 1: `1 + x ≤ eˣ` termwise
  have h1 : ∏ k ∈ range K, (1 + c * ε / (t + gridT ε k)) ≤
      Real.exp (∑ k ∈ range K, c * ε / (t + gridT ε k)) :=
    Real.prod_one_add_le_exp_sum (range K) fun k =>
      div_nonneg (mul_nonneg hc hε0.le) (hpos k).le
  -- step 2: the exponent is `c` times the Riemann sum
  have hsum : ∑ k ∈ range K, c * ε / (t + gridT ε k) =
      c * ∑ k ∈ range K, ε / (t + gridT ε k) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => mul_div_assoc c ε (t + gridT ε k)
  -- step 3: the Riemann bound, scaled by `c ≥ 0`
  have h2 : c * ∑ k ∈ range K, ε / (t + gridT ε k) ≤
      c * ε / t + Real.log ((t + gridT ε K) / t) * c := by
    have := mul_le_mul_of_nonneg_left (H_riemann_inv_grid ht hε0 hε1 K) hc
    calc c * ∑ k ∈ range K, ε / (t + gridT ε k)
        ≤ c * (ε / t + Real.log ((t + gridT ε K) / t)) := this
      _ = c * ε / t + Real.log ((t + gridT ε K) / t) * c := by ring
  -- step 4: back to the product form
  have hbase : 0 < (t + gridT ε K) / t := div_pos (hpos K) ht
  calc ∏ k ∈ range K, (1 + c * ε / (t + gridT ε k))
      ≤ Real.exp (∑ k ∈ range K, c * ε / (t + gridT ε k)) := h1
    _ = Real.exp (c * ∑ k ∈ range K, ε / (t + gridT ε k)) := by rw [hsum]
    _ ≤ Real.exp (c * ε / t + Real.log ((t + gridT ε K) / t) * c) := Real.exp_le_exp.mpr h2
    _ = Real.exp (c * ε / t) * ((t + gridT ε K) / t) ^ c := by
      rw [Real.exp_add, Real.rpow_def_of_pos hbase]

/-- The node theorem under the name requested by the prover task (identical type). -/
theorem prod_one_add_inv_grid_le_proof {c t ε : ℝ} (hc : 0 ≤ c) (ht : 0 < t) (hε0 : 0 < ε)
    (hε1 : ε < 1) (K : ℕ)
    (H_riemann_inv_grid : ∀ {t ε : ℝ}, 0 < t → 0 < ε → ε < 1 → ∀ (K : ℕ),
      ∑ k ∈ range K, ε / (t + gridT ε k) ≤ ε / t + Real.log ((t + gridT ε K) / t)) :
    ∏ k ∈ range K, (1 + c * ε / (t + gridT ε k)) ≤
      Real.exp (c * ε / t) * ((t + gridT ε K) / t) ^ c := by
  exact prod_one_add_inv_grid_le hc ht hε0 hε1 K H_riemann_inv_grid

end CritFPTAS.SCClock.N
