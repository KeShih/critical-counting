import CritFPTAS.SCClkRowsDefsStmt
import CritFPTAS.sngreenFinal
import CritFPTAS.Walks
import CritFPTAS.SCClockGrid

/-!
# scclkrows node `c12_GT` ([C12-GT]): proof (sorry-free)

Frozen statement: `SCClkRowsNodes.lean` v1, line 396 (`CritFPTAS.SCClkRows.N.c12_GT`), signature
copied verbatim from `frozen/scclkrows/plan/PlanSigs.lean` (node-file convention, design report
§11.2). No `may_assume` hypotheses. `c12_GT_proof` is the theorem under the prover-task name,
`c12_GT` the same theorem under its plan name, `c12_GT_asStmt : C12GTStmt d` the consumer form (used
by `c12_approx`, `tlim_pot`, `tlim_approx`, `row_disc`).

Source (clocks.md (C12): "`G T ≤ C G`" … "Since `G Q_t ≤ C t^{-2α} G`, the last inequality
follows"; observing.tex Lemma `clockmajor`: "`𝖳` is a fixed nonnegative matrix independent of the
model and observations").

## Proof

* **Splice** (`c12_GT_GQ_le`). `Q_u = C_q u^{-α} Σ_{m ≤ L} G_m = C_q u^{-α} G_{≤L}` with
  `L = ⌊u^{-α}⌋` (`c12_GT_greenLe_eq_sum`), and `G G_{≤L} ≤ (L+1) B G` entrywise
  (`SCGreen.splice_green_le`, `B ≥ sup_x Σ_y G(x,y)²` from `Walks.green_square_sum`, fixed before
  the graph). For `0 < u ≤ 1`, `L + 1 ≤ u^{-α} + 1 ≤ 2u^{-α}`, so `G Q_u ≤ 2 C_q B u^{-2α} G`.
* **Product** (`c12_GT_prod_le`, generic). If every factor `R_k` (`k < m`) is entrywise
  nonnegative and `g R_k ≤ a_k g` entrywise with `a_k ≥ 0`, then `∏_{k<m} R_k` (increasing order)
  is nonnegative and `g ∏_{k<m} R_k ≤ (∏_{k<m} a_k) g`: induction on `m` (`List.range_succ`,
  `List.prod_append`). Applied with `g = G`, `R_k = I + ε_j Q_{t_{k+1}}`,
  `a_k = 1 + ε_j · 2C_q B t_{k+1}^{-2α}` (`t_{k+1} = (k+1)δ/j ≤ δ ≤ 1` for `k < j`).
* **Riemann sum.** `∏(1 + x_k) ≤ exp Σ x_k` (`Real.add_one_le_exp`), `ε_j ≤ δ/j`
  (`SCClock.gridT_hit`), and `Σ_{k<j} (δ/j)((k+1)δ/j)^{-2α} ≤ δ^{1-2α}/(1-2α)`
  (`SCClock.riemann_rpow`, `2α < 1`).
* Constant: `C = e^δ · exp(2 C_q B δ^{1-2α}/(1-2α))`, independent of `j` and of the graph.

Reused (exact names): `SCGreen.splice_green_le`, `SCGreen.greenLe` (sngreenFinal / SCGreenDefs);
`Walks.green_square_sum` (Walks); `Walks.greenFn`, `Walks.greenLen`, `Walks.greenFn_nonneg`
(WalksDefs); `SCClock.gridT_hit`, `SCClock.riemann_rpow` (SCClockGrid); the proof of
`c12_GT_greenLe_eq_sum` is copied from `SCTransport.greenLe_eq_sum_greenLen`
(`SCTransportN_sop_splice.lean`, not in the root); the exponential/Riemann-sum step follows the
proof of the frozen-proved node `N.c16_disc`. Mathlib: `Real.one_le_rpow_of_pos_of_le_one_of_nonpos`,
`Real.rpow_add`, `Real.rpow_nonneg`, `Nat.floor_le`, `Real.add_one_le_exp`, `Real.exp_sum`,
`Finset.prod_le_prod₀`, `Matrix.mul_apply`, `Matrix.one_apply`. AI work, not human-reviewed.
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace CritFPTAS
namespace SCClkRows
namespace NP

open Finset SimpleGraph

section c12GThelpers

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)

/-- `G_{≤m} = Σ_{k ≤ m} G_k` (proof copied from `SCTransport.greenLe_eq_sum_greenLen`). -/
theorem c12_GT_greenLe_eq_sum (m : ℕ) (x y : V) :
    SCGreen.greenLe G d m x y = ∑ k ∈ range (m + 1), Walks.greenLen G d k x y := by
  unfold SCGreen.greenLe Walks.greenLen
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_ite_eq (range (m + 1)) p.1.length]
  simp only [Finset.mem_range, Nat.lt_succ_iff]

/-- `Q_u ≥ 0` entrywise for `C_q ≥ 0`, `u ≥ 0`. -/
theorem c12_GT_Qu_nonneg {α Cq : ℝ} (hCq : 0 ≤ Cq) {u : ℝ} (hu : 0 ≤ u) (x y : V) :
    0 ≤ Qu G d α Cq u x y := by
  unfold Qu
  refine mul_nonneg (mul_nonneg hCq (Real.rpow_nonneg hu _)) (sum_nonneg fun m _ => ?_)
  exact Finset.sum_nonneg fun _ _ => pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) _

/-- **`G Q_u ≤ 2 C_q B u^{-2α} G`** for `0 < u ≤ 1` (clocks.md (C12) "Since `G Q_t ≤ C t^{-2α} G`"):
`Q_u` has range `≤ u^{-α}`, so the splice `G G_{≤L} ≤ (L+1) B G` applies with `L + 1 ≤ 2u^{-α}`. -/
theorem c12_GT_GQ_le {α Cq B : ℝ} (hα : 0 ≤ α) (hCq : 0 ≤ Cq)
    (hB : ∀ x, ∑ y, Walks.greenFn G d x y ^ 2 ≤ B) {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1)
    (x z : V) :
    ∑ y, Walks.greenFn G d x y * Qu G d α Cq u y z ≤
      2 * Cq * B * u ^ (-(2 * α)) * Walks.greenFn G d x z := by
  have hB0 : 0 ≤ B := le_trans (Finset.sum_nonneg fun y _ => sq_nonneg _) (hB x)
  have hua : 1 ≤ u ^ (-α) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hu0 hu1 (by linarith)
  have hLle : ((⌊u ^ (-α)⌋₊ : ℕ) : ℝ) ≤ u ^ (-α) := Nat.floor_le (by positivity)
  have hQ : ∀ y, Qu G d α Cq u y z =
      Cq * u ^ (-α) * SCGreen.greenLe G d ⌊u ^ (-α)⌋₊ y z := by
    intro y
    unfold Qu
    rw [c12_GT_greenLe_eq_sum]
  have hsp := SCGreen.splice_green_le hB ⌊u ^ (-α)⌋₊ x z
  have hG0 := Walks.greenFn_nonneg G d x z
  have hpow : u ^ (-(2 * α)) = u ^ (-α) * u ^ (-α) := by
    rw [← Real.rpow_add hu0]
    congr 1
    ring
  calc ∑ y, Walks.greenFn G d x y * Qu G d α Cq u y z
      = Cq * u ^ (-α) * ∑ y, Walks.greenFn G d x y * SCGreen.greenLe G d ⌊u ^ (-α)⌋₊ y z := by
        rw [mul_sum]
        refine sum_congr rfl fun y _ => ?_
        rw [hQ]
        ring
    _ ≤ Cq * u ^ (-α) * ((((⌊u ^ (-α)⌋₊ : ℕ) : ℝ) + 1) * B * Walks.greenFn G d x z) :=
        mul_le_mul_of_nonneg_left hsp (by positivity)
    _ ≤ Cq * u ^ (-α) * ((2 * u ^ (-α)) * B * Walks.greenFn G d x z) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hB0) hG0
    _ = 2 * Cq * B * u ^ (-(2 * α)) * Walks.greenFn G d x z := by
        rw [hpow]
        ring

/-- `𝖳_j` with the grid index read in `ℕ`. In the frozen definition `Tj` the binder `k` of the factor
is elaborated in `ℝ` and the list `List.range j` is coerced to `List ℝ` (`k ↦ (k : ℝ)`, the same
list of values `0, …, j−1`); this rewrites it to the product over `k ∈ List.range j` in `ℕ`. -/
theorem c12_GT_Tj_eq (α δ Cq : ℝ) (j : ℕ) :
    Tj G d α δ Cq j = Real.exp δ • ((List.range j).map (fun k : ℕ =>
      (1 : Matrix V V ℝ) + epsJ δ j • Qu G d α Cq (((k : ℝ) + 1) * δ / j))).prod := by
  unfold Tj
  simp [← List.map_eq_flatMap, List.map_map, Function.comp_def]

/-- **Ordered products against a kernel** (generic): if every factor `R_k`, `k < m`, is entrywise
nonnegative and `g R_k ≤ a_k g` entrywise with `a_k ≥ 0`, then the ordered product
`∏_{k<m} R_k` is nonnegative and `g ∏_{k<m} R_k ≤ (∏_{k<m} a_k) g` entrywise. -/
theorem c12_GT_prod_le (g : V → V → ℝ) (R : ℕ → Matrix V V ℝ) (a : ℕ → ℝ) (m : ℕ)
    (hR0 : ∀ k < m, ∀ x y, 0 ≤ R k x y)
    (hRg : ∀ k < m, ∀ x z, ∑ y, g x y * R k y z ≤ a k * g x z) (ha : ∀ k < m, 0 ≤ a k) :
    (∀ x z, 0 ≤ ((List.range m).map R).prod x z) ∧
      ∀ x z, ∑ y, g x y * ((List.range m).map R).prod y z ≤ (∏ k ∈ range m, a k) * g x z := by
  induction m with
  | zero =>
    refine ⟨fun x z => ?_, fun x z => ?_⟩
    · simp only [List.range_zero, List.map_nil, List.prod_nil, Matrix.one_apply]
      split_ifs <;> norm_num
    · simp [Matrix.one_apply]
  | succ m ih =>
    obtain ⟨ih0, ihg⟩ := ih (fun k hk => hR0 k (by omega)) (fun k hk => hRg k (by omega))
      (fun k hk => ha k (by omega))
    have hP : ((List.range (m + 1)).map R).prod = ((List.range m).map R).prod * R m := by
      rw [List.range_succ, List.map_append, List.prod_append]
      simp
    rw [hP]
    have hRm := hR0 m (by omega)
    refine ⟨fun x z => ?_, fun x z => ?_⟩
    · rw [Matrix.mul_apply]
      exact sum_nonneg fun w _ => mul_nonneg (ih0 x w) (hRm w z)
    · have hA0 : 0 ≤ ∏ k ∈ range m, a k :=
        prod_nonneg fun k hk => ha k (by have := mem_range.1 hk; omega)
      simp_rw [Matrix.mul_apply]
      calc ∑ y, g x y * ∑ w, ((List.range m).map R).prod y w * R m w z
          = ∑ w, (∑ y, g x y * ((List.range m).map R).prod y w) * R m w z := by
            simp_rw [mul_sum, sum_mul]
            rw [sum_comm]
            exact sum_congr rfl fun w _ => sum_congr rfl fun y _ => by ring
        _ ≤ ∑ w, ((∏ k ∈ range m, a k) * g x w) * R m w z :=
            sum_le_sum fun w _ => mul_le_mul_of_nonneg_right (ihg x w) (hRm w z)
        _ = (∏ k ∈ range m, a k) * ∑ w, g x w * R m w z := by
            rw [mul_sum]
            exact sum_congr rfl fun w _ => by ring
        _ ≤ (∏ k ∈ range m, a k) * (a m * g x z) :=
            mul_le_mul_of_nonneg_left (hRg m (by omega) x z) hA0
        _ = (∏ k ∈ range (m + 1), a k) * g x z := by
            rw [prod_range_succ]
            ring

end c12GThelpers

/-- **[C12-GT]** (clocks.md (C12): "`G T ≤ C G`" … "Since `G Q_t ≤ C t^{-2α} G`, the last
inequality follows"; observing.tex Lemma `clockmajor`: "`𝖳` is a fixed nonnegative matrix
independent of the model and observations"). Discrete `𝖳_j`, uniformly in `j`. Proof under the
prover-task name. -/
theorem c12_GT_proof {d : ℕ} (hd : 2 ≤ d) {α δ Cq : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2) (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1) (hCq : 0 ≤ Cq) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ j : ℕ, 0 < j →
        (∀ x z, 0 ≤ Tj G d α δ Cq j x z) ∧
        ∀ x z, ∑ y, Walks.greenFn G d x y * Tj G d α δ Cq j y z ≤ C * Walks.greenFn G d x z := by
  obtain ⟨B, hB0, hB⟩ : ∃ B : ℝ, 0 ≤ B ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (∀ v, G.degree v ≤ d + 1) → ∀ x : V, ∑ y, Walks.greenFn G d x y ^ 2 ≤ B := by
    obtain ⟨B₀, hB₀⟩ := Walks.green_square_sum.{0} d hd
    exact ⟨max B₀ 0, le_max_right _ _,
      fun V _ _ G _ hdeg x => (hB₀ V G hdeg x).trans (le_max_left _ _)⟩
  have hβ0 : 0 ≤ 2 * α := by linarith
  have hβ1 : 2 * α < 1 := by linarith
  have hc0 : 0 ≤ 2 * Cq * B := by positivity
  refine ⟨Real.exp δ * Real.exp (2 * Cq * B * δ ^ (1 - 2 * α) / (1 - 2 * α)), by positivity,
    fun V _ _ G _ hdeg j hj => ?_⟩
  have hBV : ∀ x, ∑ y, Walks.greenFn G d x y ^ 2 ≤ B := hB V G hdeg
  have hjR : (0 : ℝ) < j := by exact_mod_cast hj
  have hε := SCClock.gridT_hit (τ := δ) hδ0.le hj
  have hεle : epsJ δ j ≤ δ / j := by unfold epsJ; exact hε.2.2.1
  have hε0 : 0 ≤ epsJ δ j := by unfold epsJ; exact hε.2.1
  have hu0 : ∀ k : ℕ, 0 < ((k : ℝ) + 1) * δ / j := fun k => by positivity
  have hu1 : ∀ k < j, ((k : ℝ) + 1) * δ / j ≤ 1 := by
    intro k hk
    rw [div_le_one hjR]
    have hkj : ((k : ℝ) + 1) ≤ j := by exact_mod_cast hk
    calc ((k : ℝ) + 1) * δ ≤ ((k : ℝ) + 1) * 1 := mul_le_mul_of_nonneg_left hδ1 (by positivity)
      _ ≤ j := by linarith
  -- the factors `R_k = I + ε_j Q_{t_{k+1}}` and the scalar majorants `a_k`
  have hR0 : ∀ k < j, ∀ x y,
      0 ≤ ((1 : Matrix V V ℝ) + epsJ δ j • Qu G d α Cq (((k : ℝ) + 1) * δ / j)) x y := by
    intro k _ x y
    rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have h1 : 0 ≤ (1 : Matrix V V ℝ) x y := by
      rw [Matrix.one_apply]
      split_ifs <;> norm_num
    exact add_nonneg h1 (mul_nonneg hε0 (c12_GT_Qu_nonneg G d hCq (hu0 k).le x y))
  have hRg : ∀ k < j, ∀ x z,
      ∑ y, Walks.greenFn G d x y *
          ((1 : Matrix V V ℝ) + epsJ δ j • Qu G d α Cq (((k : ℝ) + 1) * δ / j)) y z ≤
        (1 + epsJ δ j * (2 * Cq * B * (((k : ℝ) + 1) * δ / j) ^ (-(2 * α)))) *
          Walks.greenFn G d x z := by
    intro k hk x z
    have hGQ := c12_GT_GQ_le G d hα0.le hCq hBV (hu0 k) (hu1 k hk) x z
    have h1 : ∑ y, Walks.greenFn G d x y * (1 : Matrix V V ℝ) y z = Walks.greenFn G d x z := by
      simp [Matrix.one_apply]
    have hsplit : ∑ y, Walks.greenFn G d x y *
          ((1 : Matrix V V ℝ) + epsJ δ j • Qu G d α Cq (((k : ℝ) + 1) * δ / j)) y z =
        ∑ y, Walks.greenFn G d x y * (1 : Matrix V V ℝ) y z +
          epsJ δ j * ∑ y, Walks.greenFn G d x y * Qu G d α Cq (((k : ℝ) + 1) * δ / j) y z := by
      rw [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun y _ => ?_
      rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hsplit, h1]
    have h2 := mul_le_mul_of_nonneg_left hGQ hε0
    nlinarith
  have ha0 : ∀ k < j, 0 ≤ 1 + epsJ δ j * (2 * Cq * B * (((k : ℝ) + 1) * δ / j) ^ (-(2 * α))) := by
    intro k _
    have : 0 ≤ (((k : ℝ) + 1) * δ / j) ^ (-(2 * α)) := Real.rpow_nonneg (hu0 k).le _
    have : 0 ≤ epsJ δ j * (2 * Cq * B * (((k : ℝ) + 1) * δ / j) ^ (-(2 * α))) := by positivity
    linarith
  obtain ⟨hP0, hPg⟩ := c12_GT_prod_le (Walks.greenFn G d)
    (fun k => (1 : Matrix V V ℝ) + epsJ δ j • Qu G d α Cq (((k : ℝ) + 1) * δ / j))
    (fun k => 1 + epsJ δ j * (2 * Cq * B * (((k : ℝ) + 1) * δ / j) ^ (-(2 * α)))) j hR0 hRg ha0
  have hT : ∀ x z, Tj G d α δ Cq j x z = Real.exp δ *
      ((List.range j).map (fun k : ℕ =>
        (1 : Matrix V V ℝ) + epsJ δ j • Qu G d α Cq (((k : ℝ) + 1) * δ / j))).prod x z := by
    intro x z
    rw [c12_GT_Tj_eq, Matrix.smul_apply, smul_eq_mul]
  -- the scalar product is at most `exp(2 C_q B δ^{1-2α}/(1-2α))`
  have hx0 : ∀ k ∈ range j,
      0 ≤ epsJ δ j * (2 * Cq * B * (((k : ℝ) + 1) * δ / j) ^ (-(2 * α))) := fun k _ => by
    have : 0 ≤ (((k : ℝ) + 1) * δ / j) ^ (-(2 * α)) := Real.rpow_nonneg (hu0 k).le _
    positivity
  have hprod : ∏ k ∈ range j, (1 + epsJ δ j * (2 * Cq * B * (((k : ℝ) + 1) * δ / j) ^ (-(2 * α))))
      ≤ Real.exp (2 * Cq * B * δ ^ (1 - 2 * α) / (1 - 2 * α)) := by
    have h1 : ∏ k ∈ range j,
          (1 + epsJ δ j * (2 * Cq * B * (((k : ℝ) + 1) * δ / j) ^ (-(2 * α)))) ≤
        Real.exp (∑ k ∈ range j,
          epsJ δ j * (2 * Cq * B * (((k : ℝ) + 1) * δ / j) ^ (-(2 * α)))) := by
      rw [Real.exp_sum]
      refine prod_le_prod₀ (fun k hk => by linarith [hx0 k hk]) (fun k _ => ?_)
      have := Real.add_one_le_exp (epsJ δ j * (2 * Cq * B * (((k : ℝ) + 1) * δ / j) ^ (-(2 * α))))
      linarith
    refine h1.trans (Real.exp_le_exp.2 ?_)
    calc ∑ k ∈ range j, epsJ δ j * (2 * Cq * B * (((k : ℝ) + 1) * δ / j) ^ (-(2 * α)))
        ≤ ∑ k ∈ range j, 2 * Cq * B * ((δ / j) * (((k : ℝ) + 1) * (δ / j)) ^ (-(2 * α))) := by
          refine sum_le_sum fun k _ => ?_
          have huk : ((k : ℝ) + 1) * δ / j = ((k : ℝ) + 1) * (δ / j) := by ring
          rw [huk]
          have hp : 0 ≤ (((k : ℝ) + 1) * (δ / j)) ^ (-(2 * α)) :=
            Real.rpow_nonneg (by positivity) _
          calc epsJ δ j * (2 * Cq * B * (((k : ℝ) + 1) * (δ / j)) ^ (-(2 * α)))
              ≤ (δ / j) * (2 * Cq * B * (((k : ℝ) + 1) * (δ / j)) ^ (-(2 * α))) :=
                mul_le_mul_of_nonneg_right hεle (mul_nonneg hc0 hp)
            _ = 2 * Cq * B * ((δ / j) * (((k : ℝ) + 1) * (δ / j)) ^ (-(2 * α))) := by ring
      _ = 2 * Cq * B * ∑ k ∈ range j, (δ / j) * (((k : ℝ) + 1) * (δ / j)) ^ (-(2 * α)) := by
          rw [mul_sum]
      _ ≤ 2 * Cq * B * (((j : ℝ) * (δ / j)) ^ (1 - 2 * α) / (1 - 2 * α)) :=
          mul_le_mul_of_nonneg_left (SCClock.riemann_rpow hβ0 hβ1 (by positivity) j) hc0
      _ = 2 * Cq * B * δ ^ (1 - 2 * α) / (1 - 2 * α) := by
          rw [mul_div_cancel₀ δ hjR.ne']
          ring
  refine ⟨fun x z => ?_, fun x z => ?_⟩
  · rw [hT]
    exact mul_nonneg (Real.exp_pos δ).le (hP0 x z)
  · have hG0 := Walks.greenFn_nonneg G d x z
    calc ∑ y, Walks.greenFn G d x y * Tj G d α δ Cq j y z
        = Real.exp δ * ∑ y, Walks.greenFn G d x y *
            ((List.range j).map (fun k : ℕ =>
              (1 : Matrix V V ℝ) + epsJ δ j • Qu G d α Cq (((k : ℝ) + 1) * δ / j))).prod y z := by
          rw [mul_sum]
          refine sum_congr rfl fun y _ => ?_
          rw [hT]
          ring
      _ ≤ Real.exp δ * ((∏ k ∈ range j,
            (1 + epsJ δ j * (2 * Cq * B * (((k : ℝ) + 1) * δ / j) ^ (-(2 * α))))) *
              Walks.greenFn G d x z) :=
          mul_le_mul_of_nonneg_left (hPg x z) (Real.exp_pos δ).le
      _ ≤ Real.exp δ * (Real.exp (2 * Cq * B * δ ^ (1 - 2 * α) / (1 - 2 * α)) *
              Walks.greenFn G d x z) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hprod hG0) (Real.exp_pos δ).le
      _ = Real.exp δ * Real.exp (2 * Cq * B * δ ^ (1 - 2 * α) / (1 - 2 * α)) *
            Walks.greenFn G d x z := by ring

/-- **[C12-GT]** under its plan name (§11.2); signature verbatim from the frozen template. -/
theorem c12_GT {d : ℕ} (hd : 2 ≤ d) {α δ Cq : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2) (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1) (hCq : 0 ≤ Cq) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ j : ℕ, 0 < j →
        (∀ x z, 0 ≤ Tj G d α δ Cq j x z) ∧
        ∀ x z, ∑ y, Walks.greenFn G d x y * Tj G d α δ Cq j y z ≤ C * Walks.greenFn G d x z :=
  c12_GT_proof hd hα0 hα1 hδ0 hδ1 hCq

/-- Consumer form: the node discharges the `may_assume` proposition `C12GTStmt d`
(`SCClkRowsDefsStmt.lean`) used by `c12_approx`, `tlim_pot`, `tlim_approx` and `row_disc`. -/
theorem c12_GT_asStmt {d : ℕ} (hd : 2 ≤ d) : C12GTStmt d :=
  fun hα0 hα1 hδ0 hδ1 hCq => c12_GT hd hα0 hα1 hδ0 hδ1 hCq

end NP
end SCClkRows
end CritFPTAS
