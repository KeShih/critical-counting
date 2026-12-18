import CriticalCounting.Walks.Prop31.Predict.Visits
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.Order.Chebyshev

/-!
# Walks paper §9.2, (eq:predict): bins and the bound on the prediction (blueprint B4.2.9)

Paper (*Critical Ising and hard-core counting by compressing walks*, §9.2, "The sum of the
conditional means"):

> For an ordinary run ending before step `σ_0` put
>   `Q_t = E_t Σ_{j=t}^{σ_0−1} (M_t + M_j)^{r−2} (b'_j)²`
> before choosing slot `t`, and put `Q_t = 0` if `M_t = 0`. [...] Drop terms below `δ²` and group
> `(b'_t, M_t)` into dyadic bins, polynomially many by (eq:cancel). [...] Same-bin terms give
> `M_t^{2−r} Q_t ≳ (b'_t)² n_t`. Sum using Cauchy–Schwarz over bins.

Blueprint B4.2.9 (A-predict), step (5): for a visit `t` with `n_t ≥ N/(12L⁴)`: same-bin `t'` have
`μ_{t'} ≤ 2μ_t`, `β_{t'} ≥ 2^{−a−1}`, so `μ_t^{2−r}Q_t ≥ μ_t^{2−r}(3μ_t)^{r−2} 4^{−a−1} n_t`.

This file: dyadic levels `lev`, bins `InBin`, the prediction `predQ` (`= Q_t`), the hypotheses
`PredictData`, and the two per-bin estimates

* `Q_ge`: at a visit `t` of bin `(a, c)`, `η² 4^a n_t ≤ 3 μ_t^{2−r} Q_t`;
* `bin_sq_le`: if `N² ≤ 16k Σ_{visits} n_t` for the bin, then
  `(Σ_{visits} β_t)² ≤ 192k Σ_{visits} μ_t^{2−r} Q_t`.

The assembly (Cauchy–Schwarz over bins, union bound) is `PredictMain.lean`.

## Deviations

* Bins are `β_t ∈ [η2^a, η2^{a+1})` and `μ_t ∈ [η2^c/C_β, η2^{c+1}/C_β)` with `a, c ∈ ℕ` (levels
  measured from the threshold `η` = the paper's `δ²`), so every visit has `a, c ≤ lev(C_βC_M/η)`.
* `Q_t` is used as defined, without the convention `Q_t = 0` if `μ_t = 0` (at a visit `μ_t > 0`).
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset Real

namespace CriticalCounting.Walks.Prop31.Predict

namespace FinFilt

variable {Ω : Type*} [Fintype Ω] {F : FinFilt Ω}

/-! ### Dyadic levels -/

/-- The dyadic level of `x ≥ 1`: `2^{lev x} ≤ x < 2^{lev x + 1}`. -/
def lev (x : ℝ) : ℕ := Nat.log 2 ⌊x⌋₊

lemma two_pow_lev_le {x : ℝ} (hx : 1 ≤ x) : (2 : ℝ) ^ lev x ≤ x := by
  have h1 : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
  have h := Nat.pow_log_le_self 2 (show ⌊x⌋₊ ≠ 0 by omega)
  have h' : ((2 ^ lev x : ℕ) : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast h
  push_cast at h'
  exact h'.trans (Nat.floor_le (by linarith))

lemma lt_two_pow_lev_succ (x : ℝ) : x < (2 : ℝ) ^ (lev x + 1) := by
  have h := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) ⌊x⌋₊
  have h' : ⌊x⌋₊ + 1 ≤ 2 ^ (lev x + 1) := h
  have h'' : ((⌊x⌋₊ + 1 : ℕ) : ℝ) ≤ ((2 ^ (lev x + 1) : ℕ) : ℝ) := by exact_mod_cast h'
  push_cast at h''
  exact lt_of_lt_of_le (Nat.lt_floor_add_one x) h''

lemma lev_mono {x y : ℝ} (hxy : x ≤ y) : lev x ≤ lev y :=
  Nat.log_mono_right (Nat.floor_mono hxy)

/-- `lev x ≤ log₂ x` for `x ≥ 1`. -/
lemma lev_le_logb {x : ℝ} (hx : 1 ≤ x) : (lev x : ℝ) ≤ logb 2 x := by
  rw [le_logb_iff_rpow_le (by norm_num) (by linarith), rpow_natCast]
  exact two_pow_lev_le hx

/-! ### Bins and the prediction `Q_t` -/

/-- `t` is a visit to the bin `(a, c)`: `t ∈ [k₀, τ)`, `β_t ≥ η`, `lev(β_t/η) = a`,
`lev(μ_t C_β/η) = c`. -/
def InBin (τ : Ω → ℕ) (k₀ : ℕ) (β μ : ℕ → Ω → ℝ) (η Cβ : ℝ) (a c t : ℕ) (ω : Ω) : Prop :=
  k₀ ≤ t ∧ t < τ ω ∧ η ≤ β t ω ∧ lev (β t ω / η) = a ∧ lev (μ t ω * Cβ / η) = c

variable (F) in
/-- `Q_t = E[Σ_{t ≤ t' < τ} (μ_t + μ_{t'})^{r−2} β_{t'}² | ℱ_t]`. -/
def predQ (τ : Ω → ℕ) (β μ : ℕ → Ω → ℝ) (r : ℝ) (t : ℕ) (ω : Ω) : ℝ :=
  F.condE t (fun ω' => ∑ t' ∈ Ico t (τ ω'), (μ t ω' + μ t' ω') ^ (r - 2) * β t' ω' ^ 2) ω

/-- The number of dyadic levels used: `m = lev(C_β C_M/η)`. -/
def binCount (η Cβ CM : ℝ) : ℕ := lev (Cβ * CM / η)

lemma binCount_le_logb {η Cβ CM : ℝ} (h : 1 ≤ Cβ * CM / η) :
    (binCount η Cβ CM : ℝ) ≤ logb 2 (Cβ * CM / η) := lev_le_logb h

/-- The hypotheses of the prediction lemma: `τ ≤ T` a stopping time, `β, μ` adapted, and on the
window `[k₀, τ)`: `0 ≤ β ≤ C_β μ`, `0 ≤ μ ≤ C_M`. -/
structure PredictData (F : FinFilt Ω) (T : ℕ) (τ : Ω → ℕ) (k₀ : ℕ) (β μ : ℕ → Ω → ℝ)
    (Cβ CM : ℝ) : Prop where
  stop : F.IsStop τ
  le_T : ∀ ω, τ ω ≤ T
  β_meas : ∀ t, F.Meas t (β t)
  μ_meas : ∀ t, F.Meas t (μ t)
  β_nonneg : ∀ t ω, k₀ ≤ t → t < τ ω → 0 ≤ β t ω
  μ_nonneg : ∀ t ω, k₀ ≤ t → t < τ ω → 0 ≤ μ t ω
  β_le : ∀ t ω, k₀ ≤ t → t < τ ω → β t ω ≤ Cβ * μ t ω
  μ_le : ∀ t ω, k₀ ≤ t → t < τ ω → μ t ω ≤ CM
  Cβ_pos : 0 < Cβ

variable {T : ℕ} {τ : Ω → ℕ} {k₀ : ℕ} {β μ : ℕ → Ω → ℝ} {Cβ CM η : ℝ}

lemma inBin_adapted (D : PredictData F T τ k₀ β μ Cβ CM) (a c : ℕ) :
    Adapted F (InBin τ k₀ β μ η Cβ a c) := by
  intro t ω ω' h
  unfold InBin
  rw [D.stop.lt_iff h, D.β_meas t ω ω' h, D.μ_meas t ω ω' h]

lemma inBin_lt (D : PredictData F T τ k₀ β μ Cβ CM) {a c t : ℕ} {ω : Ω}
    (h : InBin τ k₀ β μ η Cβ a c t ω) : t < T :=
  lt_of_lt_of_le h.2.1 (D.le_T ω)

/-- The bin bounds. -/
lemma inBin_bounds (D : PredictData F T τ k₀ β μ Cβ CM) (hη : 0 < η) {a c t : ℕ} {ω : Ω}
    (h : InBin τ k₀ β μ η Cβ a c t ω) :
    η * 2 ^ a ≤ β t ω ∧ β t ω < η * 2 ^ (a + 1) ∧
      η / Cβ * 2 ^ c ≤ μ t ω ∧ μ t ω < η / Cβ * 2 ^ (c + 1) := by
  obtain ⟨hk, hτ, hβη, ha, hc⟩ := h
  have hCβ := D.Cβ_pos
  have hb1 : 1 ≤ β t ω / η := by rw [le_div_iff₀ hη]; linarith
  have hm1 : 1 ≤ μ t ω * Cβ / η := by
    have := D.β_le t ω hk hτ
    rw [le_div_iff₀ hη]; linarith
  have h1 := two_pow_lev_le hb1
  have h2 := lt_two_pow_lev_succ (β t ω / η)
  have h3 := two_pow_lev_le hm1
  have h4 := lt_two_pow_lev_succ (μ t ω * Cβ / η)
  rw [ha] at h1 h2
  rw [hc] at h3 h4
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [le_div_iff₀ hη] at h1; linarith
  · rw [div_lt_iff₀ hη] at h2; linarith
  · rw [le_div_iff₀ hη] at h3
    rw [div_mul_eq_mul_div, div_le_iff₀ hCβ]; linarith
  · rw [div_lt_iff₀ hη] at h4
    rw [div_mul_eq_mul_div, lt_div_iff₀ hCβ]; linarith

/-- **Same-bin comparison** (B4.2.9 step (5)): at a visit `t` of bin `(a, c)`,
`η² 4^a n_t ≤ 3 μ_t^{2−r} Q_t`. -/
theorem Q_ge (D : PredictData F T τ k₀ β μ Cβ CM) (hη : 0 < η) {r : ℝ} (hr1 : 1 ≤ r)
    (hr2 : r ≤ 2) {a c t : ℕ} {ω : Ω} (hv : InBin τ k₀ β μ η Cβ a c t ω) :
    η ^ 2 * 4 ^ a * F.vn T (InBin τ k₀ β μ η Cβ a c) t ω ≤
      3 * (μ t ω ^ (2 - r) * F.predQ τ β μ r t ω) := by
  classical
  set B := InBin τ k₀ β μ η Cβ a c with hB
  have hCβ := D.Cβ_pos
  have hBad : Adapted F B := inBin_adapted D a c
  -- the `ℱ_t`-measurable factor
  set h : Ω → ℝ := fun ω' => (3 * μ t ω') ^ (r - 2) * (η ^ 2 * 4 ^ a) with hh
  have hhm : F.Meas t h := (D.μ_meas t).comp (fun x => (3 * x) ^ (r - 2) * (η ^ 2 * 4 ^ a))
  have hfib : ∀ ω', F.same t ω ω' → h ω' * vN T B t ω' ≤
      ∑ t' ∈ Ico t (τ ω'), (μ t ω' + μ t' ω') ^ (r - 2) * β t' ω' ^ 2 := by
    intro ω' h'
    have hv' : B t ω' := (hBad t ω ω' h').1 hv
    have hμlo := (inBin_bounds D hη hv').2.2.1
    have hμpos : 0 < μ t ω' := lt_of_lt_of_le (by positivity) hμlo
    have hτT := D.le_T ω'
    unfold vN rem
    rw [mul_sum]
    -- restrict to `t' < τ ω'` (there are no visits after `τ`)
    rw [← sum_subset (Ico_subset_Ico_right hτT) (fun t' ht'T ht' => by
      have : ¬ B t' ω' := fun hb => ht' (mem_Ico.2 ⟨(mem_Ico.1 ht'T).1, hb.2.1⟩)
      simp [vind, this])]
    refine sum_le_sum fun t' ht' => ?_
    obtain ⟨htt', ht'τ⟩ := mem_Ico.1 ht'
    have hμ' : 0 ≤ μ t' ω' := D.μ_nonneg t' ω' (hv'.1.trans htt') ht'τ
    have hbase : 0 ≤ μ t ω' + μ t' ω' := by linarith
    by_cases hb : B t' ω'
    · simp only [vind, if_pos hb, mul_one, h]
      obtain ⟨hβlo, -, -, hμ'up⟩ := inBin_bounds D hη hb
      have h3 : μ t ω' + μ t' ω' ≤ 3 * μ t ω' := by
        have : η / Cβ * 2 ^ (c + 1) = 2 * (η / Cβ * 2 ^ c) := by ring
        linarith
      have hr : (3 * μ t ω') ^ (r - 2) ≤ (μ t ω' + μ t' ω') ^ (r - 2) :=
        rpow_le_rpow_of_nonpos (by linarith) h3 (by linarith)
      have hβ2 : η ^ 2 * 4 ^ a ≤ β t' ω' ^ 2 := by
        have e : η ^ 2 * (4 : ℝ) ^ a = (η * 2 ^ a) ^ 2 := by
          rw [mul_pow, ← pow_mul, mul_comm a 2, pow_mul]; norm_num
        rw [e]; exact pow_le_pow_left₀ (by positivity) hβlo 2
      exact mul_le_mul hr hβ2 (by positivity) (rpow_nonneg hbase _)
    · simp only [vind, if_neg hb, mul_zero]
      exact mul_nonneg (rpow_nonneg hbase _) (sq_nonneg _)
  have hQ : h ω * F.vn T B t ω ≤ F.predQ τ β μ r t ω := by
    unfold vn predQ
    rw [← condE_mul_left hhm]
    exact condE_le_of_fiber hfib
  have hμlo := (inBin_bounds D hη hv).2.2.1
  have hμpos : 0 < μ t ω := lt_of_lt_of_le (by positivity) hμlo
  have hfac : μ t ω ^ (2 - r) * h ω = 3 ^ (r - 2) * (η ^ 2 * 4 ^ a) := by
    simp only [h]
    rw [mul_rpow (by norm_num) hμpos.le, ← mul_assoc, mul_comm (μ t ω ^ (2 - r)),
      mul_assoc ((3 : ℝ) ^ (r - 2)), ← rpow_add hμpos]
    simp
  have h3 : (1 : ℝ) ≤ 3 * 3 ^ (r - 2) := by
    have : (3 : ℝ) ^ (-1 : ℝ) ≤ 3 ^ (r - 2) :=
      rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    rw [rpow_neg_one] at this
    linarith
  have hvn0 : 0 ≤ F.vn T B t ω := condE_nonneg (fun ω' => vN_nonneg t ω') ω
  have hμr : 0 ≤ μ t ω ^ (2 - r) := rpow_nonneg hμpos.le _
  calc η ^ 2 * 4 ^ a * F.vn T B t ω
      ≤ (3 * 3 ^ (r - 2)) * (η ^ 2 * 4 ^ a * F.vn T B t ω) :=
        le_mul_of_one_le_left (by positivity) h3
    _ = 3 * ((μ t ω ^ (2 - r) * h ω) * F.vn T B t ω) := by rw [hfac]; ring
    _ = 3 * (μ t ω ^ (2 - r) * (h ω * F.vn T B t ω)) := by ring
    _ ≤ 3 * (μ t ω ^ (2 - r) * F.predQ τ β μ r t ω) := by
        gcongr

/-- **One bin**: if `N² ≤ 16k Σ_{visits} n_t`, then `(Σ_{visits} β_t)² ≤ 192k Σ_{visits} μ_t^{2−r} Q_t`. -/
theorem bin_sq_le (D : PredictData F T τ k₀ β μ Cβ CM) (hη : 0 < η) {r : ℝ} (hr1 : 1 ≤ r)
    (hr2 : r ≤ 2) {k : ℕ} (a c : ℕ) (ω : Ω)
    (hgood : vN T (InBin τ k₀ β μ η Cβ a c) 0 ω ^ 2 ≤
      16 * k * ∑ t ∈ range T, vind (InBin τ k₀ β μ η Cβ a c) t ω *
        F.vn T (InBin τ k₀ β μ η Cβ a c) t ω) :
    (∑ t ∈ range T, vind (InBin τ k₀ β μ η Cβ a c) t ω * β t ω) ^ 2 ≤
      192 * k * ∑ t ∈ range T, vind (InBin τ k₀ β μ η Cβ a c) t ω *
        (μ t ω ^ (2 - r) * F.predQ τ β μ r t ω) := by
  classical
  set B := InBin τ k₀ β μ η Cβ a c
  set N := vN T B 0 ω
  have hNsum : N = ∑ t ∈ range T, vind B t ω := by simp only [N, vN, rem, range_eq_Ico]
  -- `Σ_{visits} β ≤ η 2^{a+1} N`
  have hβsum : 0 ≤ ∑ t ∈ range T, vind B t ω * β t ω ∧
      ∑ t ∈ range T, vind B t ω * β t ω ≤ η * 2 ^ (a + 1) * N := by
    rw [hNsum, mul_sum]
    constructor
    · refine sum_nonneg fun t _ => ?_
      unfold vind; split_ifs with hb
      · rw [one_mul]; exact le_trans (by positivity) (inBin_bounds D hη hb).1
      · simp
    · refine sum_le_sum fun t _ => ?_
      unfold vind; split_ifs with hb
      · rw [one_mul, mul_one]; exact (inBin_bounds D hη hb).2.1.le
      · simp
  -- `η² 4^a Σ_{visits} n_t ≤ 3 Σ_{visits} μ^{2−r} Q`
  have hQsum : η ^ 2 * 4 ^ a * ∑ t ∈ range T, vind B t ω * F.vn T B t ω ≤
      3 * ∑ t ∈ range T, vind B t ω * (μ t ω ^ (2 - r) * F.predQ τ β μ r t ω) := by
    rw [mul_sum, mul_sum]
    refine sum_le_sum fun t _ => ?_
    unfold vind; split_ifs with hb
    · simp only [one_mul]; exact Q_ge D hη hr1 hr2 hb
    · simp
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  calc (∑ t ∈ range T, vind B t ω * β t ω) ^ 2
      ≤ (η * 2 ^ (a + 1) * N) ^ 2 := pow_le_pow_left₀ hβsum.1 hβsum.2 2
    _ = 4 * (η ^ 2 * 4 ^ a) * N ^ 2 := by
        have e : (4 : ℝ) ^ a = (2 ^ a) ^ 2 := by
          rw [← pow_mul, mul_comm a 2, pow_mul]; norm_num
        rw [e]; ring
    _ ≤ 4 * (η ^ 2 * 4 ^ a) * (16 * k * ∑ t ∈ range T, vind B t ω * F.vn T B t ω) :=
        mul_le_mul_of_nonneg_left hgood (by positivity)
    _ = 64 * k * (η ^ 2 * 4 ^ a * ∑ t ∈ range T, vind B t ω * F.vn T B t ω) := by ring
    _ ≤ 64 * k * (3 * ∑ t ∈ range T, vind B t ω * (μ t ω ^ (2 - r) * F.predQ τ β μ r t ω)) :=
        mul_le_mul_of_nonneg_left hQsum (by positivity)
    _ = _ := by ring

end FinFilt

end CriticalCounting.Walks.Prop31.Predict
