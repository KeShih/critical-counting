import CriticalCounting.Walks.HardCore.Cyl
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Walks/HardCore/Fit: the kernel ridge fit (3.4)

Paper: *Critical Ising and hard-core counting by compressing walks* (December 2026), §3.1:

> Given finite positive samples `ν_t` of live histories of total mass at most one, fit the angles
> backwards from `Ŷ_H = 0`. On each history of `ν_t` apply `F` to the pulls of `Ŷ_{t+1}` and
> round within `τ` to obtain `r_t`. Set
>   `Ŷ_t = cᵀ Φ_t`, `c = argmin_b { ‖bᵀΦ_t − r_t‖²_{2,ν_t} + 2^{-2h} ‖b‖²_2 }`.          (3.4)
> This is one positive definite linear solve. Comparison with zero gives `‖c‖_1 ≤ A_h`, where
> `A_j = 3 · 2^j D_j`.

> In particular one may perform (3.4) without listing any features. With `K` the matrix in (3.6)
> on the sample and `W` its positive diagonal weight matrix, solve `(K + 2^{-2h} W^{-1}) b = r_t`.
> Then `Ŷ_t(P) = ∑_{P'} b_{P'} B_h(m(P, P'))` by the normal equations. An empty sample gives zero.

## Formalization

Generic part: features `Φ : ι → Ω → ℝ` (finite `ι`), a sample `pts : κ → Ω` with weights
`W : κ → ℝ` (positive) and targets `r : κ → ℝ`, penalty `ρ > 0`.

* `kerG Φ x y = ∑_j Φ_j(x) Φ_j(y)`; `KernelSolves`: `(K + ρ W⁻¹) b = r`;
  `coefOf Φ pts b = ∑_k b_k Φ(pts k)` (the coefficient vector `c`);
  `ridgeObj`: `∑_k W_k (cᵀΦ(pts k) − r_k)² + ρ ‖c‖²`.
* `fitted_eq_kernel`: `cᵀΦ(x) = ∑_k b_k K(x, pts k)` (any `b`);
  `l2sq_coefOf`: `‖c‖₂² = bᵀ K b` (any `b`).
* `normal_eq`: if `b` solves the kernel system, `c` satisfies the normal equations
  `∑_k W_k (cᵀΦ_k − r_k) Φ_k + ρ c = 0`; `ridgeObj_eq_add`: then
  `obj(c') = obj(c) + ∑_k W_k ((c' − c)ᵀ Φ_k)² + ρ ‖c' − c‖²`, so `c` is **the** minimiser
  (`ridgeObj_le`, `eq_of_ridgeObj_le`).
* `kernel_solvable`: for `W > 0`, `ρ > 0` the system has a solution (unique: `kernelSolves_unique`).
* `penalty_le`: comparison with zero, `ρ ‖c‖² ≤ ∑_k W_k r_k²`; `normal_test`: testing the normal
  equations by `c`, `∑ W Ŷ² + ρ‖c‖² = ∑ W r Ŷ`.

Cylinder specialisation (`Ω` = words of depth `t`, `ι` = cylinders of order `≤ h`):

* `kerG_cyl`: the kernel is `B_h(m(w, w'))` ((3.6));
* `predict_eq`: `Ŷ(w) = ∑_k b_k B_h(m(w, pts k)) = linCyl (coefficients) w`, the coefficient
  vector `coefPat` extended by zero is of order `≤ h`;
* `l1_coefPat_le`: if `∑ W ≤ 1` and `|r_k| ≤ r̄` then
  `‖c‖₁ ≤ √#{order ≤ h} · 2^h · r̄` (with `ρ = 2^{-2h}`), hence `≤ 3·2^h·D_h = A_h` for `r̄ ≤ 3`
  and `t ≤ |V| + 1` (`l1_coefPat_le_A`).

## Deviations

* The sample is indexed by an arbitrary finite type `κ` (repetitions allowed); the empirical norm
  is `∑_k W_k f(pts k)²`.
* "An empty sample gives zero": with `κ` empty, `coefOf` is zero (`coefOf_empty`).
* The paper's bound `‖c‖₁ ≤ A_h` needs `|r| ≤ 3`, i.e. the rounded responses `F(q) ± τ` with
  `F ∈ [0, 2)` and `τ < 1/2` (explicit hypothesis `|r_k| ≤ r̄`).
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CriticalCounting.Walks.HardCore

open Finset Real CriticalCounting

/-! ### Generic kernel ridge regression -/

section Generic

variable {Ω ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The kernel of the features. -/
def kerG (Φ : ι → Ω → ℝ) (x y : Ω) : ℝ := ∑ j, Φ j x * Φ j y

/-- The coefficient vector `c = ∑_k b_k Φ(pts k)`. -/
def coefOf (Φ : ι → Ω → ℝ) (pts : κ → Ω) (b : κ → ℝ) : ι → ℝ := fun j => ∑ k, b k * Φ j (pts k)

/-- The fitted function `cᵀ Φ`. -/
def fitted (Φ : ι → Ω → ℝ) (c : ι → ℝ) (x : Ω) : ℝ := ∑ j, c j * Φ j x

/-- The ridge objective (3.4) on a weighted sample. -/
def ridgeObj (Φ : ι → Ω → ℝ) (pts : κ → Ω) (W r : κ → ℝ) (ρ : ℝ) (c : ι → ℝ) : ℝ :=
  ∑ k, W k * (fitted Φ c (pts k) - r k) ^ 2 + ρ * ∑ j, c j ^ 2

/-- `b` solves the kernel system `(K + ρ W⁻¹) b = r`. -/
def KernelSolves (Φ : ι → Ω → ℝ) (pts : κ → Ω) (W r : κ → ℝ) (ρ : ℝ) (b : κ → ℝ) : Prop :=
  ∀ k, ∑ k', kerG Φ (pts k) (pts k') * b k' + ρ / W k * b k = r k

variable (Φ : ι → Ω → ℝ) (pts : κ → Ω)

lemma coefOf_empty [IsEmpty κ] (b : κ → ℝ) : coefOf Φ pts b = 0 := by
  funext j; simp [coefOf]

/-- `cᵀΦ(x) = ∑_k b_k K(x, pts k)`. -/
theorem fitted_eq_kernel (b : κ → ℝ) (x : Ω) :
    fitted Φ (coefOf Φ pts b) x = ∑ k, b k * kerG Φ x (pts k) := by
  simp only [fitted, coefOf, kerG, sum_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun k _ => sum_congr rfl fun j _ => by ring

/-- `‖c‖₂² = bᵀ K b`. -/
theorem l2sq_coefOf (b : κ → ℝ) :
    ∑ j, coefOf Φ pts b j ^ 2 = ∑ k, ∑ k', b k * b k' * kerG Φ (pts k) (pts k') := by
  have e : ∀ j, coefOf Φ pts b j ^ 2
      = ∑ k, ∑ k', b k * b k' * (Φ j (pts k) * Φ j (pts k')) := by
    intro j
    rw [coefOf, sq, sum_mul_sum]
    exact sum_congr rfl fun k _ => sum_congr rfl fun k' _ => by ring
  rw [sum_congr rfl fun j _ => e j, sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun k' _ => ?_
  rw [kerG, mul_sum]

/-- The fitted values on the sample are `K b`. -/
lemma fitted_pts (b : κ → ℝ) (k : κ) :
    fitted Φ (coefOf Φ pts b) (pts k) = ∑ k', kerG Φ (pts k) (pts k') * b k' := by
  rw [fitted_eq_kernel]; exact sum_congr rfl fun k' _ => mul_comm _ _

variable {W r : κ → ℝ} {ρ : ℝ}

/-- **The normal equations** for `c = coefOf b` when `b` solves the kernel system. -/
theorem normal_eq (hW : ∀ k, W k ≠ 0) {b : κ → ℝ} (hb : KernelSolves Φ pts W r ρ b) (j : ι) :
    ∑ k, W k * (fitted Φ (coefOf Φ pts b) (pts k) - r k) * Φ j (pts k)
      + ρ * coefOf Φ pts b j = 0 := by
  have hres : ∀ k, W k * (fitted Φ (coefOf Φ pts b) (pts k) - r k) = -(ρ * b k) := by
    intro k
    rw [fitted_pts, ← hb k]
    field_simp [hW k]
    ring
  simp only [hres, coefOf, mul_sum, ← sum_add_distrib]
  exact sum_eq_zero fun k _ => by ring

/-- Expansion of the objective around a solution of the normal equations. -/
theorem ridgeObj_eq_add (c : ι → ℝ)
    (hn : ∀ j, ∑ k, W k * (fitted Φ c (pts k) - r k) * Φ j (pts k) + ρ * c j = 0) (c' : ι → ℝ) :
    ridgeObj Φ pts W r ρ c' = ridgeObj Φ pts W r ρ c
      + ∑ k, W k * fitted Φ (fun j => c' j - c j) (pts k) ^ 2 + ρ * ∑ j, (c' j - c j) ^ 2 := by
  -- the cross term vanishes by the normal equations
  have hcross : ∑ k, W k * (fitted Φ c (pts k) - r k) * fitted Φ (fun j => c' j - c j) (pts k)
      + ρ * ∑ j, c j * (c' j - c j) = 0 := by
    have : ∑ j, (c' j - c j) * (∑ k, W k * (fitted Φ c (pts k) - r k) * Φ j (pts k)
        + ρ * c j) = 0 := sum_eq_zero fun j _ => by rw [hn j, mul_zero]
    rw [← this]
    simp only [fitted, mul_add, sum_add_distrib, mul_sum]
    congr 1
    · rw [sum_comm]
      exact sum_congr rfl fun k _ => sum_congr rfl fun j _ => by ring
    · exact sum_congr rfl fun j _ => by ring
  have hfit : ∀ k, fitted Φ c' (pts k) = fitted Φ c (pts k) + fitted Φ (fun j => c' j - c j) (pts k) := by
    intro k; simp only [fitted, ← sum_add_distrib]; exact sum_congr rfl fun j _ => by ring
  unfold ridgeObj
  simp only [hfit]
  have e1 : ∑ k, W k * (fitted Φ c (pts k) + fitted Φ (fun j => c' j - c j) (pts k) - r k) ^ 2
      = ∑ k, W k * (fitted Φ c (pts k) - r k) ^ 2
        + 2 * ∑ k, W k * (fitted Φ c (pts k) - r k) * fitted Φ (fun j => c' j - c j) (pts k)
        + ∑ k, W k * fitted Φ (fun j => c' j - c j) (pts k) ^ 2 := by
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun k _ => by ring
  have e2 : ∑ j, c' j ^ 2 = ∑ j, c j ^ 2 + 2 * ∑ j, c j * (c' j - c j) + ∑ j, (c' j - c j) ^ 2 := by
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => by ring
  rw [e1, e2]
  linear_combination 2 * hcross

/-- A solution of the normal equations minimises the ridge objective. -/
theorem ridgeObj_le (hW : ∀ k, 0 ≤ W k) (hρ : 0 ≤ ρ) (c : ι → ℝ)
    (hn : ∀ j, ∑ k, W k * (fitted Φ c (pts k) - r k) * Φ j (pts k) + ρ * c j = 0) (c' : ι → ℝ) :
    ridgeObj Φ pts W r ρ c ≤ ridgeObj Φ pts W r ρ c' := by
  rw [ridgeObj_eq_add Φ pts c hn c']
  have h1 : 0 ≤ ∑ k, W k * fitted Φ (fun j => c' j - c j) (pts k) ^ 2 :=
    sum_nonneg fun k _ => mul_nonneg (hW k) (sq_nonneg _)
  have h2 : 0 ≤ ρ * ∑ j, (c' j - c j) ^ 2 := mul_nonneg hρ (sum_nonneg fun j _ => sq_nonneg _)
  linarith

/-- The minimiser is unique (`ρ > 0`). -/
theorem eq_of_ridgeObj_le (hW : ∀ k, 0 ≤ W k) (hρ : 0 < ρ) (c : ι → ℝ)
    (hn : ∀ j, ∑ k, W k * (fitted Φ c (pts k) - r k) * Φ j (pts k) + ρ * c j = 0) (c' : ι → ℝ)
    (hle : ridgeObj Φ pts W r ρ c' ≤ ridgeObj Φ pts W r ρ c) : c' = c := by
  rw [ridgeObj_eq_add Φ pts c hn c'] at hle
  have h1 : 0 ≤ ∑ k, W k * fitted Φ (fun j => c' j - c j) (pts k) ^ 2 :=
    sum_nonneg fun k _ => mul_nonneg (hW k) (sq_nonneg _)
  have h2 : ∑ j, (c' j - c j) ^ 2 = 0 := by
    have h3 : 0 ≤ ∑ j, (c' j - c j) ^ 2 := sum_nonneg fun j _ => sq_nonneg _
    nlinarith
  funext j
  have := (sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (c' j - c j)).mp h2 j (mem_univ _)
  have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
  linarith

/-- **Comparison with zero**: `ρ ‖c‖² ≤ ∑_k W_k r_k²`. -/
theorem penalty_le (hW : ∀ k, 0 ≤ W k) (hρ : 0 ≤ ρ) (c : ι → ℝ)
    (hn : ∀ j, ∑ k, W k * (fitted Φ c (pts k) - r k) * Φ j (pts k) + ρ * c j = 0) :
    ρ * ∑ j, c j ^ 2 ≤ ∑ k, W k * r k ^ 2 := by
  have h := ridgeObj_le Φ pts hW hρ c hn 0
  have h0 : ∑ k, W k * (fitted Φ 0 (pts k) - r k) ^ 2 + ρ * ∑ j, (0 : ι → ℝ) j ^ 2
      = ∑ k, W k * r k ^ 2 := by
    simp [fitted]
  have h1 : 0 ≤ ∑ k, W k * (fitted Φ c (pts k) - r k) ^ 2 :=
    sum_nonneg fun k _ => mul_nonneg (hW k) (sq_nonneg _)
  unfold ridgeObj at h
  linarith

/-- **Testing the normal equations by `c`**: `∑ W Ŷ² + ρ ‖c‖² = ∑ W r Ŷ`. -/
theorem normal_test (c : ι → ℝ)
    (hn : ∀ j, ∑ k, W k * (fitted Φ c (pts k) - r k) * Φ j (pts k) + ρ * c j = 0) :
    ∑ k, W k * fitted Φ c (pts k) ^ 2 + ρ * ∑ j, c j ^ 2 = ∑ k, W k * r k * fitted Φ c (pts k) := by
  have h0 : ∑ j, c j * (∑ k, W k * (fitted Φ c (pts k) - r k) * Φ j (pts k) + ρ * c j) = 0 :=
    sum_eq_zero fun j _ => by rw [hn j, mul_zero]
  have e : ∑ j, c j * (∑ k, W k * (fitted Φ c (pts k) - r k) * Φ j (pts k) + ρ * c j)
      = ∑ k, W k * (fitted Φ c (pts k) - r k) * fitted Φ c (pts k) + ρ * ∑ j, c j ^ 2 := by
    simp only [mul_add, sum_add_distrib]
    congr 1
    · simp only [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun k _ => ?_
      calc ∑ j, c j * (W k * (fitted Φ c (pts k) - r k) * Φ j (pts k))
          = W k * (fitted Φ c (pts k) - r k) * ∑ j, c j * Φ j (pts k) := by
            rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
        _ = _ := rfl
    · rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
  rw [e] at h0
  have e2 : ∑ k, W k * (fitted Φ c (pts k) - r k) * fitted Φ c (pts k)
      = ∑ k, W k * fitted Φ c (pts k) ^ 2 - ∑ k, W k * r k * fitted Φ c (pts k) := by
    rw [← sum_sub_distrib]; exact sum_congr rfl fun k _ => by ring
  linarith

/-! #### Solvability -/

/-- The kernel system as a linear map. -/
def kernelMap (W : κ → ℝ) (ρ : ℝ) : (κ → ℝ) →ₗ[ℝ] (κ → ℝ) where
  toFun b k := ∑ k', kerG Φ (pts k) (pts k') * b k' + ρ / W k * b k
  map_add' b b' := by
    funext k; simp only [Pi.add_apply, mul_add, sum_add_distrib]; ring
  map_smul' a b := by
    funext k; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [mul_add, mul_sum]
    congr 1
    · exact sum_congr rfl fun k' _ => by ring
    · ring

lemma kernelMap_quad (hW : ∀ k, W k ≠ 0) (b : κ → ℝ) :
    ∑ k, b k * kernelMap Φ pts W ρ b k
      = ∑ j, coefOf Φ pts b j ^ 2 + ρ * ∑ k, b k ^ 2 / W k := by
  simp only [kernelMap, LinearMap.coe_mk, AddHom.coe_mk, mul_add, sum_add_distrib]
  rw [l2sq_coefOf, mul_sum]
  congr 1
  · exact sum_congr rfl fun k _ => by rw [mul_sum]; exact sum_congr rfl fun k' _ => by ring
  · exact sum_congr rfl fun k _ => by field_simp [hW k]

/-- **Solvability and uniqueness**: for positive weights and `ρ > 0`, `(K + ρ W⁻¹) b = r` has
exactly one solution. -/
theorem kernel_solvable (hW : ∀ k, 0 < W k) (hρ : 0 < ρ) (r : κ → ℝ) :
    ∃ b, KernelSolves Φ pts W r ρ b := by
  have hinj : Function.Injective (kernelMap Φ pts W ρ) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro b hb
    have hq := kernelMap_quad Φ pts (W := W) (ρ := ρ) (fun k => (hW k).ne') b
    rw [hb] at hq
    simp only [Pi.zero_apply, mul_zero, sum_const_zero] at hq
    have h1 : 0 ≤ ∑ j, coefOf Φ pts b j ^ 2 := sum_nonneg fun j _ => sq_nonneg _
    have h2 : 0 ≤ ∑ k, b k ^ 2 / W k := sum_nonneg fun k _ => div_nonneg (sq_nonneg _) (hW k).le
    have h3 : ∑ k, b k ^ 2 / W k = 0 := by nlinarith
    funext k
    have := (sum_eq_zero_iff_of_nonneg fun k _ => div_nonneg (sq_nonneg (b k)) (hW k).le).mp h3 k
      (mem_univ _)
    rw [div_eq_zero_iff] at this
    rcases this with h | h
    · exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h
    · exact absurd h (hW k).ne'
  obtain ⟨b, hb⟩ := LinearMap.injective_iff_surjective.mp hinj r
  exact ⟨b, fun k => congrFun hb k⟩

theorem kernelSolves_unique (hW : ∀ k, 0 < W k) (hρ : 0 < ρ) {b b' : κ → ℝ}
    (hb : KernelSolves Φ pts W r ρ b) (hb' : KernelSolves Φ pts W r ρ b') : b = b' := by
  have hq := kernelMap_quad Φ pts (W := W) (ρ := ρ) (fun k => (hW k).ne') (fun k => b k - b' k)
  have hz : kernelMap Φ pts W ρ (fun k => b k - b' k) = 0 := by
    have : (fun k => b k - b' k) = b - b' := rfl
    rw [this, map_sub]
    funext k
    simp only [Pi.sub_apply, Pi.zero_apply]
    have e1 := hb k
    have e2 := hb' k
    simp only [kernelMap, LinearMap.coe_mk, AddHom.coe_mk]
    linarith
  rw [hz] at hq
  simp only [Pi.zero_apply, mul_zero, sum_const_zero] at hq
  have h1 : 0 ≤ ∑ j, coefOf Φ pts (fun k => b k - b' k) j ^ 2 := sum_nonneg fun j _ => sq_nonneg _
  have h2 : 0 ≤ ∑ k, (b k - b' k) ^ 2 / W k :=
    sum_nonneg fun k _ => div_nonneg (sq_nonneg _) (hW k).le
  have h3 : ∑ k, (b k - b' k) ^ 2 / W k = 0 := by nlinarith
  funext k
  have := (sum_eq_zero_iff_of_nonneg fun k _ => div_nonneg (sq_nonneg (b k - b' k))
    (hW k).le).mp h3 k (mem_univ _)
  rw [div_eq_zero_iff] at this
  rcases this with h | h
  · have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h; linarith
  · exact absurd h (hW k).ne'

end Generic

/-! ### Cylinder features -/

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} (P : PortNumbering G d) (s : HState V d)

/-- The cylinder features of order `≤ h` at depth `t`. -/
def cylFeat (t h : ℕ) : {c : Pat V d t // order c ≤ h} → Word d t → ℝ := fun c => cyl P s c.1

/-- (3.6) for the feature kernel: `K(w, w') = B_h(m(w, w'))`. -/
theorem kerG_cyl {t : ℕ} (h : ℕ) (w w' : Word d t) :
    kerG (cylFeat P s t h) w w' = (Bker h #(agree P s w w') : ℝ) := by
  rw [← kernel P s h w w']
  unfold kerG cylFeat
  exact (sum_subtype _ (p := fun c => order c ≤ h) (by simp)
    (fun c => cyl P s c w * cyl P s c w')).symm

/-- Extension by zero of a coefficient vector on the cylinders of order `≤ h`. -/
def coefPat {t h : ℕ} (c : {c : Pat V d t // order c ≤ h} → ℝ) : Pat V d t → ℝ :=
  fun p => if hp : order p ≤ h then c ⟨p, hp⟩ else 0

lemma orderLE_coefPat {t h : ℕ} (c : {c : Pat V d t // order c ≤ h} → ℝ) :
    OrderLE h (coefPat c) := by
  intro p hp; simp [coefPat, not_le.mpr hp]

lemma sum_coefPat {t h : ℕ} (c : {c : Pat V d t // order c ≤ h} → ℝ) (f : ℝ → ℝ) (hf : f 0 = 0) :
    ∑ p, f (coefPat c p) = ∑ q, f (c q) := by
  rw [← sum_subset (subset_univ ({p : Pat V d t | order p ≤ h} : Finset _))
    (fun p _ hp => by simp only [mem_filter, mem_univ, true_and] at hp; simp [coefPat, hp, hf])]
  rw [sum_subtype _ (p := fun c => order c ≤ h) (by simp)]
  exact sum_congr rfl fun q _ => by simp [coefPat, q.2]

lemma l1_coefPat {t h : ℕ} (c : {c : Pat V d t // order c ≤ h} → ℝ) : l1 (coefPat c) = l1 c :=
  sum_coefPat c (fun x => |x|) abs_zero

lemma l2sq_coefPat {t h : ℕ} (c : {c : Pat V d t // order c ≤ h} → ℝ) :
    l2sq (coefPat c) = l2sq c := sum_coefPat c (fun x => x ^ 2) (by norm_num)

/-- **The kernel form of the fit**: with `c = ∑_k b_k Φ(pts k)`,
`Ŷ(w) = cᵀΦ(w) = ∑_k b_k B_h(m(w, pts k))`, and `Ŷ` is the cylinder combination with
coefficients `coefPat c` (of order `≤ h`). -/
theorem predict_eq {t h : ℕ} {κ : Type*} [Fintype κ] (pts : κ → Word d t) (b : κ → ℝ)
    (w : Word d t) :
    linCyl P s (coefPat (coefOf (cylFeat P s t h) pts b)) w
      = ∑ k, b k * (Bker h #(agree P s w (pts k)) : ℝ) ∧
    fitted (cylFeat P s t h) (coefOf (cylFeat P s t h) pts b) w
      = linCyl P s (coefPat (coefOf (cylFeat P s t h) pts b)) w := by
  have e : linCyl P s (coefPat (coefOf (cylFeat P s t h) pts b)) w
      = fitted (cylFeat P s t h) (coefOf (cylFeat P s t h) pts b) w := by
    rw [linCyl_eq_sum_order P s _ (orderLE_coefPat _) w]
    unfold fitted cylFeat
    rw [sum_subtype _ (p := fun c => order c ≤ h) (by simp)]
    exact sum_congr rfl fun q _ => by simp [coefPat, q.2]
  refine ⟨?_, e.symm⟩
  rw [e, fitted_eq_kernel]
  simp_rw [kerG_cyl]

/-- **Comparison with zero, quantitatively**: with `ρ = 2^{-2h}`, sample mass `∑ W ≤ 1` and
`|r_k| ≤ r̄`, the fitted coefficients satisfy `‖c‖₂ ≤ 2^h r̄` and `‖c‖₁ ≤ √#{order ≤ h} · 2^h r̄`. -/
theorem l1_coefPat_le {t h : ℕ} {κ : Type*} [Fintype κ] (pts : κ → Word d t) {W r : κ → ℝ}
    (hW : ∀ k, 0 < W k) (hW1 : ∑ k, W k ≤ 1) {rb : ℝ} (hrb : 0 ≤ rb) (hr : ∀ k, |r k| ≤ rb)
    {b : κ → ℝ} (hb : KernelSolves (cylFeat P s t h) pts W r ((2 : ℝ)⁻¹ ^ (2 * h)) b) :
    l2sq (coefOf (cylFeat P s t h) pts b) ≤ (2 ^ h * rb) ^ 2 ∧
    l1 (coefPat (coefOf (cylFeat P s t h) pts b))
      ≤ √(#{c : Pat V d t | order c ≤ h} : ℝ) * (2 ^ h * rb) := by
  set c := coefOf (cylFeat P s t h) pts b with hc
  have hρ : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ (2 * h) := by positivity
  have hn := normal_eq (cylFeat P s t h) pts (fun k => (hW k).ne') hb
  have hpen := penalty_le (cylFeat P s t h) pts (fun k => (hW k).le) hρ c hn
  have hr2 : ∑ k, W k * r k ^ 2 ≤ rb ^ 2 := by
    calc ∑ k, W k * r k ^ 2 ≤ ∑ k, W k * rb ^ 2 := by
          refine sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (hW k).le
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hr k) 2
      _ = (∑ k, W k) * rb ^ 2 := by rw [sum_mul]
      _ ≤ 1 * rb ^ 2 := mul_le_mul_of_nonneg_right hW1 (sq_nonneg _)
      _ = rb ^ 2 := one_mul _
  have h22 : (2 : ℝ) ^ (2 * h) * (2 : ℝ)⁻¹ ^ (2 * h) = 1 := by
    rw [← mul_pow]; norm_num
  have hl2 : l2sq c ≤ (2 ^ h * rb) ^ 2 := by
    unfold l2sq
    calc ∑ j, c j ^ 2 = (2 : ℝ) ^ (2 * h) * ((2 : ℝ)⁻¹ ^ (2 * h) * ∑ j, c j ^ 2) := by
          rw [← mul_assoc, h22, one_mul]
      _ ≤ (2 : ℝ) ^ (2 * h) * rb ^ 2 :=
          mul_le_mul_of_nonneg_left (hpen.trans hr2) (by positivity)
      _ = (2 ^ h * rb) ^ 2 := by rw [mul_pow, ← pow_mul, mul_comm h 2]
  refine ⟨hl2, ?_⟩
  calc l1 (coefPat c) ≤ √(#{c : Pat V d t | order c ≤ h} : ℝ) * √(l2sq (coefPat c)) :=
        l1_le_sqrt_card_mul_l2 (coefPat c) (orderLE_coefPat c)
    _ ≤ √(#{c : Pat V d t | order c ≤ h} : ℝ) * (2 ^ h * rb) := by
        apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
        rw [l2sq_coefPat]
        calc √(l2sq c) ≤ √((2 ^ h * rb) ^ 2) := sqrt_le_sqrt hl2
          _ = 2 ^ h * rb := sqrt_sq (by positivity)

lemma sqrt_natCast_le (N : ℕ) : √(N : ℝ) ≤ N := by
  rcases Nat.eq_zero_or_pos N with h | h
  · subst h; simp
  · have h1 : (1 : ℝ) ≤ N := by exact_mod_cast h
    calc √(N : ℝ) ≤ √((N : ℝ) ^ 2) := sqrt_le_sqrt (by nlinarith)
      _ = N := sqrt_sq (by positivity)

/-- The paper's form: `‖c‖₁ ≤ A_h = 3 · 2^h · D_h` with `D_h = ((d+1)(|V|+2))^{2h+2}`, for
responses `|r_k| ≤ 3` and depths `t ≤ |V| + 1`. -/
theorem l1_coefPat_le_A {t h : ℕ} (ht : t ≤ Fintype.card V + 1) {κ : Type*} [Fintype κ]
    (pts : κ → Word d t) {W r : κ → ℝ} (hW : ∀ k, 0 < W k) (hW1 : ∑ k, W k ≤ 1)
    (hr : ∀ k, |r k| ≤ 3) {b : κ → ℝ}
    (hb : KernelSolves (cylFeat P s t h) pts W r ((2 : ℝ)⁻¹ ^ (2 * h)) b) :
    l1 (coefPat (coefOf (cylFeat P s t h) pts b))
      ≤ 3 * 2 ^ h * (((d + 1) * (Fintype.card V + 2)) ^ (2 * h + 2) : ℕ) := by
  refine (l1_coefPat_le P s pts hW hW1 (by norm_num) hr hb).2.trans ?_
  have hN : √(#{c : Pat V d t | order c ≤ h} : ℝ)
      ≤ (((d + 1) * (Fintype.card V + 2)) ^ (2 * h + 2) : ℕ) :=
    (sqrt_natCast_le _).trans (by exact_mod_cast card_pat_le_D ht h)
  calc √(#{c : Pat V d t | order c ≤ h} : ℝ) * (2 ^ h * 3)
      ≤ (((d + 1) * (Fintype.card V + 2)) ^ (2 * h + 2) : ℕ) * (2 ^ h * 3) :=
        mul_le_mul_of_nonneg_right hN (by positivity)
    _ = _ := by ring

end CriticalCounting.Walks.HardCore
