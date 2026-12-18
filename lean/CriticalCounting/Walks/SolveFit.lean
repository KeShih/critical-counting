import CriticalCounting.Walks.Solve
import CriticalCounting.Walks.HardCore.Fit

/-!
# Walks/SolveFit: the computed kernel ridge fit (3.4) is the ridge minimiser

Paper: *Critical Ising and hard-core counting by compressing walks* (December 2026), §3.1:
> `Ŷ_t = cᵀΦ_t`, `c = argmin_b { ‖bᵀΦ_t − r_t‖²_{2,ν_t} + 2^{-2h} ‖b‖²_2 }`.          (3.4)
> This is one positive definite linear solve. ... With `K` the matrix in (3.6) on the sample and
> `W` its positive diagonal weight matrix, solve `(K + 2^{-2h} W^{-1}) b = r_t`. Then
> `Ŷ_t(P) = ∑_{P'} b_{P'} B_h(m(P, P'))` by the normal equations.

## Results

Generic part (features `Φ : ι → Ω → ℝ`, sample `pts : Fin m → Ω`, rational kernel matrix `Kq`
with `(Kq i j : ℝ) = K(pts i, pts j)`, rational weights `W > 0`, rational penalty `ρ > 0`,
rational responses `r`):

* `ridgeMatrix Kq W ρ = K + ρ W⁻¹` (computable over `ℚ`), `ridgeMatrix_posDef`: it is positive
  definite (`K` is a Gram matrix, `ρ W⁻¹` is a positive diagonal).
* **`ridge_kernelSolves`**: `b = solve m (K + ρ W⁻¹) r` satisfies `KernelSolves` of
  `HardCore/Fit.lean` (cast to `ℝ`).
* **`ridge_isMin`**: hence `c = ∑_k b_k Φ(pts k)` satisfies the normal equations and minimises the
  ridge objective (3.4) over all coefficient vectors (`normal_eq`, `ridgeObj_le`), and
  `cᵀΦ(x) = ∑_k b_k K(x, pts k)` (`fitted_eq_kernel`).

Cylinder part (`ridge_cyl`): with `K(w, w') = B_h(m(w, w'))` ((3.6)) and `ρ = 2^{-2h}`, the computed
`b` gives the ridge minimiser `c` over the order-`≤ h` cylinders, and the prediction is
`Ŷ(w) = ∑_k b_k B_h(m(w, pts k)) = linCyl (coefPat c) w`.

## Deviations

* The sample is indexed by `Fin m` (a list of histories with multiplicities).
* `ρ` is any positive rational; the paper's `2^{-2h}` is `(2⁻¹)^(2h)` in `ridge_cyl`.
-/

set_option linter.unusedSectionVars false

namespace CriticalCounting.Walks.Solve

open Matrix Finset CriticalCounting.Walks.HardCore

/-- The ridge system `K + ρ W⁻¹` (computable over `ℚ`). -/
def ridgeMatrix {m : ℕ} (Kq : Matrix (Fin m) (Fin m) ℚ) (W : Fin m → ℚ) (ρ : ℚ) :
    Matrix (Fin m) (Fin m) ℚ :=
  fun i j => Kq i j + if i = j then ρ / W i else 0

lemma qf_ridgeMatrix {m : ℕ} (Kq : Matrix (Fin m) (Fin m) ℚ) (W : Fin m → ℚ) (ρ : ℚ)
    (x : Fin m → ℚ) :
    x ⬝ᵥ (ridgeMatrix Kq W ρ *ᵥ x)
      = ∑ i, ∑ j, x i * x j * Kq i j + ρ * ∑ i, x i ^ 2 / W i := by
  simp only [dotProduct, mulVec, ridgeMatrix, add_mul, sum_add_distrib, mul_add, ite_mul,
    zero_mul, sum_ite_eq, mem_univ, if_true, mul_sum]
  congr 1
  · exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  · exact sum_congr rfl fun i _ => by ring

variable {Ω ι : Type*} [Fintype ι]

/-- **The ridge system is positive definite.** -/
theorem ridgeMatrix_posDef {m : ℕ} (Φ : ι → Ω → ℝ) (pts : Fin m → Ω)
    (Kq : Matrix (Fin m) (Fin m) ℚ) (hK : ∀ i j, (Kq i j : ℝ) = kerG Φ (pts i) (pts j))
    (W : Fin m → ℚ) (hW : ∀ k, 0 < W k) (ρ : ℚ) (hρ : 0 < ρ) :
    ∀ x, x ≠ 0 → 0 < x ⬝ᵥ (ridgeMatrix Kq W ρ *ᵥ x) := by
  intro x hx
  rw [qf_ridgeMatrix]
  have h1 : 0 ≤ ∑ i, ∑ j, x i * x j * Kq i j := by
    have e : ((∑ i, ∑ j, x i * x j * Kq i j : ℚ) : ℝ)
        = ∑ j, coefOf Φ pts (fun k => (x k : ℝ)) j ^ 2 := by
      rw [l2sq_coefOf]
      push_cast
      simp only [hK]
    have : (0 : ℝ) ≤ ((∑ i, ∑ j, x i * x j * Kq i j : ℚ) : ℝ) := by
      rw [e]; exact sum_nonneg fun j _ => sq_nonneg _
    exact_mod_cast this
  have h2 : 0 < ∑ i, x i ^ 2 / W i := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    refine lt_of_lt_of_le ?_ (single_le_sum (f := fun i => x i ^ 2 / W i)
      (fun j _ => div_nonneg (sq_nonneg _) (hW j).le) (mem_univ i))
    exact div_pos (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hi))) (hW i)
  have : 0 < ρ * ∑ i, x i ^ 2 / W i := mul_pos hρ h2
  linarith

/-- **The computed fit solves the kernel system** `(K + ρ W⁻¹) b = r`. -/
theorem ridge_kernelSolves {m : ℕ} (Φ : ι → Ω → ℝ) (pts : Fin m → Ω)
    (Kq : Matrix (Fin m) (Fin m) ℚ) (hK : ∀ i j, (Kq i j : ℝ) = kerG Φ (pts i) (pts j))
    (W : Fin m → ℚ) (hW : ∀ k, 0 < W k) (ρ : ℚ) (hρ : 0 < ρ) (r : Fin m → ℚ) :
    KernelSolves Φ pts (fun k => (W k : ℝ)) (fun k => (r k : ℝ)) (ρ : ℝ)
      (fun k => ((solve m (ridgeMatrix Kq W ρ) r k : ℚ) : ℝ)) := by
  have hsol := solve_posDef (ridgeMatrix Kq W ρ) (ridgeMatrix_posDef Φ pts Kq hK W hW ρ hρ) r
  intro k
  have hk := congrFun hsol k
  simp only [mulVec, dotProduct, ridgeMatrix, add_mul, sum_add_distrib, ite_mul, zero_mul,
    sum_ite_eq, mem_univ, if_true] at hk
  have hk' := congrArg (fun q : ℚ => (q : ℝ)) hk
  push_cast at hk'
  simp only [hK] at hk'
  exact hk'

/-- **The computed fit is the ridge minimiser (3.4).** With `b = solve (K + ρW⁻¹) r` and
`c = ∑_k b_k Φ(pts k)`: the normal equations hold, `c` minimises the ridge objective among all
coefficient vectors, and `cᵀΦ(x) = ∑_k b_k K(x, pts k)`. -/
theorem ridge_isMin {m : ℕ} (Φ : ι → Ω → ℝ) (pts : Fin m → Ω)
    (Kq : Matrix (Fin m) (Fin m) ℚ) (hK : ∀ i j, (Kq i j : ℝ) = kerG Φ (pts i) (pts j))
    (W : Fin m → ℚ) (hW : ∀ k, 0 < W k) (ρ : ℚ) (hρ : 0 < ρ) (r : Fin m → ℚ) :
    let b : Fin m → ℝ := fun k => ((solve m (ridgeMatrix Kq W ρ) r k : ℚ) : ℝ)
    (∀ j, ∑ k, (W k : ℝ) * (fitted Φ (coefOf Φ pts b) (pts k) - r k) * Φ j (pts k)
        + (ρ : ℝ) * coefOf Φ pts b j = 0) ∧
    (∀ c', ridgeObj Φ pts (fun k => (W k : ℝ)) (fun k => (r k : ℝ)) ρ (coefOf Φ pts b)
        ≤ ridgeObj Φ pts (fun k => (W k : ℝ)) (fun k => (r k : ℝ)) ρ c') ∧
    (∀ x, fitted Φ (coefOf Φ pts b) x = ∑ k, b k * kerG Φ x (pts k)) := by
  intro b
  have hb := ridge_kernelSolves Φ pts Kq hK W hW ρ hρ r
  have hn := normal_eq Φ pts (fun k => (by exact_mod_cast (hW k).ne' : (W k : ℝ) ≠ 0)) hb
  refine ⟨hn, fun c' => ridgeObj_le Φ pts (fun k => by exact_mod_cast (hW k).le)
    (by exact_mod_cast hρ.le) _ hn c', fun x => fitted_eq_kernel Φ pts b x⟩

/-! ### Cylinder features -/

section Cyl

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} (P : PortNumbering G d) (s : HState V d)

/-- **(3.4) on cylinder features.** With `K(w, w') = B_h(m(w, w'))`, `ρ = 2^{-2h}` and
`b = solve (K + ρ W⁻¹) r` (computed over `ℚ`), the coefficient vector
`c = ∑_k b_k Φ_t(pts k)` (order `≤ h`) satisfies the kernel system, minimises the ridge objective
(3.4), and the prediction is `Ŷ(w) = ∑_k b_k B_h(m(w, pts k)) = linCyl (coefPat c) w`. -/
theorem ridge_cyl {t h m : ℕ} (pts : Fin m → Word d t) (W : Fin m → ℚ) (hW : ∀ k, 0 < W k)
    (r : Fin m → ℚ) :
    let Kq : Matrix (Fin m) (Fin m) ℚ := fun i j => (Bker h #(agree P s (pts i) (pts j)) : ℚ)
    let b : Fin m → ℝ := fun k => ((solve m (ridgeMatrix Kq W ((2 : ℚ)⁻¹ ^ (2 * h))) r k : ℚ) : ℝ)
    KernelSolves (cylFeat P s t h) pts (fun k => (W k : ℝ)) (fun k => (r k : ℝ))
        ((2 : ℝ)⁻¹ ^ (2 * h)) b ∧
    (∀ c', ridgeObj (cylFeat P s t h) pts (fun k => (W k : ℝ)) (fun k => (r k : ℝ))
        ((2 : ℝ)⁻¹ ^ (2 * h)) (coefOf (cylFeat P s t h) pts b)
      ≤ ridgeObj (cylFeat P s t h) pts (fun k => (W k : ℝ)) (fun k => (r k : ℝ))
        ((2 : ℝ)⁻¹ ^ (2 * h)) c') ∧
    (∀ w, linCyl P s (coefPat (coefOf (cylFeat P s t h) pts b)) w
        = ∑ k, b k * (Bker h #(agree P s w (pts k)) : ℝ)) := by
  intro Kq b
  have hK : ∀ i j, (Kq i j : ℝ) = kerG (cylFeat P s t h) (pts i) (pts j) := by
    intro i j; rw [kerG_cyl]; simp [Kq]
  have hρ : (0 : ℚ) < (2 : ℚ)⁻¹ ^ (2 * h) := by positivity
  have hcast : (((2 : ℚ)⁻¹ ^ (2 * h) : ℚ) : ℝ) = (2 : ℝ)⁻¹ ^ (2 * h) := by push_cast; ring
  have h1 := ridge_kernelSolves (cylFeat P s t h) pts Kq hK W hW _ hρ r
  have h2 := (ridge_isMin (cylFeat P s t h) pts Kq hK W hW _ hρ r).2.1
  rw [hcast] at h1 h2
  exact ⟨h1, h2, fun w => (predict_eq P s pts b w).1⟩

end Cyl

end CriticalCounting.Walks.Solve
