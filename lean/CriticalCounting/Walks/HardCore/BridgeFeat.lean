import CriticalCounting.Walks.HardCore.BridgeNormal

/-!
# Walks/HardCore/BridgeFeat: a solution of the kernel normal equations is a global minimiser

Paper: *Critical Ising and hard-core counting by compressing walks* (December 2026), §3.3
(lane HC-bridge, deliverable 1(b), the real part):

> Each coefficient vector can be restricted to the span of the sample feature vectors, since the
> orthogonal part only adds a penalty. With `K` from (3.6) at order `l`, using span coefficients `b`
> gives sample values `Kb` and squared norm `bᵀKb`.

## Result

A generic penalised least-squares problem in feature space: features `Φ : ι → Fin N → ℝ` at `N`
sample points, blocks `B`, rows `R`, weights `W_k ≥ 0`, affine residuals
`resF_{kr}(γ) = e_{kr} + ∑_b a_{krb} ⟨γ_b, Φ(P_k)⟩` and penalty `λ ∑_b π_b ‖γ_b‖²` (`λ, π ≥ 0`).

* **`objF_min`**: if span coefficients `β` satisfy the kernel-form normal equations
  `∑_k K_{k'k} g_{bk} = 0` (`K_{k'k} = ⟨Φ(P_{k'}), Φ(P_k)⟩`,
  `g_{bk} = W_k ∑_r a_{krb} resF_{kr} + λ π_b β_{bk}`), then the span vector
  `γ_b = ∑_k β_{bk} Φ(P_k)` minimises the objective over **all** coefficient vectors.  Proof: the
  feature-space gradient `∑_k g_{bk} Φ(P_k)` has squared norm `g_bᵀ K g_b = 0`, and the objective is
  convex (exact second-order expansion).

This is the paper's span restriction, proved without orthogonal projections: it shows that the
span-form minimum (what the algorithm computes) is the minimum over all coefficient vectors (what
the analysis uses).

## Deviations

* None beyond the generic formulation (the instance is in `BridgeCheck.lean`).
-/

set_option linter.unusedSectionVars false

namespace CriticalCounting.Walks.HardCore.Alg

open Finset

section FeatQuad

variable {B R ι : Type*} [Fintype B] [Fintype R] [Fintype ι] {N : ℕ}
  (Φ : ι → Fin N → ℝ) (W : Fin N → ℝ) (a : Fin N → R → B → ℝ) (e : Fin N → R → ℝ)
  (lam : ℝ) (π : B → ℝ)

/-- The value `⟨γ_b, Φ(P_k)⟩` of block `b` at sample point `k`. -/
def featVal (γ : B → ι → ℝ) (k : Fin N) (b : B) : ℝ := ∑ c, γ b c * Φ c k

/-- The affine residual `e_{kr} + ∑_b a_{krb} ⟨γ_b, Φ(P_k)⟩`. -/
def resF (γ : B → ι → ℝ) (k : Fin N) (r : R) : ℝ := e k r + ∑ b, a k r b * featVal Φ γ k b

/-- The penalised least-squares objective
`∑_k W_k ∑_r resF_{kr}² + λ ∑_b π_b ‖γ_b‖²`. -/
def objF (γ : B → ι → ℝ) : ℝ :=
  ∑ k, W k * ∑ r, resF Φ a e γ k r ^ 2 + lam * ∑ b, π b * ∑ c, γ b c ^ 2

/-- Span coefficients: `γ_b = ∑_k β_{bk} Φ(P_k)`. -/
def spanCoef (β : B → Fin N → ℝ) : B → ι → ℝ := fun b c => ∑ k, β b k * Φ c k

lemma featVal_add (γ δ : B → ι → ℝ) (k : Fin N) (b : B) :
    featVal Φ (fun b c => γ b c + δ b c) k b = featVal Φ γ k b + featVal Φ δ k b := by
  unfold featVal; rw [← sum_add_distrib]; exact sum_congr rfl fun c _ => by ring

/-- **A solution of the kernel-form normal equations is a global minimiser.**  If the span
coefficients `β` satisfy `K g_b = 0` for every block `b`, where `K_{k'k} = ⟨Φ(P_{k'}), Φ(P_k)⟩` and
`g_{bk} = W_k ∑_r a_{krb} resF_{kr} + λ π_b β_{bk}` is the kernel form of the gradient, then the
span vector `γ_b = ∑_k β_{bk} Φ(P_k)` minimises `objF` over **all** coefficient vectors (not only
those in the span): the gradient `∑_k g_{bk} Φ(P_k)` has squared norm `g_bᵀ K g_b = 0`. -/
theorem objF_min (hW : ∀ k, 0 ≤ W k) (hlam : 0 ≤ lam) (hπ : ∀ b, 0 ≤ π b)
    (β : B → Fin N → ℝ)
    (hnorm : ∀ b k', ∑ k, (∑ c, Φ c k' * Φ c k) *
      (W k * ∑ r, a k r b * resF Φ a e (spanCoef Φ β) k r + lam * π b * β b k) = 0)
    (γ : B → ι → ℝ) : objF Φ W a e lam π (spanCoef Φ β) ≤ objF Φ W a e lam π γ := by
  set γs := spanCoef Φ β with hγs
  set g : B → Fin N → ℝ := fun b k =>
    W k * ∑ r, a k r b * resF Φ a e γs k r + lam * π b * β b k with hg
  -- the gradient vanishes
  have hG : ∀ b c, ∑ k, g b k * Φ c k = 0 := by
    intro b
    have hsq : ∑ c, (∑ k, g b k * Φ c k) ^ 2 = 0 := by
      have e1 : ∑ c, (∑ k, g b k * Φ c k) ^ 2
          = ∑ k', g b k' * ∑ k, (∑ c, Φ c k' * Φ c k) * g b k := by
        simp only [sq, mul_sum, sum_mul]
        rw [sum_comm]
        refine sum_congr rfl fun k' _ => ?_
        rw [sum_comm]
        exact sum_congr rfl fun k _ => sum_congr rfl fun c _ => by ring
      rw [e1]
      exact sum_eq_zero fun k' _ => by rw [hnorm b k', mul_zero]
    intro c
    have := (sum_eq_zero_iff_of_nonneg (fun c _ => sq_nonneg (∑ k, g b k * Φ c k))).mp hsq c
      (mem_univ c)
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
  -- expansion around `γs`
  set δ : B → ι → ℝ := fun b c => γ b c - γs b c with hδ
  have hγ : γ = fun b c => γs b c + δ b c := by funext b c; simp [hδ]
  set Δ : Fin N → R → ℝ := fun k r => ∑ b, a k r b * featVal Φ δ k b with hΔ
  have hres : ∀ k r, resF Φ a e γ k r = resF Φ a e γs k r + Δ k r := by
    intro k r
    rw [hγ]
    unfold resF
    simp only [featVal_add, mul_add, sum_add_distrib, hΔ]
    ring
  -- the linear term vanishes
  have hlin : ∑ k, W k * ∑ r, resF Φ a e γs k r * Δ k r
      + lam * ∑ b, π b * ∑ c, γs b c * δ b c = 0 := by
    have e2 : ∑ k, W k * ∑ r, resF Φ a e γs k r * Δ k r
        = ∑ b, ∑ c, δ b c * ∑ k, (W k * ∑ r, a k r b * resF Φ a e γs k r) * Φ c k := by
      simp only [hΔ, featVal, mul_sum, sum_mul]
      -- `∑ k ∑ r ∑ b ∑ c = ∑ b ∑ c ∑ k ∑ r`
      calc ∑ k, ∑ r, ∑ b, ∑ c, W k * (resF Φ a e γs k r * (a k r b * (δ b c * Φ c k)))
          = ∑ k, ∑ b, ∑ c, ∑ r, W k * (resF Φ a e γs k r * (a k r b * (δ b c * Φ c k))) := by
            refine sum_congr rfl fun k _ => ?_
            rw [sum_comm]
            exact sum_congr rfl fun b _ => sum_comm
        _ = ∑ b, ∑ c, ∑ k, ∑ r, W k * (resF Φ a e γs k r * (a k r b * (δ b c * Φ c k))) := by
            rw [sum_comm]
            exact sum_congr rfl fun b _ => sum_comm
        _ = _ := sum_congr rfl fun b _ => sum_congr rfl fun c _ => sum_congr rfl fun k _ =>
            sum_congr rfl fun r _ => by ring
    have e3 : lam * ∑ b, π b * ∑ c, γs b c * δ b c
        = ∑ b, ∑ c, δ b c * ∑ k, (lam * π b * β b k) * Φ c k := by
      simp only [hγs, spanCoef, mul_sum, sum_mul]
      refine sum_congr rfl fun b _ => sum_congr rfl fun c _ => sum_congr rfl fun k _ => by ring
    rw [e2, e3, ← sum_add_distrib]
    refine sum_eq_zero fun b _ => ?_
    rw [← sum_add_distrib]
    refine sum_eq_zero fun c _ => ?_
    rw [← mul_add, ← sum_add_distrib]
    have : ∑ k, ((W k * ∑ r, a k r b * resF Φ a e γs k r) * Φ c k + lam * π b * β b k * Φ c k)
        = ∑ k, g b k * Φ c k := sum_congr rfl fun k _ => by simp only [hg]; ring
    rw [this, hG b c, mul_zero]
  -- conclude
  have hexp : objF Φ W a e lam π γ = objF Φ W a e lam π γs
      + 2 * (∑ k, W k * ∑ r, resF Φ a e γs k r * Δ k r + lam * ∑ b, π b * ∑ c, γs b c * δ b c)
      + (∑ k, W k * ∑ r, Δ k r ^ 2 + lam * ∑ b, π b * ∑ c, δ b c ^ 2) := by
    unfold objF
    simp only [hres]
    conv_lhs => rw [hγ]
    simp only [add_sq, sum_add_distrib, mul_add, mul_sum]
    ring_nf
  rw [hexp, hlin, mul_zero, add_zero]
  have hq : 0 ≤ ∑ k, W k * ∑ r, Δ k r ^ 2 + lam * ∑ b, π b * ∑ c, δ b c ^ 2 :=
    add_nonneg (sum_nonneg fun k _ => mul_nonneg (hW k) (sum_nonneg fun r _ => sq_nonneg _))
      (mul_nonneg hlam (sum_nonneg fun b _ => mul_nonneg (hπ b)
        (sum_nonneg fun c _ => sq_nonneg _)))
  linarith

end FeatQuad

end CriticalCounting.Walks.HardCore.Alg
