import CritFPTAS.citnDefsNodes

/-!
# citn node `nys_contr` (Node CN-C2a: `1 − Π` is a contraction, contact.md Lemma 7 (1))

Frozen statement: `lean/CritFPTAS/CITNNodes.lean:87`, theorem `CritFPTAS.CITN.nys_contr` (v1); its
type is `P_nys_contr` (`citnDefsNodes.lean:266`).  Proved here as `N.nys_contr`, assuming no other
node (`may_assume` empty).  `N.nys_contr_proof` restates the frozen type verbatim (same binders) and
is proved by `N.nys_contr`.

Source (contact.md Lemma 7): "1. `0 ⪯ Π ⪯ I`" (proof: "By push-through, `Π = (T + δ²)^{-1}T` with
`T = ŶŶ^* ⪰ 0`. So `R = δ²(T+δ²)^{-1}` and `0 ⪯ R ⪯ I`"); stated as `‖(1 − Π)f‖_μ ≤ ‖f‖_μ` for any
positive regularization `Λ`.

## Proof (elementary, no push-through and no spectral theorem)

Write `A = G + diag Λ` (`G = gramM μ y`), `b_k = ⟨y_k, f⟩_μ`, `z = A⁻¹b` and `g = Σ_i z_i y_i`, so
that `Π f = g` (`nys_contr_proj_eq`).
- The quadratic form of `A` is `xᵀAx = ‖Σ_i x_i y_i‖²_μ + Σ_i Λ_i x_i²` (`nys_contr_quad`); with
  `μ ≥ 0` and `Λ > 0` it vanishes only at `x = 0`, so `A *ᵥ ·` is injective and `A` is invertible
  (`nys_contr_isUnit_det`, through Mathlib `Matrix.mulVec_injective_iff_isUnit`).
- Hence `A z = b`, and `⟨f, g⟩_μ = zᵀb = zᵀAz = ‖g‖²_μ + Σ Λ_i z_i²`.
- `‖f − g‖²_μ = ‖f‖²_μ − 2⟨f,g⟩_μ + ‖g‖²_μ = ‖f‖²_μ − ‖g‖²_μ − 2 Σ Λ_i z_i² ≤ ‖f‖²_μ`.

Null weights `μ_p = 0` are harmless: only `μ ≥ 0` is used (for `‖·‖²_μ ≥ 0`).

## Reuse

Mathlib `Matrix.mulVec_injective_iff_isUnit`, `Matrix.isUnit_iff_isUnit_det`,
`Matrix.mul_nonsing_inv`, `Matrix.mulVec_mulVec`, `Matrix.one_mulVec`, `Matrix.mulVec_sub`,
`Matrix.diagonal_apply`, `Finset.sum_comm`, `Finset.sum_mul_sum`, `Finset.sum_eq_zero_iff_of_nonneg`.
-/

namespace CritFPTAS.CITN.N

open Finset
open CritFPTAS CritFPTAS.CITN
open scoped Matrix

section NysContr

variable {ι : Type*} [Fintype ι]

/-- The quadratic form of `G + diag Λ`: `xᵀ(G + Λ)x = ‖Σ_i x_i y_i‖²_μ + Σ_i Λ_i x_i²`. -/
theorem nys_contr_quad (μ : ι → ℝ) {m : ℕ} (y : Fin m → ι → ℝ) (Λ : Fin m → ℝ)
    (x : Fin m → ℝ) :
    ∑ i, x i * ((gramM μ y + Matrix.diagonal Λ) *ᵥ x) i =
      ∑ p, μ p * (∑ i, y i p * x i) ^ 2 + ∑ i, Λ i * x i ^ 2 := by
  have hrow : ∀ i, ((gramM μ y + Matrix.diagonal Λ) *ᵥ x) i =
      ∑ k, (∑ p, μ p * y i p * y k p) * x k + Λ i * x i := by
    intro i
    simp only [Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.diagonal_apply, gramM, wip,
      add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      if_true]
  simp only [hrow, mul_add, Finset.sum_add_distrib]
  congr 1
  · have hl : ∀ i, x i * ∑ k, (∑ p, μ p * y i p * y k p) * x k =
        ∑ k, ∑ p, μ p * (y i p * x i) * (y k p * x k) := by
      intro i
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      ring
    have hr : ∀ p, μ p * (∑ i, y i p * x i) ^ 2 =
        ∑ i, ∑ k, μ p * (y i p * x i) * (y k p * x k) := by
      intro p
      rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    simp only [hl, hr]
    calc ∑ i, ∑ k, ∑ p, μ p * (y i p * x i) * (y k p * x k)
        = ∑ i, ∑ p, ∑ k, μ p * (y i p * x i) * (y k p * x k) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ p, ∑ i, ∑ k, μ p * (y i p * x i) * (y k p * x k) := Finset.sum_comm
  · refine Finset.sum_congr rfl fun i _ => ?_
    ring

/-- `G + diag Λ` is invertible when `μ ≥ 0` and `Λ > 0`. -/
theorem nys_contr_isUnit_det (μ : ι → ℝ) (hμ : ∀ p, 0 ≤ μ p) {m : ℕ} (y : Fin m → ι → ℝ)
    (Λ : Fin m → ℝ) (hΛ : ∀ i, 0 < Λ i) :
    IsUnit (gramM μ y + Matrix.diagonal Λ).det := by
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  intro x₁ x₂ h
  have h0 : (gramM μ y + Matrix.diagonal Λ) *ᵥ (x₁ - x₂) = 0 := by
    rw [Matrix.mulVec_sub, h, sub_self]
  have hq := nys_contr_quad μ y Λ (x₁ - x₂)
  rw [h0] at hq
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero] at hq
  have hA : 0 ≤ ∑ p, μ p * (∑ i, y i p * (x₁ - x₂) i) ^ 2 :=
    Finset.sum_nonneg fun p _ => mul_nonneg (hμ p) (sq_nonneg _)
  have hB : ∀ i ∈ (Finset.univ : Finset (Fin m)), 0 ≤ Λ i * (x₁ - x₂) i ^ 2 :=
    fun i _ => mul_nonneg (hΛ i).le (sq_nonneg _)
  have hB0 : ∑ i, Λ i * (x₁ - x₂) i ^ 2 = 0 :=
    le_antisymm (by linarith) (Finset.sum_nonneg hB)
  rw [Finset.sum_eq_zero_iff_of_nonneg hB] at hB0
  funext i
  have hi := hB0 i (Finset.mem_univ i)
  rcases mul_eq_zero.mp hi with h1 | h1
  · exact absurd h1 (hΛ i).ne'
  · have : (x₁ - x₂) i = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h1
    rw [Pi.sub_apply, sub_eq_zero] at this
    exact this

/-- `Π f = Σ_i z_i y_i` with `z = (G + Λ)⁻¹ b`, `b_k = ⟨y_k, f⟩_μ`. -/
theorem nys_contr_proj_eq (μ : ι → ℝ) {m : ℕ} (y : Fin m → ι → ℝ) (Λ : Fin m → ℝ)
    (f : ι → ℝ) (p : ι) :
    nysProj μ y Λ f p =
      ∑ i, y i p * ((gramM μ y + Matrix.diagonal Λ)⁻¹ *ᵥ fun k => wip μ (y k) f) i := by
  simp only [nysProj, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]

/-- **Node CN-C2a (contact.md Lemma 7 (1)).**  Source: "1. `0 ⪯ Π ⪯ I`" (proof: "By push-through,
`Π = (T + δ²)^{-1}T` with `T = ŶŶ^* ⪰ 0`. So `R = δ²(T+δ²)^{-1}` and `0 ⪯ R ⪯ I`"); stated as
`‖(1 − Π)f‖_μ ≤ ‖f‖_μ` for any positive regularization `Λ` (`Λ_i = δ²/c_i` in CIT-N).  Used with
CN-C3 for `‖1 − UU*‖ ≤ 1 + ρ'` (the hypothesis of CN-D). -/
theorem nys_contr : P_nys_contr := by
  intro ι _ μ hμ m y Λ hΛ f
  -- `z = (G + Λ)⁻¹ b`, `g = Σ_i z_i y_i = Π f`
  obtain ⟨A, hA⟩ : ∃ A, A = gramM μ y + Matrix.diagonal Λ := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : Fin m → ℝ, b = fun k => wip μ (y k) f := ⟨_, rfl⟩
  obtain ⟨z, hzd⟩ : ∃ z : Fin m → ℝ, z = A⁻¹ *ᵥ b := ⟨_, rfl⟩
  have hdet : IsUnit A.det := hA ▸ nys_contr_isUnit_det μ hμ y Λ hΛ
  have hz : A *ᵥ z = b := by
    rw [hzd, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hdet, Matrix.one_mulVec]
  have hPi : (fun p => f p - nysProj μ y Λ f p) = fun p => f p - ∑ i, y i p * z i := by
    funext p
    rw [nys_contr_proj_eq, ← hA, ← hb, ← hzd]
  rw [hPi]
  -- expansion of the square
  have h3 : wsq μ (fun p => f p - ∑ i, y i p * z i) =
      wsq μ f - 2 * ∑ p, μ p * f p * (∑ i, y i p * z i) +
        ∑ p, μ p * (∑ i, y i p * z i) ^ 2 := by
    unfold wsq
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    ring
  -- `⟨f, g⟩_μ = zᵀ b`
  have h1 : ∑ p, μ p * f p * (∑ i, y i p * z i) = ∑ i, z i * b i := by
    rw [hb]
    simp only [wip, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun p _ => ?_
    ring
  -- `zᵀ b = zᵀ A z = ‖g‖²_μ + Σ Λ_i z_i²`
  have h2 : ∑ i, z i * b i = ∑ p, μ p * (∑ i, y i p * z i) ^ 2 + ∑ i, Λ i * z i ^ 2 := by
    have hq := nys_contr_quad μ y Λ z
    rw [← hA, hz] at hq
    exact hq
  have hG : 0 ≤ ∑ p, μ p * (∑ i, y i p * z i) ^ 2 :=
    Finset.sum_nonneg fun p _ => mul_nonneg (hμ p) (sq_nonneg _)
  have hL : 0 ≤ ∑ i, Λ i * z i ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hΛ i).le (sq_nonneg _)
  rw [h3, h1, h2]
  linarith

/-- The frozen statement of node CN-C2a, verbatim (binders as in `CITNNodes.lean:87`). -/
theorem nys_contr_proof {ι : Type*} [Fintype ι] (μ : ι → ℝ) (hμ : ∀ p, 0 ≤ μ p) {m : ℕ}
    (y : Fin m → ι → ℝ) (Λ : Fin m → ℝ) (hΛ : ∀ i, 0 < Λ i) (f : ι → ℝ) :
    wsq μ (fun p => f p - nysProj μ y Λ f p) ≤ wsq μ f :=
  nys_contr μ hμ y Λ hΛ f

end NysContr

end CritFPTAS.CITN.N
