import CritFPTAS.WalksSpectral

/-!
# Mean port use and (T4) (walks.md §1, green.tex §`sec:portuse`, eqs. `meanflow`, `portnorms`)

`t4_abstract`: if a vector `g` with entries in `[0,1]` satisfies `‖C J g - g‖₁ ≤ E`
(the mean flow identity gives `E = 2(d+1)`) and the entries of `C J g` lie in `[-1,1]`, then
`‖g - J g‖² + ‖(I - U Uᵀ) g‖² ≤ X + 2(2X + 4E/(1-b²))` with `X = 2E² + 8E/(1-b)`
(a constant depending only on `E` and `b`). Only `Uᵀ U = I`, `J² = I`, `Jᵀ = J`, `ρ = 1 + b`,
`0 < b < 1` are used. This is the first assertion of (T4) (green.tex `eq:portnorms`).
-/

namespace CritFPTAS
namespace Walks

open Matrix Finset

variable {P V : Type*} [Fintype P] [Fintype V] [DecidableEq P] [DecidableEq V]

omit [DecidableEq P] [DecidableEq V] in
lemma dot_add_self_le (x y : P → ℝ) : (x + y) ⬝ᵥ (x + y) ≤ 2 * (x ⬝ᵥ x) + 2 * (y ⬝ᵥ y) := by
  simp only [dotProduct, Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (x i - y i)]

omit [DecidableEq P] [DecidableEq V] in
lemma dot_self_le_l1_sq (x : P → ℝ) : x ⬝ᵥ x ≤ (∑ i, |x i|) ^ 2 := by
  have h1 : x ⬝ᵥ x = ∑ i, |x i| ^ 2 := by
    simp only [dotProduct]; exact Finset.sum_congr rfl fun i _ => by rw [sq_abs, sq]
  rw [h1]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => abs_nonneg _

omit [DecidableEq P] [DecidableEq V] in
lemma dot_le_l1_sup (x y : P → ℝ) (M : ℝ) (hy : ∀ i, |y i| ≤ M) :
    x ⬝ᵥ y ≤ (∑ i, |x i|) * M := by
  simp only [dotProduct, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  calc x i * y i ≤ |x i * y i| := le_abs_self _
    _ = |x i| * |y i| := abs_mul _ _
    _ ≤ |x i| * M := mul_le_mul_of_nonneg_left (hy i) (abs_nonneg _)

variable (J : Matrix P P ℝ) (U : Matrix P V ℝ) (b ρ : ℝ)

/-- `‖y‖² - ‖C y‖² = (1 - b²) ‖(I - U Uᵀ) y‖²`. -/
lemma dot_sub_dot_Cop (hUU : Uᵀ * U = 1) (hρ : ρ = 1 + b) (y : P → ℝ) :
    y ⬝ᵥ y - (Cop U b ρ *ᵥ y) ⬝ᵥ (Cop U b ρ *ᵥ y) =
      (1 - b ^ 2) * ((y - (U * Uᵀ) *ᵥ y) ⬝ᵥ (y - (U * Uᵀ) *ᵥ y)) := by
  set Pm := U * Uᵀ
  set z := Pm *ᵥ y
  have hPmPm : Pm * Pm = Pm := by
    simp only [Pm]; rw [Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ, hUU, Matrix.one_mul]
  have hPmT : Pmᵀ = Pm := by simp [Pm, Matrix.transpose_mul]
  -- ⟨y, Pm y⟩ = ⟨Pm y, Pm y⟩
  have hyz : y ⬝ᵥ z = z ⬝ᵥ z := by
    simp only [z]
    rw [Matrix.dotProduct_mulVec y Pm y, ← Matrix.mulVec_transpose, hPmT]
    conv_lhs => rw [← hPmPm, ← Matrix.mulVec_mulVec]
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hPmT]
  have hC : Cop U b ρ *ᵥ y = ρ • z - b • y := by
    simp [Cop, Matrix.sub_mulVec, Matrix.smul_mulVec, z, Pm]
  rw [hC]
  simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [dotProduct_comm z y, hyz, hρ]
  ring

/-- **(T4), first assertion, abstract form.** -/
theorem t4_abstract (hb : 0 < b) (hb1 : b < 1) (hρ : ρ = 1 + b) (hJJ : J * J = 1)
    (hJT : Jᵀ = J) (hUU : Uᵀ * U = 1) (g : P → ℝ) (E : ℝ)
    (hg : ∀ i, |g i| ≤ 1) (hCg : ∀ i, |((Cop U b ρ * J) *ᵥ g) i| ≤ 1)
    (hE : ∑ i, |((Cop U b ρ * J) *ᵥ g - g) i| ≤ E) :
    (g - J *ᵥ g) ⬝ᵥ (g - J *ᵥ g) + (g - (U * Uᵀ) *ᵥ g) ⬝ᵥ (g - (U * Uᵀ) *ᵥ g) ≤
      2 * E ^ 2 + 8 * E / (1 - b) + 2 * (2 * (2 * E ^ 2 + 8 * E / (1 - b)) +
        4 * E / (1 - b ^ 2)) := by
  set Pm := U * Uᵀ with hPm
  have hPmPm : Pm * Pm = Pm := by
    simp only [Pm]; rw [Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ, hUU, Matrix.one_mul]
  have hPmT : Pmᵀ = Pm := by simp [Pm, Matrix.transpose_mul]
  have hproj : ∀ v : P → ℝ, (v - Pm *ᵥ v) ⬝ᵥ (v - Pm *ᵥ v) ≤ v ⬝ᵥ v := by
    intro v
    have hvz : v ⬝ᵥ (Pm *ᵥ v) = (Pm *ᵥ v) ⬝ᵥ (Pm *ᵥ v) := by
      rw [Matrix.dotProduct_mulVec v Pm v, ← Matrix.mulVec_transpose, hPmT]
      conv_lhs => rw [← hPmPm, ← Matrix.mulVec_mulVec]
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hPmT]
    have h0 : 0 ≤ (Pm *ᵥ v) ⬝ᵥ (Pm *ᵥ v) := Finset.sum_nonneg fun i _ => mul_self_nonneg _
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, hvz, dotProduct_comm (Pm *ᵥ v) v, hvz]
    linarith
  have hE0 : 0 ≤ E := le_trans (Finset.sum_nonneg fun i _ => abs_nonneg _) hE
  have hb2 : 0 < 1 - b ^ 2 := by nlinarith
  have hb1' : 0 < 1 - b := by linarith
  set y := J *ᵥ g with hy
  set w := (Cop U b ρ * J) *ᵥ g with hw
  have hwy : w = Cop U b ρ *ᵥ y := by rw [hw, hy, Matrix.mulVec_mulVec]
  -- (2)+(3): (1-b²)‖R y‖² ≤ 2E
  have h23 : (1 - b ^ 2) * ((y - Pm *ᵥ y) ⬝ᵥ (y - Pm *ᵥ y)) ≤ 2 * E := by
    rw [← dot_sub_dot_Cop U b ρ hUU hρ y, ← hwy, hy, dot_J J hJJ hJT g]
    have : g ⬝ᵥ g - w ⬝ᵥ w = (g - w) ⬝ᵥ (g + w) := by
      simp only [sub_dotProduct, dotProduct_add]; rw [dotProduct_comm w g]; ring
    rw [this]
    have hsup : ∀ i, |(g + w) i| ≤ 2 := fun i => by
      simp only [Pi.add_apply]
      exact (abs_add_le _ _).trans (by linarith [hg i, hCg i])
    have hl1 : ∑ i, |(g - w) i| ≤ E := by
      refine le_trans (le_of_eq ?_) hE
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← abs_neg]; simp [hw]
    calc (g - w) ⬝ᵥ (g + w) ≤ (∑ i, |(g - w) i|) * 2 := dot_le_l1_sup _ _ 2 hsup
      _ ≤ E * 2 := by gcongr
      _ = 2 * E := by ring
  have hRy : (y - Pm *ᵥ y) ⬝ᵥ (y - Pm *ᵥ y) ≤ 2 * E / (1 - b ^ 2) := by
    rw [le_div_iff₀ hb2]; linarith
  -- (4): w - y = -ρ (y - Pm y)
  have hwy2 : w - y = (-ρ) • (y - Pm *ᵥ y) := by
    rw [hwy]
    ext i
    simp [Cop, Matrix.sub_mulVec, Matrix.smul_mulVec, hρ, Pm]
    ring
  have h4 : (w - y) ⬝ᵥ (w - y) ≤ 4 * E / (1 - b) := by
    rw [hwy2, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc]
    have hρ2 : -ρ * -ρ ≤ 2 * (1 + b) := by rw [hρ]; nlinarith
    have hR0 : 0 ≤ (y - Pm *ᵥ y) ⬝ᵥ (y - Pm *ᵥ y) := Finset.sum_nonneg fun i _ => mul_self_nonneg _
    calc -ρ * -ρ * ((y - Pm *ᵥ y) ⬝ᵥ (y - Pm *ᵥ y))
        ≤ 2 * (1 + b) * (2 * E / (1 - b ^ 2)) := by
          apply mul_le_mul hρ2 hRy hR0 (by linarith)
      _ = 4 * E / (1 - b) := by
          rw [show 1 - b ^ 2 = (1 - b) * (1 + b) by ring]
          field_simp
          ring
  -- (5)
  have hgw : (g - w) ⬝ᵥ (g - w) ≤ E ^ 2 := by
    refine (dot_self_le_l1_sq _).trans ?_
    have : ∑ i, |(g - w) i| ≤ E := by
      refine le_trans (le_of_eq ?_) hE
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← abs_neg]; simp [hw]
    exact pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => abs_nonneg _) this 2
  have h5 : (g - y) ⬝ᵥ (g - y) ≤ 2 * E ^ 2 + 8 * E / (1 - b) := by
    have := dot_add_self_le (g - w) (w - y)
    rw [show g - w + (w - y) = g - y by abel] at this
    have : 2 * (4 * E / (1 - b)) = 8 * E / (1 - b) := by ring
    linarith
  -- (6)
  have h6 : (g - Pm *ᵥ g) ⬝ᵥ (g - Pm *ᵥ g) ≤
      2 * (2 * E ^ 2 + 8 * E / (1 - b)) + 4 * E / (1 - b ^ 2) := by
    have hsplit : g - Pm *ᵥ g = ((g - y) - Pm *ᵥ (g - y)) + (y - Pm *ᵥ y) := by
      rw [Matrix.mulVec_sub]; abel
    rw [hsplit]
    refine (dot_add_self_le _ _).trans ?_
    have := hproj (g - y)
    have : 2 * (2 * E / (1 - b ^ 2)) = 4 * E / (1 - b ^ 2) := by ring
    nlinarith
  have hnn : 0 ≤ 2 * (2 * E ^ 2 + 8 * E / (1 - b)) + 4 * E / (1 - b ^ 2) := by positivity
  nlinarith

end Walks
end CritFPTAS
