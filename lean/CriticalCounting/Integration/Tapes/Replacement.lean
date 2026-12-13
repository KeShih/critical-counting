import CriticalCounting.Integration.Greedy
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The replacement lemma (Appendix A, "Fixed-arity Markov integral")

Target (c) for the paragraph "Fixed-arity Markov integral" of Appendix A of *Critical Ising and
Hard-Core Counting: compact self-contained proof*:

> In their conditional `L²` space let `g_c` be the product of factors touching the block with `c`
> inserted. All other factors are a common test of norm at most one. … Apply (Tape 1), replacing
> this conditional law by its uniform representative list. The error for the full conditional
> integral is `O(M^{-1/2} + √ζ)` by Cauchy–Schwarz; integrate over `y`.

## Setting

A finite "outside" space `Z` carries a nonnegative weight `q` (an unnormalized conditional law; its
mass `∑ q` may be `< 1`, e.g. `q = P(· , parent state = y)`). The block assignment `c` has the
finite law `α`; `g c : Z → ℝ` is the block factor with `c` inserted and `h : Z → ℝ` the common
test. The `L²(q)` space is realized inside `EuclideanSpace ℝ Z` by the isometric embedding
`f ↦ (√(q z) f z)_z` (`wemb`), so that (Tape 1) of `Greedy.lean` applies verbatim.

## Main results

* `isGreedy_smul`: the greedy rule is invariant under multiplying the approximate Gram by a
  constant `λ ≥ 0`; so the oracle may return the normalized (conditional) Gram `E[g_c g_c' | y]`
  while the analysis uses the unnormalized one.
* `replacement_error`: if `|λ K(a,b) − ∑_z q g_a g_b| ≤ ζ` and `c` is greedy for `K`, then
  `|∑_z q (M⁻¹∑_{i<M} g_{c_i} − ∑_b α_b g_b) h| ≤ (C/√M + √(6ζ)) · √(∑_z q h²)`
  whenever `∑_z q g_c² ≤ C²` (Tape 1 + Cauchy–Schwarz).
* `replacement_error_unit`: for `|g| ≤ 1`, `|h| ≤ 1` and Gram accuracy `ζ · ∑ q`
  (i.e. accuracy `ζ` for the conditional Gram), the error is at most
  `(∑ q) · (1/√M + √(6ζ))`. Summed over parent states `y` this is `1/√M + √(6ζ)`.

## Deviations from the paper

Explicit constants (`1/√M + √(6ζ)` instead of `O(M^{-1/2} + √ζ)`). The Gram accuracy is measured
for the unnormalized weight `q` up to a free scale `λ ≥ 0`, which covers both the conditional
Gram (with `λ = ∑ q`) and zero-probability parent states (where `q = 0` and any oracle answer
is accepted: "zero-probability rows may use dummy laws").
-/

open Finset
open scoped InnerProductSpace

namespace CriticalCounting.Integration

namespace Tapes

theorem approxPhi_smul {ι : Type*} [Fintype ι] (l : ℝ) (K : ι → ι → ℝ) (α : ι → ℝ)
    (c : ℕ → ι) (j : ℕ) (x : ι) :
    approxPhi (fun a b => l * K a b) α c j x = l * approxPhi K α c j x := by
  simp only [approxPhi, ← Finset.mul_sum]
  have : ∑ b, α b * (l * K b x) = l * ∑ b, α b * K b x := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
  rw [this]
  ring

/-- The greedy rule is invariant under scaling the approximate Gram by `l ≥ 0`. -/
theorem isGreedy_smul {ι : Type*} [Fintype ι] {K : ι → ι → ℝ} {α : ι → ℝ} {c : ℕ → ι}
    (hc : IsGreedy K α c) {l : ℝ} (hl : 0 ≤ l) : IsGreedy (fun a b => l * K a b) α c := by
  intro j x
  rw [approxPhi_smul, approxPhi_smul]
  exact mul_le_mul_of_nonneg_left (hc j x) hl


variable {Z : Type*} [Fintype Z]

/-- The isometric embedding of `L²(q)` into `EuclideanSpace ℝ Z`: `f ↦ (√(q z) · f z)_z`. -/
noncomputable def wemb (q : Z → ℝ) : (Z → ℝ) →ₗ[ℝ] EuclideanSpace ℝ Z where
  toFun f := WithLp.toLp 2 (fun z => √(q z) * f z)
  map_add' f g := by
    ext z; simp [mul_add]
  map_smul' c f := by
    ext z; simp; ring

theorem inner_wemb {q : Z → ℝ} (hq : ∀ z, 0 ≤ q z) (f g : Z → ℝ) :
    ⟪wemb q f, wemb q g⟫_ℝ = ∑ z, q z * f z * g z := by
  simp only [wemb, LinearMap.coe_mk, AddHom.coe_mk, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun z _ => ?_
  have h := Real.mul_self_sqrt (hq z)
  simp only [RCLike.inner_apply, conj_trivial]
  linear_combination (f z * g z) * h

theorem norm_wemb {q : Z → ℝ} (hq : ∀ z, 0 ≤ q z) (f : Z → ℝ) :
    ‖wemb q f‖ = √(∑ z, q z * f z ^ 2) := by
  rw [norm_eq_sqrt_real_inner, inner_wemb hq]
  congr 1
  exact Finset.sum_congr rfl fun z _ => by ring

variable {ι : Type*} [Fintype ι]

/-- **(c) The replacement lemma.** Replacing the law `α` of the block by the uniform list of the
first `M` greedy representatives changes the integral of (block factor) × (common test `h`)
against `q` by at most `(C/√M + √(6ζ)) ‖h‖_{L²(q)}`. -/
theorem replacement_error (q : Z → ℝ) (hq : ∀ z, 0 ≤ q z) (α : ι → ℝ) (hα0 : ∀ c, 0 ≤ α c)
    (hα1 : ∑ c, α c = 1) (g : ι → Z → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hg : ∀ c, ∑ z, q z * g c z ^ 2 ≤ C ^ 2) (K : ι → ι → ℝ) {l ζ : ℝ} (hl : 0 ≤ l)
    (hK : ∀ a b, |l * K a b - ∑ z, q z * g a z * g b z| ≤ ζ) (c : ℕ → ι)
    (hc : IsGreedy K α c) {M : ℕ} (hM : 1 ≤ M) (h : Z → ℝ) :
    |∑ z, q z * (((M : ℝ)⁻¹ * ∑ i ∈ range M, g (c i) z) - ∑ b, α b * g b z) * h z| ≤
      (C / √(M : ℝ) + √(6 * ζ)) * √(∑ z, q z * h z ^ 2) := by
  set G : ι → EuclideanSpace ℝ Z := fun c => wemb q (g c) with hG
  have hGC : ∀ c, ‖G c‖ ≤ C := by
    intro c
    rw [hG, norm_wemb hq]
    calc √(∑ z, q z * g c z ^ 2) ≤ √(C ^ 2) := Real.sqrt_le_sqrt (hg c)
      _ = C := Real.sqrt_sq hC
  have hGK : ∀ a b, |l * K a b - ⟪G a, G b⟫_ℝ| ≤ ζ := by
    intro a b
    rw [hG, inner_wemb hq]
    exact hK a b
  have htape := (isGreedy_smul hc hl).norm_mean_sub_le hα0 hα1 hGC hGK hM
  set D : Z → ℝ := fun z => ((M : ℝ)⁻¹ * ∑ i ∈ range M, g (c i) z) - ∑ b, α b * g b z with hD
  have hDG : (M : ℝ)⁻¹ • ∑ i ∈ range M, G (c i) - wmean α G = wemb q D := by
    have : D = (M : ℝ)⁻¹ • ∑ i ∈ range M, g (c i) - ∑ b, α b • g b := by
      funext z
      simp [hD, Finset.sum_apply]
    rw [this, map_sub, map_smul, map_sum, map_sum]
    simp only [hG, wmean, map_smul]
  rw [hDG] at htape
  have hin : ∑ z, q z * D z * h z = ⟪wemb q D, wemb q h⟫_ℝ := (inner_wemb hq D h).symm
  rw [hin, ← norm_wemb hq h]
  calc |⟪wemb q D, wemb q h⟫_ℝ| ≤ ‖wemb q D‖ * ‖wemb q h‖ := abs_real_inner_le_norm _ _
    _ ≤ (C / √(M : ℝ) + √(6 * ζ)) * ‖wemb q h‖ :=
        mul_le_mul_of_nonneg_right htape (norm_nonneg _)

/-- **(c), normalized form.** For `|g| ≤ 1`, `|h| ≤ 1` and Gram accuracy `ζ · ∑ q` up to a scale
`l ≥ 0`, the replacement error is at most `(∑_z q z) · (1/√M + √(6ζ))`. -/
theorem replacement_error_unit (q : Z → ℝ) (hq : ∀ z, 0 ≤ q z) (α : ι → ℝ)
    (hα0 : ∀ c, 0 ≤ α c) (hα1 : ∑ c, α c = 1) (g : ι → Z → ℝ) (hg : ∀ c z, |g c z| ≤ 1)
    (K : ι → ι → ℝ) {l ζ : ℝ} (hl : 0 ≤ l) (hζ : 0 ≤ ζ)
    (hK : ∀ a b, |l * K a b - ∑ z, q z * g a z * g b z| ≤ ζ * ∑ z, q z) (c : ℕ → ι)
    (hc : IsGreedy K α c) {M : ℕ} (hM : 1 ≤ M) (h : Z → ℝ) (hh : ∀ z, |h z| ≤ 1) :
    |∑ z, q z * (((M : ℝ)⁻¹ * ∑ i ∈ range M, g (c i) z) - ∑ b, α b * g b z) * h z| ≤
      (∑ z, q z) * (1 / √(M : ℝ) + √(6 * ζ)) := by
  set π := ∑ z, q z with hπ
  have hπ0 : 0 ≤ π := Finset.sum_nonneg fun z _ => hq z
  have hsq : ∀ (f : Z → ℝ), (∀ z, |f z| ≤ 1) → ∑ z, q z * f z ^ 2 ≤ π := by
    intro f hf
    refine Finset.sum_le_sum fun z _ => ?_
    have : f z ^ 2 ≤ 1 := by
      rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (hf z)
    calc q z * f z ^ 2 ≤ q z * 1 := mul_le_mul_of_nonneg_left this (hq z)
      _ = q z := mul_one _
  have h1 := replacement_error q hq α hα0 hα1 g (C := √π) (Real.sqrt_nonneg _)
    (fun c => by rw [Real.sq_sqrt hπ0]; exact hsq (g c) (hg c)) K hl hK c hc hM h
  refine h1.trans ?_
  have hsh : √(∑ z, q z * h z ^ 2) ≤ √π := Real.sqrt_le_sqrt (hsq h hh)
  have hM0 : 0 < √(M : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hM)
  have e1 : √(6 * (ζ * π)) = √(6 * ζ) * √π := by
    rw [← mul_assoc, Real.sqrt_mul (by positivity)]
  have hpos : 0 ≤ √π / √(M : ℝ) + √(6 * (ζ * π)) := by positivity
  calc (√π / √(M : ℝ) + √(6 * (ζ * π))) * √(∑ z, q z * h z ^ 2)
      ≤ (√π / √(M : ℝ) + √(6 * (ζ * π))) * √π := mul_le_mul_of_nonneg_left hsh hpos
    _ = π * (1 / √(M : ℝ) + √(6 * ζ)) := by
        rw [e1]
        have h2 : √π * √π = π := Real.mul_self_sqrt hπ0
        calc (√π / √(M : ℝ) + √(6 * ζ) * √π) * √π = (√π * √π) * (1 / √(M : ℝ) + √(6 * ζ)) := by
              ring
          _ = π * (1 / √(M : ℝ) + √(6 * ζ)) := by rw [h2]

end Tapes

end CriticalCounting.Integration
