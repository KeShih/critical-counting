import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.Normed.Module.HahnBanach
import CritFPTAS.InterpLogAux1
import CritFPTAS.InterpLogAux2

/-!
# The logarithmic-substitution interpolation lemma (pivots.md §3, last paragraph)

Source: `proof/pivots.md` §3, the paragraph "Here is the interpolation calculation", used by
(V8) (pivots.md) and by (I14) (`proof/integration.md` §2: "The logarithmic substitution preceding
(V8) in pivots now gives an approximation to `b_1` by the first `k+1` Taylor coefficients at zero
with weights of modulus at most one and `k = O(1 + log((n+2)/ε))`.  This use of the substitution
requires only Cauchy's estimate.").

**Statement (source).** For a vector-valued polynomial `f` of norm bounded by `B` in a fixed
complex tube around `[0,1]`, approximate `f(1)` to tolerance `ξ` by a linear combination of the
coefficients `[z^j] f(z)` at orders `O(1 + log⁺(B/ξ))`; each retained coefficient has weight at most
one (and at least zero).

**Proof (source).** `φ(w) = -h log(1 - α w)`, `α = 1 - e^{-1/h}`, small fixed `h > 0`.  On
`|w| ≤ ρ := (1 + 1/α)/2 > 1` the image lies in the tube (real part in `[-h log 2, 1 + h log 2]`,
imaginary part at most `hπ/2`), `φ(0) = 0`, `φ(1) = 1`.  Truncate `f ∘ φ` on the disk using Cauchy's
estimate and evaluate at one.  The weight of `[z^j] f` is `∑_{m ≤ K} [w^m] φ(w)^j ∈ [0, 1]`, by the
nonnegative coefficients of `φ` summing to one.

**Lean form.** Constants are quantified before the inputs: the order constant `K₀` and the weight
table `lam K j` depend only on the tube radius `r`, not on the space `E`, the degree `D`, the
coefficients `c`, the bound `B` or the tolerance `ξ`.  Weights lie in `[0,1]` and vanish above the
truncation order `K`.  The value space is any complex normed space (applications use the
complexified live prefix `L²`).
-/

namespace CritFPTAS.InterpLog

open Complex Finset

/-- The closed tube of radius `r` around the segment `[0,1]` in `ℂ`. -/
def tube (r : ℝ) : Set ℂ := {z | ∃ x : ℝ, 0 ≤ x ∧ x ≤ 1 ∧ ‖z - (x : ℂ)‖ ≤ r}

/-- A vector-valued polynomial of degree `≤ D` with coefficients `c j`, evaluated at `z`. -/
noncomputable def polyEval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (D : ℕ) (c : ℕ → E) (z : ℂ) : E :=
  ∑ j ∈ range (D + 1), z ^ j • c j

open CritFPTAS.InterpLogAux in
/-- The tail estimate behind the interpolation lemma: with the substitution `φ` of parameter
`h ≤ r/3`, truncating the expansion of `polyEval D c ∘ φ` after order `K` and evaluating at one
costs at most `B ρ^{-(K+1)} / (1 - ρ⁻¹)`.  (Reduction to scalars by Hahn–Banach, then Cauchy's
estimate on the circle of radius `ρ`.) -/
theorem tail_bound {h r : ℝ} (hh : 0 < h) (hr : 3 * h ≤ r) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (D : ℕ) (c : ℕ → E) (B : ℝ)
    (hB : ∀ z ∈ tube r, ‖polyEval D c z‖ ≤ B) (K : ℕ) :
    ‖polyEval D c 1 - ∑ j ∈ range (D + 1), (lam h K j : ℂ) • c j‖ ≤
      B / rho h ^ (K + 1) / (1 - (rho h)⁻¹) := by
  set v := polyEval D c 1 - ∑ j ∈ range (D + 1), (lam h K j : ℂ) • c j with hv
  obtain ⟨ℓ, hℓ1, hℓv⟩ := exists_dual_vector'' ℂ v
  set b : ℕ → ℂ := fun m => ∑ j ∈ range (D + 1), (pw h j m : ℂ) * ℓ (c j) with hb
  set G : ℂ → ℂ := fun w => ∑ j ∈ range (D + 1), phi h w ^ j * ℓ (c j) with hG
  have hGeq : ∀ w, G w = ℓ (polyEval D c (phi h w)) := by
    intro w; simp [hG, polyEval, map_sum, map_smul, smul_eq_mul]
  have hsum : ∀ w : ℂ, ‖w‖ < 1 / alpha h → HasSum (fun m => b m * w ^ m) (G w) := by
    intro w hw
    have hw' : alpha h * ‖w‖ < 1 := by
      rwa [lt_div_iff₀ (alpha_pos hh), mul_comm] at hw
    have e : (fun m => b m * w ^ m) =
        fun m => ∑ j ∈ range (D + 1), (pw h j m : ℂ) * w ^ m * ℓ (c j) := by
      funext m; simp only [hb, Finset.sum_mul]; exact sum_congr rfl fun j _ => by ring
    rw [e]; exact hasSum_sum fun j _ => (hasSum_pw hh j hw').mul_right (ℓ (c j))
  have hbound : ∀ m, ‖b m‖ ≤ B / rho h ^ m := by
    intro m
    refine norm_coeff_le_of_sphere (rho_pos hh) (rho_lt hh) hsum ?_ m
    intro w hw
    rw [hGeq]
    have hmem : phi h w ∈ tube r :=
      phi_mem_tube hh hr (by rw [hw, alpha_mul_rho hh])
    calc ‖ℓ (polyEval D c (phi h w))‖ ≤ ‖ℓ‖ * ‖polyEval D c (phi h w)‖ := ℓ.le_opNorm _
      _ ≤ 1 * B := mul_le_mul hℓ1 (hB _ hmem) (norm_nonneg _) zero_le_one
      _ = B := one_mul B
  have hb1 : HasSum b (G 1) := by
    have := hsum 1 (by rw [norm_one]; exact one_lt_inv_alpha hh)
    simpa only [one_pow, mul_one] using this
  have hℓv' : ℓ v = G 1 - ∑ m ∈ range (K + 1), b m := by
    rw [hGeq 1, phi_one hh, hv, map_sub, map_sum]
    congr 1
    simp only [hb, map_smul, smul_eq_mul, lam]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun j _ => ?_
    push_cast
    rw [Finset.sum_mul]
  have htail : ℓ v = ∑' m, b (m + (K + 1)) := by
    rw [hℓv', ← hb1.tsum_eq, ← hb1.summable.sum_add_tsum_nat_add (K + 1)]; ring
  have hρ1 := one_lt_rho hh
  have hρ0 := rho_pos hh
  have hq0 : 0 ≤ (rho h)⁻¹ := inv_nonneg.mpr hρ0.le
  have hq1 : (rho h)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρ1
  have hgeq : ∀ m : ℕ, B / rho h ^ (m + (K + 1)) = B / rho h ^ (K + 1) * ((rho h)⁻¹) ^ m := by
    intro m; rw [pow_add, inv_pow]; field_simp
  have hgeom : Summable (fun m : ℕ => B / rho h ^ (m + (K + 1))) := by
    simp_rw [hgeq]; exact (summable_geometric_of_lt_one hq0 hq1).mul_left _
  have hnorm_sum : Summable (fun m => ‖b (m + (K + 1))‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => hbound _) hgeom
  calc ‖v‖ = ‖ℓ v‖ := by rw [hℓv]; simp
    _ = ‖∑' m, b (m + (K + 1))‖ := by rw [htail]
    _ ≤ ∑' m, ‖b (m + (K + 1))‖ := norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' m, B / rho h ^ (m + (K + 1)) := hnorm_sum.tsum_le_tsum (fun m => hbound _) hgeom
    _ = B / rho h ^ (K + 1) / (1 - (rho h)⁻¹) := by
      simp_rw [hgeq]
      rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1, div_eq_mul_inv _ (1 - _)]

/-- **The logarithmic-substitution interpolation lemma** (pivots.md §3). -/
theorem log_subst_interpolation (r : ℝ) (hr : 0 < r) :
    ∃ (K₀ : ℝ) (lam : ℕ → ℕ → ℝ), 0 < K₀ ∧
      (∀ K j, 0 ≤ lam K j ∧ lam K j ≤ 1) ∧ (∀ K j, K < j → lam K j = 0) ∧
      ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (D : ℕ) (c : ℕ → E) (B ξ : ℝ),
        0 < ξ → (∀ z ∈ tube r, ‖polyEval D c z‖ ≤ B) →
        ∀ K : ℕ, K₀ * (1 + Real.log (max 1 (B / ξ))) ≤ K →
          ‖polyEval D c 1 - ∑ j ∈ range (D + 1), (lam K j : ℂ) • c j‖ ≤ ξ := by
  open CritFPTAS.InterpLogAux in
  have hh : 0 < r / 3 := by positivity
  have hr3 : 3 * (r / 3) ≤ r := by linarith
  have hρ1 : 1 < rho (r / 3) := one_lt_rho hh
  have hL : 0 < Real.log (rho (r / 3)) := Real.log_pos hρ1
  have hc₁ : 0 ≤ |Real.log (rho (r / 3) - 1)| := abs_nonneg _
  refine ⟨(1 + |Real.log (rho (r / 3) - 1)|) / Real.log (rho (r / 3)), lam (r / 3),
    by positivity, fun K j => ⟨lam_nonneg hh K j, lam_le_one hh K j⟩,
    fun K j hKj => lam_eq_zero _ hKj, ?_⟩
  intro E _ _ D c B ξ hξ hB K hK
  refine (tail_bound hh hr3 D c B hB K).trans ?_
  set ρ := rho (r / 3) with hρ
  have hB0 : 0 ≤ B :=
    (norm_nonneg _).trans (hB 0 ⟨0, le_rfl, zero_le_one, by simpa using hr.le⟩)
  set M := max 1 (B / ξ) with hMdef
  have hM1 : 1 ≤ M := le_max_left _ _
  have hBM : B / ξ ≤ M := le_max_right _ _
  have hlogM : 0 ≤ Real.log M := Real.log_nonneg hM1
  have hKL : |Real.log (ρ - 1)| + Real.log M ≤ K * Real.log ρ := by
    have h2 : (1 + |Real.log (ρ - 1)|) * (1 + Real.log M) ≤ K * Real.log ρ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hL] at hK; linarith
    nlinarith [mul_nonneg hc₁ hlogM]
  have hρm1 : 0 < ρ - 1 := by linarith
  have hlog : Real.log (M / (ρ - 1)) ≤ Real.log (ρ ^ K) := by
    rw [Real.log_div (by positivity) hρm1.ne', Real.log_pow]
    have := neg_abs_le (Real.log (ρ - 1))
    linarith
  have hMρ : M / (ρ - 1) ≤ ρ ^ K :=
    (Real.log_le_log_iff (by positivity) (by positivity)).mp hlog
  have hMρ' : M ≤ ρ ^ K * (ρ - 1) := by rwa [div_le_iff₀ hρm1] at hMρ
  have hρ0 : 0 < ρ := by linarith
  have e : B / ρ ^ (K + 1) / (1 - ρ⁻¹) = B / (ρ ^ K * (ρ - 1)) := by
    have : ρ - 1 ≠ 0 := hρm1.ne'
    field_simp
    ring
  rw [e, div_le_iff₀ (by positivity)]
  calc B = ξ * (B / ξ) := by field_simp
    _ ≤ ξ * M := by gcongr
    _ ≤ ξ * (ρ ^ K * (ρ - 1)) := by gcongr

end CritFPTAS.InterpLog
