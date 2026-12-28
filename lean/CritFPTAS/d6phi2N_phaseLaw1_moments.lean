import CritFPTAS.d6phi2Defs
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Node proof `phaseLaw1_moments` (d6phi2; frozen statement in `d6phi2Nodes`, line 171)

Proves the frozen node **PHASE-MOMENTS** verbatim as `phaseLaw1_moments_proof` in namespace
`CritFPTAS.SC.Phi.N2` (helpers in `N2.PhaseMom`) (statement-review NIT (6): the bridge from D6-HID's continuous phase density
to SNCUBE's finite `SCCube.PhaseLaw`).  Source: W-L §4.2 "`ρ_q` i.i.d. `2e^{iφ}`, density
`(1+cos φ)/2π`"; SNCUBE `SCCube.PhaseLaw`: "`E W = 1`, `E W^b = 0` for `2 ≤ b ≤ N`".
Imports only the sorry-free `d6phi2Defs` (and Mathlib).  No `may_assume` hypotheses are used.

## Proof

1. `integral_phaseLaw1`: `∫ g ∂phaseLaw1 = ∫_0^{2π} ((1+cos φ)/2π) · g φ dφ`
   (Mathlib `integral_withDensity_eq_integral_toReal_smul`, `ENNReal.toReal_ofReal`,
   `integral_Ico_eq_integral_Ioo`, `integral_Ioc_eq_integral_Ioo`, `intervalIntegral.integral_of_le`;
   the same chain as `phaseLaw1_prob` in `d6phi2N_muPhi2_isProb`).
2. `dens_mul_phaseVal_pow`: with `E = e^{iφ}`, `2cos φ = E + E⁻¹` (`Complex.two_cos`,
   `Complex.exp_neg`), so `((1+cos φ)/2π)·(2E)^{n+1} = 2^{n+1}/2π · (E^{n+1} + E^{n+2}/2 + E^n/2)`.
3. `integral_expIPow_eq_zero`: `∫_0^{2π} E^k = 0` for `k ≥ 1` (`Complex.exp_nat_mul`,
   `integral_exp_mul_complex`, `Complex.exp_nat_mul_two_pi_mul_I`); `∫_0^{2π} E^0 = 2π`.
4. `b = 1`: `2/2π · (0 + 0 + 2π/2) = 1`; `b = n+1 ≥ 2`: all three modes vanish.
-/

namespace CritFPTAS.SC.Phi.N2

open MeasureTheory

/-! Helpers live in `N2.PhaseMom` (no clash with other `N2` node files). -/

namespace PhaseMom

/-- `∫_0^{2π} (e^{iφ})^k dφ = 0` for `k ≥ 1`. -/
theorem integral_expIPow_eq_zero (k : ℕ) (hk : 1 ≤ k) :
    (∫ φ in (0 : ℝ)..2 * Real.pi, Complex.exp (Complex.I * φ) ^ k) = 0 := by
  have hc : ((k : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.2 (by omega)) Complex.I_ne_zero
  have hfun : (fun φ : ℝ => Complex.exp (Complex.I * φ) ^ k) =
      fun φ : ℝ => Complex.exp (((k : ℂ) * Complex.I) * φ) := by
    funext φ
    rw [← Complex.exp_nat_mul]
    ring_nf
  rw [hfun, integral_exp_mul_complex hc]
  have h1 : Complex.exp ((k : ℂ) * Complex.I * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
    have := Complex.exp_nat_mul_two_pi_mul_I k
    rw [← this]
    congr 1
    push_cast
    ring
  rw [h1]
  simp

/-- `∫_0^{2π} (e^{iφ})^0 dφ = 2π`. -/
theorem integral_expIPow_zero :
    (∫ φ in (0 : ℝ)..2 * Real.pi, Complex.exp (Complex.I * φ) ^ 0) = ((2 * Real.pi : ℝ) : ℂ) := by
  simp

/-- The Fourier modes are interval integrable. -/
theorem expIPow_intervalIntegrable (k : ℕ) (a b : ℝ) :
    IntervalIntegrable (fun φ : ℝ => Complex.exp (Complex.I * φ) ^ k) MeasureTheory.volume a b := by
  apply Continuous.intervalIntegrable
  fun_prop

/-- Integrals against `phaseLaw1` as interval integrals with the density `(1 + cos φ)/2π`. -/
theorem integral_phaseLaw1 (g : ℝ → ℂ) :
    (∫ φ, g φ ∂Hid2.phaseLaw1) =
      ∫ φ in (0 : ℝ)..2 * Real.pi, (((1 + Real.cos φ) / (2 * Real.pi) : ℝ) : ℂ) * g φ := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hnn : ∀ φ : ℝ, 0 ≤ (1 + Real.cos φ) / (2 * Real.pi) := fun φ =>
    div_nonneg (by linarith [Real.neg_one_le_cos φ]) hpi.le
  have hmeas : Measurable fun φ : ℝ => ENNReal.ofReal ((1 + Real.cos φ) / (2 * Real.pi)) :=
    ((continuous_const.add Real.continuous_cos).div_const _).measurable.ennreal_ofReal
  rw [Hid2.phaseLaw1, integral_withDensity_eq_integral_toReal_smul hmeas
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have hfun : (fun φ : ℝ => (ENNReal.ofReal ((1 + Real.cos φ) / (2 * Real.pi))).toReal • g φ) =
      fun φ : ℝ => (((1 + Real.cos φ) / (2 * Real.pi) : ℝ) : ℂ) * g φ := by
    funext φ
    rw [ENNReal.toReal_ofReal (hnn φ), Complex.real_smul]
  rw [hfun, integral_Ico_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hpi.le]

/-- Pointwise expansion of the density times `ρ^{n+1}` into Fourier modes. -/
theorem dens_mul_phaseVal_pow (n : ℕ) (φ : ℝ) :
    (((1 + Real.cos φ) / (2 * Real.pi) : ℝ) : ℂ) * Hid2.phaseVal φ ^ (n + 1) =
      (2 : ℂ) ^ (n + 1) / ((2 * Real.pi : ℝ) : ℂ) *
        (Complex.exp (Complex.I * φ) ^ (n + 1) + Complex.exp (Complex.I * φ) ^ (n + 2) / 2 +
          Complex.exp (Complex.I * φ) ^ n / 2) := by
  set E := Complex.exp (Complex.I * φ) with hEdef
  have hE0 : E ≠ 0 := Complex.exp_ne_zero _
  have hcos : 2 * Complex.cos (φ : ℂ) = E + E⁻¹ := by
    rw [Complex.two_cos, hEdef, mul_comm (φ : ℂ) Complex.I, neg_mul, mul_comm (φ : ℂ) Complex.I,
      Complex.exp_neg]
  have hpi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
  have hcos' : Complex.cos (φ : ℂ) = (E + E⁻¹) / 2 := by
    rw [← hcos]; ring
  simp only [Hid2.phaseVal]
  rw [← hEdef]
  push_cast
  rw [hcos']
  field_simp
  ring

/-- The moment of order `n+1` of `ρ = 2e^{iφ}` under `phaseLaw1`, as three Fourier-mode integrals. -/
theorem phaseLaw1_pow_succ (n : ℕ) :
    (∫ φ, Hid2.phaseVal φ ^ (n + 1) ∂Hid2.phaseLaw1) =
      (2 : ℂ) ^ (n + 1) / ((2 * Real.pi : ℝ) : ℂ) *
        ((∫ φ in (0 : ℝ)..2 * Real.pi, Complex.exp (Complex.I * φ) ^ (n + 1)) +
          (∫ φ in (0 : ℝ)..2 * Real.pi, Complex.exp (Complex.I * φ) ^ (n + 2)) / 2 +
          (∫ φ in (0 : ℝ)..2 * Real.pi, Complex.exp (Complex.I * φ) ^ n) / 2) := by
  rw [integral_phaseLaw1]
  simp_rw [dens_mul_phaseVal_pow n]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add, intervalIntegral.integral_add,
    intervalIntegral.integral_div, intervalIntegral.integral_div]
  · exact expIPow_intervalIntegrable _ _ _
  · exact (expIPow_intervalIntegrable _ _ _).div_const _
  · exact (expIPow_intervalIntegrable _ _ _).add ((expIPow_intervalIntegrable _ _ _).div_const _)
  · exact (expIPow_intervalIntegrable _ _ _).div_const _

end PhaseMom

open PhaseMom in
/-- **Node PHASE-MOMENTS** (frozen statement `CritFPTAS.SC.Phi.phaseLaw1_moments`, verbatim type).
W-L §4.2: "`ρ_q` i.i.d. `2e^{iφ}`, density `(1+cos φ)/2π`"; SNCUBE `SCCube.PhaseLaw`: "`E W = 1`,
`E W^b = 0` for `2 ≤ b ≤ N`".  The phase value `ρ = 2e^{iφ}` under `phaseLaw1` has mean one and
vanishing moments of every order `b ≥ 2`. -/
theorem phaseLaw1_moments_proof : (∫ φ, Hid2.phaseVal φ ∂Hid2.phaseLaw1) = 1 ∧
    ∀ b : ℕ, 2 ≤ b → (∫ φ, Hid2.phaseVal φ ^ b ∂Hid2.phaseLaw1) = 0 := by
  have hpi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
  constructor
  · have h := phaseLaw1_pow_succ 0
    simp only [pow_one, zero_add] at h
    have h1 := integral_expIPow_eq_zero 1 le_rfl
    simp only [pow_one] at h1
    rw [h, h1, integral_expIPow_eq_zero 2 (by norm_num)]
    rw [show (∫ φ in (0 : ℝ)..2 * Real.pi, Complex.exp (Complex.I * φ) ^ 0) = _ from
      integral_expIPow_zero]
    field_simp
    ring
  · intro b hb
    obtain ⟨n, rfl⟩ : ∃ n, b = n + 1 := ⟨b - 1, by omega⟩
    rw [phaseLaw1_pow_succ, integral_expIPow_eq_zero (n + 1) (by omega),
      integral_expIPow_eq_zero (n + 2) (by omega), integral_expIPow_eq_zero n (by omega)]
    simp

end CritFPTAS.SC.Phi.N2
