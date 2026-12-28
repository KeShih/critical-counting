import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# SCPROB: DV (Gibbs/KL variational inequality on finite spaces), RECORD, Rademacher KL, Herbst

Design: `formalization/reports/SCPROB-design.md` §3.3.  Shared node row: SPINCORE-SIMPLIFIED §3.3
"DV" ("Gibbs/KL variational inequality on finite spaces; Bernoulli KL ≥ m²/2; Herbst").

## Sources (quoted) and consumers

* RD14 (`G8-readout-B25-B26-D6.md`, S5): "Let μ be a probability on a finite Ω, F: Ω → ℝ,
  ν_F := e^Fμ/E_μe^F, m := E_{ν_F}F and Λ := log E_μe^F. Suppose E_{ν_F}F ≤ ε(A + KL(ν_F‖μ)) with
  ε < 1. Since KL(ν_F‖μ) = m − Λ ≥ 0 (Gibbs' inequality, from log x ≤ x − 1): (1−ε)Λ ≤ (1−ε)m ≤
  εA − εΛ, so Λ ≤ εA."  → `kl_tilt_eq`, `dv_min`.
* (Y6) `proof/static.md:161` ("The entropy variational inequality with small fixed α proves (Y6)"),
  (N9) `proof/levels.md:115` ("Integrating the bound on E_t ΣS_i² and applying entropy duality"),
  (N13) `proof/levels.md:207` ("apply entropy duality in (N11)"), (U5) and (N14)/(N18) ("expand the
  exponential of the count … then use entropy duality", `proof/levels.md:213`). → `dv_gibbs`.
* (N13) "Comparison to these normalized weights bounds entropy by C Z plus A times the expected sum"
  (Gibbs with unnormalized weights) → `dv_gibbs` with `F = 0` and `kl_nonneg_of_le`.
* (N9) record version (`proof/levels.md:115`): "Replace |J| by its expectation and K by K + H_ν(R),
  with Shannon entropy in natural units. This follows directly by expanding the conditional
  relative entropies." → `kl_record`.
* (Y3) `proof/static.md:146` ("apply Jensen … to the exponential under π_H with likelihood raised
  to h₁−1") and Lemma S1 step 1 (`G5-interp-v6-static-scores.md` §4.1: "Convexity of h ↦ log E L^h
  gives log E L^h ≥ (h−1)E[L log L]") → `renyi_ge`.
* Lemma S1 step 1 (same place): "Superadditivity of KL over the product law, with the Bernoulli
  bound KL ≥ m²/2, gives E[L log L] ≥ Σ_i(τz_i)²/2." → `kl_rademacher` (the conclusion, proved
  directly by duality), `kl_bern` (the Bernoulli bound).
* (N11) `proof/levels.md:184–190` ("sH'(s) − H(s) ≤ C t^{-B} a^{-2}‖B_mat‖² s² H'(s) … Divide by s²
  and integrate to obtain H(s) ≤ 2s πD''"; "The centered log moment is at most C t^{-B}e^{-cr}m_R s²
  for every real s, by integrating the entropy inequality") → `herbst`.

## Conventions

Finite `Ω`, weights as functions (`ν μ : Ω → ℝ`), `kl ν μ = Σ ν log(ν/μ)` with Lean's
`log 0 = 0`; every statement assumes `ν ≪ μ` (`μ ω = 0 → ν ω = 0`), so the convention is never
used where `KL = ∞`.  `μ` need not be normalized unless stated.

Reused: `Real.add_one_le_exp`, `Real.log_le_sub_one_of_pos`, `Real.cosh_le_exp_half_sq`,
`Fintype.prod_sum`, `Real.exp_sum`.  Negative searches: Mathlib's `InformationTheory.klDiv` is
measure-theoretic (`ℝ≥0∞`, `Measure`); no finite DV/Pinsker/log-sum lemma at the pin (REUSE-MAP
reuse/mathlib-external-remote.md row 364, rechecked); `CriticalCounting.Walks.Prop31.Moment.gibbs`,
`kl_ge` are for the uniform reference on `Fin d` only (pattern only).
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CritFPTAS.SCProb

open Finset Real

variable {Ω : Type*} [Fintype Ω]

/-- Finite relative entropy `KL(ν‖μ) = Σ_ω ν ω log(ν ω / μ ω)`. -/
def kl (ν μ : Ω → ℝ) : ℝ := ∑ ω, ν ω * Real.log (ν ω / μ ω)

/-- The tilted law `ν_F = e^F μ / E_μ e^F`. -/
def tilt (μ F : Ω → ℝ) (ω : Ω) : ℝ := μ ω * Real.exp (F ω) / ∑ ω', μ ω' * Real.exp (F ω')

/-- Shannon entropy (natural units) of a record `R` under `ν`. -/
def entR {ρ : Type*} [Fintype ρ] [DecidableEq ρ] (ν : Ω → ℝ) (R : Ω → ρ) : ℝ :=
  -∑ r, (∑ ω ∈ univ.filter (fun ω => R ω = r), ν ω) *
    Real.log (∑ ω ∈ univ.filter (fun ω => R ω = r), ν ω)

/-- The conditional law `ν(· | R = r)`. -/
def condR {ρ : Type*} [Fintype ρ] [DecidableEq ρ] (ν : Ω → ℝ) (R : Ω → ρ) (r : ρ) (ω : Ω) : ℝ :=
  if R ω = r then ν ω / ∑ ω' ∈ univ.filter (fun ω' => R ω' = r), ν ω' else 0

/-! ## Gibbs' inequality and the variational inequality -/

/-- Pointwise: `ν log(ν/ρ) ≥ ν − ρ` (from `log x ≤ x − 1`). -/
theorem mul_log_div_ge {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : b = 0 → a = 0) :
    a - b ≤ a * Real.log (a / b) := by
  rcases ha.eq_or_lt with h0 | hapos
  · rw [← h0]; simp [hb]
  · have hbpos : 0 < b := by
      rcases hb.eq_or_lt with h | h
      · exact absurd (hab h.symm) hapos.ne'
      · exact h
    have := Real.log_le_sub_one_of_pos (div_pos hbpos hapos)
    rw [Real.log_div hbpos.ne' hapos.ne'] at this
    rw [Real.log_div hapos.ne' hbpos.ne']
    have h2 : a * (Real.log b - Real.log a) ≤ a * (b / a - 1) :=
      mul_le_mul_of_nonneg_left this hapos.le
    have h3 : a * (b / a - 1) = b - a := by field_simp
    nlinarith

/-- **Gibbs' inequality** with unnormalized weights: `KL(ν‖μ) ≥ Σν − Σμ` for `ν ≪ μ`. -/
theorem kl_ge_sub (ν μ : Ω → ℝ) (hν : ∀ ω, 0 ≤ ν ω) (hμ : ∀ ω, 0 ≤ μ ω)
    (hac : ∀ ω, μ ω = 0 → ν ω = 0) : ∑ ω, ν ω - ∑ ω, μ ω ≤ kl ν μ := by
  rw [← sum_sub_distrib]; exact sum_le_sum fun ω _ => mul_log_div_ge (hν ω) (hμ ω) (hac ω)

/-- **Gibbs' inequality**: `KL(ν‖μ) ≥ 0` when `Σμ ≤ Σν` (e.g. two probabilities). -/
theorem kl_nonneg_of_le (ν μ : Ω → ℝ) (hν : ∀ ω, 0 ≤ ν ω) (hμ : ∀ ω, 0 ≤ μ ω)
    (hac : ∀ ω, μ ω = 0 → ν ω = 0) (hle : ∑ ω, μ ω ≤ ∑ ω, ν ω) : 0 ≤ kl ν μ :=
  (sub_nonneg.mpr hle).trans (kl_ge_sub ν μ hν hμ hac)

/-- **DV** (Gibbs/KL variational inequality, entropy duality): for a probability `ν ≪ μ`,
`E_ν F ≤ KL(ν‖μ) + log E_μ e^F` (`μ ≥ 0`, not necessarily normalized).
Source (`proof/static.md:161`): "The entropy variational inequality with small fixed α proves
(Y6)"; (`proof/levels.md:115`): "applying entropy duality proves (N9)". -/
theorem dv_gibbs (ν μ F : Ω → ℝ) (hν : ∀ ω, 0 ≤ ν ω) (hν1 : ∑ ω, ν ω = 1) (hμ : ∀ ω, 0 ≤ μ ω)
    (hac : ∀ ω, μ ω = 0 → ν ω = 0) :
    ∑ ω, ν ω * F ω ≤ kl ν μ + Real.log (∑ ω, μ ω * Real.exp (F ω)) := by
  set Z := ∑ ω, μ ω * Real.exp (F ω) with hZ
  have hZpos : 0 < Z := by
    by_contra hneg
    have hz : Z = 0 := le_antisymm (not_lt.mp hneg)
      (sum_nonneg fun ω _ => mul_nonneg (hμ ω) (Real.exp_pos _).le)
    have hμ0 : ∀ ω, μ ω = 0 := fun ω => by
      have := (sum_eq_zero_iff_of_nonneg fun ω _ =>
        mul_nonneg (hμ ω) (Real.exp_pos (F ω)).le).1 hz ω (mem_univ ω)
      rcases mul_eq_zero.1 this with h | h
      · exact h
      · exact absurd h (Real.exp_pos _).ne'
    have : ∑ ω, ν ω = 0 := sum_eq_zero fun ω _ => hac ω (hμ0 ω)
    linarith
  set ρ : Ω → ℝ := fun ω => μ ω * Real.exp (F ω) / Z with hρ
  have hρ0 : ∀ ω, 0 ≤ ρ ω := fun ω => div_nonneg (mul_nonneg (hμ ω) (Real.exp_pos _).le) hZpos.le
  have hρ1 : ∑ ω, ρ ω = 1 := by rw [hρ, ← sum_div, ← hZ, div_self hZpos.ne']
  have hacρ : ∀ ω, ρ ω = 0 → ν ω = 0 := by
    intro ω h
    apply hac ω
    simp only [hρ, div_eq_zero_iff, mul_eq_zero, (Real.exp_pos _).ne', or_false] at h
    rcases h with h | h
    · exact h
    · exact absurd h hZpos.ne'
  have hgibbs := kl_nonneg_of_le ν ρ hν hρ0 hacρ (by rw [hρ1, hν1])
  -- `KL(ν‖ρ) = KL(ν‖μ) + log Z − E_ν F`
  have hexp : kl ν ρ = kl ν μ + Real.log Z - ∑ ω, ν ω * F ω := by
    simp only [kl]
    have : ∀ ω, ν ω * Real.log (ν ω / ρ ω) =
        ν ω * Real.log (ν ω / μ ω) + ν ω * Real.log Z - ν ω * F ω := by
      intro ω
      rcases (hν ω).eq_or_lt with h0 | hpos
      · rw [← h0]; ring
      · have hμpos : 0 < μ ω := by
          rcases (hμ ω).eq_or_lt with h | h
          · exact absurd (hac ω h.symm) hpos.ne'
          · exact h
        simp only [hρ]
        rw [Real.log_div hpos.ne' (by positivity), Real.log_div hpos.ne' hμpos.ne',
          Real.log_div (by positivity) hZpos.ne', Real.log_mul hμpos.ne' (Real.exp_pos _).ne',
          Real.log_exp]
        ring
    simp only [this, sum_sub_distrib, sum_add_distrib, ← sum_mul, hν1, one_mul]
  linarith

/-- **DV, tilted equality**: `KL(ν_F‖μ) = E_{ν_F} F − log E_μ e^F` (`μ ≥ 0`, `E_μ e^F > 0`).
Source (`G8-…md` S5): "KL(ν_F‖μ) = m − Λ". -/
theorem kl_tilt_eq (μ F : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω)
    (hZ : 0 < ∑ ω, μ ω * Real.exp (F ω)) :
    kl (tilt μ F) μ = ∑ ω, tilt μ F ω * F ω - Real.log (∑ ω, μ ω * Real.exp (F ω)) := by
  set Z := ∑ ω, μ ω * Real.exp (F ω) with hZdef
  have hsum : ∑ ω, tilt μ F ω = 1 := by
    simp only [tilt]; rw [← sum_div, ← hZdef, div_self hZ.ne']
  simp only [kl]
  have : ∀ ω, tilt μ F ω * Real.log (tilt μ F ω / μ ω) = tilt μ F ω * F ω -
      tilt μ F ω * Real.log Z := by
    intro ω
    rcases (hμ ω).eq_or_lt with h0 | hpos
    · simp [tilt, ← h0]
    · simp only [tilt]
      rw [show μ ω * Real.exp (F ω) / Z / μ ω = Real.exp (F ω) / Z by field_simp,
        Real.log_div (Real.exp_pos _).ne' hZ.ne', Real.log_exp]
      ring
  simp only [this, sum_sub_distrib, ← sum_mul, hsum, one_mul]

/-- **DV, minimal form** (RD14). Source (`G8-…md` S5): "Suppose E_{ν_F}F ≤ ε(A + KL(ν_F‖μ)) with
ε < 1. … (1−ε)Λ ≤ (1−ε)m ≤ εA − εΛ, so Λ ≤ εA." -/
theorem dv_min (μ F : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω) (hμ1 : ∑ ω, μ ω = 1) {ε A : ℝ} (hε1 : ε < 1)
    (h : ∑ ω, tilt μ F ω * F ω ≤ ε * (A + kl (tilt μ F) μ)) :
    Real.log (∑ ω, μ ω * Real.exp (F ω)) ≤ ε * A := by
  have hZ : 0 < ∑ ω, μ ω * Real.exp (F ω) := by
    obtain ⟨ω, hω⟩ : ∃ ω, 0 < μ ω := by
      by_contra hcon; push_neg at hcon
      have : ∑ ω, μ ω = 0 := sum_eq_zero fun ω _ => le_antisymm (hcon ω) (hμ ω)
      linarith
    exact lt_of_lt_of_le (mul_pos hω (Real.exp_pos _))
      (single_le_sum (fun ω _ => mul_nonneg (hμ ω) (Real.exp_pos _).le) (mem_univ ω))
  have heq := kl_tilt_eq μ F hμ hZ
  have hnn : 0 ≤ kl (tilt μ F) μ := by
    refine kl_nonneg_of_le _ μ (fun ω => div_nonneg (mul_nonneg (hμ ω) (Real.exp_pos _).le)
      hZ.le) hμ (fun ω h => by simp [tilt, h]) ?_
    rw [hμ1]; simp only [tilt]; rw [← sum_div, div_self hZ.ne']
  nlinarith

/-- **RECORD** (chain rule for a finite record): `Σ_r ν(R=r) KL(ν_r‖μ) = KL(ν‖μ) + H_ν(R)`.
Source (`proof/levels.md:115`): "Replace |J| by its expectation and K by K + H_ν(R), with Shannon
entropy in natural units. This follows directly by expanding the conditional relative
entropies."; V5 F12: "Σ_ρ ν(ρ)KL(ν_ρ‖μ) = KL(ν‖μ) + H_ν(R)". -/
theorem kl_record {ρ : Type*} [Fintype ρ] [DecidableEq ρ] (ν μ : Ω → ℝ) (R : Ω → ρ)
    (hν : ∀ ω, 0 ≤ ν ω) (hμ : ∀ ω, 0 ≤ μ ω) (hac : ∀ ω, μ ω = 0 → ν ω = 0) :
    ∑ r, (∑ ω ∈ univ.filter (fun ω => R ω = r), ν ω) * kl (condR ν R r) μ =
      kl ν μ + entR ν R := by
  set p : ρ → ℝ := fun r => ∑ ω ∈ univ.filter (fun ω => R ω = r), ν ω with hp
  have hpν : ∀ ω, ν ω ≤ p (R ω) := fun ω =>
    single_le_sum (f := ν) (fun ω' _ => hν ω') (mem_filter.2 ⟨mem_univ ω, rfl⟩)
  have key : ∀ r, p r * kl (condR ν R r) μ =
      ∑ ω ∈ univ.filter (fun ω => R ω = r),
        (ν ω * Real.log (ν ω / μ ω) - ν ω * Real.log (p (R ω))) := by
    intro r
    simp only [kl, condR]
    rw [mul_sum, ← sum_filter_add_sum_filter_not univ (fun ω => R ω = r)]
    have h2 : ∑ ω ∈ univ.filter (fun ω => ¬ R ω = r), p r * ((if R ω = r then ν ω / p r else 0) *
        Real.log ((if R ω = r then ν ω / p r else 0) / μ ω)) = 0 :=
      sum_eq_zero fun ω hω => by rw [if_neg (mem_filter.1 hω).2]; simp
    rw [h2, add_zero]
    refine sum_congr rfl fun ω hω => ?_
    have hr : R ω = r := (mem_filter.1 hω).2
    rw [if_pos hr, hr]
    rcases (hν ω).eq_or_lt with h0 | hpos
    · rw [← h0]; simp
    · have hppos : 0 < p r := hr ▸ lt_of_lt_of_le hpos (hpν ω)
      have hμpos : 0 < μ ω := by
        rcases (hμ ω).eq_or_lt with h | h
        · exact absurd (hac ω h.symm) hpos.ne'
        · exact h
      have hpr : (∑ ω' ∈ univ.filter (fun ω' => R ω' = r), ν ω') = p r := rfl
      rw [hpr, Real.log_div (by positivity) hμpos.ne', Real.log_div hpos.ne' hppos.ne',
        Real.log_div hpos.ne' hμpos.ne']
      field_simp
      ring
  have hfib : ∑ ω, ν ω * Real.log (p (R ω)) = ∑ r, p r * Real.log (p r) := by
    rw [← sum_fiberwise univ R (fun ω => ν ω * Real.log (p (R ω)))]
    refine sum_congr rfl fun r _ => ?_
    have e : ∑ ω ∈ univ.filter (fun ω => R ω = r), ν ω * Real.log (p (R ω)) =
        ∑ ω ∈ univ.filter (fun ω => R ω = r), ν ω * Real.log (p r) :=
      sum_congr rfl fun ω hω => by rw [(mem_filter.1 hω).2]
    rw [e, ← sum_mul]
  calc ∑ r, p r * kl (condR ν R r) μ
      = ∑ r, ∑ ω ∈ univ.filter (fun ω => R ω = r),
          (ν ω * Real.log (ν ω / μ ω) - ν ω * Real.log (p (R ω))) := sum_congr rfl fun r _ => key r
    _ = ∑ ω, (ν ω * Real.log (ν ω / μ ω) - ν ω * Real.log (p (R ω))) := sum_fiberwise univ R _
    _ = kl ν μ + entR ν R := by
        rw [sum_sub_distrib, hfib]; simp only [kl, entR, hp]; ring

/-- **RÉNYI–KL (Jensen)**: for a probability `μ` and a density `L ≥ 0` (`E_μ L = 1`) and `h ≥ 1`,
`(h−1) E_μ[L log L] ≤ log E_μ L^h`.
Source (`G5-interp-v6-static-scores.md` §4.1, Lemma S1 step 1): "Convexity of h ↦ log E L^h gives
log E L^h ≥ (h−1)E[L log L]"; (Y3) `proof/static.md:146`. -/
theorem renyi_ge (μ L : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω) (hL : ∀ ω, 0 ≤ L ω)
    (hL1 : ∑ ω, μ ω * L ω = 1) {h : ℝ} (hh : 1 ≤ h) :
    (h - 1) * ∑ ω, μ ω * (L ω * Real.log (L ω)) ≤ Real.log (∑ ω, μ ω * L ω ^ h) := by
  set Q : Ω → ℝ := fun ω => μ ω * L ω with hQ
  have hQ0 : ∀ ω, 0 ≤ Q ω := fun ω => mul_nonneg (hμ ω) (hL ω)
  have h1 := dv_gibbs Q Q (fun ω => (h - 1) * Real.log (L ω)) hQ0 hL1 hQ0 (fun ω h => h)
  have hkl : kl Q Q = 0 := by
    simp only [kl]
    refine sum_eq_zero fun ω _ => ?_
    rcases (hQ0 ω).eq_or_lt with h0 | hpos
    · rw [← h0]; simp
    · rw [div_self hpos.ne', Real.log_one, mul_zero]
  rw [hkl, zero_add] at h1
  have e1 : ∑ ω, Q ω * ((h - 1) * Real.log (L ω)) = (h - 1) * ∑ ω, μ ω * (L ω * Real.log (L ω)) := by
    rw [mul_sum]; exact sum_congr rfl fun ω _ => by simp only [hQ]; ring
  have e2 : ∑ ω, Q ω * Real.exp ((h - 1) * Real.log (L ω)) = ∑ ω, μ ω * L ω ^ h := by
    refine sum_congr rfl fun ω _ => ?_
    simp only [hQ]
    rcases (hL ω).eq_or_lt with h0 | hpos
    · rw [← h0, Real.zero_rpow (by linarith)]; ring
    · rw [mul_comm ((h - 1)) _, ← Real.rpow_def_of_pos hpos, mul_assoc,
        ← Real.rpow_one_add' hpos.le (by linarith)]
      ring_nf
  rw [e1, e2] at h1
  exact h1

/-- The Rademacher sign of a bit. -/
def sgn (b : Bool) : ℝ := if b then 1 else -1

/-- **KL-RADEMACHER** (Lemma S1, step 1: product superadditivity + Bernoulli bound, in one):
for a density `L ≥ 0` w.r.t. the uniform law on `{±1}ⁿ` (`E L = 1`),
`Σ_i (E[L ε_i])²/2 ≤ E[L log L]`.
Source (`G5-interp-v6-static-scores.md` §4.1): "Superadditivity of KL over the product law, with
the Bernoulli bound KL ≥ m²/2, gives E[L log L] ≥ Σ_i(τz_i)²/2" (here `E L ε_i = τ z_i`). -/
theorem kl_rademacher {n : ℕ} (L : (Fin n → Bool) → ℝ) (hL : ∀ x, 0 ≤ L x)
    (hL1 : ∑ x, (2 : ℝ)⁻¹ ^ n * L x = 1) :
    ∑ i, (∑ x, (2 : ℝ)⁻¹ ^ n * L x * sgn (x i)) ^ 2 / 2 ≤
      ∑ x, (2 : ℝ)⁻¹ ^ n * (L x * Real.log (L x)) := by
  set P : (Fin n → Bool) → ℝ := fun _ => (2 : ℝ)⁻¹ ^ n with hP
  set Q : (Fin n → Bool) → ℝ := fun x => (2 : ℝ)⁻¹ ^ n * L x with hQ
  set m : Fin n → ℝ := fun i => ∑ x, (2 : ℝ)⁻¹ ^ n * L x * sgn (x i) with hm
  have hP0 : ∀ x, 0 ≤ P x := fun x => by positivity
  have hQ0 : ∀ x, 0 ≤ Q x := fun x => mul_nonneg (by positivity) (hL x)
  have hac : ∀ x, P x = 0 → Q x = 0 := fun x h => by
    exfalso; simp only [hP] at h; exact (pow_ne_zero n (by norm_num : (2 : ℝ)⁻¹ ≠ 0)) h
  have hdv := dv_gibbs Q P (fun x => ∑ i, m i * sgn (x i)) hQ0 hL1 hP0 hac
  -- `E_Q G = Σ m_i²`
  have e1 : ∑ x, Q x * ∑ i, m i * sgn (x i) = ∑ i, m i ^ 2 := by
    have hmi : ∀ i, ∑ x, Q x * sgn (x i) = m i := fun i => rfl
    calc ∑ x, Q x * ∑ i, m i * sgn (x i) = ∑ i, m i * ∑ x, Q x * sgn (x i) := by
          simp only [mul_sum]; rw [sum_comm]
          exact sum_congr rfl fun i _ => sum_congr rfl fun x _ => by ring
      _ = ∑ i, m i ^ 2 := sum_congr rfl fun i _ => by rw [hmi, sq]
  -- `KL(Q‖P) = E[L log L]`
  have e2 : kl Q P = ∑ x, (2 : ℝ)⁻¹ ^ n * (L x * Real.log (L x)) := by
    simp only [kl]
    refine sum_congr rfl fun x _ => ?_
    simp only [hQ, hP]
    rw [mul_div_cancel_left₀ _ (pow_ne_zero n (by norm_num : (2 : ℝ)⁻¹ ≠ 0))]
    ring
  -- `log E_P e^G ≤ Σ m_i²/2`
  have e3 : Real.log (∑ x, P x * Real.exp (∑ i, m i * sgn (x i))) ≤ ∑ i, m i ^ 2 / 2 := by
    have hfac : ∑ x, P x * Real.exp (∑ i, m i * sgn (x i)) =
        ∏ i, Real.cosh (m i) := by
      have : ∀ x : Fin n → Bool, P x * Real.exp (∑ i, m i * sgn (x i)) =
          ∏ i, ((2 : ℝ)⁻¹ * Real.exp (m i * sgn (x i))) := by
        intro x
        rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, Real.exp_sum]
      simp only [this]
      rw [← Fintype.prod_sum (fun i (b : Bool) => (2 : ℝ)⁻¹ * Real.exp (m i * sgn b))]
      refine prod_congr rfl fun i _ => ?_
      simp [sgn, Real.cosh_eq]; ring
    rw [hfac]
    have hpos : ∀ i, 0 < Real.cosh (m i) := fun i => Real.cosh_pos _
    rw [Real.log_prod (fun i _ => (hpos i).ne')]
    refine sum_le_sum fun i _ => ?_
    have := Real.cosh_le_exp_half_sq (m i)
    calc Real.log (Real.cosh (m i)) ≤ Real.log (Real.exp (m i ^ 2 / 2)) :=
          Real.log_le_log (hpos i) this
      _ = m i ^ 2 / 2 := Real.log_exp _
  rw [e1, e2] at hdv
  have : ∑ i, m i ^ 2 / 2 = ∑ i, m i ^ 2 - ∑ i, m i ^ 2 / 2 := by
    rw [← sum_sub_distrib]; exact sum_congr rfl fun i _ => by ring
  simp only [hm] at this e3 hdv ⊢
  linarith

/-- **Bernoulli KL ≥ m²/2**: `KL(Bern((1+m)/2) ‖ Bern(1/2)) ≥ m²/2` for `|m| ≤ 1`.
Source (`G5-interp-v6-static-scores.check.md`, Lemma S1 row): "Pinsker
KL(Bern((1+m)/2)‖Bern(1/2)) ≥ m²/2". -/
theorem kl_bern {m : ℝ} (hm : |m| ≤ 1) :
    m ^ 2 / 2 ≤ (1 + m) / 2 * Real.log (1 + m) + (1 - m) / 2 * Real.log (1 - m) := by
  have hm' := abs_le.mp hm
  set Q : Bool → ℝ := fun b => (1 + m * sgn b) / 2 with hQ
  set P : Bool → ℝ := fun _ => 1 / 2 with hP
  have hQ0 : ∀ b, 0 ≤ Q b := by
    intro b; cases b <;> simp only [hQ, sgn] <;> norm_num <;> linarith
  have hQ1 : ∑ b, Q b = 1 := by simp only [hQ, sgn, Fintype.sum_bool]; norm_num; ring
  have hdv := dv_gibbs Q P (fun b => m * sgn b) hQ0 hQ1 (fun b => by norm_num [hP])
    (fun b h => by norm_num [hP] at h)
  have eL : ∑ b, Q b * (m * sgn b) = m ^ 2 := by
    simp only [hQ, sgn, Fintype.sum_bool]; norm_num; ring
  have eK : kl Q P = (1 + m) / 2 * Real.log (1 + m) + (1 - m) / 2 * Real.log (1 - m) := by
    simp only [kl, hQ, hP, sgn, Fintype.sum_bool]
    norm_num
    have e1 : (1 + m) / 2 / (1 / 2) = 1 + m := by ring
    have e2 : (1 + -m) / 2 / (1 / 2) = 1 - m := by ring
    rw [e1, e2]; ring_nf
  have eZ : Real.log (∑ b, P b * Real.exp (m * sgn b)) ≤ m ^ 2 / 2 := by
    have : ∑ b, P b * Real.exp (m * sgn b) = Real.cosh m := by
      simp only [hP, sgn, Fintype.sum_bool, Real.cosh_eq]; norm_num; ring
    rw [this]
    calc Real.log (Real.cosh m) ≤ Real.log (Real.exp (m ^ 2 / 2)) :=
          Real.log_le_log (Real.cosh_pos _) (Real.cosh_le_exp_half_sq m)
      _ = m ^ 2 / 2 := Real.log_exp _
  rw [eL, eK] at hdv
  linarith

/-- **HERBST** (entropy form, both the constant-gradient and the self-bounding case).
With `H(s) = log E_pr e^{sF}` (`pr` a probability), the hypothesis is `s H'(s) − H(s) ≤ s²(κ₀ + κ₁ H'(s))` on
`(0, s₀]`, written without derivatives as
`Ent_pr(e^{sF}) ≤ s² (κ₀ E_pr e^{sF} + κ₁ E_pr[F e^{sF}])`; the conclusion is
`(1 − κ₁ s) H(s) ≤ s E_π F + κ₀ s²` on `[0, s₀]`.
Source (`proof/levels.md:184–190`, (N11)): "For H(s)=log π e^{sD''} this gives sH'(s)−H(s) ≤
C t^{-B} a^{-2}‖B_mat‖² s² H'(s) … Divide by s² and integrate to obtain H(s) ≤ 2s πD''"; and "The
centered log moment is at most C t^{-B}e^{-cr}m_R s² for every real s, by integrating the entropy
inequality." -/
theorem herbst (pr F : Ω → ℝ) (hpr : ∀ ω, 0 ≤ pr ω) (hpr1 : ∑ ω, pr ω = 1) {κ₀ κ₁ s₀ : ℝ}
    (hκ₀ : 0 ≤ κ₀) (hκ₁ : 0 ≤ κ₁) (hs₀ : 0 < s₀)
    (hent : ∀ s, 0 < s → s ≤ s₀ →
      ∑ ω, pr ω * (s * F ω * Real.exp (s * F ω)) -
          (∑ ω, pr ω * Real.exp (s * F ω)) * Real.log (∑ ω, pr ω * Real.exp (s * F ω)) ≤
        s ^ 2 * (κ₀ * ∑ ω, pr ω * Real.exp (s * F ω) +
          κ₁ * ∑ ω, pr ω * (F ω * Real.exp (s * F ω))))
    {s : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ s₀) :
    (1 - κ₁ * s) * Real.log (∑ ω, pr ω * Real.exp (s * F ω)) ≤
      s * ∑ ω, pr ω * F ω + κ₀ * s ^ 2 := by
  set Z : ℝ → ℝ := fun u => ∑ ω, pr ω * Real.exp (u * F ω) with hZ
  set M : ℝ → ℝ := fun u => ∑ ω, pr ω * (F ω * Real.exp (u * F ω)) with hM
  have hZpos : ∀ u, 0 < Z u := by
    intro u
    obtain ⟨ω, hω⟩ : ∃ ω, 0 < pr ω := by
      by_contra hcon; push_neg at hcon
      have : ∑ ω, pr ω = 0 := sum_eq_zero fun ω _ => le_antisymm (hcon ω) (hpr ω)
      linarith
    exact lt_of_lt_of_le (mul_pos hω (Real.exp_pos _))
      (single_le_sum (fun ω _ => mul_nonneg (hpr ω) (Real.exp_pos _).le) (mem_univ ω))
  have hZd : ∀ u, HasDerivAt Z (M u) u := by
    intro u
    have h : ∀ ω ∈ (univ : Finset Ω), HasDerivAt (fun u => pr ω * Real.exp (u * F ω))
        (pr ω * (F ω * Real.exp (u * F ω))) u := by
      intro ω _
      have h1 : HasDerivAt (fun u => u * F ω) (F ω) u := by
        simpa using (hasDerivAt_id u).mul_const (F ω)
      exact (h1.exp.const_mul (pr ω)).congr_deriv (by ring)
    exact HasDerivAt.fun_sum h
  set H : ℝ → ℝ := fun u => Real.log (Z u) with hHdef
  have hHd : ∀ u, HasDerivAt H (M u / Z u) u := fun u => (hZd u).log (hZpos u).ne'
  have hZ0 : Z 0 = 1 := by simp [hZ, hpr1]
  have hH0 : H 0 = 0 := by simp [hHdef, hZ0]
  have hM0 : M 0 / Z 0 = ∑ ω, pr ω * F ω := by simp [hM, hZ0]
  -- the function `φ(u) = H(u)/u − κ₁ H(u) − κ₀ u` is antitone on `(0, s₀]`
  set φ : ℝ → ℝ := fun u => H u / u - κ₁ * H u - κ₀ * u with hφdef
  have hφd : ∀ u, u ≠ 0 → HasDerivAt φ
      ((M u / Z u * u - H u * 1) / u ^ 2 - κ₁ * (M u / Z u) - κ₀ * 1) u := by
    intro u hu
    have h1 := (hHd u).div (hasDerivAt_id u) hu
    have h2 := (hHd u).const_mul κ₁
    have h3 := (hasDerivAt_id u).const_mul κ₀
    have := (h1.sub h2).sub h3
    refine this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
    simp [hφdef]
  have hφneg : ∀ u, 0 < u → u ≤ s₀ →
      (M u / Z u * u - H u * 1) / u ^ 2 - κ₁ * (M u / Z u) - κ₀ * 1 ≤ 0 := by
    intro u hu hus
    have h := hent u hu hus
    have e1 : ∑ ω, pr ω * (u * F ω * Real.exp (u * F ω)) = u * M u := by
      rw [hM, mul_sum]; exact sum_congr rfl fun ω _ => by ring
    rw [e1] at h
    have hZu := hZpos u
    have key : (M u / Z u * u - H u * 1) / u ^ 2 - κ₁ * (M u / Z u) - κ₀ * 1 =
        (u * M u - Z u * H u - u ^ 2 * (κ₀ * Z u + κ₁ * M u)) / (u ^ 2 * Z u) := by
      field_simp; ring
    rw [key, div_le_iff₀ (by positivity), zero_mul]
    simp only [hHdef]
    linarith
  rcases hs0.eq_or_lt with h0 | hspos
  · rw [← h0]; simp [hpr1]
  -- `φ(s) ≤ φ(u)` for `0 < u ≤ s`
  have hmono : ∀ u, 0 < u → u ≤ s → φ s ≤ φ u := by
    intro u hu hus
    have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc u s)
      (f := φ) (f' := fun x => (M x / Z x * x - H x * 1) / x ^ 2 - κ₁ * (M x / Z x) - κ₀ * 1)
      (fun x hx => (hφd x (ne_of_gt (lt_of_lt_of_le hu hx.1))).continuousAt.continuousWithinAt)
      (fun x hx => by
        rw [interior_Icc] at hx
        exact (hφd x (ne_of_gt (lt_trans hu hx.1))).hasDerivWithinAt)
      (fun x hx => by
        rw [interior_Icc] at hx
        exact hφneg x (lt_trans hu hx.1) (le_trans hx.2.le hs))
    exact hanti ⟨le_rfl, hus⟩ ⟨hus, le_rfl⟩ hus
  -- `φ(u) → E F` as `u → 0⁺`
  have hslope := hasDerivAt_iff_tendsto_slope.mp (hHd 0)
  have hsl : ∀ u, slope H 0 u = H u / u := by
    intro u; simp [slope, hH0, div_eq_inv_mul]
  have hlim : Filter.Tendsto φ (nhdsWithin 0 (Set.Ioi 0)) (nhds (∑ ω, pr ω * F ω)) := by
    have hle : nhdsWithin (0 : ℝ) (Set.Ioi 0) ≤ nhdsWithin 0 {0}ᶜ :=
      nhdsWithin_mono _ fun x hx => ne_of_gt hx
    have t1 : Filter.Tendsto (fun u => H u / u) (nhdsWithin 0 (Set.Ioi 0)) (nhds (M 0 / Z 0)) := by
      have := hslope.mono_left hle
      rwa [show slope H 0 = fun u => H u / u from funext hsl] at this
    have t2 : Filter.Tendsto H (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have := (hHd 0).continuousAt.tendsto
      rw [hH0] at this
      exact this.mono_left nhdsWithin_le_nhds
    have t3 : Filter.Tendsto (fun u : ℝ => u) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds Filter.tendsto_id
    have := (t1.sub (t2.const_mul κ₁)).sub (t3.const_mul κ₀)
    rw [hM0] at this
    simpa [hφdef] using this
  have hφs : φ s ≤ ∑ ω, pr ω * F ω := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT hspos] with u hu
    exact hmono u hu.1 hu.2.le
  have e : (1 - κ₁ * s) * H s = s * φ s + κ₀ * s ^ 2 := by
    simp only [hφdef]; field_simp; ring
  show (1 - κ₁ * s) * H s ≤ _
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_left hφs hspos.le]

end CritFPTAS.SCProb
