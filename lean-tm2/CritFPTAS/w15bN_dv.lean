import CritFPTAS.WalksT2Stmts

/-!
# WALKS-15 (T2), node DV: the two finite entropy inequalities of walks.md §5.3

Source: `proof/walks.md` line 396 ("Hölder's inequality and the entropy variational inequality") and
line 426 ("The entropy variational formula on the finite path space implies (30), by taking `c_d` so
that `c_d C_d < 1`"). Frozen statement: `DVStmt` (`WalksT2Stmts.lean`), template `dv_node`
(`WalksT2Sub.lean`). Generic: a finset `s`, a reference weight `ρ > 0` on `s`, laws `ν` on `s`
(`IsLawOn`), relative entropy `relEnt s ν ρ = Σ_{i∈s} ν i log(ν i/ρ i)` (`WalksT2SubDefs.lean`).

## Proof

* `w15bDV_term` (pointwise Gibbs): for `ν ≥ 0`, `ρ > 0`, `Z > 0`,
  `ν g − ν log(ν/ρ) − ν log Z ≤ ρ e^g/Z − ν`. For `ν > 0` this is `ν log u ≤ ν(u − 1)` with
  `u = ρe^g/(νZ)` (`Real.log_le_sub_one_of_pos`); for `ν = 0` both Lean conventions give `0` on the left.
* `w15bDV_gibbs` (part (i)): sum the pointwise bound with `Z = Σ_{i∈s} ρ e^g > 0` (`s ≠ ∅` since
  `Σν = 1`); the right side sums to `1 − 1 = 0`.
* `w15bDV_converse` (part (ii)): if `s = ∅` the left side is `0`. Otherwise put `Z = Σ ρ e^{cF} > 0` and
  take the Gibbs law `ν = ρ e^{cF}/Z`. Then `relEnt s ν ρ = c E_ν F − log Z`, and `relEnt s ν ρ ≥
  −log Σρ ≥ 0` by part (i) with `g = 0` and `Σρ ≤ 1`. The hypothesis at `ν` gives
  `log Z = cE_νF − H ≤ cC(1 + H) − H = cC + (cC − 1)H ≤ cC`, so `Z ≤ e^{cC}`.

## Reused (exact names)

Mathlib: `Real.log_le_sub_one_of_pos`, `Real.log_div`, `Real.log_mul`, `Real.log_exp`, `Real.exp_log`,
`Real.exp_le_exp`, `Real.log_nonpos`, `Finset.sum_pos`, `Finset.sum_le_sum`, `Finset.sum_sub_distrib`,
`Finset.sum_mul`, `Finset.mul_sum`, `Finset.sum_div`, `Finset.sum_congr`.
Pattern only: `CriticalCounting.Walks.Prop31.Moment.gibbs` (termwise `log_le_sub_one_of_pos`, then
sum; `Walks/Prop31/Moment/PowerGap.lean:59`).

No hypotheses beyond those of the frozen statement; the proof is complete (standard axioms only).
-/

namespace CritFPTAS
namespace Walks
namespace W15b

open Finset

/-- Pointwise Gibbs inequality: `ν g − ν log(ν/ρ) − ν log Z ≤ ρ e^g / Z − ν` for `ν ≥ 0`, `ρ, Z > 0`
(with Lean's conventions the left side is `0` when `ν = 0`). -/
lemma w15bDV_term {ν ρ g Z : ℝ} (hν : 0 ≤ ν) (hρ : 0 < ρ) (hZ : 0 < Z) :
    ν * g - ν * Real.log (ν / ρ) - ν * Real.log Z ≤ ρ * Real.exp g / Z - ν := by
  rcases hν.eq_or_lt with rfl | hν
  · simp only [zero_mul, sub_self, sub_zero]
    exact div_nonneg (mul_nonneg hρ.le (Real.exp_pos g).le) hZ.le
  · have hu : 0 < ρ * Real.exp g / (ν * Z) :=
      div_pos (mul_pos hρ (Real.exp_pos g)) (mul_pos hν hZ)
    have h1 := Real.log_le_sub_one_of_pos hu
    have hlog : Real.log (ρ * Real.exp g / (ν * Z)) = g - Real.log (ν / ρ) - Real.log Z := by
      rw [Real.log_div (mul_pos hρ (Real.exp_pos g)).ne' (mul_pos hν hZ).ne',
        Real.log_mul hρ.ne' (Real.exp_pos g).ne', Real.log_exp, Real.log_mul hν.ne' hZ.ne',
        Real.log_div hν.ne' hρ.ne']
      ring
    rw [hlog] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 hν.le
    have h3 : ν * (ρ * Real.exp g / (ν * Z) - 1) = ρ * Real.exp g / Z - ν := by
      field_simp
    have h4 : ν * (g - Real.log (ν / ρ) - Real.log Z) =
        ν * g - ν * Real.log (ν / ρ) - ν * Real.log Z := by ring
    linarith

/-- **DV (i)**, the Gibbs variational inequality on a finset:
`E_ν g ≤ H(ν|ρ) + log Σ_{i∈s} ρ e^g` for a law `ν` on `s` and `ρ > 0` on `s`. -/
theorem w15bDV_gibbs {ι : Type} (s : Finset ι) (ρ ν g : ι → ℝ) (hρ : ∀ i ∈ s, 0 < ρ i)
    (hν : IsLawOn s ν) :
    ∑ i ∈ s, ν i * g i ≤ relEnt s ν ρ + Real.log (∑ i ∈ s, ρ i * Real.exp (g i)) := by
  obtain ⟨hν0, hν1⟩ := hν
  have hne : s.Nonempty := by
    rcases s.eq_empty_or_nonempty with rfl | h
    · simp at hν1
    · exact h
  have hZ : 0 < ∑ i ∈ s, ρ i * Real.exp (g i) :=
    Finset.sum_pos (fun i hi => mul_pos (hρ i hi) (Real.exp_pos _)) hne
  have hsum := Finset.sum_le_sum fun i hi =>
    w15bDV_term (g := g i) (Z := ∑ i ∈ s, ρ i * Real.exp (g i)) (hν0 i hi) (hρ i hi) hZ
  simp only [Finset.sum_sub_distrib] at hsum
  have e1 : ∑ i ∈ s, ν i * Real.log (∑ i ∈ s, ρ i * Real.exp (g i)) =
      Real.log (∑ i ∈ s, ρ i * Real.exp (g i)) := by
    rw [← Finset.sum_mul, hν1, one_mul]
  have e2 : ∑ i ∈ s, ρ i * Real.exp (g i) / (∑ i ∈ s, ρ i * Real.exp (g i)) = 1 := by
    rw [← Finset.sum_div, div_self hZ.ne']
  unfold relEnt
  linarith

/-- **DV (ii)**, the converse used for (30): if `E_ν F ≤ C(1 + H(ν|ρ))` for every law `ν` on `s`,
`ρ > 0` on `s`, `Σρ ≤ 1`, `C, c ≥ 0` and `cC ≤ 1`, then `Σ_{i∈s} ρ e^{cF} ≤ e^{cC}`. -/
theorem w15bDV_converse {ι : Type} (s : Finset ι) (ρ F : ι → ℝ) (C c : ℝ)
    (hρ : ∀ i ∈ s, 0 < ρ i) (hρ1 : ∑ i ∈ s, ρ i ≤ 1) (_hC : 0 ≤ C) (hc : 0 ≤ c)
    (hcC : c * C ≤ 1)
    (hF : ∀ ν : ι → ℝ, IsLawOn s ν → ∑ i ∈ s, ν i * F i ≤ C * (1 + relEnt s ν ρ)) :
    ∑ i ∈ s, ρ i * Real.exp (c * F i) ≤ Real.exp (c * C) := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp only [Finset.sum_empty]
    exact (Real.exp_pos _).le
  obtain ⟨Z, hZdef⟩ : ∃ Z, Z = ∑ i ∈ s, ρ i * Real.exp (c * F i) := ⟨_, rfl⟩
  have hZ : 0 < Z := by
    rw [hZdef]
    exact Finset.sum_pos (fun i hi => mul_pos (hρ i hi) (Real.exp_pos _)) hne
  -- the Gibbs law `ν = ρ e^{cF} / Z`
  set ν : ι → ℝ := fun i => ρ i * Real.exp (c * F i) / Z with hνdef
  have hlaw : IsLawOn s ν := by
    refine ⟨fun i hi => ?_, ?_⟩
    · exact div_nonneg (mul_nonneg (hρ i hi).le (Real.exp_pos _).le) hZ.le
    · simp only [hνdef]
      rw [← Finset.sum_div, ← hZdef, div_self hZ.ne']
  -- its relative entropy
  have hH : relEnt s ν ρ = c * ∑ i ∈ s, ν i * F i - Real.log Z := by
    unfold relEnt
    have hterm : ∀ i ∈ s, ν i * Real.log (ν i / ρ i) = c * (ν i * F i) - ν i * Real.log Z := by
      intro i hi
      have hρi := hρ i hi
      have hq : ν i / ρ i = Real.exp (c * F i) / Z := by
        simp only [hνdef]
        field_simp
      rw [hq, Real.log_div (Real.exp_pos _).ne' hZ.ne', Real.log_exp]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
      hlaw.2, one_mul]
  -- `H ≥ −log Σρ ≥ 0` by part (i) with `g = 0`
  have hH0 : 0 ≤ relEnt s ν ρ := by
    have h := w15bDV_gibbs s ρ ν (fun _ => 0) hρ hlaw
    simp only [mul_zero, Finset.sum_const_zero, Real.exp_zero, mul_one] at h
    have hρpos : 0 < ∑ i ∈ s, ρ i := Finset.sum_pos (fun i hi => hρ i hi) hne
    have := Real.log_nonpos hρpos.le hρ1
    linarith
  -- `log Z = cE − H ≤ cC(1 + H) − H = cC + (cC − 1)H ≤ cC`
  have hE := hF ν hlaw
  have h1 : c * ∑ i ∈ s, ν i * F i ≤ c * (C * (1 + relEnt s ν ρ)) :=
    mul_le_mul_of_nonneg_left hE hc
  have h2 : (c * C - 1) * relEnt s ν ρ ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) hH0
  have h3 : c * (C * (1 + relEnt s ν ρ)) = c * C + (c * C - 1) * relEnt s ν ρ + relEnt s ν ρ := by
    ring
  have hlogZ : Real.log Z ≤ c * C := by linarith
  rw [← hZdef]
  calc Z = Real.exp (Real.log Z) := (Real.exp_log hZ).symm
    _ ≤ Real.exp (c * C) := Real.exp_le_exp.mpr hlogZ

/-- **DV** (walks.md line 396: "Hölder's inequality and the entropy variational inequality"; line 426:
"The entropy variational formula on the finite path space implies (30), by taking `c_d` so that
`c_d C_d < 1`."): the frozen statement `DVStmt`, proved. -/
theorem dv_proof : DVStmt :=
  ⟨fun s ρ ν g hρ hν => w15bDV_gibbs s ρ ν g hρ hν,
    fun s ρ F C c hρ hρ1 hC hc hcC hF => w15bDV_converse s ρ F C c hρ hρ1 hC hc hcC hF⟩

/-- The template `dv_node` of `WalksT2Sub.lean` (same name and type). Never import this file together
with `WalksT2Sub.lean` (duplicate `dv_node`). -/
theorem dv_node : DVStmt := dv_proof

end W15b
end Walks
end CritFPTAS
