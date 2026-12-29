import CritFPTAS.SCProbMaximal

/-!
# SCPROB node `doob_ls_sub` (review nit (b): DOOB-LS for nonnegative submartingales)

Frozen statement: `SCProbNodes.lean:271` (`CritFPTAS.SCProb.doob_ls_sub`); design report
`formalization/reports/SCPROB-design.md` §11.1 (item 6b) and §12.  `may_assume`: none.

* `N.doob_ls_sub` — the frozen statement, verbatim (node-file convention, design report §12.2).
* `N.doob_ls_sub_proof` — alias under the name requested by the prover task (same type).

Proof: the trajectorial Doob argument of `SCProb.doob_ls` (`SCProbMaximal.lean:133–180`), copied.
With `q = s/(s−1)`, `R = runMax x |w|` and `Ψ = R^s − q·x·R^{s−1}`, the pathwise step
`doob_step` gives `Ψ(v·a) ≤ Ψ(v) − q R(v)^{s−1} (x(v·a) − x(v))`.  Averaging over `a` with the
probability kernel `κ v` gives
`Σ_a κ v a Ψ(v·a) ≤ Ψ(v) − q R(v)^{s−1} (Σ_a κ v a x(v·a) − x(v))`.  In `doob_ls` the martingale
identity makes the last bracket `0`; here the submartingale hypothesis `hsub` makes it `≥ 0`, and
`q R(v)^{s−1} ≥ 0` (`q ≥ 1`, `runMax_nonneg`, `Real.rpow_nonneg`), so `Ψ` is still a
supermartingale.  The rest (`Ψ(w) ≤ 0`, pointwise Young `doob_young`, linearity of `ex`) is
unchanged.

Reused (exact names): `CritFPTAS.SCProb.doob_step`, `CritFPTAS.SCProb.doob_young`,
`CritFPTAS.SCProb.mul_rpow_sub_one` (`SCProbMaximal`); `CritFPTAS.SCProb.runMax`,
`CritFPTAS.SCProb.runMax_concat`, `CritFPTAS.SCProb.runMax_eq_self`,
`CritFPTAS.SCProb.runMax_nonneg`, `CritFPTAS.SCProb.ex_le_of_supermart`,
`CritFPTAS.SCProb.ex_add_fun` (`SCProbKernel`); `CriticalCounting.HardCore.Walk.Entropy.ex`,
`IsKernel`, `ex_mono`, `ex_mul_const` (old project); Mathlib `Finset.sum_le_sum`,
`Finset.mul_sum`, `Finset.sum_add_distrib`, `Finset.sum_sub_distrib`, `mul_le_mul_of_nonneg_left`,
`Real.rpow_nonneg`, `le_div_iff₀`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCProb.N

open Finset Real
open CriticalCounting.HardCore.Walk.Entropy (IsKernel ex ex_mono ex_mul_const)

section Nits

variable {α : Type*} [Fintype α]

/-- **DOOB-LS for nonnegative submartingales** (review nit (b)): `doob_ls` with the martingale
identity weakened to `x_v ≤ E[x_{v·a} | v]`.  Gives a signed-martingale Doob `L^s` bound via `|S|`.
Source (statement review 2026-12-23, nit (b)): "doob_ls could take a nonnegative submartingale
(`x (w++u) ≤ ∑ a, κ … * x (w++u++[a])`); the proof is unchanged because the dropped term has sign
q·y^{s−1} ≥ 0." -/
theorem doob_ls_sub {κ : List α → α → ℝ} (hκ : IsKernel κ) (x : List α → ℝ) (hx : ∀ v, 0 ≤ x v)
    {s : ℝ} (hs : 1 < s) (n : ℕ) (w : List α)
    (hsub : ∀ u : List α, u.length < n → x (w ++ u) ≤ ∑ a, κ (w ++ u) a * x (w ++ u ++ [a])) :
    ex κ n w (fun v => runMax x w.length v ^ s) ≤
      (s / (s - 1)) ^ s * ex κ n w (fun v => x v ^ s) := by
  set q := s / (s - 1) with hq_def
  have hs0 : 0 < s - 1 := by linarith
  have hq1 : 1 ≤ q := by rw [hq_def, le_div_iff₀ hs0]; linarith
  set m := w.length
  set Ψ : List α → ℝ := fun v => runMax x m v ^ s - q * x v * runMax x m v ^ (s - 1) with hΨ
  -- `Ψ` is a supermartingale along the extensions of `w`
  have hsup : ex κ n w Ψ ≤ Ψ w := by
    refine ex_le_of_supermart hκ Ψ n w fun u hu => ?_
    set v := w ++ u
    have hmv : m ≤ v.length + 1 := by simp [v, m]; omega
    have hstep : ∀ a, Ψ (v ++ [a]) ≤ Ψ v - q * runMax x m v ^ (s - 1) * (x (v ++ [a]) - x v) := by
      intro a
      have h := doob_step hs (hx (v ++ [a])) (runMax_nonneg (x := x) (m := m) v)
      simp only [hΨ, runMax_concat v a hmv]
      rw [← hq_def] at h
      nlinarith [h]
    have hR : 0 ≤ q * runMax x m v ^ (s - 1) :=
      mul_nonneg (by linarith) (Real.rpow_nonneg (runMax_nonneg v) _)
    have hsv : x v ≤ ∑ a, κ v a * x (v ++ [a]) := hsub u hu
    have hdrop := mul_le_mul_of_nonneg_left hsv hR
    calc ∑ a, κ v a * Ψ (v ++ [a])
        ≤ ∑ a, κ v a * (Ψ v - q * runMax x m v ^ (s - 1) * (x (v ++ [a]) - x v)) :=
          sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hstep a) (hκ.nonneg v a)
      _ = ∑ a, (Ψ v * κ v a - q * runMax x m v ^ (s - 1) * (κ v a * x (v ++ [a])) +
            q * runMax x m v ^ (s - 1) * x v * κ v a) := sum_congr rfl fun a _ => by ring
      _ = Ψ v * ∑ a, κ v a - q * runMax x m v ^ (s - 1) * ∑ a, κ v a * x (v ++ [a]) +
            q * runMax x m v ^ (s - 1) * x v * ∑ a, κ v a := by
          simp only [sum_add_distrib, sum_sub_distrib, mul_sum]
      _ ≤ Ψ v := by rw [hκ.sum_one]; linarith
  have hΨw : Ψ w ≤ 0 := by
    have hr : runMax x m w = x w := runMax_eq_self w (hx w) rfl
    simp only [hΨ, hr]
    rw [mul_assoc, mul_rpow_sub_one hs (hx w)]
    have := Real.rpow_nonneg (hx w) s
    nlinarith
  -- pointwise Young and integration
  have hpt : ∀ v, runMax x m v ^ s ≤ s * Ψ v + q ^ s * x v ^ s := fun v =>
    doob_young hs (hx v) (runMax_nonneg v)
  calc ex κ n w (fun v => runMax x m v ^ s)
      ≤ ex κ n w (fun v => s * Ψ v + q ^ s * x v ^ s) := ex_mono hκ n w fun u _ => hpt _
    _ = s * ex κ n w Ψ + q ^ s * ex κ n w (fun v => x v ^ s) := by
        rw [ex_add_fun, ex_mul_const, ex_mul_const]
    _ ≤ s * 0 + q ^ s * ex κ n w (fun v => x v ^ s) := by
        gcongr; exact hsup.trans hΨw
    _ = q ^ s * ex κ n w (fun v => x v ^ s) := by ring

/-- Alias of `N.doob_ls_sub` under the name requested by the prover task (same type, the frozen
statement `SCProbNodes.lean:271` verbatim). -/
theorem doob_ls_sub_proof {κ : List α → α → ℝ} (hκ : IsKernel κ) (x : List α → ℝ)
    (hx : ∀ v, 0 ≤ x v) {s : ℝ} (hs : 1 < s) (n : ℕ) (w : List α)
    (hsub : ∀ u : List α, u.length < n → x (w ++ u) ≤ ∑ a, κ (w ++ u) a * x (w ++ u ++ [a])) :
    ex κ n w (fun v => runMax x w.length v ^ s) ≤
      (s / (s - 1)) ^ s * ex κ n w (fun v => x v ^ s) :=
  doob_ls_sub hκ x hx hs n w hsub

end Nits

end CritFPTAS.SCProb.N
