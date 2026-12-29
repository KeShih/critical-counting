import CritFPTAS.SCN10Defs

/-!
# SCN10 node proof: `logmgf_le`

Proves the frozen node `SCN10Nodes.logmgf_le` (`proof/levels.md:133`).
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CritFPTAS.SCN10

open Finset CritFPTAS.SCClock

section Static

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- `proof/levels.md:133`: uniform variance bound along the tilted segment bounds the log-MGF. -/
theorem logmgf_le_proof {b : V → ℝ} (hb : ∀ v, 0 ≤ b v) (T : Finset V) (h : V → ℝ) {M : ℝ}
    (hvar : ∀ θ ∈ Set.Icc (0 : ℝ) 1, hcVar G (tiltAct b h θ) T (linStat h) ≤ M) :
    Real.log (hcE G b T (fun J => Real.exp (linStat h J))) ≤ hcE G b T (linStat h) + M / 2 := by
  let X : Finset V → ℝ := linStat h
  let Z : ℝ → ℝ := fun θ => ∑ J ∈ indepSets G T, (∏ v ∈ J, b v) * Real.exp (θ * X J)
  let Z₁ : ℝ → ℝ := fun θ => ∑ J ∈ indepSets G T, (∏ v ∈ J, b v) * (X J * Real.exp (θ * X J))
  let Z₂ : ℝ → ℝ := fun θ => ∑ J ∈ indepSets G T, (∏ v ∈ J, b v) * (X J ^ 2 * Real.exp (θ * X J))
  have hwt : ∀ θ (J : Finset V),
      (∏ v ∈ J, b v) * Real.exp (θ * X J) = ∏ v ∈ J, tiltAct b h θ v := by
    intro θ J
    dsimp only [X]
    unfold linStat tiltAct
    rw [mul_sum, Real.exp_sum, ← prod_mul_distrib]
  have htb : ∀ θ v, 0 ≤ tiltAct b h θ v := fun θ v => mul_nonneg (hb v) (Real.exp_pos _).le
  have hZ_eq : ∀ θ, Z θ = Zw G (tiltAct b h θ) T := fun θ =>
    sum_congr rfl fun J _ => hwt θ J
  have hZpos : ∀ θ, 0 < Z θ := fun θ => hZ_eq θ ▸ Zw_pos (htb θ) T
  have hZ0 : Z 0 = Zw G b T := by
    simp [Z, Zw]
  have hZ1 : Z 1 / Z 0 = hcE G b T (fun J => Real.exp (linStat h J)) := by
    rw [hZ0]
    simp [Z, X, hcE]
  have hZ₁_div : ∀ θ, Z₁ θ / Z θ = hcE G (tiltAct b h θ) T X := by
    intro θ
    rw [hZ_eq θ]
    unfold hcE
    congr 1
    refine sum_congr rfl fun J _ => ?_
    rw [← hwt θ J]
    ring
  have hZ₂_div : ∀ θ, Z₂ θ / Z θ = hcE G (tiltAct b h θ) T (fun J => X J ^ 2) := by
    intro θ
    rw [hZ_eq θ]
    unfold hcE
    congr 1
    refine sum_congr rfl fun J _ => ?_
    rw [← hwt θ J]
    ring
  have hμ0 : Z₁ 0 / Z 0 = hcE G b T (linStat h) := by
    rw [hZ0]
    simp [Z₁, X, hcE]
  have hZd : ∀ θ, HasDerivAt Z (Z₁ θ) θ := by
    intro θ
    have hterm : ∀ J ∈ indepSets G T,
        HasDerivAt (fun u => (∏ v ∈ J, b v) * Real.exp (u * X J))
          ((∏ v ∈ J, b v) * (X J * Real.exp (θ * X J))) θ := by
      intro J _
      have h1 : HasDerivAt (fun u => u * X J) (X J) θ := by
        simpa using (hasDerivAt_id θ).mul_const (X J)
      exact (h1.exp.const_mul (∏ v ∈ J, b v)).congr_deriv (by ring)
    exact HasDerivAt.fun_sum hterm
  have hZ₁d : ∀ θ, HasDerivAt Z₁ (Z₂ θ) θ := by
    intro θ
    have hterm : ∀ J ∈ indepSets G T,
        HasDerivAt (fun u => (∏ v ∈ J, b v) * (X J * Real.exp (u * X J)))
          ((∏ v ∈ J, b v) * (X J ^ 2 * Real.exp (θ * X J))) θ := by
      intro J _
      have h1 : HasDerivAt (fun u => u * X J) (X J) θ := by
        simpa using (hasDerivAt_id θ).mul_const (X J)
      exact ((h1.exp.const_mul (X J)).const_mul (∏ v ∈ J, b v)).congr_deriv (by ring)
    exact HasDerivAt.fun_sum hterm
  let μ : ℝ → ℝ := fun θ => Z₁ θ / Z θ
  have hμd : ∀ θ, HasDerivAt μ (hcVar G (tiltAct b h θ) T X) θ := by
    intro θ
    have hq := (hZ₁d θ).div (hZd θ) (hZpos θ).ne'
    refine hq.congr_deriv ?_
    have hZne : Z θ ≠ 0 := (hZpos θ).ne'
    unfold hcVar
    rw [← hZ₂_div θ, ← hZ₁_div θ]
    field_simp
  let ψ : ℝ → ℝ := fun θ => μ θ - μ 0 - M * θ
  have hψd : ∀ θ, HasDerivAt ψ (hcVar G (tiltAct b h θ) T X - M) θ := by
    intro θ
    have h1 : HasDerivAt (fun u => μ u - μ 0) (hcVar G (tiltAct b h θ) T X) θ :=
      (hμd θ).sub_const (μ 0)
    have h2 : HasDerivAt (fun u => M * u) M θ := by
      simpa using (hasDerivAt_id θ).const_mul M
    exact h1.sub h2
  have hψ_anti : AntitoneOn ψ (Set.Icc (0 : ℝ) 1) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc (0 : ℝ) 1)
      (fun θ _ => (hψd θ).continuousAt.continuousWithinAt)
      (fun θ _ => (hψd θ).hasDerivWithinAt)
      (fun θ hθ => sub_nonpos.mpr (hvar θ (interior_subset hθ)))
  have hψ_nonpos : ∀ θ ∈ Set.Icc (0 : ℝ) 1, ψ θ ≤ 0 := by
    intro θ hθ
    have h0 : ψ 0 = 0 := by simp [ψ]
    rw [← h0]
    exact hψ_anti ⟨le_rfl, zero_le_one⟩ hθ hθ.1
  let φ : ℝ → ℝ := fun θ => Real.log (Z θ) - Real.log (Z 0) - μ 0 * θ - M / 2 * θ ^ 2
  have hφd : ∀ θ, HasDerivAt φ (ψ θ) θ := by
    intro θ
    have h1 : HasDerivAt (fun u => Real.log (Z u) - Real.log (Z 0)) (μ θ) θ :=
      ((hZd θ).log (hZpos θ).ne').sub_const (Real.log (Z 0))
    have h2 : HasDerivAt (fun u => μ 0 * u) (μ 0) θ := by
      simpa using (hasDerivAt_id θ).const_mul (μ 0)
    have h3 : HasDerivAt (fun u => M / 2 * u ^ 2) (M * θ) θ := by
      have hsq : HasDerivAt (fun u : ℝ => u ^ 2) (2 * θ) θ := by
        simpa using hasDerivAt_pow 2 θ
      exact (hsq.const_mul (M / 2)).congr_deriv (by ring)
    exact (h1.sub h2).sub h3
  have hφ_anti : AntitoneOn φ (Set.Icc (0 : ℝ) 1) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc (0 : ℝ) 1)
      (fun θ _ => (hφd θ).continuousAt.continuousWithinAt)
      (fun θ _ => (hφd θ).hasDerivWithinAt)
      (fun θ hθ => hψ_nonpos θ (interior_subset hθ))
  have hφ1 : φ 1 ≤ φ 0 := hφ_anti ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  have hφ0 : φ 0 = 0 := by simp [φ]
  rw [hφ0] at hφ1
  have hlog : Real.log (hcE G b T (fun J => Real.exp (linStat h J))) =
      Real.log (Z 1) - Real.log (Z 0) := by
    rw [← hZ1, Real.log_div (hZpos 1).ne' (hZpos 0).ne']
  rw [hlog, ← hμ0]
  have hφ1' : Real.log (Z 1) - Real.log (Z 0) - μ 0 - M / 2 ≤ 0 := by
    simpa [φ] using hφ1
  linarith

end Static

end CritFPTAS.SCN10
