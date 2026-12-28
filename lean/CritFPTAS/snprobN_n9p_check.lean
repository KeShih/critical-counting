import CritFPTAS.SCProbTilt

/-!
# snprob node `n9p_check` (CONSUMER-CHECKS: the (N9′) composition check of TILT-CORE)

Frozen statement: `CritFPTAS.SCProb.n9p_check` (`SCProbNodes.lean:331`); `may_assume`: none.
Design: `formalization/reports/SCPROB-design.md` §11.3–§11.4 and §12.

Proof: TILT-CORE v1 (`tilt_core`, `SCProbTilt`, row-dependent error bounds) applied to the rescaled
rows `S'_i = w_i S_i`, `ξ'_i = w_i ξ_i`, `c'_iz = w_i c_iz`, `L'_iz = w_i L_iz`, `B'_iz = w_i B_iz`,
with row-dependent error bounds `ε_i = w_i η` (source F6: "Multiply (N7) by d^{−|y_i|}: S̃_i =
Σ_z c̃_iz D_z + ξ̃_i, with |c̃| ≤ L̃ = d^{−|y_i|}L, δ̃_zS ≤ B̃ = d^{−|y_i|}B and
|ξ̃_i| ≤ Cd^{−|y_i|}e^{−cr}").  The node's `hnorm` is literally TILT-CORE's bilinear hypothesis for
the scaled matrices.  Each side condition is the unscaled one multiplied by `w_i ≥ 0`
(`abs_mul`, `abs_of_nonneg`, `mul_le_mul_of_nonneg_left`, `mul_sub`, `mul_add`, `Finset.mul_sum`);
the conclusion is TILT-CORE's after `Σ_z (w_i L_iz)(w_i B_iz) = w_i² Σ_z L_iz B_iz` and
`Σ_J (w_i η)² = η² Σ_J w_i²` (`Finset.mul_sum`, `ring`).

Reused (exact names): `CritFPTAS.SCProb.tilt_core`, `flipAt`, `hbRes`, `sqSum` (`SCProbTilt`),
`CritFPTAS.SCProb.kl` (`SCProbDV`); Mathlib `abs_mul`, `abs_of_nonneg`, `mul_le_mul_of_nonneg_left`,
`mul_nonneg`, `mul_sub`, `mul_add`, `Finset.mul_sum`, `Finset.sum_congr`.  No new mathematics: this
node checks that (N9′) is an instance of the row-dependent TILT-CORE (design report §11.3).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset Real

namespace CritFPTAS.SCProb.N

variable {Z : Type*} [Fintype Z] [DecidableEq Z] {ι : Type*}

/-- `Σ_J Σ_z (w_i L_iz)(w_i B_iz) = Σ_J w_i² Σ_z L_iz B_iz`. -/
theorem n9p_check_LB_eq (J : Finset ι) (L B : ι → Z → ℝ) (w : ι → ℝ) :
    ∑ i ∈ J, ∑ z, (w i * L i z) * (w i * B i z) = ∑ i ∈ J, w i ^ 2 * ∑ z, L i z * B i z := by
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun z _ => by ring

/-- `Σ_J (w_i η)² = η² Σ_J w_i²`. -/
theorem n9p_check_err_eq (J : Finset ι) (w : ι → ℝ) (η : ℝ) :
    ∑ i ∈ J, (w i * η) ^ 2 = η ^ 2 * ∑ i ∈ J, w i ^ 2 := by
  rw [mul_sum]
  exact sum_congr rfl fun i _ => by ring

/-- node `n9p_check` (`may_assume`: none).
**(N9′) composition check** (`reports/WN-residual.md` §2.4 and F6): rows rescaled by weights
`w_i ≥ 0` (`w_i = d^{−|y_i|}`), an unscaled error bound `η` (`|ξ_i| ≤ η = Ce^{−cr}`) and the
bilinear bound of the **scaled** matrices `w_i L_iz`, `w_j B_jz` give
`E_ν Σ_J (w_i S_i)² ≤ 2(Σ_J w_i² Σ_z L_iz B_iz + η² Σ_J w_i²) + 8κ KL(ν‖μ)`.
Source (F6): "Multiply (N7) by d^{−|y_i|}: S̃_i = Σ_z c̃_iz D_z + ξ̃_i, with |c̃| ≤ L̃ = d^{−|y_i|}L,
δ̃_zS ≤ B̃ = d^{−|y_i|}B and |ξ̃_i| ≤ Cd^{−|y_i|}e^{−cr}"; "(N9′): E_ν Σ_{i∈J}(d^{−|y_i|}S_i)² ≤
Ce^{−c₁r} Σ_{i∈J} d^{−2|y_i|} + Ce^{−c₂r}K". -/
theorem n9p_check (μ : (Z → Bool) → ℝ) (hμ : ∀ σ, 0 ≤ μ σ) (hμ1 : ∑ σ, μ σ = 1)
    (ν : (Z → Bool) → ℝ) (hν : ∀ σ, 0 ≤ ν σ) (hν1 : ∑ σ, ν σ = 1)
    (hac : ∀ σ, μ σ = 0 → ν σ = 0) (J : Finset ι)
    (S ξ : ι → (Z → Bool) → ℝ) (c : ι → Z → (Z → Bool) → ℝ) (L B : ι → Z → ℝ)
    (hL : ∀ i z, 0 ≤ L i z) (hB : ∀ i z, 0 ≤ B i z) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    {η κ : ℝ} (hκ : 0 ≤ κ)
    (hrep : ∀ i ∈ J, ∀ σ, 0 < μ σ → S i σ = ∑ z, c i z σ * hbRes μ z σ + ξ i σ)
    (homit : ∀ i ∈ J, ∀ z σ, c i z (flipAt σ z) = c i z σ)
    (hc : ∀ i ∈ J, ∀ z σ, 0 < μ σ → |c i z σ| ≤ L i z)
    (hξ : ∀ i ∈ J, ∀ σ, 0 < μ σ → |ξ i σ| ≤ η)
    (hflip : ∀ i ∈ J, ∀ z σ, 0 < μ σ → 0 < μ (flipAt σ z) → |S i σ - S i (flipAt σ z)| ≤ B i z)
    (hnorm : ∀ x : ι → ℝ, (∀ i, 0 ≤ x i) →
      ∑ i ∈ J, ∑ j ∈ J, x i * (∑ z, (w i * L i z) * (w j * B j z)) * x j ≤
        κ * ∑ i ∈ J, x i ^ 2) :
    ∑ σ, ν σ * ∑ i ∈ J, (w i * S i σ) ^ 2 ≤
      2 * ((∑ i ∈ J, w i ^ 2 * ∑ z, L i z * B i z) + η ^ 2 * ∑ i ∈ J, w i ^ 2) +
        8 * κ * kl ν μ := by
  have h := tilt_core μ hμ hμ1 ν hν hν1 hac J
    (fun i σ => w i * S i σ) (fun i σ => w i * ξ i σ) (fun i z σ => w i * c i z σ)
    (fun i z => w i * L i z) (fun i z => w i * B i z)
    (fun i z => mul_nonneg (hw i) (hL i z)) (fun i z => mul_nonneg (hw i) (hB i z))
    (fun i => w i * η) hκ
    (fun i hi σ hσ => by
      rw [hrep i hi σ hσ, mul_add, mul_sum]
      congr 1
      exact sum_congr rfl fun z _ => by ring)
    (fun i hi z σ => by rw [homit i hi z σ])
    (fun i hi z σ hσ => by
      rw [abs_mul, abs_of_nonneg (hw i)]
      exact mul_le_mul_of_nonneg_left (hc i hi z σ hσ) (hw i))
    (fun i hi σ hσ => by
      rw [abs_mul, abs_of_nonneg (hw i)]
      exact mul_le_mul_of_nonneg_left (hξ i hi σ hσ) (hw i))
    (fun i hi z σ h1 h2 => by
      rw [← mul_sub, abs_mul, abs_of_nonneg (hw i)]
      exact mul_le_mul_of_nonneg_left (hflip i hi z σ h1 h2) (hw i))
    hnorm
  simp only [sqSum] at h
  rw [n9p_check_LB_eq, n9p_check_err_eq] at h
  exact h

/-- The node theorem under the name requested by the proving workflow (same type, verbatim). -/
theorem n9p_check_proof (μ : (Z → Bool) → ℝ) (hμ : ∀ σ, 0 ≤ μ σ) (hμ1 : ∑ σ, μ σ = 1)
    (ν : (Z → Bool) → ℝ) (hν : ∀ σ, 0 ≤ ν σ) (hν1 : ∑ σ, ν σ = 1)
    (hac : ∀ σ, μ σ = 0 → ν σ = 0) (J : Finset ι)
    (S ξ : ι → (Z → Bool) → ℝ) (c : ι → Z → (Z → Bool) → ℝ) (L B : ι → Z → ℝ)
    (hL : ∀ i z, 0 ≤ L i z) (hB : ∀ i z, 0 ≤ B i z) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    {η κ : ℝ} (hκ : 0 ≤ κ)
    (hrep : ∀ i ∈ J, ∀ σ, 0 < μ σ → S i σ = ∑ z, c i z σ * hbRes μ z σ + ξ i σ)
    (homit : ∀ i ∈ J, ∀ z σ, c i z (flipAt σ z) = c i z σ)
    (hc : ∀ i ∈ J, ∀ z σ, 0 < μ σ → |c i z σ| ≤ L i z)
    (hξ : ∀ i ∈ J, ∀ σ, 0 < μ σ → |ξ i σ| ≤ η)
    (hflip : ∀ i ∈ J, ∀ z σ, 0 < μ σ → 0 < μ (flipAt σ z) → |S i σ - S i (flipAt σ z)| ≤ B i z)
    (hnorm : ∀ x : ι → ℝ, (∀ i, 0 ≤ x i) →
      ∑ i ∈ J, ∑ j ∈ J, x i * (∑ z, (w i * L i z) * (w j * B j z)) * x j ≤
        κ * ∑ i ∈ J, x i ^ 2) :
    ∑ σ, ν σ * ∑ i ∈ J, (w i * S i σ) ^ 2 ≤
      2 * ((∑ i ∈ J, w i ^ 2 * ∑ z, L i z * B i z) + η ^ 2 * ∑ i ∈ J, w i ^ 2) +
        8 * κ * kl ν μ :=
  n9p_check μ hμ hμ1 ν hν hν1 hac J S ξ c L B hL hB w hw hκ hrep homit hc hξ hflip hnorm

/-- Non-vacuity witness (not part of the frozen statement): all hypotheses of `n9p_check` hold
together with a nonzero weight `w = 2`, a nonzero row `S = D` (the heat-bath residual itself:
`c = 1`, `ξ = 0`), `L = B = 1`, `η = 0` and `κ = 4` (the scaled bilinear form is `4x²`), on one
site with `μ = ν` uniform on `Unit → Bool`; the conclusion is then a genuine bound on
`E_ν (2D)² = 1`. -/
example : ∑ σ : Unit → Bool, (fun _ => (1 : ℝ) / 2) σ *
      ∑ i ∈ (univ : Finset Unit), ((fun _ => (2 : ℝ)) i * hbRes (fun _ => (1 : ℝ) / 2) () σ) ^ 2 ≤
    2 * ((∑ i ∈ (univ : Finset Unit), (fun _ => (2 : ℝ)) i ^ 2 * ∑ z : Unit, (1 : ℝ) * 1) +
        (0 : ℝ) ^ 2 * ∑ i ∈ (univ : Finset Unit), (fun _ => (2 : ℝ)) i ^ 2) +
      8 * 4 * kl (fun _ : Unit → Bool => (1 : ℝ) / 2) (fun _ : Unit → Bool => (1 : ℝ) / 2) := by
  set μ : (Unit → Bool) → ℝ := fun _ => 1 / 2 with hμdef
  have hμ1 : ∑ σ : Unit → Bool, μ σ = 1 := by simp [μ, Finset.sum_const, Finset.card_univ]
  have hres : ∀ σ : Unit → Bool, hbRes μ () σ = (if σ () then 1 else 0) - 1 / 2 := by
    intro σ; simp only [hbRes, μ]; norm_num
  exact n9p_check (Z := Unit) (ι := Unit) μ (fun _ => by norm_num [μ]) hμ1 μ
    (fun _ => by norm_num [μ]) hμ1 (fun _ h => h) univ
    (fun _ σ => hbRes μ () σ) (fun _ _ => 0) (fun _ _ _ => 1) (fun _ _ => 1) (fun _ _ => 1)
    (fun _ _ => zero_le_one) (fun _ _ => zero_le_one) (fun _ => 2) (fun _ => zero_le_two)
    (η := 0) (κ := 4) (by norm_num)
    (fun _ _ σ _ => by simp)
    (fun _ _ _ _ => rfl)
    (fun _ _ _ _ _ => by simp)
    (fun _ _ _ _ => by simp)
    (fun _ _ z σ _ _ => by
      cases z
      rw [hres, hres]
      have hf : flipAt σ () () = !σ () := by simp [flipAt]
      rw [hf]; cases σ () <;> norm_num)
    (fun x _ => by simp; nlinarith [sq_nonneg (x ())])

end CritFPTAS.SCProb.N
