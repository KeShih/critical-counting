import CritFPTAS.SCStaticBasic
import CritFPTAS.SCPositiveFinal
import CritFPTAS.snprobFinal

/-!
# SC-STATIC node [Y6]: proof (the frozen type `Y6Stmt`)

Source (`static.md:157–161`): "For any weights `0≤L_z≤t_z`, even chosen from the entire path and its
priorities, one has `Σ_zL_zΔ_z² ≤ C(I+Σ_zL_z²)`. (Y6) Use the test
`α Σ_{z:t_z>0}(L_zΔ_z/t_z)(1_{z∈B}−t_zE_Gσ_z)`. Its `π_H` mean is `αΣL_zΔ_z²`. Its log moment under
`π_G` costs `Cα²ΣL_zΔ_z²` for the conditional Bernoulli noise by the bounded scalar exponential
estimate. For the conditional mean apply (F10) with fields `αL_zΔ_z`. The cost is at most
`CΣ(α²L_zΔ_z²+L_z²)` by Young's inequality. The entropy variational inequality with small fixed `α`
proves (Y6)." R-6: (F3) suffices (`SCPositive.pos_lin_diag`).

Frozen statement: `Y6Stmt` (`SCStaticDefs.lean`), template `N.y6` (`SCStaticNodes.lean`). This
file imports `SCStaticBasic` only (never the templates).

## Proof

* Report algebra: `repK = ∏_z kz`, `Σ_B ∏_z f_z(B_z) = ∏_z Σ_b f_z(b)` (`Fintype.prod_sum`), so
  `Σ_B repK = 1`, the report marginal `Σ_B repK·1_{B_z} = τ_z σ_z`, and the conditional MGF
  `Σ_B repK·e^{F} = e^{−Σa_zτ_zm_z} ∏_z (1 − τ_z + τ_ze^{a_z})^{σ_z}`.
* With `a_z = αL_zΔ_z/τ_z` (`0` if `τ_z = 0`), `|a_z| ≤ α ≤ 1`, `g_z = log(1−τ_z+τ_ze^{a_z})`:
  `log E_{π_G}e^F = Σ(g_z − a_zτ_z)m_z + logMGF μ_G (linStat g)`; `|g_z| ≤ 6τ_z|a_z|`
  (`log x ≤ x−1`, `log x ≥ 1−1/x`, `|e^a−1| ≤ 2|a|`), `g_z − a_zτ_z ≤ τ_za_z²`
  (`|e^a−1−a| ≤ a²`); `pos_lin_diag` at `τ = L` with field `g`.
* `SCProb.y6_check` (DV with the linear test) at `C₁ = 36C₃ + 1`, `α = 1/(2C₁)`, then `KL ≥ 0`.

Reused: `SCPositive.pos_lin_diag`, `SCProb.y6_check`, `SCProb.kl_nonneg_of_le`, `SCProb.hcMu_prob`,
`Fintype.prod_sum`, `Fintype.sum_bool`, `Real.exp_sum`, `Real.abs_exp_sub_one_le`,
`Real.abs_exp_sub_one_sub_id_le`, `Real.log_le_sub_one_of_pos`, `Real.add_one_le_exp`.
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace CritFPTAS
namespace SCStatic
namespace NP

open Finset

section rep

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The per-site report kernel. -/
def kz (τ : V → ℝ) (σ : V → Bool) (z : V) (b : Bool) : ℝ :=
  if σ z then (if b then τ z else 1 - τ z) else (if b then 0 else 1)

theorem repK_eq (τ : V → ℝ) (σ B : V → Bool) : repK τ σ B = ∏ z, kz τ σ z (B z) := rfl

theorem kz_nonneg {τ : V → ℝ} (hτ : ∀ z, 0 ≤ τ z ∧ τ z ≤ 1) (σ : V → Bool) (z : V) (b : Bool) :
    0 ≤ kz τ σ z b := by
  unfold kz
  have := hτ z
  split_ifs <;> linarith

theorem sum_kz (τ : V → ℝ) (σ : V → Bool) (z : V) : ∑ b, kz τ σ z b = 1 := by
  rw [Fintype.sum_bool]; unfold kz; by_cases h : σ z = true <;> simp [h]

/-- `Σ_B ∏_z f_z(B_z) = ∏_z Σ_b f_z(b)`. -/
theorem sum_prod_bool (f : V → Bool → ℝ) : ∑ B : V → Bool, ∏ z, f z (B z) = ∏ z, ∑ b, f z b :=
  (Fintype.prod_sum f).symm

theorem repK_nonneg {τ : V → ℝ} (hτ : ∀ z, 0 ≤ τ z ∧ τ z ≤ 1) (σ B : V → Bool) :
    0 ≤ repK τ σ B :=
  Finset.prod_nonneg fun z _ => kz_nonneg hτ σ z (B z)

theorem sum_repK (τ : V → ℝ) (σ : V → Bool) : ∑ B, repK τ σ B = 1 := by
  simp_rw [repK_eq]
  rw [sum_prod_bool]
  exact Finset.prod_eq_one fun z _ => sum_kz τ σ z

/-- The report marginal: `Σ_B repK·1_{B_z₀} = τ_{z₀}σ_{z₀}`. -/
theorem sum_repK_ind (τ : V → ℝ) (σ : V → Bool) (z₀ : V) :
    ∑ B, repK τ σ B * (if B z₀ then 1 else 0) = τ z₀ * SCPositive.spinR σ z₀ := by
  have e : ∀ B : V → Bool, repK τ σ B * (if B z₀ then 1 else 0) =
      ∏ z, (kz τ σ z (B z) * (if z = z₀ then (if B z then 1 else 0) else 1)) := by
    intro B
    rw [Finset.prod_mul_distrib, repK_eq, Finset.prod_ite_eq' univ z₀]
    simp
  simp_rw [e]
  rw [sum_prod_bool (fun z b => kz τ σ z b * if z = z₀ then (if b = true then 1 else 0) else 1)]
  rw [← Finset.mul_prod_erase univ _ (Finset.mem_univ z₀)]
  have h1 : ∏ z ∈ univ.erase z₀, ∑ b, kz τ σ z b * (if z = z₀ then (if b then 1 else 0) else 1) =
      1 := Finset.prod_eq_one fun z hz => by
    simp only [if_neg (Finset.ne_of_mem_erase hz), mul_one]; exact sum_kz τ σ z
  rw [h1, mul_one, Fintype.sum_bool]
  by_cases h : σ z₀ = true <;> simp [kz, SCPositive.spinR, h]

/-- The conditional report MGF of a linear test. -/
theorem sum_repK_exp (τ : V → ℝ) (σ : V → Bool) (a c : V → ℝ) :
    ∑ B, repK τ σ B * Real.exp (∑ z, a z * ((if B z then 1 else 0) - c z)) =
      ∏ z, (Real.exp (-(a z * c z)) *
        (if σ z then 1 - τ z + τ z * Real.exp (a z) else 1)) := by
  have e : ∀ B : V → Bool, repK τ σ B * Real.exp (∑ z, a z * ((if B z then 1 else 0) - c z)) =
      ∏ z, (kz τ σ z (B z) * Real.exp (a z * ((if B z then 1 else 0) - c z))) := by
    intro B
    rw [Finset.prod_mul_distrib, repK_eq, Real.exp_sum]
  simp_rw [e]
  rw [sum_prod_bool (fun z b => kz τ σ z b * Real.exp (a z * ((if b = true then 1 else 0) - c z)))]
  refine Finset.prod_congr rfl fun z _ => ?_
  rw [Fintype.sum_bool]
  have h1 : Real.exp (a z * (1 - c z)) = Real.exp (-(a z * c z)) * Real.exp (a z) := by
    rw [← Real.exp_add]; ring_nf
  have h0 : Real.exp (a z * (0 - c z)) = Real.exp (-(a z * c z)) := by ring_nf
  by_cases h : σ z = true
  · simp only [kz, h, ↓reduceIte, Bool.false_eq_true]
    rw [h1, h0]; ring
  · simp only [kz, h, ↓reduceIte, Bool.false_eq_true]
    rw [h0]; ring

end rep

/-! ## Scalar estimates -/

theorem w_pos {τ a : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) : 0 < 1 - τ + τ * Real.exp a := by
  have he := Real.exp_pos a
  rcases le_or_gt τ (1 / 2) with h | h
  · have : 0 ≤ τ * Real.exp a := mul_nonneg hτ0 he.le
    linarith
  · have : 0 < τ * Real.exp a := mul_pos (by linarith) he
    linarith

theorem g_abs_le {τ a : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (ha : |a| ≤ 1) :
    |Real.log (1 - τ + τ * Real.exp a)| ≤ 6 * (τ * |a|) := by
  have hea := Real.abs_exp_sub_one_le ha
  have hpos := w_pos (a := a) hτ0 hτ1
  have hu : |τ * (Real.exp a - 1)| ≤ 2 * (τ * |a|) := by
    rw [abs_mul, abs_of_nonneg hτ0]
    have := mul_le_mul_of_nonneg_left hea hτ0
    linarith
  have he1 : Real.exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith
  have he3 : (1 : ℝ) / 3 ≤ Real.exp a := by
    have h1 : Real.exp (-1) ≤ Real.exp a := Real.exp_le_exp.2 (by linarith [neg_abs_le a])
    have h2 : (1 : ℝ) / 3 ≤ Real.exp (-1) := by
      rw [Real.exp_neg, one_div]; exact inv_anti₀ (Real.exp_pos 1) he1
    linarith
  have hw3 : 1 / 3 ≤ 1 - τ + τ * Real.exp a := by
    have h1 : 0 ≤ (1 - τ) * (1 - 1 / 3) := mul_nonneg (by linarith) (by norm_num)
    have h2 : 0 ≤ τ * (Real.exp a - 1 / 3) := mul_nonneg hτ0 (by linarith)
    nlinarith
  have hup : Real.log (1 - τ + τ * Real.exp a) ≤ τ * (Real.exp a - 1) := by
    have := Real.log_le_sub_one_of_pos hpos; linarith
  have hlo : -(3 * |τ * (Real.exp a - 1)|) ≤ Real.log (1 - τ + τ * Real.exp a) := by
    have h1 := Real.log_le_sub_one_of_pos (inv_pos.2 hpos)
    rw [Real.log_inv] at h1
    have h2 : 1 - (1 - τ + τ * Real.exp a)⁻¹ ≤ Real.log (1 - τ + τ * Real.exp a) := by linarith
    have h3 : -(3 * |τ * (Real.exp a - 1)|) ≤ 1 - (1 - τ + τ * Real.exp a)⁻¹ := by
      rw [show 1 - (1 - τ + τ * Real.exp a)⁻¹ =
          (τ * (Real.exp a - 1)) / (1 - τ + τ * Real.exp a) by field_simp; ring,
        le_div_iff₀ hpos]
      have h4 := neg_abs_le (τ * (Real.exp a - 1))
      have h5 := mul_nonneg (abs_nonneg (τ * (Real.exp a - 1)))
        (by linarith : (0 : ℝ) ≤ 3 * (1 - τ + τ * Real.exp a) - 1)
      nlinarith
    linarith
  rw [abs_le]
  constructor
  · linarith
  · have := le_abs_self (τ * (Real.exp a - 1)); linarith

theorem g_sub_le {τ a : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (ha : |a| ≤ 1) :
    Real.log (1 - τ + τ * Real.exp a) - a * τ ≤ τ * a ^ 2 := by
  have hpos := w_pos (a := a) hτ0 hτ1
  have hup := Real.log_le_sub_one_of_pos hpos
  have h2 := Real.abs_exp_sub_one_sub_id_le ha
  have h3 : Real.exp a - 1 - a ≤ a ^ 2 := (le_abs_self _).trans h2
  have : τ * (Real.exp a - 1 - a) ≤ τ * a ^ 2 := mul_le_mul_of_nonneg_left h3 hτ0
  nlinarith

/-! ## The node -/

open Classical in
/-- **[Y6]** (`static.md:157–161`), proved. Signature of `N.y6` (`SCStaticNodes.lean`). -/
theorem y6 {d : ℕ} (hd : 2 ≤ d) : Y6Stmt d := by
  obtain ⟨C₃, hC₃, hlin⟩ := SCPositive.pos_lin_diag hd
  set C₁ : ℝ := 36 * C₃ + 1 with hC₁
  have hC₁1 : 1 ≤ C₁ := by linarith
  set α : ℝ := 1 / (2 * C₁) with hα
  have hα0 : 0 < α := by positivity
  have hα1 : α ≤ 1 := by
    rw [hα, div_le_one (by positivity)]; linarith
  have hsmall : C₁ * α ≤ 1 / 2 := by rw [hα]; field_simp; norm_num
  refine ⟨2 / α * max 1 C₃, by positivity, ?_⟩
  intro V _ _ G _ hdeg lamG lamH hG hH hsupp τ L hL
  set μG := SCProb.hcMu G lamG with hμG
  set μH := SCProb.hcMu G lamH with hμH
  set mG := SCPositive.hcMean G lamG with hmG
  set mH := SCPositive.hcMean G lamH with hmH
  have hτ : ∀ z, 0 ≤ τ z ∧ τ z ≤ 1 := fun z => ⟨(hL z).1.trans (hL z).2.1, (hL z).2.2⟩
  obtain ⟨hμG0, hμG1⟩ : (∀ σ, 0 ≤ μG σ) ∧ ∑ σ, μG σ = 1 :=
    SCProb.hcMu_prob G lamG (fun z => (hG z).1)
  obtain ⟨hμH0, hμH1⟩ : (∀ σ, 0 ≤ μH σ) ∧ ∑ σ, μH σ = 1 :=
    SCProb.hcMu_prob G lamH (fun z => (hH z).1)
  -- means in `[0,1]`
  have hmean01 : ∀ (μ : (V → Bool) → ℝ), (∀ σ, 0 ≤ μ σ) → ∑ σ, μ σ = 1 → ∀ z,
      0 ≤ SCPositive.expect μ (fun σ => SCPositive.spinR σ z) ∧
        SCPositive.expect μ (fun σ => SCPositive.spinR σ z) ≤ 1 := by
    intro μ h0 h1 z
    unfold SCPositive.expect SCPositive.spinR
    constructor
    · exact Finset.sum_nonneg fun σ _ => mul_nonneg (h0 σ)
        (by show (0 : ℝ) ≤ if σ z = true then 1 else 0; split_ifs <;> norm_num)
    · calc ∑ σ, μ σ * (if σ z = true then (1 : ℝ) else 0) ≤ ∑ σ, μ σ :=
            Finset.sum_le_sum fun σ _ => by split_ifs <;> nlinarith [h0 σ]
        _ = 1 := h1
  have hmG01 := hmean01 μG hμG0 hμG1
  have hmH01 := hmean01 μH hμH0 hμH1
  have hΔ : ∀ z, |mH z - mG z| ≤ 1 := fun z => by
    have a := hmG01 z; have b := hmH01 z
    show |SCPositive.expect μH _ - SCPositive.expect μG _| ≤ 1
    rw [abs_le]; constructor <;> linarith [a.1, a.2, b.1, b.2]
  -- the test
  set a : V → ℝ := fun z => if τ z = 0 then 0 else α * L z * (mH z - mG z) / τ z with ha
  have haτ : ∀ z, a z * τ z = α * L z * (mH z - mG z) := fun z => by
    by_cases h : τ z = 0
    · have hL0 : L z = 0 := le_antisymm (h ▸ (hL z).2.1) (hL z).1
      simp [ha, h, hL0]
    · simp only [ha, if_neg h]; field_simp
  have ha1 : ∀ z, |a z| ≤ α := fun z => by
    by_cases h : τ z = 0
    · simp [ha, h, hα0.le]
    · simp only [ha, if_neg h]
      have hτp : 0 < τ z := lt_of_le_of_ne (hτ z).1 (Ne.symm h)
      rw [abs_div, abs_mul, abs_mul, abs_of_pos hα0, abs_of_nonneg (hL z).1, abs_of_pos hτp,
        div_le_iff₀ hτp]
      have := mul_le_mul (hL z).2.1 (hΔ z) (abs_nonneg _) (hτ z).1
      nlinarith
  have ha1' : ∀ z, |a z| ≤ 1 := fun z => (ha1 z).trans hα1
  set F : (V → Bool) → ℝ := fun B => ∑ z, a z * ((if B z then 1 else 0) - τ z * mG z) with hF
  set πG := repLaw μG τ with hπG
  set πH := repLaw μH τ with hπH
  have hπG0 : ∀ B, 0 ≤ πG B := fun B =>
    Finset.sum_nonneg fun σ _ => mul_nonneg (hμG0 σ) (repK_nonneg hτ σ B)
  have hπH0 : ∀ B, 0 ≤ πH B := fun B =>
    Finset.sum_nonneg fun σ _ => mul_nonneg (hμH0 σ) (repK_nonneg hτ σ B)
  have hπH1 : ∑ B, πH B = 1 := by
    show ∑ B, ∑ σ, μH σ * repK τ σ B = 1
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, sum_repK, mul_one]
    exact hμH1
  have hπG1 : ∑ B, πG B = 1 := by
    show ∑ B, ∑ σ, μG σ * repK τ σ B = 1
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, sum_repK, mul_one]
    exact hμG1
  -- absolute continuity `π_H ≪ π_G`
  have hμac : ∀ σ, 0 < μH σ → 0 < μG σ := by
    intro σ hσ
    have hw : 0 < SCProb.hcWeight G lamH σ := by
      by_contra hc
      push Not at hc
      have : SCProb.hcWeight G lamH σ = 0 := by
        refine le_antisymm hc ?_
        unfold SCProb.hcWeight; split_ifs
        · exact Finset.prod_nonneg fun z _ => (hH z).1
        · exact le_rfl
      have : μH σ = 0 := by rw [hμH]; unfold SCProb.hcMu; rw [this, zero_div]
      linarith
    unfold SCProb.hcWeight at hw
    split_ifs at hw with hind
    · have hG' : 0 < SCProb.hcWeight G lamG σ := by
        unfold SCProb.hcWeight
        rw [if_pos hind]
        refine Finset.prod_pos fun z hz => ?_
        rcases (hG z).1.lt_or_eq with h | h
        · exact h
        · exfalso
          have h0 := hsupp z h.symm
          have : ∏ z ∈ SCProb.occSet σ, lamH z = 0 := Finset.prod_eq_zero hz h0
          linarith
      have hZ : 0 < ∑ τ', SCProb.hcWeight G lamG τ' := by
        refine lt_of_lt_of_le hG' ?_
        exact Finset.single_le_sum (f := fun τ' => SCProb.hcWeight G lamG τ')
          (fun τ' _ => by unfold SCProb.hcWeight; split_ifs
                          · exact Finset.prod_nonneg fun z _ => (hG z).1
                          · exact le_rfl) (Finset.mem_univ σ)
      rw [hμG]; unfold SCProb.hcMu; exact div_pos hG' hZ
    · exact absurd hw (lt_irrefl 0)
  have hac : ∀ B, πG B = 0 → πH B = 0 := by
    intro B hB
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun σ _ =>
      mul_nonneg (hμG0 σ) (repK_nonneg hτ σ B)).1 hB
    show ∑ σ, μH σ * repK τ σ B = 0
    refine Finset.sum_eq_zero fun σ _ => ?_
    rcases (hμH0 σ).lt_or_eq with h | h
    · have hg := hμac σ h
      have := h0 σ (Finset.mem_univ σ)
      rcases mul_eq_zero.1 this with h1 | h1
      · linarith
      · rw [h1, mul_zero]
    · rw [← h, zero_mul]
  -- the `π_H` mean of the test
  have hmeanH : ∑ B, πH B * F B = α * ∑ z, L z * (mH z - mG z) ^ 2 := by
    have e1 : ∑ B, πH B * F B = ∑ z, a z * (∑ B, πH B * (if B z then 1 else 0) -
        τ z * mG z * ∑ B, πH B) := by
      simp only [hF, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun B _ => by ring
    have e2 : ∀ z, ∑ B, πH B * (if B z then 1 else 0) = τ z * mH z := fun z => by
      show ∑ B, (∑ σ, μH σ * repK τ σ B) * (if B z then 1 else 0) = _
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      simp_rw [mul_assoc, ← Finset.mul_sum, sum_repK_ind]
      show ∑ σ, μH σ * (τ z * SCPositive.spinR σ z) = τ z * SCPositive.expect μH _
      unfold SCPositive.expect
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun σ _ => by ring
    rw [e1]
    simp_rw [e2, hπH1, mul_one]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    have := haτ z
    calc a z * (τ z * mH z - τ z * mG z) = a z * τ z * (mH z - mG z) := by ring
      _ = α * (L z * (mH z - mG z) ^ 2) := by rw [this]; ring
  -- the log moment under `π_G`
  set g : V → ℝ := fun z => Real.log (1 - τ z + τ z * Real.exp (a z)) with hg
  have hwpos : ∀ z, 0 < 1 - τ z + τ z * Real.exp (a z) := fun z => w_pos (hτ z).1 (hτ z).2
  have hspin : ∀ (σ : V → Bool) z, (if σ z then 1 - τ z + τ z * Real.exp (a z) else 1) =
      Real.exp (g z * SCPositive.spinR σ z) := fun σ z => by
    unfold SCPositive.spinR
    split_ifs
    · rw [mul_one, hg, Real.exp_log (hwpos z)]
    · rw [mul_zero, Real.exp_zero]
  have hGsum : ∑ B, πG B * Real.exp (F B) =
      Real.exp (∑ z, (g z - a z * τ z) * mG z) *
        ∑ σ, μG σ * Real.exp (SCPositive.linStat G lamG g σ) := by
    show ∑ B, (∑ σ, μG σ * repK τ σ B) * Real.exp (F B) = _
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    simp_rw [mul_assoc, ← Finset.mul_sum]
    have e : ∀ σ, ∑ B, repK τ σ B * Real.exp (F B) =
        Real.exp (∑ z, (g z - a z * τ z) * mG z) *
          Real.exp (SCPositive.linStat G lamG g σ) := fun σ => by
      rw [hF]
      have := sum_repK_exp τ σ a (fun z => τ z * mG z)
      rw [this]
      simp_rw [hspin]
      rw [Finset.prod_mul_distrib, ← Real.exp_sum, ← Real.exp_sum, ← Real.exp_add, ← Real.exp_add]
      congr 1
      unfold SCPositive.linStat SCPositive.centSpin
      try rw [← hmG]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun z _ => by ring
    simp_rw [e]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun σ _ => by ring
  have hg0 : ∀ z, L z = 0 → g z = 0 := fun z hz => by
    have : a z = 0 := by
      by_cases h : τ z = 0
      · simp [ha, h]
      · simp [ha, h, hz]
    simp [hg, this]
  have hlin' := hlin V G hdeg lamG hG L (fun z => ⟨(hL z).1, (hL z).2.1.trans (hL z).2.2⟩) g hg0
  have hgL : ∀ z, (if L z = 0 then 0 else g z ^ 2 / L z) ≤ 36 * α ^ 2 * (L z * (mH z - mG z) ^ 2) :=
    fun z => by
      split_ifs with h
      · have : 0 ≤ L z * (mH z - mG z) ^ 2 := mul_nonneg (hL z).1 (sq_nonneg _)
        exact mul_nonneg (by positivity) this
      · have hLp : 0 < L z := lt_of_le_of_ne (hL z).1 (Ne.symm h)
        have hgz := g_abs_le (hτ z).1 (hτ z).2 (ha1' z)
        have hτa : τ z * |a z| = α * L z * |mH z - mG z| := by
          rw [← abs_of_nonneg (hτ z).1, ← abs_mul, mul_comm, haτ z, abs_mul, abs_mul,
            abs_of_pos hα0, abs_of_nonneg (hL z).1]
        rw [hτa] at hgz
        have hsq : g z ^ 2 ≤ (6 * (α * L z * |mH z - mG z|)) ^ 2 := by
          rw [← sq_abs (g z)]
          exact pow_le_pow_left₀ (abs_nonneg _) hgz 2
        rw [div_le_iff₀ hLp]
        have e : (6 * (α * L z * |mH z - mG z|)) ^ 2 = 36 * α ^ 2 * (L z * (mH z - mG z) ^ 2) * L z := by
          rw [mul_pow, mul_pow, mul_pow, sq_abs]; ring
        linarith
  have hK0 : ∑ z, (g z - a z * τ z) * mG z ≤ α ^ 2 * ∑ z, L z * (mH z - mG z) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun z _ => ?_
    have h1 := g_sub_le (hτ z).1 (hτ z).2 (ha1' z)
    have hm := hmG01 z
    have h2 : τ z * a z ^ 2 ≤ α ^ 2 * (L z * (mH z - mG z) ^ 2) := by
      by_cases h : τ z = 0
      · rw [h, zero_mul]; exact mul_nonneg (sq_nonneg _) (mul_nonneg (hL z).1 (sq_nonneg _))
      · have hτp : 0 < τ z := lt_of_le_of_ne (hτ z).1 (Ne.symm h)
        have e : τ z * a z ^ 2 = (a z * τ z) ^ 2 / τ z := by field_simp
        rw [e, haτ z, div_le_iff₀ hτp]
        have : L z * L z ≤ L z * τ z := mul_le_mul_of_nonneg_left (hL z).2.1 (hL z).1
        have h3 : 0 ≤ α ^ 2 * (mH z - mG z) ^ 2 := by positivity
        nlinarith
    rcases le_total 0 (g z - a z * τ z) with hs | hs
    · have : (g z - a z * τ z) * mG z ≤ (g z - a z * τ z) * 1 :=
        mul_le_mul_of_nonneg_left hm.2 hs
      have e : g z - a z * τ z = Real.log (1 - τ z + τ z * Real.exp (a z)) - a z * τ z := rfl
      linarith
    · have : (g z - a z * τ z) * mG z ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hs hm.1
      have : 0 ≤ α ^ 2 * (L z * (mH z - mG z) ^ 2) :=
        mul_nonneg (sq_nonneg _) (mul_nonneg (hL z).1 (sq_nonneg _))
      linarith
  set Q := ∑ z, L z * (mH z - mG z) ^ 2 with hQ
  have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun z _ => mul_nonneg (hL z).1 (sq_nonneg _)
  have hmom : Real.log (∑ B, πG B * Real.exp (F B)) ≤ C₁ * α ^ 2 * Q + C₃ * ∑ z, L z ^ 2 := by
    rw [hGsum]
    have hpos : 0 < ∑ σ, μG σ * Real.exp (SCPositive.linStat G lamG g σ) := by
      have hnn : ∀ σ ∈ univ, 0 ≤ μG σ * Real.exp (SCPositive.linStat G lamG g σ) :=
        fun σ _ => mul_nonneg (hμG0 σ) (Real.exp_pos _).le
      rcases (Finset.sum_nonneg hnn).lt_or_eq with h | h
      · exact h
      · exfalso
        have hz := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 h.symm
        have : ∑ σ, μG σ = 0 := Finset.sum_eq_zero fun σ hσ => by
          rcases mul_eq_zero.1 (hz σ hσ) with h' | h'
          · exact h'
          · exact absurd h' (Real.exp_pos _).ne'
        linarith
    rw [Real.log_mul (Real.exp_pos _).ne' hpos.ne', Real.log_exp]
    have hl : Real.log (∑ σ, μG σ * Real.exp (SCPositive.linStat G lamG g σ)) ≤
        C₃ * ∑ z, (L z ^ 2 + if L z = 0 then 0 else g z ^ 2 / L z) := hlin'
    have hs : ∑ z, (L z ^ 2 + if L z = 0 then 0 else g z ^ 2 / L z) ≤
        ∑ z, L z ^ 2 + 36 * α ^ 2 * Q := by
      rw [Finset.sum_add_distrib, hQ, Finset.mul_sum]
      exact add_le_add le_rfl (Finset.sum_le_sum fun z _ => hgL z)
    have hs' := mul_le_mul_of_nonneg_left hs hC₃
    have e : C₁ * α ^ 2 * Q = 36 * C₃ * α ^ 2 * Q + α ^ 2 * Q := by rw [hC₁]; ring
    nlinarith
  have hmain := SCProb.y6_check πG πH F hπG0 hπH0 hπH1 hac hα0 hQ0 (by linarith) hsmall hmeanH hmom
  -- `KL ≥ 0`, and `max 1 C₃` absorbs both coefficients
  have hkl : 0 ≤ SCProb.kl πH πG :=
    SCProb.kl_nonneg_of_le πH πG hπH0 hπG0 hac (by rw [hπG1, hπH1])
  have hL2 : 0 ≤ ∑ z, L z ^ 2 := Finset.sum_nonneg fun z _ => sq_nonneg _
  have h2α : 0 ≤ 2 / α := by positivity
  have hb : SCProb.kl πH πG + C₃ * ∑ z, L z ^ 2 ≤
      max 1 C₃ * (SCProb.kl πH πG + ∑ z, L z ^ 2) := by
    have h1 : SCProb.kl πH πG ≤ max 1 C₃ * SCProb.kl πH πG := by
      have := mul_le_mul_of_nonneg_right (le_max_left 1 C₃) hkl; linarith
    have h2 : C₃ * ∑ z, L z ^ 2 ≤ max 1 C₃ * ∑ z, L z ^ 2 :=
      mul_le_mul_of_nonneg_right (le_max_right 1 C₃) hL2
    linarith
  calc Q ≤ 2 / α * (SCProb.kl πH πG + C₃ * ∑ z, L z ^ 2) := hmain
    _ ≤ 2 / α * (max 1 C₃ * (SCProb.kl πH πG + ∑ z, L z ^ 2)) :=
        mul_le_mul_of_nonneg_left hb h2α
    _ = 2 / α * max 1 C₃ * (SCProb.kl πH πG + ∑ z, L z ^ 2) := by ring

end NP
end SCStatic
end CritFPTAS
