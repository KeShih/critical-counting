import CritFPTAS.SCCutsPreStmts
import CritFPTAS.SCProbTilt

/-!
# CUTS-PRE node [P14-TILT] `p14_tilt`: proof (the frozen type `P14TiltStmt`)

Source (cuts.md:134–138): "Tilt the spin law by `e^g`, `g=tΣ_iM_i^2` over these rows, `t>0` small.
Denote this law by `ν` … Orient each feasible flip starting at the higher `g`, whose tilted mass
dominates the other endpoint up to a constant by the fixed positive activity bounds. There the
decrease in `g` is at most `2tΣ_i|M_i|Γ_{iz}`." Frozen statement `P14TiltStmt`
(`SCCutsPreStmts.lean`, round-0 sha256 `0221dd06…`). No `may_assume` inputs.

## Proof (constant `C = 4(1 + 1/cr)K`)

Write `w = μ e^g` (the unnormalized tilt) and `D_z = Δ_z g`, `Q_z(σ) = (Σ_i|M_i(σ)|Γ_{iz}(σ))²`.
For each `z`, split `Σ_σ w D_z²` by the orientation `g(σ^z) ≤ g(σ)` (`σ^z` the flip at `z`).
* At an upper end: `0 ≤ g(σ) − g(σ^z) ≤ tΣ_i 2|M_i(σ)||M_i(σ) − M_i(σ^z)|` (`a² − b² ≤ 2|a||a−b|`),
  so `D_z² ≤ 4t²Q_z` (`up_bound`).
* At a lower end, move to the upper end by the flip involution; the mass of the lower end is at
  most `w(σ)/cr` there (`FlipRatio`, `g(σ^z) ≤ g(σ)`).
So `Σ_σ wD_z² ≤ 4(1+1/cr)t² Σ_σ wQ_z`, and the weighted column hypothesis at `x_i = |M_i(σ)|` gives
`Σ_z r̄_z Q_z(σ) ≤ KΣ_iM_i(σ)²`. Divide by the normalizer `Σ_σ w > 0`.

Reused: `SCProb.tilt`, `SCProb.flipAt`, `SCProb.flipAt_flipAt` (`SCProbTilt`, the involution as in
`SCProb.tc_flip`); Mathlib `Fintype.sum_equiv`, `Function.update_idem`, `Function.update_eq_self_iff`.

Sorry-free; axioms `[propext, Classical.choice, Quot.sound]`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CritFPTAS.SCCutsPre.N

open CritFPTAS.SCCutsPre

section flips

variable {Z : Type} [Fintype Z] [DecidableEq Z]

lemma upd_flipAt (σ : Z → Bool) (z : Z) (b : Bool) :
    Function.update (SCProb.flipAt σ z) z b = Function.update σ z b := by
  unfold SCProb.flipAt; exact Function.update_idem _ _ _

/-- The two ends of the flip at `z` are `σ` and `σ^z`. -/
lemma flip_ends (σ : Z → Bool) (z : Z) :
    (Function.update σ z true = σ ∧ Function.update σ z false = SCProb.flipAt σ z) ∨
      (Function.update σ z true = SCProb.flipAt σ z ∧ Function.update σ z false = σ) := by
  cases h : σ z
  · right
    refine ⟨?_, Function.update_eq_self_iff.mpr h.symm⟩
    unfold SCProb.flipAt; rw [h]; rfl
  · left
    refine ⟨Function.update_eq_self_iff.mpr h.symm, ?_⟩
    unfold SCProb.flipAt; rw [h]; rfl

/-- Feasibility of the flip at `z`. -/
def Feas (μ : (Z → Bool) → ℝ) (z : Z) (σ : Z → Bool) : Prop :=
  0 < μ (Function.update σ z true) ∧ 0 < μ (Function.update σ z false)

lemma feas_flip (μ : (Z → Bool) → ℝ) (z : Z) (σ : Z → Bool) :
    Feas μ z (SCProb.flipAt σ z) ↔ Feas μ z σ := by
  unfold Feas; rw [upd_flipAt, upd_flipAt]

lemma flipDiff_flip (μ : (Z → Bool) → ℝ) (f : (Z → Bool) → ℝ) (z : Z) (σ : Z → Bool) :
    flipDiff μ f z (SCProb.flipAt σ z) = flipDiff μ f z σ := by
  unfold flipDiff; rw [upd_flipAt, upd_flipAt]

lemma flipDiff_infeas (μ : (Z → Bool) → ℝ) (f : (Z → Bool) → ℝ) (z : Z) (σ : Z → Bool)
    (h : ¬ Feas μ z σ) : flipDiff μ f z σ = 0 := by
  unfold Feas at h; unfold flipDiff; rw [if_neg h]

lemma abs_flipDiff_feas (μ : (Z → Bool) → ℝ) (f : (Z → Bool) → ℝ) (z : Z) (σ : Z → Bool)
    (h : Feas μ z σ) : |flipDiff μ f z σ| = |f σ - f (SCProb.flipAt σ z)| := by
  have h' := h
  unfold Feas at h'; unfold flipDiff; rw [if_pos h']
  rcases flip_ends σ z with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2, abs_sub_comm]

lemma sq_flipDiff_feas (μ : (Z → Bool) → ℝ) (f : (Z → Bool) → ℝ) (z : Z) (σ : Z → Bool)
    (h : Feas μ z σ) : flipDiff μ f z σ ^ 2 = (f σ - f (SCProb.flipAt σ z)) ^ 2 := by
  rw [← sq_abs, abs_flipDiff_feas μ f z σ h, sq_abs]

lemma feas_pos (μ : (Z → Bool) → ℝ) (z : Z) (σ : Z → Bool) (h : Feas μ z σ) :
    0 < μ σ ∧ 0 < μ (SCProb.flipAt σ z) := by
  rcases flip_ends σ z with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨h1 ▸ h.1, h2 ▸ h.2⟩
  · exact ⟨h2 ▸ h.2, h1 ▸ h.1⟩

lemma flipRatio_at {cr : ℝ} {μ : (Z → Bool) → ℝ} (hfr : FlipRatio cr μ) (z : Z) (σ : Z → Bool)
    (h : Feas μ z σ) : cr * μ (SCProb.flipAt σ z) ≤ μ σ := by
  obtain ⟨hA, hB⟩ := hfr σ z h.1 h.2
  rcases flip_ends σ z with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2] at hA; exact hA
  · rw [h1, h2] at hB; exact hB

end flips

/-- `a² − b² ≤ 2|a||a − b|`. -/
lemma sq_sub_sq_le (a b : ℝ) : a ^ 2 - b ^ 2 ≤ 2 * |a| * |a - b| := by
  have h1 : a ^ 2 - b ^ 2 = 2 * a * (a - b) - (a - b) ^ 2 := by ring
  have h2 : 2 * a * (a - b) ≤ 2 * |a| * |a - b| := by
    rw [mul_assoc, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rw [← abs_mul]; exact le_abs_self _
  nlinarith [sq_nonneg (a - b)]

/-- **[P14-TILT]**. -/
theorem p14_tilt_proof : P14TiltStmt := by
  intro cr K hcr hK
  refine ⟨4 * (1 + 1 / cr) * K, by positivity, ?_⟩
  intro Z _ _ μ hμ hμ1 hfr ι _ M rbar hr hnorm t ht
  set g : (Z → Bool) → ℝ := fun τ => t * ∑ i, M i τ ^ 2 with hg
  set w : (Z → Bool) → ℝ := fun σ => μ σ * Real.exp (g σ) with hw
  set N : ℝ := ∑ σ, μ σ * Real.exp (g σ) with hN
  have hw0 : ∀ σ, 0 ≤ w σ := fun σ => mul_nonneg (hμ σ) (Real.exp_pos _).le
  have hNpos : 0 < N := by
    obtain ⟨σ₀, hσ₀⟩ : ∃ σ, 0 < μ σ := by
      by_contra hcon
      have hcon' : ∀ σ, μ σ ≤ 0 := fun σ => not_lt.1 (fun h => hcon ⟨σ, h⟩)
      have : ∑ σ, μ σ ≤ 0 := Finset.sum_nonpos (fun σ _ => hcon' σ)
      linarith
    exact lt_of_lt_of_le (mul_pos hσ₀ (Real.exp_pos _))
      (Finset.single_le_sum (f := fun σ => μ σ * Real.exp (g σ)) (fun σ _ => hw0 σ) (mem_univ σ₀))
  set Q : Z → (Z → Bool) → ℝ := fun z σ => (∑ i, |M i σ| * |flipDiff μ (M i) z σ|) ^ 2 with hQ
  have hQ0 : ∀ z σ, 0 ≤ Q z σ := fun z σ => sq_nonneg _
  have hcr' : 0 < 1 / cr := by positivity
  -- the bound at an upper end
  have up_bound : ∀ z σ, g (SCProb.flipAt σ z) ≤ g σ →
      flipDiff μ g z σ ^ 2 ≤ 4 * t ^ 2 * Q z σ := by
    intro z σ hup
    by_cases hf : Feas μ z σ
    · rw [sq_flipDiff_feas μ g z σ hf]
      have hdiff : g σ - g (SCProb.flipAt σ z) ≤
          2 * t * ∑ i, |M i σ| * |flipDiff μ (M i) z σ| := by
        have e : g σ - g (SCProb.flipAt σ z) =
            t * ∑ i, (M i σ ^ 2 - M i (SCProb.flipAt σ z) ^ 2) := by
          simp only [hg, Finset.sum_sub_distrib]; ring
        rw [e]
        have hs : ∑ i, (M i σ ^ 2 - M i (SCProb.flipAt σ z) ^ 2) ≤
            2 * ∑ i, |M i σ| * |flipDiff μ (M i) z σ| := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun i _ => ?_
          rw [abs_flipDiff_feas μ (M i) z σ hf]
          have := sq_sub_sq_le (M i σ) (M i (SCProb.flipAt σ z))
          linarith
        calc t * ∑ i, (M i σ ^ 2 - M i (SCProb.flipAt σ z) ^ 2)
            ≤ t * (2 * ∑ i, |M i σ| * |flipDiff μ (M i) z σ|) := mul_le_mul_of_nonneg_left hs ht
          _ = 2 * t * ∑ i, |M i σ| * |flipDiff μ (M i) z σ| := by ring
      have h0 : 0 ≤ g σ - g (SCProb.flipAt σ z) := by linarith
      have hsq := pow_le_pow_left₀ h0 hdiff 2
      calc (g σ - g (SCProb.flipAt σ z)) ^ 2
          ≤ (2 * t * ∑ i, |M i σ| * |flipDiff μ (M i) z σ|) ^ 2 := hsq
        _ = 4 * t ^ 2 * Q z σ := by simp only [hQ]; ring
    · rw [flipDiff_infeas μ g z σ hf]
      have := hQ0 z σ
      nlinarith [sq_nonneg t]
  -- the mass of the lower end at an upper end
  have low_mass : ∀ z σ, g (SCProb.flipAt σ z) ≤ g σ →
      w (SCProb.flipAt σ z) * flipDiff μ g z σ ^ 2 ≤ (1 / cr) * w σ * flipDiff μ g z σ ^ 2 := by
    intro z σ hup
    by_cases hf : Feas μ z σ
    · refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have hfl := flipRatio_at hfr z σ hf
      have hmu : μ (SCProb.flipAt σ z) ≤ (1 / cr) * μ σ := by
        rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hcr]; linarith
      have hex : Real.exp (g (SCProb.flipAt σ z)) ≤ Real.exp (g σ) := Real.exp_le_exp.2 hup
      calc w (SCProb.flipAt σ z) = μ (SCProb.flipAt σ z) * Real.exp (g (SCProb.flipAt σ z)) := rfl
        _ ≤ ((1 / cr) * μ σ) * Real.exp (g σ) :=
            mul_le_mul hmu hex (Real.exp_pos _).le (by have := hμ σ; positivity)
        _ = (1 / cr) * w σ := by simp only [hw]; ring
    · rw [flipDiff_infeas μ g z σ hf]; simp
  -- the per-site bound
  have hsite : ∀ z, ∑ σ, w σ * flipDiff μ g z σ ^ 2 ≤
      (1 + 1 / cr) * (4 * t ^ 2) * ∑ σ, w σ * Q z σ := by
    intro z
    have hinv : Function.Involutive (fun σ : Z → Bool => SCProb.flipAt σ z) :=
      fun σ => SCProb.flipAt_flipAt σ z
    set U : (Z → Bool) → Prop := fun σ => g (SCProb.flipAt σ z) ≤ g σ with hU
    have hsplit : ∑ σ, w σ * flipDiff μ g z σ ^ 2 =
        ∑ σ, (if U σ then w σ * flipDiff μ g z σ ^ 2 else 0) +
          ∑ σ, (if U σ then 0 else w σ * flipDiff μ g z σ ^ 2) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun σ _ => ?_
      split_ifs <;> ring
    -- move the lower ends to their upper ends
    have hmove : ∑ σ, (if U σ then 0 else w σ * flipDiff μ g z σ ^ 2) ≤
        ∑ σ, (if U σ then w (SCProb.flipAt σ z) * flipDiff μ g z σ ^ 2 else 0) := by
      have e : ∑ σ, (if U σ then 0 else w σ * flipDiff μ g z σ ^ 2) =
          ∑ σ, (if U (SCProb.flipAt σ z) then 0 else
            w (SCProb.flipAt σ z) * flipDiff μ g z (SCProb.flipAt σ z) ^ 2) :=
        (Fintype.sum_equiv (hinv.toPerm _) _ _ (fun _ => rfl)).symm
      rw [e]
      refine Finset.sum_le_sum fun σ _ => ?_
      rw [flipDiff_flip]
      by_cases h1 : U (SCProb.flipAt σ z)
      · rw [if_pos h1]
        split_ifs
        · exact mul_nonneg (hw0 _) (sq_nonneg _)
        · exact le_rfl
      · rw [if_neg h1]
        have h2 : U σ := by
          simp only [hU, SCProb.flipAt_flipAt] at h1 ⊢
          linarith
        rw [if_pos h2]
    rw [hsplit]
    calc ∑ σ, (if U σ then w σ * flipDiff μ g z σ ^ 2 else 0) +
          ∑ σ, (if U σ then 0 else w σ * flipDiff μ g z σ ^ 2)
        ≤ ∑ σ, (if U σ then w σ * flipDiff μ g z σ ^ 2 else 0) +
          ∑ σ, (if U σ then w (SCProb.flipAt σ z) * flipDiff μ g z σ ^ 2 else 0) :=
          add_le_add le_rfl hmove
      _ = ∑ σ, (if U σ then (w σ + w (SCProb.flipAt σ z)) * flipDiff μ g z σ ^ 2 else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun σ _ => ?_
          split_ifs <;> ring
      _ ≤ ∑ σ, (1 + 1 / cr) * (4 * t ^ 2) * (w σ * Q z σ) := by
          refine Finset.sum_le_sum fun σ _ => ?_
          split_ifs with hu
          · have h1 := up_bound z σ hu
            have h2 := low_mass z σ hu
            have hws := hw0 σ
            have : (w σ + w (SCProb.flipAt σ z)) * flipDiff μ g z σ ^ 2 ≤
                (1 + 1 / cr) * w σ * flipDiff μ g z σ ^ 2 := by nlinarith
            calc (w σ + w (SCProb.flipAt σ z)) * flipDiff μ g z σ ^ 2
                ≤ (1 + 1 / cr) * w σ * flipDiff μ g z σ ^ 2 := this
              _ ≤ (1 + 1 / cr) * w σ * (4 * t ^ 2 * Q z σ) :=
                  mul_le_mul_of_nonneg_left h1 (by positivity)
              _ = (1 + 1 / cr) * (4 * t ^ 2) * (w σ * Q z σ) := by ring
          · exact mul_nonneg (by positivity) (mul_nonneg (hw0 σ) (hQ0 z σ))
      _ = (1 + 1 / cr) * (4 * t ^ 2) * ∑ σ, w σ * Q z σ := by rw [Finset.mul_sum]
  -- sum over sites
  have hmain : ∑ σ, w σ * ∑ z, rbar z * flipDiff μ g z σ ^ 2 ≤
      4 * (1 + 1 / cr) * K * t ^ 2 * ∑ σ, w σ * ∑ i, M i σ ^ 2 := by
    calc ∑ σ, w σ * ∑ z, rbar z * flipDiff μ g z σ ^ 2
        = ∑ z, rbar z * ∑ σ, w σ * flipDiff μ g z σ ^ 2 := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun σ _ => by ring
      _ ≤ ∑ z, rbar z * ((1 + 1 / cr) * (4 * t ^ 2) * ∑ σ, w σ * Q z σ) :=
          Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hsite z) (hr z)
      _ = (1 + 1 / cr) * (4 * t ^ 2) * ∑ σ, w σ * ∑ z, rbar z * Q z σ := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun z _ => by ring
      _ ≤ (1 + 1 / cr) * (4 * t ^ 2) * ∑ σ, w σ * (K * ∑ i, M i σ ^ 2) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ => ?_) (by positivity)
          refine mul_le_mul_of_nonneg_left ?_ (hw0 σ)
          have h := hnorm σ (fun i => |M i σ|) (fun i => abs_nonneg _)
          simpa only [hQ, sq_abs] using h
      _ = 4 * (1 + 1 / cr) * K * t ^ 2 * ∑ σ, w σ * ∑ i, M i σ ^ 2 := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun σ _ => by ring
  -- normalize
  have htilt : ∀ σ, SCProb.tilt μ g σ = w σ / N := fun σ => rfl
  simp only [htilt, div_mul_eq_mul_div, ← Finset.sum_div]
  rw [div_le_iff₀ hNpos, mul_div_assoc', div_mul_cancel₀ _ hNpos.ne']
  exact hmain

end CritFPTAS.SCCutsPre.N

#print axioms CritFPTAS.SCCutsPre.N.p14_tilt_proof
