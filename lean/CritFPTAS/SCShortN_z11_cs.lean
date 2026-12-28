import CritFPTAS.SCShortDefs

/-!
# Proof of `z11_cs` (`SCShortN_z11_cs`, sorry-free)

Source: `proof/shortening.md:125–130`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCShort

open Finset
open CritFPTAS.SC.Proj

private lemma poly_exp_le (k : ℕ) {α : ℝ} (hα : 0 < α) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : ℝ, 0 ≤ x → (1 + x) ^ k * Real.exp (-(α * x)) ≤ K := by
  cases k with
  | zero =>
      refine ⟨1, zero_le_one, fun x hx => ?_⟩
      rw [pow_zero, one_mul]
      exact Real.exp_le_one_iff.mpr (by nlinarith)
  | succ k' =>
      set m : ℕ := k' + 1
      have hm : (0 : ℝ) < (m : ℝ) := by positivity
      refine ⟨((m : ℝ) / α) ^ m * Real.exp α, by positivity, fun x hx => ?_⟩
      set u : ℝ := (α / (m : ℝ)) * (1 + x)
      have hu0 : 0 ≤ u := by positivity
      have hu : u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
      have hpow : u ^ m ≤ Real.exp (α * (1 + x)) := by
        calc u ^ m ≤ (Real.exp u) ^ m := pow_le_pow_left₀ hu0 hu m
          _ = Real.exp ((m : ℝ) * u) := by rw [← Real.exp_nat_mul]
          _ = Real.exp (α * (1 + x)) := by
              congr 1
              dsimp [u]
              field_simp
      have h1x : 1 + x = ((m : ℝ) / α) * u := by
        dsimp [u]; field_simp
      have hexp : Real.exp (α * (1 + x)) * Real.exp (-(α * x)) = Real.exp α := by
        rw [← Real.exp_add]; congr 1; ring
      calc (1 + x) ^ m * Real.exp (-(α * x))
          = (((m : ℝ) / α) * u) ^ m * Real.exp (-(α * x)) := by rw [h1x]
        _ = ((m : ℝ) / α) ^ m * (u ^ m * Real.exp (-(α * x))) := by rw [mul_pow]; ring
        _ ≤ ((m : ℝ) / α) ^ m * (Real.exp (α * (1 + x)) * Real.exp (-(α * x))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hpow (by positivity)) (by positivity)
        _ = ((m : ℝ) / α) ^ m * Real.exp α := by rw [hexp]

/-- Proof of node `z11_cs` (`proof/shortening.md:125`). -/
theorem z11_cs_proof (n : ℕ) : Z11Stmt n := by
  intro hn c' cG5 C5 C9 Cp hc' hcG5 hC5 hC9
  have hd_ge2 : (2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hn
  have hd_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by linarith
  have hlog_pos : 0 < Real.log (n + 1 : ℕ) := Real.log_pos (by linarith)
  obtain ⟨Kpoly, hKpoly0, hpoly⟩ := poly_exp_le Cp (α := c' / 2) (by positivity)
  set C := Real.sqrt (C5 * C9 * Kpoly)
  refine ⟨C, Real.sqrt_nonneg _, ?_, ?_⟩
  · intro ι Λ _ _ _ _ D ℓ₀ T v mv g M Z Ocard Dsup hmvM hZ hO hDsup hmass hμ hG5 hDsq
    have hμ_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ)⁻¹ ^ mv := by positivity
    have hμ_inv : (((n + 1 : ℕ) : ℝ)⁻¹ ^ mv) * ((n + 1 : ℕ) : ℝ) ^ mv = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ (ne_of_gt hd_pos), one_pow]
    have hcs_sq : (z11DiagSum D ℓ₀ T v Dsup) ^ 2 ≤
        (∑ x : Λ, ((n + 1 : ℕ) : ℝ) ^ mv * Dsup x ^ 2) *
          (∑ x : Λ, D.μ v x * ((D.pin v x).massOn ℓ₀ T) ^ 2) := by
      unfold z11DiagSum
      have hrew : ∀ x : Λ, Dsup x * (D.pin v x).massOn ℓ₀ T =
          (Real.sqrt (((n + 1 : ℕ) : ℝ) ^ mv) * Dsup x) *
            (Real.sqrt (D.μ v x) * (D.pin v x).massOn ℓ₀ T) := by
        intro x
        rw [hμ x]
        have hsq : Real.sqrt (((n + 1 : ℕ) : ℝ) ^ mv) *
            Real.sqrt (((n + 1 : ℕ) : ℝ)⁻¹ ^ mv) = 1 := by
          rw [← Real.sqrt_mul (by positivity)]
          have : ((n + 1 : ℕ) : ℝ) ^ mv * ((n + 1 : ℕ) : ℝ)⁻¹ ^ mv = 1 := by linarith
          rw [this, Real.sqrt_one]
        calc Dsup x * (D.pin v x).massOn ℓ₀ T
            = (Real.sqrt (((n + 1 : ℕ) : ℝ) ^ mv) *
                Real.sqrt (((n + 1 : ℕ) : ℝ)⁻¹ ^ mv)) *
                Dsup x * (D.pin v x).massOn ℓ₀ T := by rw [hsq, one_mul]
          _ = _ := by ring
      calc (∑ x : Λ, Dsup x * (D.pin v x).massOn ℓ₀ T) ^ 2
          = (∑ x : Λ, (Real.sqrt (((n + 1 : ℕ) : ℝ) ^ mv) * Dsup x) *
              (Real.sqrt (D.μ v x) * (D.pin v x).massOn ℓ₀ T)) ^ 2 := by
            congr 1; exact Finset.sum_congr rfl fun x _ => hrew x
        _ ≤ (∑ x : Λ, (Real.sqrt (((n + 1 : ℕ) : ℝ) ^ mv) * Dsup x) ^ 2) *
            (∑ x : Λ, (Real.sqrt (D.μ v x) * (D.pin v x).massOn ℓ₀ T) ^ 2) :=
            Finset.sum_mul_sq_le_sq_mul_sq univ _ _
        _ = (∑ x : Λ, ((n + 1 : ℕ) : ℝ) ^ mv * Dsup x ^ 2) *
            (∑ x : Λ, D.μ v x * ((D.pin v x).massOn ℓ₀ T) ^ 2) := by
            congr 1
            · refine Finset.sum_congr rfl fun x _ => ?_
              rw [mul_pow, Real.sq_sqrt (by positivity)]
            · refine Finset.sum_congr rfl fun x _ => ?_
              rw [mul_pow, hμ x, Real.sq_sqrt (by positivity)]
    have hDsq' : ∑ x : Λ, ((n + 1 : ℕ) : ℝ) ^ mv * Dsup x ^ 2 ≤
        Real.exp (-(c' * ((mv : ℝ) + g))) * (C9 * Ocard) := by
      have hfactor : Real.exp (c' * ((mv : ℝ) + g)) *
          ∑ x : Λ, ((n + 1 : ℕ) : ℝ) ^ mv * Dsup x ^ 2 ≤ C9 * Ocard := by
        rw [Finset.mul_sum]
        exact le_trans (le_of_eq (Finset.sum_congr rfl fun x _ => by ring)) hDsq
      have hpos : 0 < Real.exp (c' * ((mv : ℝ) + g)) := Real.exp_pos _
      calc ∑ x : Λ, ((n + 1 : ℕ) : ℝ) ^ mv * Dsup x ^ 2
          = Real.exp (-(c' * ((mv : ℝ) + g))) *
              (Real.exp (c' * ((mv : ℝ) + g)) *
                ∑ x : Λ, ((n + 1 : ℕ) : ℝ) ^ mv * Dsup x ^ 2) := by
            rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
        _ ≤ Real.exp (-(c' * ((mv : ℝ) + g))) * (C9 * Ocard) :=
            mul_le_mul_of_nonneg_left hfactor (by positivity)
    set c0 := min (c' / 4) (cG5 * Real.log (n + 1 : ℕ) / 2)
    have hc0_le1 : 2 * c0 ≤ c' / 2 := by
      have : c0 ≤ c' / 4 := min_le_left _ _
      linarith
    have hc0_le2 : 2 * c0 ≤ cG5 * Real.log (n + 1 : ℕ) := by
      have : c0 ≤ cG5 * Real.log (n + 1 : ℕ) / 2 := min_le_right _ _
      linarith
    have hsum_nn : 0 ≤ ∑ x : Λ, ((n + 1 : ℕ) : ℝ) ^ mv * Dsup x ^ 2 :=
      Finset.sum_nonneg fun x _ => mul_nonneg (by positivity) (sq_nonneg _)
    have hexp_comb :
        Real.exp (-(c' * ((mv : ℝ) + g))) * (1 + (mv : ℝ)) ^ Cp *
          SCGeom.dneg (Real.log (n + 1 : ℕ)) (cG5 * (M - mv)) ≤
        Kpoly * Real.exp (-(2 * c0 * (M + g))) := by
      unfold SCGeom.dneg
      have hpe := hpoly (mv : ℝ) (Nat.cast_nonneg mv)
      have hrem : -(c' / 2 * (mv : ℝ)) - c' * (g : ℝ) -
          cG5 * (M - mv) * Real.log (n + 1 : ℕ) ≤ -(2 * c0 * (M + g)) := by
        have hMmv : 0 ≤ M - (mv : ℝ) := sub_nonneg.mpr hmvM
        have h1 : 2 * c0 * (mv : ℝ) ≤ (c' / 2) * (mv : ℝ) :=
          mul_le_mul_of_nonneg_right hc0_le1 (Nat.cast_nonneg _)
        have h2 : 2 * c0 * (g : ℝ) ≤ c' * (g : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
        have h3 : 2 * c0 * (M - (mv : ℝ)) ≤ cG5 * Real.log (n + 1 : ℕ) * (M - (mv : ℝ)) :=
          mul_le_mul_of_nonneg_right hc0_le2 hMmv
        linarith
      have hsplit : Real.exp (-(c' * ((mv : ℝ) + g))) *
          Real.exp (-(cG5 * (M - mv) * Real.log (n + 1 : ℕ))) =
          Real.exp (-(c' / 2 * (mv : ℝ))) *
          Real.exp (-(c' / 2 * (mv : ℝ)) - c' * (g : ℝ) -
            cG5 * (M - mv) * Real.log (n + 1 : ℕ)) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      calc Real.exp (-(c' * ((mv : ℝ) + g))) * (1 + (mv : ℝ)) ^ Cp *
            Real.exp (-(cG5 * (M - mv) * Real.log (n + 1 : ℕ)))
          = ((1 + (mv : ℝ)) ^ Cp * Real.exp (-(c' / 2 * (mv : ℝ)))) *
            Real.exp (-(c' / 2 * (mv : ℝ)) - c' * (g : ℝ) -
              cG5 * (M - mv) * Real.log (n + 1 : ℕ)) := by
            calc _ = (1 + (mv : ℝ)) ^ Cp *
                (Real.exp (-(c' * ((mv : ℝ) + g))) *
                  Real.exp (-(cG5 * (M - mv) * Real.log (n + 1 : ℕ)))) := by ring
              _ = _ := by rw [hsplit]; ring
        _ ≤ Kpoly * Real.exp (-(2 * c0 * (M + g))) :=
            mul_le_mul hpe (Real.exp_le_exp.mpr hrem) (by positivity) hKpoly0
    have hsq_bound : (z11DiagSum D ℓ₀ T v Dsup) ^ 2 ≤
        (C * Real.exp (-(c0 * (M + g))) * Real.sqrt (Z * Ocard)) ^ 2 := by
      have h1 : (z11DiagSum D ℓ₀ T v Dsup) ^ 2 ≤
          (Real.exp (-(c' * ((mv : ℝ) + g))) * (C9 * Ocard)) *
          (C5 * (1 + (mv : ℝ)) ^ Cp *
            SCGeom.dneg (Real.log (n + 1 : ℕ)) (cG5 * (M - mv)) * Z) :=
        hcs_sq.trans (mul_le_mul hDsq' hG5
          (Finset.sum_nonneg fun x _ => mul_nonneg (by rw [hμ x]; positivity) (sq_nonneg _))
          (by positivity))
      have h2 : (Real.exp (-(c' * ((mv : ℝ) + g))) * (C9 * Ocard)) *
          (C5 * (1 + (mv : ℝ)) ^ Cp *
            SCGeom.dneg (Real.log (n + 1 : ℕ)) (cG5 * (M - mv)) * Z) =
          (C5 * C9 * (Z * Ocard)) *
          (Real.exp (-(c' * ((mv : ℝ) + g))) * (1 + (mv : ℝ)) ^ Cp *
            SCGeom.dneg (Real.log (n + 1 : ℕ)) (cG5 * (M - mv))) := by ring
      have h3 : (C * Real.exp (-(c0 * (M + g))) * Real.sqrt (Z * Ocard)) ^ 2 =
          (C5 * C9 * (Z * Ocard)) * (Kpoly * Real.exp (-(2 * c0 * (M + g)))) := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
          ← Real.exp_nat_mul]
        push_cast
        have : (2 : ℝ) * -(c0 * (M + (g : ℝ))) = -(2 * c0 * (M + (g : ℝ))) := by ring
        rw [this]; ring
      rw [h3]
      exact h1.trans (h2.le.trans (mul_le_mul_of_nonneg_left hexp_comb (by positivity)))
    have h_abs := Real.le_sqrt_of_sq_le hsq_bound
    have hrhs_nn : 0 ≤ C * Real.exp (-(c0 * (M + g))) * Real.sqrt (Z * Ocard) := by positivity
    rw [Real.sqrt_sq hrhs_nn] at h_abs
    simpa [c0, neg_mul] using h_abs
  · intro ι Λ I J _ _ _ _ _ _ _ _ D ℓ₀ T v piv shift hsh g M Z Ocard Dlink
      hZ hO hDl hpos hG5 hDsq
    have hcs_sq : (z11LinkSum D ℓ₀ T v piv shift Dlink) ^ 2 ≤
        (∑ i : I, Dlink (shift i) ^ 2) *
          (∑ i : I, (∑ x ∈ univ.filter (fun x => piv x = i),
            D.μ v x * (D.pin v x).massOn ℓ₀ T) ^ 2) := by
      unfold z11LinkSum
      exact Finset.sum_mul_sq_le_sq_mul_sq univ _ _
    have hinj_sum : ∑ i : I, Dlink (shift i) ^ 2 ≤ ∑ j : J, Dlink j ^ 2 := by
      have heq : ∑ i : I, Dlink (shift i) ^ 2 = ∑ j ∈ univ.image shift, Dlink j ^ 2 := by
        rw [Finset.sum_image (fun a _ b _ h => hsh h)]
      rw [heq]
      exact Finset.sum_le_univ_sum_of_nonneg (fun j => sq_nonneg _)
    have hDsq' : ∑ j : J, Dlink j ^ 2 ≤ Real.exp (-(c' * (g : ℝ))) * (C9 * Ocard) := by
      have hfactor : Real.exp (c' * (g : ℝ)) * ∑ j : J, Dlink j ^ 2 ≤ C9 * Ocard := by
        rw [Finset.mul_sum]; exact hDsq
      calc ∑ j : J, Dlink j ^ 2
          = Real.exp (-(c' * (g : ℝ))) * (Real.exp (c' * (g : ℝ)) * ∑ j : J, Dlink j ^ 2) := by
            rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
        _ ≤ Real.exp (-(c' * (g : ℝ))) * (C9 * Ocard) :=
            mul_le_mul_of_nonneg_left hfactor (by positivity)
    have hsq_bound : (z11LinkSum D ℓ₀ T v piv shift Dlink) ^ 2 ≤
        (Real.sqrt (C5 * C9) * Real.exp (-(c' / 2) * g) *
          SCGeom.dneg (Real.log (n + 1 : ℕ)) (cG5 / 2 * M) * Real.sqrt (Z * Ocard)) ^ 2 := by
      have h1 : (z11LinkSum D ℓ₀ T v piv shift Dlink) ^ 2 ≤
          (Real.exp (-(c' * (g : ℝ))) * (C9 * Ocard)) *
          (C5 * SCGeom.dneg (Real.log (n + 1 : ℕ)) (cG5 * M) * Z) :=
        hcs_sq.trans (mul_le_mul (hinj_sum.trans hDsq') hG5
          (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
      have h2 : (Real.sqrt (C5 * C9) * Real.exp (-(c' / 2) * g) *
          SCGeom.dneg (Real.log (n + 1 : ℕ)) (cG5 / 2 * M) * Real.sqrt (Z * Ocard)) ^ 2 =
          (Real.exp (-(c' * (g : ℝ))) * (C9 * Ocard)) *
          (C5 * SCGeom.dneg (Real.log (n + 1 : ℕ)) (cG5 * M) * Z) := by
        unfold SCGeom.dneg
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
          ← Real.exp_nat_mul, ← Real.exp_nat_mul]
        have e1 : ((2 : ℕ) : ℝ) * (-(c' / 2) * (g : ℝ)) = -(c' * (g : ℝ)) := by push_cast; ring
        have e2 : ((2 : ℕ) : ℝ) * -(cG5 / 2 * M * Real.log (n + 1 : ℕ)) =
            -(cG5 * M * Real.log (n + 1 : ℕ)) := by
          have : ((2 : ℕ) : ℝ) = 2 := by norm_num
          rw [this]; ring
        rw [e1, e2]; ring
      rw [h2]; exact h1
    have h_abs := Real.le_sqrt_of_sq_le hsq_bound
    have hrhs_nn : 0 ≤ Real.sqrt (C5 * C9) * Real.exp (-(c' / 2) * g) *
        SCGeom.dneg (Real.log (n + 1 : ℕ)) (cG5 / 2 * M) * Real.sqrt (Z * Ocard) := by
      unfold SCGeom.dneg; positivity
    rw [Real.sqrt_sq hrhs_nn] at h_abs
    exact h_abs

end CritFPTAS.SCShort
