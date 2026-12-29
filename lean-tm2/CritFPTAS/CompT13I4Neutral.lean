import CritFPTAS.SCInterpN_i4_soft
import CritFPTAS.SCChainDefs
import Batteries.Tactic.OpenPrivate

/-!
# COMP-T13: the (I4)-neutral producer `SCChain.I4NeutralStmt`

Target (consumer `SCChainDefs.lean:332`, used by the SC-CHAIN node `r5_close` at `h = 16`,
`proof/chain.md:109`):

`CompT13.i4Neutral (hd : 2 ≤ d) (H_C3 : SCClkSib.C3Stmt d) : SCChain.I4NeutralStmt d`.

Source: `proof/interpolation.md:89` ("The same proof at `x=w=0` allows any prescribed fixed `h`,
shrinking the size of the rectangle about that point and of the signs"), with the proof of (I4) at
`interpolation.md:31–87`. At `x = w = 0` (and sign size `τ = 0`) every slot label is `p₀`, the
unselected-slot deviations vanish, `B = V₀ = 0`, and the left side of (I3) is `Q(p₀) ≥ (d-1)/3`
for every exponent. So the compensated supermartingale of (I4) runs at any integer exponent
`b ≥ 3`; Hölder with exponents `b/h, b/(b-h)` against (C3) then gives every real moment `h > 0`
(`b = ⌈h⌉₊ + 3 > h`, so no separate Lyapunov step is needed for `h ≤ 2`).

## Remaining hypotheses (all named)

* `H_C3 : SCClkSib.C3Stmt d` — the frozen sibling bound (C3) (`frozen/scclksib`,
  `SCClkSibDefs.lean:282`), the same input as the template `SCInterp.N.i4_soft_proof`.

No other hypothesis. A quadrature is taken from the root (`AH.exists_quadrature`); the statement
itself does not mention one (at `x = y = τ = 0` the process `L_t` does not depend on it).

## Reuse (LOCAL_WORKFLOW §4a)

The template `SCInterpN_i4_soft.lean` (its import closure was scanned free of forbidden tokens)
is imported, and its private lemmas are used through Batteries'
`open private … from CritFPTAS.SCInterpN_i4_soft`, without copying: the process `i4L`, the angle
`i4Ang`, the ordinary-row step (`i4_ordinary_step_all`), the Taylor expansion of `log R_mean`
(`i4Rmean_log_expand`), the exceptional-row step bound (`i4L_step_le_global`), the (I3) criterion
on the segment (`i4_criterion_seg`), the noise weights, the reindexing lemmas of the iteration,
the accounting `Hlab ≤ e^{CR} U L_t` (`i4_Hlab_le_i4L`) and the charge comparison
(`i4_charges_le_dampCharge`).

Copied and generalized (exponent `3 ↦ b`, because the template fixes the exponent `3` inside the
statements): the compensator `T` and its two bounds (`nT`, `nT_bounds`, `nT_avg_bound`), the two
one-step bounds (`n_one_step_exc`, `n_one_step_ord`), the one-step assembly (`n_one_step_bound`,
here at `x = y = τ = 0`, where the noise factor is identically `1`), the iteration
(`n_iter_bound`) and the final Hölder step (`i4Neutral`, exponents `b/h, b/(b-h)` in place of
`6/5, 6`).
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace CritFPTAS
namespace CompT13

open Finset AH SCInterp

open private quad_moments i4Q i4m i4B i4V0 i4_criterion_seg stepNoiseW stepNoiseW_nonneg
  stepNoiseW_sum_one stepXi oneStepGen_sum i4SideLab i4StepLab i4StepLab_castSucc i4StepLab_last
  i4L i4Ang i4Ang_abs_le i4L_zero i4L_pos i4L_nonneg i4L_step_le_global Bsup_nonneg_local i4c1
  i4Lcoef i4Rmean i4Alpha i4Rmean_log_expand i4_ordinary_step_all i4Lcoef_abs_le sum_word_succ
  sum_prio_succ sum_sgn_succ mass_succ postW_ext i4_Hlab_le_i4L i4_charges_le_dampCharge
  from CritFPTAS.SCInterpN_i4_soft

variable {d : ℕ}

/-! ## §1. The neutral point `x = y = τ = 0` -/

section Neutral

private lemma p0_pos (d : ℕ) : 0 < p0 d := by unfold p0; positivity

private lemma p0_le_third (hd : 2 ≤ d) : p0 d ≤ 1 / 3 := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  unfold p0
  rw [div_le_div_iff₀ (by linarith) (by norm_num)]
  linarith

private lemma i4m_zero (d : ℕ) : i4m d 0 = p0 d := by unfold i4m; ring

private lemma i4B_zero (d : ℕ) : i4B d 0 0 0 = 0 := by unfold i4B; ring

private lemma i4V0_zero (d : ℕ) : i4V0 d 0 0 0 = 0 := by unfold i4V0; ring

private lemma stepXi_zero {m : ℕ} (Qd : Quadrature d m) (c : Fin d) (l : Fin m)
    (M ε : Fin d → Bool) (s : Fin d) : stepXi Qd 0 0 0 c l M ε s = 0 := by
  unfold stepXi; split_ifs <;> ring

private lemma sideLab_zero {m t : ℕ} (Qd : Quadrature d m) (w : Word d t) (ρ : Fin t → Fin m)
    (ε : Fin t → Fin d → Bool) (k : Fin t) (s : Fin d) :
    i4SideLab Qd 0 0 0 w ρ ε k s = p0 d := by
  unfold i4SideLab; ring

private lemma stepLab_zero {m t : ℕ} (Qd : Quadrature d m) (w : Word d t) (ρ : Fin t → Fin m)
    (ε : Fin t → Fin d → Bool) (k : Fin t) (s : Fin d) :
    i4StepLab Qd 0 0 0 w ρ ε k s = p0 d := by
  unfold i4StepLab
  split_ifs
  · exact i4m_zero d
  · exact sideLab_zero Qd w ρ ε k s

/-- **The neutral slot labels** (`interpolation.md:14`, `u_i(0,0) = p₀`): `slotLab Qd w ρ 0 0` is the
constant label `p₀`, whatever the priorities. -/
theorem slotLab_zero {m t : ℕ} (Qd : Quadrature d m) (w : Word d t) (ρ : Fin t → Fin m) :
    slotLab Qd w ρ 0 0 = fun _ _ => (p0 d : ℂ) := by
  funext k s; unfold slotLab; ring

/-- `(I3)` at the neutral point, for every exponent `b`: `Q(p₀) + B − bV₀ = Q(p₀) ≥ (d-1)/3 ≥ 1/6`
(`interpolation.md:89`). -/
private lemma crit_zero (hd : 2 ≤ d) (b : ℕ) :
    1 / 6 ≤ i4Q d (i4m d 0) + i4B d 0 0 0 - (b : ℝ) * i4V0 d 0 0 0 := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 := i4_criterion_seg hd (le_refl (0 : ℝ)) zero_le_one
  rw [i4B_zero, i4V0_zero] at h1 ⊢
  linarith

end Neutral

/-! ## §2. The compensator `T_b` (exponent `b` in place of `3`) -/

section Compensator

/-- Scalar compensator `T_b(a) = exp(-(b/2) L(m) a - K a²)` (`interpolation.md:84`, `T(a)` at the
moment exponent `h = b`). -/
private def nT (d b : ℕ) (mval K a : ℝ) : ℝ :=
  Real.exp (-((b : ℝ) / 2) * i4Lcoef d mval * a - K * a ^ 2)

private lemma nT_bounds (hd : 2 ≤ d) (b : ℕ) {mval K a : ℝ} (hm0 : 0 ≤ mval) (hm1 : mval ≤ 1)
    (hK : 0 ≤ K) (ha : |a| ≤ am_A0 d) :
    Real.exp (-((b : ℝ) * ((d : ℝ) + 1) * am_A0 d + K * am_A0 d ^ 2)) ≤ nT d b mval K a ∧
    nT d b mval K a ≤ Real.exp ((b : ℝ) * ((d : ℝ) + 1) * am_A0 d + K * am_A0 d ^ 2) := by
  have hL := i4Lcoef_abs_le hd hm0 hm1
  have hA0 : 0 ≤ am_A0 d := (cs_A0_pos hd).le
  have hb2 : (0 : ℝ) ≤ (b : ℝ) / 2 := by positivity
  have h1 : |-((b : ℝ) / 2) * i4Lcoef d mval * a| ≤ (b : ℝ) * ((d : ℝ) + 1) * am_A0 d := by
    rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg hb2]
    calc (b : ℝ) / 2 * |i4Lcoef d mval| * |a| ≤ (b : ℝ) / 2 * (2 * ((d : ℝ) + 1)) * am_A0 d := by
          gcongr
      _ = (b : ℝ) * ((d : ℝ) + 1) * am_A0 d := by ring
  have h2 : K * a ^ 2 ≤ K * am_A0 d ^ 2 := by
    have ha2 : a ^ 2 ≤ am_A0 d ^ 2 := by
      rw [← sq_abs a]; exact pow_le_pow_left₀ (abs_nonneg _) ha 2
    exact mul_le_mul_of_nonneg_left ha2 hK
  have h20 : 0 ≤ K * a ^ 2 := mul_nonneg hK (sq_nonneg a)
  have e1 := abs_le.1 h1
  unfold nT
  exact ⟨Real.exp_le_exp.2 (by linarith), Real.exp_le_exp.2 (by linarith)⟩

/-- Uniform child average of `T_b(Y_c)`: variance minimality absorbs `K` with a `K`-free constant. -/
private lemma nT_avg_bound (hd : 2 ≤ d) (b : ℕ) {mval K : ℝ} (hm0 : 0 ≤ mval) (hm1 : mval ≤ 1)
    (hK : 0 ≤ K) (Y : Fin d → ℝ)
    (hKY : ∀ c : Fin d, K * |Y c| ≤ 1)
    (hY : ∀ c : Fin d, ((b : ℝ) * ((d : ℝ) + 1) + 2) * (2 * |Y c|) + 4 * |Y c| ≤ 1) :
    let mY := (d : ℝ)⁻¹ * ∑ c : Fin d, Y c
    let VY := (d : ℝ)⁻¹ * ∑ c : Fin d, (Y c - mY) ^ 2
    (d : ℝ)⁻¹ * ∑ c : Fin d, nT d b mval K (Y c) ≤
      Real.exp (-((b : ℝ) / 2) * i4Lcoef d mval * mY - K * mY ^ 2 -
        (K - ((b : ℝ) * ((d : ℝ) + 1) + 2) ^ 2) * VY) := by
  intro mY VY
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hL := i4Lcoef_abs_le hd hm0 hm1
  have hb2 : (0 : ℝ) ≤ (b : ℝ) / 2 := by positivity
  set L0 : ℝ := (b : ℝ) * ((d : ℝ) + 1) + 2 with hL0def
  have hL0_nn : 0 ≤ L0 := by rw [hL0def]; positivity
  set φ : Fin d → ℝ := fun c => -((b : ℝ) / 2) * i4Lcoef d mval * Y c - K * Y c ^ 2
  set μφ : ℝ := (d : ℝ)⁻¹ * ∑ c : Fin d, φ c
  have hsum_sq : (d : ℝ)⁻¹ * ∑ c : Fin d, Y c ^ 2 = mY ^ 2 + VY := by
    dsimp only [VY]
    have e : ∑ c : Fin d, (Y c - mY) ^ 2 = (∑ c : Fin d, Y c ^ 2) - 2 * mY * (∑ c : Fin d, Y c) +
        (d : ℝ) * mY ^ 2 := by
      have : ∀ c : Fin d, (Y c - mY) ^ 2 = Y c ^ 2 - 2 * mY * Y c + mY ^ 2 := fun c => by ring
      simp_rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [e]
    have hsm : ∑ c : Fin d, Y c = (d : ℝ) * mY := by dsimp only [mY]; field_simp [hd0.ne']
    rw [hsm]; field_simp [hd0.ne']; ring
  have hμφ_eq : μφ = -((b : ℝ) / 2) * i4Lcoef d mval * mY - K * (mY ^ 2 + VY) := by
    dsimp only [μφ, φ]
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
    have e1 : (d : ℝ)⁻¹ * (-((b : ℝ) / 2) * i4Lcoef d mval * ∑ c : Fin d, Y c -
        K * ∑ c : Fin d, Y c ^ 2) =
        -((b : ℝ) / 2) * i4Lcoef d mval * ((d : ℝ)⁻¹ * ∑ c : Fin d, Y c) -
          K * ((d : ℝ)⁻¹ * ∑ c : Fin d, Y c ^ 2) := by ring
    rw [e1, hsum_sq]
  set φm : ℝ := -((b : ℝ) / 2) * i4Lcoef d mval * mY - K * mY ^ 2
  have hKmY : K * |mY| ≤ 1 := by
    dsimp only [mY]
    rw [abs_mul, abs_of_pos (inv_pos.2 hd0)]
    calc K * ((d : ℝ)⁻¹ * |∑ c : Fin d, Y c|)
        ≤ K * ((d : ℝ)⁻¹ * ∑ c : Fin d, |Y c|) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _)
            (inv_pos.2 hd0).le) hK
      _ = (d : ℝ)⁻¹ * ∑ c : Fin d, K * |Y c| := by rw [← Finset.mul_sum]; ring
      _ ≤ (d : ℝ)⁻¹ * ∑ _c : Fin d, (1 : ℝ) :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun c _ => hKY c) (inv_pos.2 hd0).le
      _ = 1 := by simp [inv_mul_cancel₀ hd0.ne']
  have hlip_c : ∀ c : Fin d, |φ c - φm| ≤ L0 * |Y c - mY| := by
    intro c
    have e : φ c - φm = (-((b : ℝ) / 2) * i4Lcoef d mval - K * (Y c + mY)) * (Y c - mY) := by
      dsimp only [φ, φm]; ring
    rw [e, abs_mul]
    have h1 : |-((b : ℝ) / 2) * i4Lcoef d mval| ≤ (b : ℝ) * ((d : ℝ) + 1) := by
      rw [abs_mul, abs_neg, abs_of_nonneg hb2]
      have := mul_le_mul_of_nonneg_left hL hb2
      linarith
    have h2 : |K * (Y c + mY)| ≤ 2 := by
      rw [abs_mul, abs_of_nonneg hK]
      have := mul_le_mul_of_nonneg_left (abs_add_le (Y c) mY) hK
      linarith only [this, hKY c, hKmY]
    have h3 : |-((b : ℝ) / 2) * i4Lcoef d mval - K * (Y c + mY)| ≤ L0 :=
      (abs_sub _ _).trans (by rw [hL0def]; linarith only [h1, h2])
    exact mul_le_mul_of_nonneg_right h3 (abs_nonneg _)
  have hmaxY : ∃ M : ℝ, (∀ c : Fin d, |Y c| ≤ M) ∧ K * M ≤ 1 ∧ L0 * (2 * M) + 4 * M ≤ 1 := by
    have hne : (univ : Finset (Fin d)).Nonempty := ⟨⟨0, by omega⟩, mem_univ _⟩
    obtain ⟨c0, _, hc0⟩ := Finset.exists_max_image univ (fun c : Fin d => |Y c|) hne
    exact ⟨|Y c0|, fun c => hc0 c (mem_univ c), hKY c0, hY c0⟩
  obtain ⟨M, hM_ge, hKM, hM1⟩ := hmaxY
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM_ge ⟨0, by omega⟩)
  have hmY_M : |mY| ≤ M := by
    dsimp only [mY]
    rw [abs_mul, abs_of_pos (inv_pos.2 hd0)]
    calc (d : ℝ)⁻¹ * |∑ c : Fin d, Y c| ≤ (d : ℝ)⁻¹ * ∑ c : Fin d, |Y c| :=
          mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (inv_pos.2 hd0).le
      _ ≤ (d : ℝ)⁻¹ * ∑ _c : Fin d, M :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun c _ => hM_ge c) (inv_pos.2 hd0).le
      _ = M := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp [hd0.ne']
  have hKVY : K * VY ≤ 4 * M := by
    have hVY_le : VY ≤ 4 * M ^ 2 := by
      dsimp only [VY]
      calc (d : ℝ)⁻¹ * ∑ c : Fin d, (Y c - mY) ^ 2
          ≤ (d : ℝ)⁻¹ * ∑ _c : Fin d, (2 * M) ^ 2 := mul_le_mul_of_nonneg_left (sum_le_sum fun c _ => by
              rw [← sq_abs]
              have h1 : |Y c - mY| ≤ 2 * M := (abs_sub _ _).trans (by linarith [hM_ge c, hmY_M])
              exact pow_le_pow_left₀ (abs_nonneg _) h1 2) (inv_pos.2 hd0).le
        _ = 4 * M ^ 2 := by
            rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp [hd0.ne']; ring
    calc K * VY ≤ K * (4 * M ^ 2) := mul_le_mul_of_nonneg_left hVY_le hK
      _ = 4 * (K * M) * M := by ring
      _ ≤ 4 * 1 * M := by nlinarith only [hKM, hM0]
      _ = 4 * M := by ring
  have hΔ_le1 : ∀ c : Fin d, |φ c - μφ| ≤ 1 := fun c => by
    have e : φ c - μφ = (φ c - φm) + K * VY := by rw [hμφ_eq]; dsimp only [φm]; ring
    rw [e]
    have h1 : |φ c - φm| ≤ L0 * (2 * M) :=
      (hlip_c c).trans (mul_le_mul_of_nonneg_left
        ((abs_sub _ _).trans (by linarith [hM_ge c, hmY_M])) hL0_nn)
    have h2 : |K * VY| = K * VY :=
      abs_of_nonneg (mul_nonneg hK (mul_nonneg (inv_pos.2 hd0).le (sum_nonneg fun _ _ => sq_nonneg _)))
    exact (abs_add_le _ _).trans (by linarith only [h1, h2, hKVY, hM1])
  have hexp_avg : (d : ℝ)⁻¹ * ∑ c : Fin d, Real.exp (φ c - μφ) ≤
      1 + (d : ℝ)⁻¹ * ∑ c : Fin d, (φ c - μφ) ^ 2 := by
    have hpt : ∀ c : Fin d, Real.exp (φ c - μφ) ≤ 1 + (φ c - μφ) + (φ c - μφ) ^ 2 := fun c => by
      have := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (hΔ_le1 c))).2
      linarith only [this]
    have hsum0 : ∑ c : Fin d, (φ c - μφ) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      dsimp only [μφ]; field_simp [hd0.ne']; ring
    calc (d : ℝ)⁻¹ * ∑ c : Fin d, Real.exp (φ c - μφ)
        ≤ (d : ℝ)⁻¹ * ∑ c : Fin d, (1 + (φ c - μφ) + (φ c - μφ) ^ 2) :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun c _ => hpt c) (inv_pos.2 hd0).le
      _ = (d : ℝ)⁻¹ * ((d : ℝ) + (∑ c : Fin d, (φ c - μφ)) + ∑ c : Fin d, (φ c - μφ) ^ 2) := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, card_univ, Fintype.card_fin,
            nsmul_eq_mul, mul_one]
      _ = 1 + (d : ℝ)⁻¹ * ∑ c : Fin d, (φ c - μφ) ^ 2 := by
          rw [hsum0, add_zero, mul_add, inv_mul_cancel₀ hd0.ne']
  have hvar_min : (d : ℝ)⁻¹ * ∑ c : Fin d, (φ c - μφ) ^ 2 ≤ L0 ^ 2 * VY := by
    have hmin : ∑ c : Fin d, (φ c - μφ) ^ 2 ≤ ∑ c : Fin d, (φ c - φm) ^ 2 := by
      have e : ∑ c : Fin d, (φ c - φm) ^ 2 = (∑ c : Fin d, (φ c - μφ) ^ 2) +
          2 * (μφ - φm) * (∑ c : Fin d, (φ c - μφ)) + (d : ℝ) * (μφ - φm) ^ 2 := by
        have : ∀ c : Fin d, (φ c - φm) ^ 2 =
            (φ c - μφ) ^ 2 + 2 * (μφ - φm) * (φ c - μφ) + (μφ - φm) ^ 2 := fun c => by ring
        simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, card_univ,
          Fintype.card_fin, nsmul_eq_mul]
      have hsum0 : ∑ c : Fin d, (φ c - μφ) = 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        dsimp only [μφ]; field_simp [hd0.ne']; ring
      rw [e, hsum0, mul_zero, add_zero]
      linarith [mul_nonneg hd0.le (sq_nonneg (μφ - φm))]
    calc (d : ℝ)⁻¹ * ∑ c : Fin d, (φ c - μφ) ^ 2
        ≤ (d : ℝ)⁻¹ * ∑ c : Fin d, (φ c - φm) ^ 2 :=
          mul_le_mul_of_nonneg_left hmin (inv_pos.2 hd0).le
      _ ≤ (d : ℝ)⁻¹ * ∑ c : Fin d, (L0 * |Y c - mY|) ^ 2 :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun c _ => by
            rw [← sq_abs (φ c - φm)]; exact pow_le_pow_left₀ (abs_nonneg _) (hlip_c c) 2)
            (inv_pos.2 hd0).le
      _ = L0 ^ 2 * VY := by
          dsimp only [VY]
          simp_rw [mul_pow, sq_abs, ← Finset.mul_sum]; ring
  have hfactor : (d : ℝ)⁻¹ * ∑ c : Fin d, nT d b mval K (Y c) =
      Real.exp μφ * ((d : ℝ)⁻¹ * ∑ c : Fin d, Real.exp (φ c - μφ)) := by
    calc (d : ℝ)⁻¹ * ∑ c : Fin d, nT d b mval K (Y c)
        = (d : ℝ)⁻¹ * ∑ c : Fin d, (Real.exp μφ * Real.exp (φ c - μφ)) := by
            congr 1; refine sum_congr rfl fun c _ => ?_
            unfold nT; rw [← Real.exp_add]; congr 1; dsimp only [φ]; ring
      _ = Real.exp μφ * ((d : ℝ)⁻¹ * ∑ c : Fin d, Real.exp (φ c - μφ)) := by
            rw [← Finset.mul_sum]; ring
  rw [hfactor]
  calc Real.exp μφ * ((d : ℝ)⁻¹ * ∑ c : Fin d, Real.exp (φ c - μφ))
      ≤ Real.exp μφ * (1 + L0 ^ 2 * VY) :=
        mul_le_mul_of_nonneg_left (hexp_avg.trans (by linarith only [hvar_min])) (Real.exp_pos _).le
    _ ≤ Real.exp μφ * Real.exp (L0 ^ 2 * VY) :=
        mul_le_mul_of_nonneg_left (by linarith only [Real.add_one_le_exp (L0 ^ 2 * VY)])
          (Real.exp_pos _).le
    _ = Real.exp (-((b : ℝ) / 2) * i4Lcoef d mval * mY - K * mY ^ 2 - (K - L0 ^ 2) * VY) := by
        rw [← Real.exp_add, hμφ_eq]; congr 1; ring

/-- The weights of one departure `(ℓ, l, εnew)` sum to one. -/
private lemma step_weights_sum (hd : 2 ≤ d) {m : ℕ} (Qd : Quadrature d m) :
    ∑ ℓ : Letter d, ∑ l : Fin m, ∑ _εnew : Fin d → Bool,
      mass d 1 * Qd.post (ℓ.2 : ℕ) l * ((2 : ℝ)⁻¹) ^ d = 1 := by
  have h1 : ∀ (ℓ : Letter d) (l : Fin m),
      ∑ _εnew : Fin d → Bool, mass d 1 * Qd.post (ℓ.2 : ℕ) l * ((2 : ℝ)⁻¹) ^ d =
      mass d 1 * Qd.post (ℓ.2 : ℕ) l := fun ℓ l => by
    rw [Finset.sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      nsmul_eq_mul]
    have h2p : ((2 ^ d : ℕ) : ℝ) * ((2 : ℝ)⁻¹) ^ d = 1 := by push_cast; rw [← mul_pow]; norm_num
    calc ((2 ^ d : ℕ) : ℝ) * (mass d 1 * Qd.post (ℓ.2 : ℕ) l * ((2 : ℝ)⁻¹) ^ d)
        = (mass d 1 * Qd.post (ℓ.2 : ℕ) l) * (((2 ^ d : ℕ) : ℝ) * ((2 : ℝ)⁻¹) ^ d) := by ring
      _ = mass d 1 * Qd.post (ℓ.2 : ℕ) l := by rw [h2p, mul_one]
  simp_rw [h1, ← Finset.mul_sum]
  have h2 : ∀ ℓ : Letter d, ∑ l : Fin m, Qd.post (ℓ.2 : ℕ) l = 1 := fun ℓ =>
    Qd.post_sum (by omega) (by have := ℓ.2.isLt; omega)
  simp_rw [h2]
  rw [Finset.sum_const, card_univ, nsmul_eq_mul, mul_one]
  have hcard : Fintype.card (Letter d) = d.factorial * d := by
    unfold Letter; rw [Fintype.card_prod, Fintype.card_perm, Fintype.card_fin]
  rw [hcard]; unfold mass; rw [pow_one]; push_cast
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hne : (d.factorial : ℝ) * (d : ℝ) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero d)) hd0.ne'
  field_simp [hne]

/-- Exceptional-row crude one-step bound for `i4L^b * T_b` (template `i4_one_step_exc`, `3 ↦ b`). -/
private lemma n_one_step_exc (hd : 2 ≤ d) (b : ℕ) {K : ℝ} (hK : 0 ≤ K)
    {V : Type} [Fintype V] [DecidableEq V] (P : DirectedProblem V d)
    {m t : ℕ} (Qd : Quadrature d m) (x y τ : ℝ)
    (hm0 : 0 ≤ i4m d x) (hm1 : i4m d x ≤ 1)
    (w : Word d t) (ρ : Fin t → Fin m) (ε : Fin t → Fin d → Bool)
    {bs : BareState V} (hbs : P.bareRun w = some bs)
    (hlab_w : ∀ k s, 0 ≤ i4StepLab Qd x y τ w ρ ε k s ∧ i4StepLab Qd x y τ w ρ ε k s ≤ 1)
    (hu_all : ∀ (c : Fin d) (l : Fin m) (M εnew : Fin d → Bool) (s : Fin d),
      0 ≤ i4m d x + stepXi Qd x y τ c l M εnew s ∧ i4m d x + stepXi Qd x y τ c l M εnew s ≤ 1) :
    let C_exc : ℝ := (b : ℝ) * ((d : ℝ) + 1) * Real.log ((qd d)⁻¹) +
        2 * ((b : ℝ) * ((d : ℝ) + 1) * am_A0 d + K * am_A0 d ^ 2)
    ∑ ℓ : Letter d, ∑ l : Fin m, ∑ εnew : Fin d → Bool,
      mass d 1 * Qd.post (ℓ.2 : ℕ) l * ((2 : ℝ)⁻¹) ^ d *
        (i4L P Qd x y τ (ext w ℓ) (Fin.cons l ρ) (Fin.snoc ε εnew) ^ b *
          nT d b (i4m d x) K (i4Ang P Qd x y τ (ext w ℓ) (Fin.cons l ρ) (Fin.snoc ε εnew))) ≤
      (i4L P Qd x y τ w ρ ε ^ b * nT d b (i4m d x) K (i4Ang P Qd x y τ w ρ ε)) *
        Real.exp C_exc := by
  intro C_exc
  have hq := qd_pos hd
  have hpt : ∀ (ℓ : Letter d) (l : Fin m) (εnew : Fin d → Bool),
      i4L P Qd x y τ (ext w ℓ) (Fin.cons l ρ) (Fin.snoc ε εnew) ^ b *
        nT d b (i4m d x) K (i4Ang P Qd x y τ (ext w ℓ) (Fin.cons l ρ) (Fin.snoc ε εnew)) ≤
      (i4L P Qd x y τ w ρ ε ^ b * nT d b (i4m d x) K (i4Ang P Qd x y τ w ρ ε)) *
        Real.exp C_exc := by
    intro ℓ l εnew
    have hlab_ext : ∀ k s, 0 ≤ i4StepLab Qd x y τ (ext w ℓ) (Fin.cons l ρ) (Fin.snoc ε εnew) k s ∧
        i4StepLab Qd x y τ (ext w ℓ) (Fin.cons l ρ) (Fin.snoc ε εnew) k s ≤ 1 := by
      intro k s; refine Fin.lastCases ?_ (fun k' => ?_) k
      · rw [i4StepLab_last]; exact hu_all _ _ _ _ _
      · rw [i4StepLab_castSucc]; exact hlab_w k' s
    have hL_le := i4L_step_le_global P hd Qd x y τ w ℓ ρ l ε εnew hlab_ext hbs
    have hL_nn := i4L_nonneg P hd Qd x y τ (ext w ℓ) (Fin.cons l ρ) (Fin.snoc ε εnew) hlab_ext
    have hLb : i4L P Qd x y τ (ext w ℓ) (Fin.cons l ρ) (Fin.snoc ε εnew) ^ b ≤
        ((qd d)⁻¹ ^ (d + 1)) ^ b * i4L P Qd x y τ w ρ ε ^ b := by
      rw [← mul_pow]; exact pow_le_pow_left₀ hL_nn hL_le b
    have hT1 := (nT_bounds hd b hm0 hm1 hK
      (i4Ang_abs_le P hd Qd x y τ (ext w ℓ) (Fin.cons l ρ) (Fin.snoc ε εnew) hlab_ext)).2
    have hT0 := (nT_bounds hd b hm0 hm1 hK (i4Ang_abs_le P hd Qd x y τ w ρ ε hlab_w)).1
    have hT_rat : nT d b (i4m d x) K (i4Ang P Qd x y τ (ext w ℓ) (Fin.cons l ρ) (Fin.snoc ε εnew)) ≤
        nT d b (i4m d x) K (i4Ang P Qd x y τ w ρ ε) *
          Real.exp (2 * ((b : ℝ) * ((d : ℝ) + 1) * am_A0 d + K * am_A0 d ^ 2)) := by
      set B := (b : ℝ) * ((d : ℝ) + 1) * am_A0 d + K * am_A0 d ^ 2
      calc _ ≤ Real.exp B := hT1
        _ = Real.exp (-B) * Real.exp (2 * B) := by rw [← Real.exp_add]; ring_nf
        _ ≤ nT d b (i4m d x) K (i4Ang P Qd x y τ w ρ ε) * Real.exp (2 * B) :=
            mul_le_mul_of_nonneg_right hT0 (Real.exp_pos _).le
    have hqb_eq : ((qd d)⁻¹ ^ (d + 1)) ^ b =
        Real.exp ((b : ℝ) * ((d : ℝ) + 1) * Real.log ((qd d)⁻¹)) := by
      rw [← pow_mul, ← Real.exp_log (pow_pos (inv_pos.2 hq) _), Real.log_pow]
      congr 1; push_cast; ring
    rw [hqb_eq] at hLb
    have hL_nn0 := i4L_nonneg P hd Qd x y τ w ρ ε hlab_w
    have hmul := mul_le_mul hLb hT_rat (by unfold nT; exact (Real.exp_pos _).le)
      (mul_nonneg (Real.exp_pos _).le (pow_nonneg hL_nn0 b))
    calc _ ≤ _ := hmul
      _ = (i4L P Qd x y τ w ρ ε ^ b * nT d b (i4m d x) K (i4Ang P Qd x y τ w ρ ε)) *
            Real.exp C_exc := by
          dsimp only [C_exc]; rw [Real.exp_add]; ring
  calc ∑ ℓ : Letter d, ∑ l : Fin m, ∑ εnew : Fin d → Bool,
        mass d 1 * Qd.post (ℓ.2 : ℕ) l * ((2 : ℝ)⁻¹) ^ d *
          (i4L P Qd x y τ (ext w ℓ) (Fin.cons l ρ) (Fin.snoc ε εnew) ^ b *
            nT d b (i4m d x) K (i4Ang P Qd x y τ (ext w ℓ) (Fin.cons l ρ) (Fin.snoc ε εnew)))
      ≤ ∑ ℓ : Letter d, ∑ l : Fin m, ∑ _εnew : Fin d → Bool,
          mass d 1 * Qd.post (ℓ.2 : ℕ) l * ((2 : ℝ)⁻¹) ^ d *
            ((i4L P Qd x y τ w ρ ε ^ b * nT d b (i4m d x) K (i4Ang P Qd x y τ w ρ ε)) *
              Real.exp C_exc) :=
        sum_le_sum fun ℓ _ => sum_le_sum fun l _ => sum_le_sum fun εnew _ =>
          mul_le_mul_of_nonneg_left (hpt ℓ l εnew)
            (mul_nonneg (mul_nonneg (by unfold mass; positivity) (Qd.post_nonneg _ _)) (by positivity))
    _ = (∑ ℓ : Letter d, ∑ l : Fin m, ∑ _εnew : Fin d → Bool,
          mass d 1 * Qd.post (ℓ.2 : ℕ) l * ((2 : ℝ)⁻¹) ^ d) *
          ((i4L P Qd x y τ w ρ ε ^ b * nT d b (i4m d x) K (i4Ang P Qd x y τ w ρ ε)) *
            Real.exp C_exc) := by
        rw [Finset.sum_mul]; refine sum_congr rfl fun ℓ _ => ?_
        rw [Finset.sum_mul]; refine sum_congr rfl fun l _ => ?_
        rw [Finset.sum_mul]
    _ = (i4L P Qd x y τ w ρ ε ^ b * nT d b (i4m d x) K (i4Ang P Qd x y τ w ρ ε)) *
          Real.exp C_exc := by rw [step_weights_sum hd Qd, one_mul]

end Compensator

section OrdStep

/-- Ordinary-row supermartingale step bound for `i4L^b * T_b` (template `i4_one_step_ord`,
`3 ↦ b`; the criterion `(I3)` and the noise moment are hypotheses at the exponent `b`). -/
private lemma n_one_step_ord (hd : 2 ≤ d) (b : ℕ) (hb : 3 ≤ b)
    {C_mean C_Vn C_Mn C_aB C_a' C_rat K δ_small : ℝ}
    (hC_mean : 0 ≤ C_mean) (hC_Mn : 0 ≤ C_Mn) (hK_pos : 0 < K)
    (hK_def : K = (b : ℝ) * C_mean + C_Vn + ((b : ℝ) * ((d : ℝ) + 1) + 2) ^ 2 +
        ((b : ℝ) * ((d : ℝ) + 1) + 2) * ((d : ℝ) / 2) + 1)
    (hδ2 : δ_small ≤ 1 / K)
    (hδ3 : δ_small ≤ 1 / (2 * ((b : ℝ) * ((d : ℝ) + 1) + 2) + 4))
    (hδ4 : δ_small ≤ (i4c1 d ^ 2 / 8) / ((b : ℝ) * C_mean + C_Mn +
        ((b : ℝ) * ((d : ℝ) + 1) + 2) * ((d : ℝ) * (2 + 3 * (d : ℝ) + 3 * (d : ℝ) ^ 2) / 6) + 1))
    {V : Type} [Fintype V] [DecidableEq V] (P : DirectedProblem V d)
    {m t : ℕ} (Qd : Quadrature d m) (x y τ : ℝ)
    (hm0 : 0 ≤ i4m d x) (hm1 : i4m d x ≤ 1)
    (hcrit : 1 / 6 ≤ i4Q d (i4m d x) + i4B d x y τ - (b : ℝ) * i4V0 d x y τ)
    (w : Word d t) (ρ : Fin t → Fin m) (ε : Fin t → Fin d → Bool)
    {bs : BareState V} (hbs : P.bareRun w = some bs)
    (hlab_w : ∀ k s, 0 ≤ i4StepLab Qd x y τ w ρ ε k s ∧ i4StepLab Qd x y τ w ρ ε k s ≤ 1)
    (hu_all : ∀ (c : Fin d) (l : Fin m) (M εnew : Fin d → Bool) (s : Fin d),
      0 ≤ i4m d x + stepXi Qd x y τ c l M εnew s ∧ i4m d x + stepXi Qd x y τ c l M εnew s ≤ 1)
    (Y : Fin d → ℝ)
    (ha_δ : |i4Ang P Qd x y τ w ρ ε| ≤ δ_small)
    (hY_δ : ∀ s : Fin d, |Y s| ≤ δ_small)
    (ha_pert : |i4Ang P Qd x y τ w ρ ε + (d : ℝ)⁻¹ * ∑ s : Fin d, Y s| ≤
      C_aB * SCClkSib.sibB P t w +
        (d : ℝ) / 2 * ((d : ℝ)⁻¹ * ∑ s : Fin d, (Y s - (d : ℝ)⁻¹ * ∑ r : Fin d, Y r) ^ 2) +
        (d : ℝ) * (2 + 3 * (d : ℝ) + 3 * (d : ℝ) ^ 2) / 6 * |(d : ℝ)⁻¹ * ∑ s : Fin d, Y s| ^ 3)
    (hRm_pos : 0 < i4Rmean d (i4m d x) Y)
    (hRm_log : |Real.log (i4Rmean d (i4m d x) Y) -
        (i4Lcoef d (i4m d x) * ((d : ℝ)⁻¹ * ∑ s : Fin d, Y s) -
          (i4c1 d ^ 2 / 2) * i4Q d (i4m d x) * ((d : ℝ)⁻¹ * ∑ s : Fin d, Y s) ^ 2)| ≤
      C_mean * (((d : ℝ)⁻¹ * ∑ s : Fin d, (Y s - (d : ℝ)⁻¹ * ∑ r : Fin d, Y r) ^ 2) +
        |(d : ℝ)⁻¹ * ∑ s : Fin d, Y s| ^ 3))
    (hNoise_Y : ∀ c : Fin d,
      ∑ l : Fin m, ∑ M : Fin d → Bool, ∑ εnew : Fin d → Bool,
        stepNoiseW Qd c l M εnew *
          ∏ s : Fin d, (1 - stepXi Qd x y τ c l M εnew s * i4Alpha d (i4m d x) (Y s)) ^ b ≤
      Real.exp (((b : ℝ) * i4c1 d ^ 2 / 2) * ((b : ℝ) * i4V0 d x y τ - i4B d x y τ) *
          ((d : ℝ)⁻¹ * ∑ s : Fin d, Y s) ^ 2 +
        (i4c1 d ^ 2 / 8) * ((d : ℝ)⁻¹ * ∑ s : Fin d, Y s) ^ 2 +
        C_Vn * ((d : ℝ)⁻¹ * ∑ s : Fin d, (Y s - (d : ℝ)⁻¹ * ∑ r : Fin d, Y r) ^ 2) +
        C_Mn * |(d : ℝ)⁻¹ * ∑ s : Fin d, Y s| ^ 3))
    (hstep_all : ∀ (ℓ : Letter d) (l : Fin m) (εnew : Fin d → Bool),
      |i4Ang P Qd x y τ (ext w ℓ) (Fin.cons l ρ) (Fin.snoc ε εnew) - Y (ℓ.1 ℓ.2)| ≤
        C_a' * SCClkSib.sibB P t w ∧
      i4L P Qd x y τ (ext w ℓ) (Fin.cons l ρ) (Fin.snoc ε εnew) ≤
        i4L P Qd x y τ w ρ ε * i4Rmean d (i4m d x) Y *
          (∏ s : Fin d, (1 - stepXi Qd x y τ (ℓ.1 ℓ.2) l
            (fun r => decide (ℓ.1.symm r < ℓ.2)) εnew s * i4Alpha d (i4m d x) (Y s))) *
          Real.exp (C_rat * SCClkSib.sibB P t w)) :
    let L0 : ℝ := (b : ℝ) * ((d : ℝ) + 1) + 2
    let C_TK : ℝ := ((b : ℝ) * ((d : ℝ) + 1) + K * am_A0 d + 1) * C_a'
    let C_B : ℝ := (b : ℝ) * C_rat + C_TK + L0 * C_aB
    ∑ ℓ : Letter d, ∑ l : Fin m, ∑ εnew : Fin d → Bool,
      mass d 1 * Qd.post (ℓ.2 : ℕ) l * ((2 : ℝ)⁻¹) ^ d *
        (i4L P Qd x y τ (ext w ℓ) (Fin.cons l ρ) (Fin.snoc ε εnew) ^ b *
          nT d b (i4m d x) K (i4Ang P Qd x y τ (ext w ℓ) (Fin.cons l ρ) (Fin.snoc ε εnew))) ≤
      (i4L P Qd x y τ w ρ ε ^ b * nT d b (i4m d x) K (i4Ang P Qd x y τ w ρ ε)) *
        Real.exp (C_B * SCClkSib.sibB P t w) := by
  intro L0 C_TK C_B
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hbR : (3 : ℝ) ≤ b := by exact_mod_cast hb
  have hb2 : (0 : ℝ) ≤ (b : ℝ) / 2 := by positivity
  have hA0 : 0 ≤ am_A0 d := (cs_A0_pos hd).le
  have hL0_pos : 0 < L0 := by dsimp only [L0]; positivity
  have hLpos := i4L_pos P hd Qd x y τ w ρ ε hlab_w (by simp [hbs])
  set C_F : ℝ := (d : ℝ) * (2 + 3 * (d : ℝ) + 3 * (d : ℝ) ^ 2) / 6
  set C_cub : ℝ := (b : ℝ) * C_mean + C_Mn + L0 * C_F
  have hCF_nn : 0 ≤ C_F := by dsimp only [C_F]; positivity
  have hCcub_nn : 0 ≤ C_cub := by dsimp only [C_cub]; positivity
  set mY := (d : ℝ)⁻¹ * ∑ s : Fin d, Y s
  set VY := (d : ℝ)⁻¹ * ∑ s : Fin d, (Y s - mY) ^ 2
  have hmY_δ : |mY| ≤ δ_small := by
    dsimp only [mY]; rw [abs_mul, abs_of_pos (inv_pos.2 hd0)]
    calc (d : ℝ)⁻¹ * |∑ s : Fin d, Y s| ≤ (d : ℝ)⁻¹ * ∑ s : Fin d, |Y s| :=
          mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (inv_pos.2 hd0).le
      _ ≤ (d : ℝ)⁻¹ * ∑ _s : Fin d, δ_small :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun s _ => hY_δ s) (inv_pos.2 hd0).le
      _ = δ_small := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp [hd0.ne']
  have hVY_nn : 0 ≤ VY := mul_nonneg (inv_pos.2 hd0).le (sum_nonneg fun _ _ => sq_nonneg _)
  have hKY : ∀ c : Fin d, K * |Y c| ≤ 1 := fun c => (le_div_iff₀' hK_pos).1 ((hY_δ c).trans hδ2)
  have hRmb : i4Rmean d (i4m d x) Y ^ b ≤
      Real.exp ((b : ℝ) * i4Lcoef d (i4m d x) * mY -
        ((b : ℝ) * i4c1 d ^ 2 / 2) * i4Q d (i4m d x) * mY ^ 2 +
        (b : ℝ) * C_mean * (VY + |mY| ^ 3)) := by
    have h1 : i4Rmean d (i4m d x) Y ^ b = Real.exp ((b : ℝ) * Real.log (i4Rmean d (i4m d x) Y)) := by
      rw [Real.exp_nat_mul, Real.exp_log hRm_pos]
    have h2 := mul_le_mul_of_nonneg_left (abs_le.1 hRm_log).2 (Nat.cast_nonneg b : (0 : ℝ) ≤ b)
    rw [h1]; exact Real.exp_le_exp.2 (by linarith only [h2])
  have hT_pert : ∀ (ℓ : Letter d) (l : Fin m) (εnew : Fin d → Bool),
      nT d b (i4m d x) K (i4Ang P Qd x y τ (ext w ℓ) (Fin.cons l ρ) (Fin.snoc ε εnew)) ≤
        nT d b (i4m d x) K (Y (ℓ.1 ℓ.2)) * Real.exp (C_TK * SCClkSib.sibB P t w) := by
    intro ℓ l εnew
    have hlab_ext : ∀ k s, 0 ≤ i4StepLab Qd x y τ (ext w ℓ) (Fin.cons l ρ) (Fin.snoc ε εnew) k s ∧
        i4StepLab Qd x y τ (ext w ℓ) (Fin.cons l ρ) (Fin.snoc ε εnew) k s ≤ 1 := by
      intro k s; refine Fin.lastCases ?_ (fun k' => ?_) k
      · rw [i4StepLab_last]; exact hu_all _ _ _ _ _
      · rw [i4StepLab_castSucc]; exact hlab_w k' s
    have ha'_abs := i4Ang_abs_le P hd Qd x y τ (ext w ℓ) (Fin.cons l ρ) (Fin.snoc ε εnew) hlab_ext
    have ha'_diff := (hstep_all ℓ l εnew).1
    set a' := i4Ang P Qd x y τ (ext w ℓ) (Fin.cons l ρ) (Fin.snoc ε εnew)
    set yc := Y (ℓ.1 ℓ.2)
    unfold nT; rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have ediff : (-((b : ℝ) / 2) * i4Lcoef d (i4m d x) * a' - K * a' ^ 2) -
        (-((b : ℝ) / 2) * i4Lcoef d (i4m d x) * yc - K * yc ^ 2) =
        (-((b : ℝ) / 2) * i4Lcoef d (i4m d x) - K * (a' + yc)) * (a' - yc) := by ring
    have hL := i4Lcoef_abs_le hd hm0 hm1
    have hfac : |-((b : ℝ) / 2) * i4Lcoef d (i4m d x) - K * (a' + yc)| ≤
        (b : ℝ) * ((d : ℝ) + 1) + K * am_A0 d + 1 := by
      have h1 : |-((b : ℝ) / 2) * i4Lcoef d (i4m d x)| ≤ (b : ℝ) * ((d : ℝ) + 1) := by
        rw [abs_mul, abs_neg, abs_of_nonneg hb2]
        have := mul_le_mul_of_nonneg_left hL hb2
        linarith only [this]
      have h2 : |K * (a' + yc)| ≤ K * am_A0 d + 1 := by
        rw [abs_mul, abs_of_nonneg hK_pos.le]
        have htri := mul_le_mul_of_nonneg_left (abs_add_le a' yc) hK_pos.le
        have hka' := mul_le_mul_of_nonneg_left ha'_abs hK_pos.le
        have hkyc := hKY (ℓ.1 ℓ.2)
        linarith only [htri, hka', hkyc]
      exact (abs_sub _ _).trans (by linarith only [h1, h2])
    have hab : |(-((b : ℝ) / 2) * i4Lcoef d (i4m d x) * a' - K * a' ^ 2) -
        (-((b : ℝ) / 2) * i4Lcoef d (i4m d x) * yc - K * yc ^ 2)| ≤ C_TK * SCClkSib.sibB P t w := by
      rw [ediff, abs_mul]
      calc _ ≤ ((b : ℝ) * ((d : ℝ) + 1) + K * am_A0 d + 1) * (C_a' * SCClkSib.sibB P t w) :=
            mul_le_mul hfac ha'_diff (abs_nonneg _) (by positivity)
        _ = C_TK * SCClkSib.sibB P t w := by dsimp only [C_TK]; ring
    linarith only [(abs_le.1 hab).2]
  have hpt_step : ∀ (ℓ : Letter d) (l : Fin m) (εnew : Fin d → Bool),
      i4L P Qd x y τ (ext w ℓ) (Fin.cons l ρ) (Fin.snoc ε εnew) ^ b *
        nT d b (i4m d x) K (i4Ang P Qd x y τ (ext w ℓ) (Fin.cons l ρ) (Fin.snoc ε εnew)) ≤
      i4L P Qd x y τ w ρ ε ^ b * i4Rmean d (i4m d x) Y ^ b *
        Real.exp (((b : ℝ) * C_rat + C_TK) * SCClkSib.sibB P t w) *
        (nT d b (i4m d x) K (Y (ℓ.1 ℓ.2)) *
          ∏ s : Fin d, (1 - stepXi Qd x y τ (ℓ.1 ℓ.2) l
            (fun r => decide (ℓ.1.symm r < ℓ.2)) εnew s * i4Alpha d (i4m d x) (Y s)) ^ b) := by
    intro ℓ l εnew
    have hlab_ext : ∀ k s, 0 ≤ i4StepLab Qd x y τ (ext w ℓ) (Fin.cons l ρ) (Fin.snoc ε εnew) k s ∧
        i4StepLab Qd x y τ (ext w ℓ) (Fin.cons l ρ) (Fin.snoc ε εnew) k s ≤ 1 := by
      intro k s; refine Fin.lastCases ?_ (fun k' => ?_) k
      · rw [i4StepLab_last]; exact hu_all _ _ _ _ _
      · rw [i4StepLab_castSucc]; exact hlab_w k' s
    have hL_nn := i4L_nonneg P hd Qd x y τ (ext w ℓ) (Fin.cons l ρ) (Fin.snoc ε εnew) hlab_ext
    have hrat := (hstep_all ℓ l εnew).2
    have hLb := pow_le_pow_left₀ hL_nn hrat b
    rw [mul_pow, mul_pow, mul_pow, ← Finset.prod_pow, ← Real.exp_nat_mul] at hLb
    have hT := hT_pert ℓ l εnew
    have hmul := mul_le_mul hLb hT (by unfold nT; exact (Real.exp_pos _).le)
      (le_trans (pow_nonneg hL_nn b) hLb)
    calc _ ≤ _ := hmul
      _ = _ := by
          have he : Real.exp ((b : ℝ) * (C_rat * SCClkSib.sibB P t w)) *
              Real.exp (C_TK * SCClkSib.sibB P t w) =
              Real.exp (((b : ℝ) * C_rat + C_TK) * SCClkSib.sibB P t w) := by
            rw [← Real.exp_add]; congr 1; ring
          calc _ = i4L P Qd x y τ w ρ ε ^ b * i4Rmean d (i4m d x) Y ^ b *
                  (Real.exp ((b : ℝ) * (C_rat * SCClkSib.sibB P t w)) *
                    Real.exp (C_TK * SCClkSib.sibB P t w)) *
                  (nT d b (i4m d x) K (Y (ℓ.1 ℓ.2)) *
                    ∏ s : Fin d, (1 - stepXi Qd x y τ (ℓ.1 ℓ.2) l
                      (fun r => decide (ℓ.1.symm r < ℓ.2)) εnew s *
                        i4Alpha d (i4m d x) (Y s)) ^ b) := by ring
            _ = _ := by rw [he]
  set Pre := i4L P Qd x y τ w ρ ε ^ b * i4Rmean d (i4m d x) Y ^ b *
      Real.exp (((b : ℝ) * C_rat + C_TK) * SCClkSib.sibB P t w)
  have hPre_nn : 0 ≤ Pre := by positivity
  have hsum1 : ∑ ℓ : Letter d, ∑ l : Fin m, ∑ εnew : Fin d → Bool,
      mass d 1 * Qd.post (ℓ.2 : ℕ) l * ((2 : ℝ)⁻¹) ^ d *
        (i4L P Qd x y τ (ext w ℓ) (Fin.cons l ρ) (Fin.snoc ε εnew) ^ b *
          nT d b (i4m d x) K (i4Ang P Qd x y τ (ext w ℓ) (Fin.cons l ρ) (Fin.snoc ε εnew))) ≤
      Pre * ∑ c : Fin d, (d : ℝ)⁻¹ * (nT d b (i4m d x) K (Y c) *
        ∑ l : Fin m, ∑ M : Fin d → Bool, ∑ εnew : Fin d → Bool,
          stepNoiseW Qd c l M εnew *
            ∏ s : Fin d, (1 - stepXi Qd x y τ c l M εnew s * i4Alpha d (i4m d x) (Y s)) ^ b) := by
    have hw_nn : ∀ (ℓ : Letter d) (l : Fin m),
        0 ≤ mass d 1 * Qd.post (ℓ.2 : ℕ) l * ((2 : ℝ)⁻¹) ^ d := fun ℓ l =>
      mul_nonneg (mul_nonneg (by unfold mass; positivity) (Qd.post_nonneg _ _)) (by positivity)
    have h1 := sum_le_sum fun ℓ (_ : ℓ ∈ univ) => sum_le_sum fun l (_ : l ∈ univ) =>
      sum_le_sum fun εnew (_ : εnew ∈ univ) => mul_le_mul_of_nonneg_left (hpt_step ℓ l εnew) (hw_nn ℓ l)
    refine h1.trans (le_of_eq ?_)
    let F : Fin d → Fin m → (Fin d → Bool) → ℝ := fun c l M =>
      nT d b (i4m d x) K (Y c) * ∑ εnew : Fin d → Bool, ((2 : ℝ)⁻¹) ^ d *
        ∏ s : Fin d, (1 - stepXi Qd x y τ c l M εnew s * i4Alpha d (i4m d x) (Y s)) ^ b
    have hlhs : ∑ ℓ : Letter d, ∑ l : Fin m, ∑ εnew : Fin d → Bool,
        mass d 1 * Qd.post (ℓ.2 : ℕ) l * ((2 : ℝ)⁻¹) ^ d *
          (Pre * (nT d b (i4m d x) K (Y (ℓ.1 ℓ.2)) *
            ∏ s : Fin d, (1 - stepXi Qd x y τ (ℓ.1 ℓ.2) l
              (fun r => decide (ℓ.1.symm r < ℓ.2)) εnew s * i4Alpha d (i4m d x) (Y s)) ^ b)) =
        Pre * ∑ ℓ : Letter d, ∑ l : Fin m, mass d 1 * Qd.post (ℓ.2 : ℕ) l *
          F (ℓ.1 ℓ.2) l (fun r => decide (ℓ.1.symm r < ℓ.2)) := by
      rw [Finset.mul_sum]; refine sum_congr rfl fun ℓ _ => ?_
      rw [Finset.mul_sum]; refine sum_congr rfl fun l _ => ?_
      dsimp only [F]; rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine sum_congr rfl fun εnew _ => by ring
    rw [hlhs, oneStepGen_sum Qd F]
    congr 1; refine sum_congr rfl fun c _ => ?_; congr 1
    rw [Finset.mul_sum]; refine sum_congr rfl fun l _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]; refine sum_congr rfl fun M _ => ?_
    dsimp only [F, stepNoiseW]; rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine sum_congr rfl fun εnew _ => by ring
  set NoiseExp := Real.exp (((b : ℝ) * i4c1 d ^ 2 / 2) * ((b : ℝ) * i4V0 d x y τ - i4B d x y τ) *
      mY ^ 2 + (i4c1 d ^ 2 / 8) * mY ^ 2 + C_Vn * VY + C_Mn * |mY| ^ 3)
  have hsum2 : ∑ c : Fin d, (d : ℝ)⁻¹ * (nT d b (i4m d x) K (Y c) *
      ∑ l : Fin m, ∑ M : Fin d → Bool, ∑ εnew : Fin d → Bool,
        stepNoiseW Qd c l M εnew *
          ∏ s : Fin d, (1 - stepXi Qd x y τ c l M εnew s * i4Alpha d (i4m d x) (Y s)) ^ b) ≤
      NoiseExp * ((d : ℝ)⁻¹ * ∑ c : Fin d, nT d b (i4m d x) K (Y c)) := by
    rw [mul_left_comm, Finset.mul_sum, Finset.mul_sum]
    refine sum_le_sum fun c _ => ?_
    have hT_nn : ∀ c : Fin d, 0 ≤ nT d b (i4m d x) K (Y c) := fun c => by
      unfold nT; exact (Real.exp_pos _).le
    have h1 := mul_le_mul_of_nonneg_left (hNoise_Y c) (hT_nn c)
    have h2 := mul_le_mul_of_nonneg_left h1 (inv_pos.2 hd0).le
    linarith only [h2, (show (d : ℝ)⁻¹ * (NoiseExp * nT d b (i4m d x) K (Y c)) =
      (d : ℝ)⁻¹ * (nT d b (i4m d x) K (Y c) * NoiseExp) by ring)]
  have hY_cond : ∀ c : Fin d, ((b : ℝ) * ((d : ℝ) + 1) + 2) * (2 * |Y c|) + 4 * |Y c| ≤ 1 := fun c => by
    have h2 := (le_div_iff₀ (by positivity : 0 < 2 * L0 + 4)).1 ((hY_δ c).trans hδ3)
    dsimp only [L0] at h2; linarith only [h2]
  have hTavg := nT_avg_bound hd b hm0 hm1 hK_pos.le Y hKY hY_cond
  set a := i4Ang P Qd x y τ w ρ ε
  have hKa : K * |a| ≤ 1 := (le_div_iff₀' hK_pos).1 (ha_δ.trans hδ2)
  have hKmY : K * |mY| ≤ 1 := (le_div_iff₀' hK_pos).1 (hmY_δ.trans hδ2)
  have hexp_main : ((b : ℝ) * i4Lcoef d (i4m d x) * mY -
        ((b : ℝ) * i4c1 d ^ 2 / 2) * i4Q d (i4m d x) * mY ^ 2 +
        (b : ℝ) * C_mean * (VY + |mY| ^ 3)) +
      (((b : ℝ) * i4c1 d ^ 2 / 2) * ((b : ℝ) * i4V0 d x y τ - i4B d x y τ) * mY ^ 2 +
        (i4c1 d ^ 2 / 8) * mY ^ 2 + C_Vn * VY + C_Mn * |mY| ^ 3) +
      (-((b : ℝ) / 2) * i4Lcoef d (i4m d x) * mY - K * mY ^ 2 - (K - L0 ^ 2) * VY) +
      ((b : ℝ) * C_rat + C_TK) * SCClkSib.sibB P t w ≤
      (-((b : ℝ) / 2) * i4Lcoef d (i4m d x) * a - K * a ^ 2) + C_B * SCClkSib.sibB P t w := by
    have hL := i4Lcoef_abs_le hd hm0 hm1
    have hcancel : ((b : ℝ) / 2 * i4Lcoef d (i4m d x) + K * (a - mY)) * (a + mY) ≤
        L0 * |a + mY| := by
      have h1 : |(b : ℝ) / 2 * i4Lcoef d (i4m d x)| ≤ (b : ℝ) * ((d : ℝ) + 1) := by
        rw [abs_mul, abs_of_nonneg hb2]
        have := mul_le_mul_of_nonneg_left hL hb2
        linarith only [this]
      have h2 : |K * (a - mY)| ≤ 2 := by
        rw [abs_mul, abs_of_nonneg hK_pos.le]
        have := mul_le_mul_of_nonneg_left (abs_sub a mY) hK_pos.le
        linarith only [this, hKa, hKmY]
      have h3 : |(b : ℝ) / 2 * i4Lcoef d (i4m d x) + K * (a - mY)| ≤ L0 :=
        (abs_add_le _ _).trans (by dsimp only [L0]; linarith only [h1, h2])
      exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right h3 (abs_nonneg _))
    have hL0_pert : L0 * |a + mY| ≤
        L0 * C_aB * SCClkSib.sibB P t w + L0 * ((d : ℝ) / 2) * VY + L0 * C_F * |mY| ^ 3 := by
      have h1 := mul_le_mul_of_nonneg_left ha_pert hL0_pos.le
      dsimp only [C_F, mY, VY, a] at h1 ⊢; linarith only [h1]
    have hquad : -((b : ℝ) * i4c1 d ^ 2 / 2) * i4Q d (i4m d x) * mY ^ 2 +
        ((b : ℝ) * i4c1 d ^ 2 / 2) * ((b : ℝ) * i4V0 d x y τ - i4B d x y τ) * mY ^ 2 +
        (i4c1 d ^ 2 / 8) * mY ^ 2 ≤ -(i4c1 d ^ 2 / 8) * mY ^ 2 := by
      have hX : 0 ≤ i4c1 d ^ 2 * mY ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
      have h1 := mul_le_mul_of_nonneg_right hcrit hX
      have h2 := mul_le_mul_of_nonneg_left h1 hb2
      have h3 := mul_le_mul_of_nonneg_right hbR hX
      have hq_id : (-((b : ℝ) * i4c1 d ^ 2 / 2) * i4Q d (i4m d x) * mY ^ 2 +
          ((b : ℝ) * i4c1 d ^ 2 / 2) * ((b : ℝ) * i4V0 d x y τ - i4B d x y τ) * mY ^ 2 +
          (i4c1 d ^ 2 / 8) * mY ^ 2) - (-(i4c1 d ^ 2 / 8) * mY ^ 2) =
          -((b : ℝ) / 2) * ((i4Q d (i4m d x) + i4B d x y τ - (b : ℝ) * i4V0 d x y τ) *
            (i4c1 d ^ 2 * mY ^ 2)) + (1 / 4) * (i4c1 d ^ 2 * mY ^ 2) := by ring
      nlinarith only [h2, h3, hq_id]
    have hcub : C_cub * |mY| ^ 3 ≤ (i4c1 d ^ 2 / 8) * mY ^ 2 := by
      have h1 : (C_cub + 1) * |mY| ≤ i4c1 d ^ 2 / 8 :=
        (le_div_iff₀' (by positivity)).1 (hmY_δ.trans hδ4)
      have h2 : C_cub * |mY| ≤ i4c1 d ^ 2 / 8 := by linarith only [h1, abs_nonneg mY]
      have h3 := mul_le_mul_of_nonneg_right h2 (sq_nonneg mY)
      have e3 : |mY| ^ 3 = |mY| * mY ^ 2 := by rw [pow_succ', sq_abs]
      rw [e3]; linarith only [h3]
    have hVY_term : ((b : ℝ) * C_mean + C_Vn + L0 ^ 2 + L0 * ((d : ℝ) / 2) - K) * VY ≤ 0 := by
      have eK : (b : ℝ) * C_mean + C_Vn + L0 ^ 2 + L0 * ((d : ℝ) / 2) - K = -1 := by
        rw [hK_def]; dsimp only [L0]; ring
      rw [eK]; linarith only [hVY_nn]
    have hident : (((b : ℝ) * i4Lcoef d (i4m d x) * mY -
          ((b : ℝ) * i4c1 d ^ 2 / 2) * i4Q d (i4m d x) * mY ^ 2 +
          (b : ℝ) * C_mean * (VY + |mY| ^ 3)) +
        (((b : ℝ) * i4c1 d ^ 2 / 2) * ((b : ℝ) * i4V0 d x y τ - i4B d x y τ) * mY ^ 2 +
          (i4c1 d ^ 2 / 8) * mY ^ 2 + C_Vn * VY + C_Mn * |mY| ^ 3) +
        (-((b : ℝ) / 2) * i4Lcoef d (i4m d x) * mY - K * mY ^ 2 - (K - L0 ^ 2) * VY) +
        ((b : ℝ) * C_rat + C_TK) * SCClkSib.sibB P t w) -
        ((-((b : ℝ) / 2) * i4Lcoef d (i4m d x) * a - K * a ^ 2) + C_B * SCClkSib.sibB P t w) =
        (((b : ℝ) / 2 * i4Lcoef d (i4m d x) + K * (a - mY)) * (a + mY) -
          (L0 * C_aB * SCClkSib.sibB P t w + L0 * ((d : ℝ) / 2) * VY + L0 * C_F * |mY| ^ 3)) +
        (-((b : ℝ) * i4c1 d ^ 2 / 2) * i4Q d (i4m d x) * mY ^ 2 +
          ((b : ℝ) * i4c1 d ^ 2 / 2) * ((b : ℝ) * i4V0 d x y τ - i4B d x y τ) * mY ^ 2 +
          (i4c1 d ^ 2 / 8) * mY ^ 2) +
        C_cub * |mY| ^ 3 +
        ((b : ℝ) * C_mean + C_Vn + L0 ^ 2 + L0 * ((d : ℝ) / 2) - K) * VY := by
      dsimp only [C_B, C_cub]; ring
    linarith only [hident, hcancel, hL0_pert, hquad, hcub, hVY_term]
  calc ∑ ℓ : Letter d, ∑ l : Fin m, ∑ εnew : Fin d → Bool,
        mass d 1 * Qd.post (ℓ.2 : ℕ) l * ((2 : ℝ)⁻¹) ^ d *
          (i4L P Qd x y τ (ext w ℓ) (Fin.cons l ρ) (Fin.snoc ε εnew) ^ b *
            nT d b (i4m d x) K (i4Ang P Qd x y τ (ext w ℓ) (Fin.cons l ρ) (Fin.snoc ε εnew)))
      ≤ Pre * (NoiseExp * ((d : ℝ)⁻¹ * ∑ c : Fin d, nT d b (i4m d x) K (Y c))) :=
        hsum1.trans (mul_le_mul_of_nonneg_left hsum2 hPre_nn)
    _ ≤ (i4L P Qd x y τ w ρ ε ^ b *
          Real.exp ((b : ℝ) * i4Lcoef d (i4m d x) * mY -
            ((b : ℝ) * i4c1 d ^ 2 / 2) * i4Q d (i4m d x) * mY ^ 2 +
            (b : ℝ) * C_mean * (VY + |mY| ^ 3)) *
          Real.exp (((b : ℝ) * C_rat + C_TK) * SCClkSib.sibB P t w)) *
        (NoiseExp * Real.exp (-((b : ℝ) / 2) * i4Lcoef d (i4m d x) * mY - K * mY ^ 2 -
          (K - L0 ^ 2) * VY)) := by
          refine mul_le_mul ?_ ?_ (mul_nonneg (by dsimp only [NoiseExp]; exact (Real.exp_pos _).le)
            (mul_nonneg (inv_pos.2 hd0).le
              (sum_nonneg fun _ _ => by unfold nT; exact (Real.exp_pos _).le)))
            (by positivity)
          · dsimp only [Pre]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hRmb (pow_nonneg hLpos.le b)) (Real.exp_pos _).le
          · exact mul_le_mul_of_nonneg_left hTavg (Real.exp_pos _).le
    _ = i4L P Qd x y τ w ρ ε ^ b *
          Real.exp (((b : ℝ) * i4Lcoef d (i4m d x) * mY -
              ((b : ℝ) * i4c1 d ^ 2 / 2) * i4Q d (i4m d x) * mY ^ 2 +
              (b : ℝ) * C_mean * (VY + |mY| ^ 3)) +
            (((b : ℝ) * i4c1 d ^ 2 / 2) * ((b : ℝ) * i4V0 d x y τ - i4B d x y τ) * mY ^ 2 +
              (i4c1 d ^ 2 / 8) * mY ^ 2 + C_Vn * VY + C_Mn * |mY| ^ 3) +
            (-((b : ℝ) / 2) * i4Lcoef d (i4m d x) * mY - K * mY ^ 2 - (K - L0 ^ 2) * VY) +
            ((b : ℝ) * C_rat + C_TK) * SCClkSib.sibB P t w) := by
          dsimp only [NoiseExp]
          rw [mul_assoc (i4L P Qd x y τ w ρ ε ^ b), mul_assoc (i4L P Qd x y τ w ρ ε ^ b)]
          congr 1
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    _ ≤ i4L P Qd x y τ w ρ ε ^ b *
          Real.exp ((-((b : ℝ) / 2) * i4Lcoef d (i4m d x) * a - K * a ^ 2) +
            C_B * SCClkSib.sibB P t w) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hexp_main) (pow_nonneg hLpos.le b)
    _ = (i4L P Qd x y τ w ρ ε ^ b * nT d b (i4m d x) K a) * Real.exp (C_B * SCClkSib.sibB P t w) := by
        unfold nT; rw [Real.exp_add]; ring

end OrdStep

section Iteration

/-- **One-step compensated supermartingale inequality at the neutral point** (template
`i4_one_step_bound` at `x = y = τ = 0`, exponent `b ≥ 3`; `interpolation.md:85–87`). At the neutral
point the noise factor `∏ (1 - ξ_s α_s)^b` is identically `1`, so no noise moment is needed. -/
private lemma n_one_step_bound (hd : 2 ≤ d) (b : ℕ) (hb : 3 ≤ b) :
    ∃ (K : ℝ) (r_step : ℕ) (C_step : ℝ), 0 ≤ K ∧ 0 ≤ C_step ∧
      ∀ {V : Type} [Fintype V] [DecidableEq V] (P : DirectedProblem V d)
        {m t : ℕ} (Qd : Quadrature d m)
        (w : Word d t) (ρ : Fin t → Fin m) (ε : Fin t → Fin d → Bool),
          ∑ ℓ : Letter d, ∑ l : Fin m, ∑ εnew : Fin d → Bool,
            mass d 1 * Qd.post (ℓ.2 : ℕ) l * ((2 : ℝ)⁻¹) ^ d *
              (i4L P Qd 0 0 0 (ext w ℓ) (Fin.cons l ρ) (Fin.snoc ε εnew) ^ b *
                nT d b (i4m d 0) K (i4Ang P Qd 0 0 0 (ext w ℓ) (Fin.cons l ρ) (Fin.snoc ε εnew))) ≤
            (i4L P Qd 0 0 0 w ρ ε ^ b * nT d b (i4m d 0) K (i4Ang P Qd 0 0 0 w ρ ε)) *
              Real.exp (C_step * (SCClkSib.sibB P t w + P.bareCloseInd r_step t w +
                if t = 0 then 1 else 0)) := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hq := qd_pos hd
  have hq1 := qd_lt_one hd
  have hc1_sq : i4c1 d ^ 2 = 4 / (d : ℝ) := by
    unfold i4c1; rw [div_pow, Real.sq_sqrt hd0.le]; norm_num
  have hA0 : 0 ≤ am_A0 d := (cs_A0_pos hd).le
  have hp0 := p0_pos d
  have hp0_le := p0_le_third hd
  have hm0 : 0 ≤ i4m d 0 := by rw [i4m_zero]; exact hp0.le
  have hm1 : i4m d 0 ≤ 1 := by rw [i4m_zero]; linarith
  have hcrit := crit_zero hd b
  obtain ⟨C_mean, hC_mean, hRmean⟩ := i4Rmean_log_expand hd
  obtain ⟨C_near, C_aB, C_a', C_rat, hC_near, hC_aB, hC_a', hC_rat, hOrd⟩ := i4_ordinary_step_all hd
  set L0 : ℝ := (b : ℝ) * ((d : ℝ) + 1) + 2
  set C_F : ℝ := (d : ℝ) * (2 + 3 * (d : ℝ) + 3 * (d : ℝ) ^ 2) / 6
  set K : ℝ := (b : ℝ) * C_mean + 0 + L0 ^ 2 + L0 * ((d : ℝ) / 2) + 1
  set C_cub : ℝ := (b : ℝ) * C_mean + 0 + L0 * C_F
  have hL0_pos : 0 < L0 := by positivity
  have hCF_nn : 0 ≤ C_F := by dsimp only [C_F]; positivity
  have hK_pos : 0 < K := by dsimp only [K]; positivity
  have hCcub_nn : 0 ≤ C_cub := by dsimp only [C_cub]; positivity
  set δ_small : ℝ := min (qd d / (128 * (d : ℝ)))
      (min (1 / K) (min (1 / (2 * L0 + 4)) ((i4c1 d ^ 2 / 8) / (C_cub + 1))))
  have hδ_pos : 0 < δ_small := by
    dsimp only [δ_small]
    refine lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) ?_))
    rw [hc1_sq]; positivity
  set R0 : ℕ := max 1 (Nat.ceil ((C_near / δ_small) ^ 2) + 1)
  have hR0_1 : 1 ≤ R0 := le_max_left _ _
  have hR0_small : C_near / Real.sqrt (R0 : ℝ) ≤ δ_small := by
    have hR0_ge : (C_near / δ_small) ^ 2 ≤ (R0 : ℝ) := by
      have h1 : (Nat.ceil ((C_near / δ_small) ^ 2) : ℝ) ≤ (R0 : ℝ) := by
        exact_mod_cast le_trans (Nat.le_succ _) (le_max_right 1 _)
      exact (Nat.le_ceil _).trans h1
    have hsq : C_near / δ_small ≤ Real.sqrt (R0 : ℝ) := by
      calc C_near / δ_small = Real.sqrt ((C_near / δ_small) ^ 2) :=
            (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt (R0 : ℝ) := Real.sqrt_le_sqrt hR0_ge
    rw [div_le_iff₀ (Real.sqrt_pos.2 (by positivity))]
    exact (div_le_iff₀ hδ_pos).1 hsq |>.trans (by linarith [mul_comm (Real.sqrt (R0 : ℝ)) δ_small])
  set C_TK : ℝ := ((b : ℝ) * ((d : ℝ) + 1) + K * am_A0 d + 1) * C_a'
  set C_B : ℝ := (b : ℝ) * C_rat + C_TK + L0 * C_aB
  set C_exc : ℝ := (b : ℝ) * ((d : ℝ) + 1) * Real.log ((qd d)⁻¹) +
      2 * ((b : ℝ) * ((d : ℝ) + 1) * am_A0 d + K * am_A0 d ^ 2)
  set C_step : ℝ := max C_B C_exc
  have hlogq_nn : 0 ≤ Real.log ((qd d)⁻¹) := Real.log_nonneg ((one_le_inv₀ hq).2 hq1.le)
  have hC_step_nn : 0 ≤ C_step := le_trans (by positivity : 0 ≤ C_B) (le_max_left _ _)
  refine ⟨K, R0 + 3, C_step, hK_pos.le, hC_step_nn, ?_⟩
  intro V _ _ P m t Qd w ρ ε
  have hlab_w : ∀ k s, 0 ≤ i4StepLab Qd 0 0 0 w ρ ε k s ∧ i4StepLab Qd 0 0 0 w ρ ε k s ≤ 1 :=
    fun k s => by rw [stepLab_zero]; exact ⟨hp0.le, by linarith⟩
  have hu_all : ∀ (c : Fin d) (l : Fin m) (M εnew : Fin d → Bool) (s : Fin d),
      0 ≤ i4m d 0 + stepXi Qd 0 0 0 c l M εnew s ∧ i4m d 0 + stepXi Qd 0 0 0 c l M εnew s ≤ 1 :=
    fun c l M εnew s => by rw [stepXi_zero, add_zero]; exact ⟨hm0, hm1⟩
  cases hbs : P.bareRun w with
  | none =>
    have hL0 : i4L P Qd 0 0 0 w ρ ε = 0 := by unfold i4L; simp [hbs]
    have hL1 : ∀ ℓ l εnew, i4L P Qd 0 0 0 (ext w ℓ) (Fin.cons l ρ) (Fin.snoc ε εnew) = 0 :=
      fun ℓ l εnew => by unfold i4L; rw [P.bareRun_ext, hbs]; simp
    have hb0 : b ≠ 0 := by omega
    simp [hL0, hL1, zero_pow hb0]
  | some bs =>
    have hLpos := i4L_pos P hd Qd 0 0 0 w ρ ε hlab_w (by simp [hbs])
    have hB_nn : 0 ≤ SCClkSib.sibB P t w := by
      unfold SCClkSib.sibB; rw [hbs]; exact Bsup_nonneg_local P.GS _ _ _
    have hJ_nn : 0 ≤ P.bareCloseInd (R0 + 3) t w := by
      unfold DirectedProblem.bareCloseInd; split_ifs <;> norm_num
    have h0_nn : (0 : ℝ) ≤ if t = 0 then 1 else 0 := by split_ifs <;> norm_num
    have hLT_nn : 0 ≤ i4L P Qd 0 0 0 w ρ ε ^ b * nT d b (i4m d 0) K (i4Ang P Qd 0 0 0 w ρ ε) :=
      mul_nonneg (pow_nonneg hLpos.le b) (by unfold nT; exact (Real.exp_pos _).le)
    by_cases hord : 1 ≤ t ∧ ¬ P.bareClose (R0 + 3) w
    · obtain ⟨ht1, hfar⟩ := hord
      have hR0_8 : C_near / Real.sqrt (R0 : ℝ) ≤ qd d / (8 * (d : ℝ)) :=
        hR0_small.trans ((min_le_left _ _).trans
          (by rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith))
      obtain ⟨childV, Y, ha_sm, hY_sm, ha_pert, hstep_all⟩ :=
        hOrd P Qd 0 0 0 w ρ ε hbs ht1 R0 hR0_1 hfar hlab_w hm0 hm1 hR0_8
      have hY_128 : ∀ s : Fin d, |Y s| ≤ qd d / (128 * (d : ℝ)) := fun s =>
        ((hY_sm s).trans hR0_small).trans (min_le_left _ _)
      have hY_8 : ∀ s : Fin d, |Y s| ≤ qd d / (8 * (d : ℝ)) := fun s =>
        (hY_128 s).trans (by rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith)
      obtain ⟨hRm_pos, hRm_log⟩ := hRmean (i4m d 0) hm0 hm1 Y hY_8
      have hNoise0 : ∀ c : Fin d,
          ∑ l : Fin m, ∑ M : Fin d → Bool, ∑ εnew : Fin d → Bool,
            stepNoiseW Qd c l M εnew *
              ∏ s : Fin d, (1 - stepXi Qd 0 0 0 c l M εnew s * i4Alpha d (i4m d 0) (Y s)) ^ b ≤
          Real.exp (((b : ℝ) * i4c1 d ^ 2 / 2) * ((b : ℝ) * i4V0 d 0 0 0 - i4B d 0 0 0) *
              ((d : ℝ)⁻¹ * ∑ s : Fin d, Y s) ^ 2 +
            (i4c1 d ^ 2 / 8) * ((d : ℝ)⁻¹ * ∑ s : Fin d, Y s) ^ 2 +
            0 * ((d : ℝ)⁻¹ * ∑ s : Fin d, (Y s - (d : ℝ)⁻¹ * ∑ r : Fin d, Y r) ^ 2) +
            0 * |(d : ℝ)⁻¹ * ∑ s : Fin d, Y s| ^ 3) := fun c => by
        have hprod : ∀ (l : Fin m) (M εnew : Fin d → Bool),
            ∏ s : Fin d, (1 - stepXi Qd 0 0 0 c l M εnew s * i4Alpha d (i4m d 0) (Y s)) ^ b = 1 :=
          fun l M εnew => prod_eq_one fun s _ => by rw [stepXi_zero, zero_mul, sub_zero, one_pow]
        simp only [hprod, mul_one]
        rw [stepNoiseW_sum_one Qd c, i4V0_zero, i4B_zero]
        refine Real.one_le_exp ?_
        have hnn : (0 : ℝ) ≤ (i4c1 d ^ 2 / 8) * ((d : ℝ)⁻¹ * ∑ s : Fin d, Y s) ^ 2 := by positivity
        simp only [mul_zero, sub_zero, zero_mul, zero_add, add_zero]
        exact hnn
      have hord_bd := n_one_step_ord hd b hb hC_mean (le_refl (0 : ℝ)) hK_pos rfl
        ((min_le_right _ _).trans (min_le_left _ _))
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
        P Qd 0 0 0 hm0 hm1 hcrit w ρ ε hbs hlab_w hu_all Y
        (ha_sm.trans hR0_small) (fun s => (hY_sm s).trans hR0_small) ha_pert hRm_pos hRm_log
        hNoise0 (fun ℓ l εnew => hstep_all ℓ l εnew (fun s => hu_all _ _ _ _ s))
      refine hord_bd.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hLT_nn)
      have hle : C_B ≤ C_step := le_max_left _ _
      nlinarith only [hle, hC_step_nn, hB_nn, hJ_nn, h0_nn]
    · have hflag : 1 ≤ P.bareCloseInd (R0 + 3) t w + if t = 0 then 1 else 0 := by
        by_cases ht0 : t = 0
        · rw [if_pos ht0]; linarith
        · have hbc : P.bareClose (R0 + 3) w := by by_contra hnb; exact hord ⟨by omega, hnb⟩
          unfold DirectedProblem.bareCloseInd; rw [if_pos hbc]; linarith
      have hexc_bd := n_one_step_exc hd b hK_pos.le P Qd 0 0 0 hm0 hm1 w ρ ε hbs hlab_w hu_all
      refine hexc_bd.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hLT_nn)
      have hle : C_exc ≤ C_step := le_max_right _ _
      nlinarith only [hle, hC_step_nn, hB_nn, hflag]

/-- **Iterated `b`-th moment bound for `L_t` at the neutral point** (template `i4_iter_bound`,
`3 ↦ b`; `interpolation.md:87`, "Iterate with the compensating exponent, use that `T` is bounded
above and below on all angles"). -/
private lemma n_iter_bound (hd : 2 ≤ d) (b : ℕ) (hb : 3 ≤ b) :
    ∃ (r_step : ℕ) (C_step C_iter : ℝ), 0 ≤ C_step ∧ 0 < C_iter ∧
      ∀ {V : Type} [Fintype V] [DecidableEq V] (P : DirectedProblem V d)
        {m : ℕ} (Qd : Quadrature d m) (t : ℕ),
          ∑ w : Word d t, mass d t * ∑ ρ : Fin t → Fin m, postW Qd w ρ *
            avgSgnT (d := d) (fun ε =>
              i4L P Qd 0 0 0 w ρ ε ^ b *
                Real.exp (-C_step * (cumSum P.bareLiveP (SCClkSib.sibB P) t w +
                  cumSum P.bareLiveP (P.bareCloseInd r_step) t w))) ≤ C_iter := by
  obtain ⟨K, r_step, C_step, hK, hC_step, hone⟩ := n_one_step_bound hd b hb
  have hp0 := p0_pos d
  have hp0_le := p0_le_third hd
  have hm0 : 0 ≤ i4m d 0 := by rw [i4m_zero]; exact hp0.le
  have hm1 : i4m d 0 ≤ 1 := by rw [i4m_zero]; linarith
  set B_T : ℝ := (b : ℝ) * ((d : ℝ) + 1) * am_A0 d + K * am_A0 d ^ 2
  set C_iter : ℝ := Real.exp (2 * B_T + C_step)
  refine ⟨r_step, C_step, C_iter, hC_step, Real.exp_pos _, ?_⟩
  intro V _ _ P m Qd
  have hlab_all : ∀ {t : ℕ} (w : Word d t) (ρ : Fin t → Fin m) (ε : Fin t → Fin d → Bool) k s,
      0 ≤ i4StepLab Qd 0 0 0 w ρ ε k s ∧ i4StepLab Qd 0 0 0 w ρ ε k s ≤ 1 :=
    fun w ρ ε k s => by rw [stepLab_zero]; exact ⟨hp0.le, by linarith⟩
  let Φ : ∀ t, Word d t → (Fin t → Fin m) → (Fin t → Fin d → Bool) → ℝ := fun t w ρ ε =>
    i4L P Qd 0 0 0 w ρ ε ^ b * nT d b (i4m d 0) K (i4Ang P Qd 0 0 0 w ρ ε) *
      Real.exp (-C_step * (cumSum P.bareLiveP (SCClkSib.sibB P) t w +
        cumSum P.bareLiveP (P.bareCloseInd r_step) t w + if 0 < t then 1 else 0))
  have hΦ_le : ∀ t : ℕ,
      ∑ w : Word d t, mass d t * ∑ ρ : Fin t → Fin m, postW Qd w ρ *
        avgSgnT (d := d) (fun ε => Φ t w ρ ε) ≤ Real.exp B_T := by
    intro t
    induction t with
    | zero =>
      have hw0 : ∀ (w : Word d 0) (ρ : Fin 0 → Fin m) (ε : Fin 0 → Fin d → Bool),
          Φ 0 w ρ ε ≤ Real.exp B_T := fun w ρ ε => by
        dsimp only [Φ]
        rw [i4L_zero P hd Qd 0 0 0 w ρ ε, one_pow, one_mul]
        have hS0 : cumSum P.bareLiveP (SCClkSib.sibB P) 0 w = 0 := rfl
        have hJ0 : cumSum P.bareLiveP (P.bareCloseInd r_step) 0 w = 0 := rfl
        simp only [hS0, hJ0, lt_self_iff_false, ite_false, add_zero, mul_zero, Real.exp_zero,
          mul_one]
        exact (nT_bounds hd b hm0 hm1 hK (i4Ang_abs_le P hd Qd 0 0 0 w ρ ε (fun k => k.elim0))).2
      calc ∑ w : Word d 0, mass d 0 * ∑ ρ : Fin 0 → Fin m, postW Qd w ρ *
              avgSgnT (d := d) (fun ε => Φ 0 w ρ ε)
          ≤ ∑ w : Word d 0, mass d 0 * ∑ ρ : Fin 0 → Fin m, postW Qd w ρ *
              avgSgnT (d := d) (fun _ => Real.exp B_T) :=
            sum_le_sum fun w _ => mul_le_mul_of_nonneg_left
              (sum_le_sum fun ρ _ => mul_le_mul_of_nonneg_left
                (sum_le_sum fun ε _ => mul_le_mul_of_nonneg_left (hw0 w ρ ε) (by positivity))
                (postW_nonneg Qd w ρ)) (by unfold mass; positivity)
        _ = Real.exp B_T := by
            have havg : avgSgnT (d := d) (t := 0) (fun _ => Real.exp B_T) = Real.exp B_T := by
              unfold avgSgnT; simp
            simp_rw [havg, ← Finset.sum_mul, postW_sum Qd hd, one_mul]
            simp [mass]
    | succ t ih =>
      refine le_trans ?_ ih
      rw [sum_word_succ]
      have hreidx : ∑ w : Word d t, ∑ ℓ : Letter d,
          mass d (t + 1) * ∑ ρ' : Fin (t + 1) → Fin m, postW Qd (ext w ℓ) ρ' *
            avgSgnT (d := d) (fun ε' => Φ (t + 1) (ext w ℓ) ρ' ε') =
          ∑ w : Word d t, mass d t * ∑ ρ : Fin t → Fin m, postW Qd w ρ *
            ∑ ε : Fin t → Fin d → Bool, ((2 : ℝ)⁻¹) ^ (t * d) *
              ∑ ℓ : Letter d, ∑ l : Fin m, ∑ εnew : Fin d → Bool,
                mass d 1 * Qd.post (ℓ.2 : ℕ) l * ((2 : ℝ)⁻¹) ^ d *
                  Φ (t + 1) (ext w ℓ) (Fin.cons l ρ) (Fin.snoc ε εnew) := by
        refine sum_congr rfl fun w _ => ?_
        have hstep : ∀ ℓ : Letter d,
            mass d (t + 1) * ∑ ρ' : Fin (t + 1) → Fin m, postW Qd (ext w ℓ) ρ' *
              avgSgnT (d := d) (fun ε' => Φ (t + 1) (ext w ℓ) ρ' ε') =
            ∑ ρ : Fin t → Fin m, ∑ ε : Fin t → Fin d → Bool, ∑ l : Fin m, ∑ εnew : Fin d → Bool,
              (mass d t * postW Qd w ρ * ((2 : ℝ)⁻¹) ^ (t * d)) *
                (mass d 1 * Qd.post (ℓ.2 : ℕ) l * ((2 : ℝ)⁻¹) ^ d *
                  Φ (t + 1) (ext w ℓ) (Fin.cons l ρ) (Fin.snoc ε εnew)) := fun ℓ => by
          rw [mass_succ, sum_prio_succ]
          unfold avgSgnT
          simp_rw [sum_sgn_succ, postW_ext, Nat.succ_mul, pow_add]
          rw [Finset.mul_sum]
          refine sum_congr rfl fun ρ _ => ?_
          rw [Finset.mul_sum]
          trans ∑ l : Fin m, ∑ ε : Fin t → Fin d → Bool, ∑ εnew : Fin d → Bool,
              (mass d t * postW Qd w ρ * ((2 : ℝ)⁻¹) ^ (t * d)) *
                (mass d 1 * Qd.post (ℓ.2 : ℕ) l * ((2 : ℝ)⁻¹) ^ d *
                  Φ (t + 1) (ext w ℓ) (Fin.cons l ρ) (Fin.snoc ε εnew))
          · refine sum_congr rfl fun l _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine sum_congr rfl fun ε _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine sum_congr rfl fun εnew _ => by ring
          · exact Finset.sum_comm
        simp_rw [hstep]
        trans ∑ ρ : Fin t → Fin m, ∑ ε : Fin t → Fin d → Bool, ∑ ℓ : Letter d, ∑ l : Fin m,
            ∑ εnew : Fin d → Bool,
            (mass d t * postW Qd w ρ * ((2 : ℝ)⁻¹) ^ (t * d)) *
              (mass d 1 * Qd.post (ℓ.2 : ℕ) l * ((2 : ℝ)⁻¹) ^ d *
                Φ (t + 1) (ext w ℓ) (Fin.cons l ρ) (Fin.snoc ε εnew))
        · rw [Finset.sum_comm]
          refine sum_congr rfl fun ρ _ => Finset.sum_comm
        · rw [Finset.mul_sum]
          refine sum_congr rfl fun ρ _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine sum_congr rfl fun ε _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine sum_congr rfl fun ℓ _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine sum_congr rfl fun l _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine sum_congr rfl fun εnew _ => by ring
      rw [hreidx]
      unfold avgSgnT
      refine sum_le_sum fun w _ => mul_le_mul_of_nonneg_left
        (sum_le_sum fun ρ _ => mul_le_mul_of_nonneg_left
          (sum_le_sum fun ε _ => mul_le_mul_of_nonneg_left ?_ (by positivity))
          (postW_nonneg Qd w ρ)) (by unfold mass; positivity)
      by_cases hlive : P.bareLiveP t w
      · have hΦ_ext : ∀ ℓ l εnew, Φ (t + 1) (ext w ℓ) (Fin.cons l ρ) (Fin.snoc ε εnew) =
            (i4L P Qd 0 0 0 (ext w ℓ) (Fin.cons l ρ) (Fin.snoc ε εnew) ^ b *
              nT d b (i4m d 0) K (i4Ang P Qd 0 0 0 (ext w ℓ) (Fin.cons l ρ) (Fin.snoc ε εnew))) *
              Real.exp (-C_step * (SCClkSib.sibB P t w + P.bareCloseInd r_step t w +
                if t = 0 then 1 else 0)) *
              Real.exp (-C_step * (cumSum P.bareLiveP (SCClkSib.sibB P) t w +
                cumSum P.bareLiveP (P.bareCloseInd r_step) t w + if 0 < t then 1 else 0)) :=
            fun ℓ l εnew => by
          dsimp only [Φ]
          rw [cumSum_ext P.bareLiveP (SCClkSib.sibB P) w ℓ,
            cumSum_ext P.bareLiveP (P.bareCloseInd r_step) w ℓ, if_pos hlive, if_pos hlive]
          have h01 : (if 0 < t + 1 then (1 : ℝ) else 0) =
              (if 0 < t then (1 : ℝ) else 0) + (if t = 0 then (1 : ℝ) else 0) := by
            rcases t with _ | t' <;> simp
          have hexp : Real.exp (-C_step * (cumSum P.bareLiveP (SCClkSib.sibB P) t w +
              SCClkSib.sibB P t w +
              (cumSum P.bareLiveP (P.bareCloseInd r_step) t w + P.bareCloseInd r_step t w) +
              ((if 0 < t then (1 : ℝ) else 0) + (if t = 0 then (1 : ℝ) else 0)))) =
              Real.exp (-C_step * (SCClkSib.sibB P t w + P.bareCloseInd r_step t w +
                if t = 0 then 1 else 0)) *
              Real.exp (-C_step * (cumSum P.bareLiveP (SCClkSib.sibB P) t w +
                cumSum P.bareLiveP (P.bareCloseInd r_step) t w + if 0 < t then 1 else 0)) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [h01, hexp]; ring
        simp_rw [hΦ_ext]
        set E1 := Real.exp (-C_step * (SCClkSib.sibB P t w + P.bareCloseInd r_step t w +
          if t = 0 then 1 else 0))
        set E0 := Real.exp (-C_step * (cumSum P.bareLiveP (SCClkSib.sibB P) t w +
            cumSum P.bareLiveP (P.bareCloseInd r_step) t w + if 0 < t then 1 else 0))
        have hpull : ∑ ℓ : Letter d, ∑ l : Fin m, ∑ εnew : Fin d → Bool,
            mass d 1 * Qd.post (ℓ.2 : ℕ) l * ((2 : ℝ)⁻¹) ^ d *
              ((i4L P Qd 0 0 0 (ext w ℓ) (Fin.cons l ρ) (Fin.snoc ε εnew) ^ b *
                nT d b (i4m d 0) K (i4Ang P Qd 0 0 0 (ext w ℓ) (Fin.cons l ρ) (Fin.snoc ε εnew))) *
                  E1 * E0) =
            (∑ ℓ : Letter d, ∑ l : Fin m, ∑ εnew : Fin d → Bool,
              mass d 1 * Qd.post (ℓ.2 : ℕ) l * ((2 : ℝ)⁻¹) ^ d *
                (i4L P Qd 0 0 0 (ext w ℓ) (Fin.cons l ρ) (Fin.snoc ε εnew) ^ b *
                  nT d b (i4m d 0) K (i4Ang P Qd 0 0 0 (ext w ℓ) (Fin.cons l ρ) (Fin.snoc ε εnew)))) *
              (E1 * E0) := by
          rw [Finset.sum_mul]
          refine sum_congr rfl fun ℓ _ => ?_
          rw [Finset.sum_mul]
          refine sum_congr rfl fun l _ => ?_
          rw [Finset.sum_mul]
          refine sum_congr rfl fun εnew _ => by ring
        rw [hpull]
        have hstep := hone P Qd w ρ ε
        have hE_nn : 0 ≤ E1 * E0 := mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
        have hmul := mul_le_mul_of_nonneg_right hstep hE_nn
        refine hmul.trans (le_of_eq ?_)
        dsimp only [Φ, E1, E0]
        have hcancel : Real.exp (C_step * (SCClkSib.sibB P t w + P.bareCloseInd r_step t w +
              if t = 0 then 1 else 0)) *
            Real.exp (-C_step * (SCClkSib.sibB P t w + P.bareCloseInd r_step t w +
              if t = 0 then 1 else 0)) = 1 := by
          rw [← Real.exp_add]; simp
        calc _ = (i4L P Qd 0 0 0 w ρ ε ^ b * nT d b (i4m d 0) K (i4Ang P Qd 0 0 0 w ρ ε)) *
              (Real.exp (C_step * (SCClkSib.sibB P t w + P.bareCloseInd r_step t w +
                  if t = 0 then 1 else 0)) *
                Real.exp (-C_step * (SCClkSib.sibB P t w + P.bareCloseInd r_step t w +
                  if t = 0 then 1 else 0))) *
              Real.exp (-C_step * (cumSum P.bareLiveP (SCClkSib.sibB P) t w +
                cumSum P.bareLiveP (P.bareCloseInd r_step) t w + if 0 < t then 1 else 0)) := by ring
          _ = _ := by rw [hcancel, mul_one]
      · have hnone : P.bareRun w = none := by
          unfold DirectedProblem.bareLiveP at hlive
          cases h : P.bareRun w with
          | none => rfl
          | some bs => exfalso; exact hlive (by simp [h])
        have hb0 : b ≠ 0 := by omega
        have hL0 : i4L P Qd 0 0 0 w ρ ε = 0 := by unfold i4L; simp [hnone]
        have hL1 : ∀ ℓ l εnew, i4L P Qd 0 0 0 (ext w ℓ) (Fin.cons l ρ) (Fin.snoc ε εnew) = 0 :=
          fun ℓ l εnew => by unfold i4L; rw [P.bareRun_ext, hnone]; simp
        simp [Φ, hL0, hL1, zero_pow hb0]
  intro t
  have hpt_drop : ∀ (w : Word d t) (ρ : Fin t → Fin m) (ε : Fin t → Fin d → Bool),
      i4L P Qd 0 0 0 w ρ ε ^ b *
        Real.exp (-C_step * (cumSum P.bareLiveP (SCClkSib.sibB P) t w +
          cumSum P.bareLiveP (P.bareCloseInd r_step) t w)) ≤
      Real.exp (B_T + C_step) * Φ t w ρ ε := by
    intro w ρ ε
    have hL_nn := i4L_nonneg P hd Qd 0 0 0 w ρ ε (hlab_all w ρ ε)
    have hTlo := (nT_bounds hd b hm0 hm1 hK (i4Ang_abs_le P hd Qd 0 0 0 w ρ ε (hlab_all w ρ ε))).1
    have h01 : (if 0 < t then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
    have hexp_ge : Real.exp (-C_step) ≤ Real.exp (-C_step * (if 0 < t then (1 : ℝ) else 0)) :=
      Real.exp_le_exp.2 (by nlinarith only [hC_step, h01])
    have h1 : 1 ≤ Real.exp (B_T + C_step) * nT d b (i4m d 0) K (i4Ang P Qd 0 0 0 w ρ ε) *
        Real.exp (-C_step * (if 0 < t then (1 : ℝ) else 0)) := by
      calc (1 : ℝ) = Real.exp (B_T + C_step) * Real.exp (-B_T) * Real.exp (-C_step) := by
            rw [← Real.exp_add, ← Real.exp_add]; ring_nf; exact Real.exp_zero.symm
        _ ≤ Real.exp (B_T + C_step) * nT d b (i4m d 0) K (i4Ang P Qd 0 0 0 w ρ ε) *
              Real.exp (-C_step * (if 0 < t then (1 : ℝ) else 0)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hTlo (Real.exp_pos _).le) hexp_ge
              (Real.exp_pos _).le
              (mul_nonneg (Real.exp_pos _).le (by unfold nT; exact (Real.exp_pos _).le))
    have hmul := mul_le_mul_of_nonneg_left h1
      (mul_nonneg (pow_nonneg hL_nn b)
        (Real.exp_pos (-C_step * (cumSum P.bareLiveP (SCClkSib.sibB P) t w +
          cumSum P.bareLiveP (P.bareCloseInd r_step) t w))).le)
    rw [mul_one] at hmul
    refine hmul.trans (le_of_eq ?_)
    dsimp only [Φ]
    have hsp : Real.exp (-C_step * (cumSum P.bareLiveP (SCClkSib.sibB P) t w +
        cumSum P.bareLiveP (P.bareCloseInd r_step) t w + if 0 < t then 1 else 0)) =
        Real.exp (-C_step * (cumSum P.bareLiveP (SCClkSib.sibB P) t w +
          cumSum P.bareLiveP (P.bareCloseInd r_step) t w)) *
        Real.exp (-C_step * (if 0 < t then 1 else 0)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hsp]; ring
  calc ∑ w : Word d t, mass d t * ∑ ρ : Fin t → Fin m, postW Qd w ρ *
        avgSgnT (d := d) (fun ε => i4L P Qd 0 0 0 w ρ ε ^ b *
          Real.exp (-C_step * (cumSum P.bareLiveP (SCClkSib.sibB P) t w +
            cumSum P.bareLiveP (P.bareCloseInd r_step) t w)))
      ≤ ∑ w : Word d t, mass d t * ∑ ρ : Fin t → Fin m, postW Qd w ρ *
          avgSgnT (d := d) (fun ε => Real.exp (B_T + C_step) * Φ t w ρ ε) :=
        sum_le_sum fun w _ => mul_le_mul_of_nonneg_left
          (sum_le_sum fun ρ _ => mul_le_mul_of_nonneg_left
            (sum_le_sum fun ε _ => mul_le_mul_of_nonneg_left (hpt_drop w ρ ε) (by positivity))
            (postW_nonneg Qd w ρ)) (by unfold mass; positivity)
    _ = Real.exp (B_T + C_step) * ∑ w : Word d t, mass d t * ∑ ρ : Fin t → Fin m, postW Qd w ρ *
          avgSgnT (d := d) (fun ε => Φ t w ρ ε) := by
        unfold avgSgnT
        rw [Finset.mul_sum]; refine sum_congr rfl fun w _ => ?_
        calc mass d t * ∑ ρ : Fin t → Fin m, postW Qd w ρ * ∑ ε : Fin t → Fin d → Bool,
              ((2 : ℝ)⁻¹) ^ (t * d) * (Real.exp (B_T + C_step) * Φ t w ρ ε)
            = mass d t * ∑ ρ : Fin t → Fin m, Real.exp (B_T + C_step) *
                (postW Qd w ρ * ∑ ε : Fin t → Fin d → Bool, ((2 : ℝ)⁻¹) ^ (t * d) * Φ t w ρ ε) := by
              congr 1; refine sum_congr rfl fun ρ _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
              refine sum_congr rfl fun ε _ => by ring
          _ = Real.exp (B_T + C_step) * (mass d t * ∑ ρ : Fin t → Fin m, postW Qd w ρ *
                ∑ ε : Fin t → Fin d → Bool, ((2 : ℝ)⁻¹) ^ (t * d) * Φ t w ρ ε) := by
              rw [← Finset.mul_sum]; ring
    _ ≤ Real.exp (B_T + C_step) * Real.exp B_T :=
        mul_le_mul_of_nonneg_left (hΦ_le t) (Real.exp_pos _).le
    _ = C_iter := by dsimp only [C_iter]; rw [← Real.exp_add]; congr 1; ring

end Iteration

/-! ## §3. Accounting, Hölder with (C3), and the target -/

section Main

/-- The neutral labels of `i4_Hlab_le_i4L` at `x = y = τ = 0` are the constant label `p₀`. -/
private lemma lab_zero {m t : ℕ} (Qd : Quadrature d m) (w : Word d t) (ρ : Fin t → Fin m)
    (ε : Fin t → Fin d → Bool) :
    (fun k s => slotLab Qd w ρ ((0 : ℝ) : ℂ) ((0 : ℝ) : ℂ) k s +
        (((0 : ℝ) * SCProb.sgn (ε k s) : ℝ) : ℂ)) = fun _ _ => (p0 d : ℂ) := by
  funext k s; unfold slotLab; push_cast; ring

/-- **[I4-NEUTRAL]** (`proof/interpolation.md:89`: "The same proof at `x=w=0` allows any
prescribed fixed `h`"; `proof/chain.md:109`, used at `h = 16`): at the neutral labels `p₀`, `H` has
bounded `h`-th live moment for every fixed `h > 0`, for all large damping. Input: the frozen sibling
bound (C3). -/
theorem i4Neutral {d : ℕ} (hd : 2 ≤ d) (H_C3 : SCClkSib.C3Stmt d) : SCChain.I4NeutralStmt d := by
  classical
  intro h hh
  obtain ⟨m, ⟨Qd⟩⟩ := exists_quadrature d
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hq := qd_pos hd
  have hq1 := qd_lt_one hd
  have hlogq_nn : 0 ≤ Real.log ((qd d)⁻¹) := Real.log_nonneg ((one_le_inv₀ hq).2 hq1.le)
  have hp0 := p0_pos d
  have hp0_le := p0_le_third hd
  have hm0 : i4m d 0 = p0 d := i4m_zero d
  set b : ℕ := Nat.ceil h + 3 with hbdef
  have hb3 : 3 ≤ b := by omega
  have hbR : (b : ℝ) = (Nat.ceil h : ℝ) + 3 := by rw [hbdef]; push_cast; ring
  have hhb : h < (b : ℝ) := by have := Nat.le_ceil h; linarith
  have hb_pos : (0 : ℝ) < b := by linarith
  have hb1 : (1 : ℝ) ≤ b := by linarith
  have hb0 : (b : ℝ) ≠ 0 := hb_pos.ne'
  have hbh_pos : 0 < (b : ℝ) - h := by linarith
  have hbh0 : (b : ℝ) - h ≠ 0 := hbh_pos.ne'
  have hh0 : h ≠ 0 := hh.ne'
  obtain ⟨r_step, C_step, C_iter, hC_step, hC_iter, hIter⟩ := n_iter_bound hd b hb3
  set κ : ℝ := h / ((b : ℝ) - h) with hκdef
  have hκ : 0 < κ := div_pos hh hbh_pos
  set A_C3 : ℝ := κ * C_step + 1
  have hA_pos : 0 < A_C3 := by positivity
  obtain ⟨r_C3, C_C3, hC_C3, hC3⟩ := H_C3 A_C3 hA_pos
  set C_H : ℝ := 2 * (d : ℝ) * Real.log ((qd d)⁻¹)
  have hC_H : 0 ≤ C_H := by positivity
  set rb₀ : ℕ := max r_step r_C3
  set bexp₀ : ℕ := Nat.ceil (2 * C_step + 2 * C_H + 2 * C_C3 / (κ * b) + 1)
  set M_const : ℝ := p0 d ^ (-h) * C_iter ^ (h / b) * (max 1 C_C3) ^ (((b : ℝ) - h) / b)
  have hM_nn : 0 ≤ M_const := by positivity
  set C_exp : ℝ := max 0 (Real.log (max 1 M_const) / Real.log 2)
  refine ⟨rb₀, fun rb hrb => ⟨bexp₀, fun bexp hbexp => ⟨C_exp, ?_⟩⟩⟩
  intro V _ _ P Dp n _hn hD t
  have hDp_bd : ∀ v, 0 ≤ Dp v ∧ Dp v ≤ 1 := P.sdl_sandwich_bounds hD
  have hIter_t := hIter P Qd t
  have hC3_t := hC3 V P t
  have hM_le : M_const ≤ (2 * (n : ℝ) + 2) ^ C_exp := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h2_le : (2 : ℝ) ≤ 2 * (n : ℝ) + 2 := by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith
    have hC0 : 0 ≤ C_exp := le_max_left _ _
    have hlogM : Real.log (max 1 M_const) ≤ C_exp * Real.log 2 := by
      have h1 : Real.log (max 1 M_const) / Real.log 2 ≤ C_exp := le_max_right _ _
      exact (div_le_iff₀ hlog2).1 h1
    calc M_const ≤ max 1 M_const := le_max_right _ _
      _ = Real.exp (Real.log (max 1 M_const)) :=
          (Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _))).symm
      _ ≤ Real.exp (C_exp * Real.log 2) := Real.exp_le_exp.2 hlogM
      _ = (2 : ℝ) ^ C_exp := by rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
      _ ≤ (2 * (n : ℝ) + 2) ^ C_exp := Real.rpow_le_rpow (by norm_num) h2_le hC0
  refine le_trans ?_ hM_le
  let Ω := Word d t × (Fin t → Fin m) × (Fin t → Fin d → Bool)
  let W : Ω → ℝ := fun ω =>
    if P.live ω.1 then mass d t * postW Qd ω.1 ω.2.1 * ((2 : ℝ)⁻¹) ^ (t * d) else 0
  have hW_nn : ∀ ω : Ω, 0 ≤ W ω := fun ω => by
    dsimp only [W]; split_ifs
    · exact mul_nonneg (mul_nonneg (by unfold mass; positivity) (postW_nonneg Qd ω.1 ω.2.1))
        (by positivity)
    · exact le_rfl
  let SB : Word d t → ℝ := cumSum P.bareLiveP (SCClkSib.sibB P) t
  let SJ : Word d t → ℝ := cumSum P.bareLiveP (P.bareCloseInd r_step) t
  have hSB_nn : ∀ w, 0 ≤ SB w := fun w => sdl_cumSum_nonneg _ _ (fun s u => by
    unfold SCClkSib.sibB
    cases P.bareRun u with
    | none => exact le_rfl
    | some bs => exact Bsup_nonneg_local P.GS _ _ _) t w
  let LL : Ω → ℝ := fun ω => i4L P Qd 0 0 0 ω.1 ω.2.1 ω.2.2
  have hL_nn : ∀ ω : Ω, 0 ≤ LL ω := fun ω =>
    i4L_nonneg P hd Qd 0 0 0 ω.1 ω.2.1 ω.2.2 (fun k s => by
      rw [stepLab_zero]; exact ⟨hp0.le, by linarith⟩)
  let F1 : Ω → ℝ := fun ω => LL ω ^ h * Real.exp (-(h / b) * C_step * (SB ω.1 + SJ ω.1))
  let F2 : Ω → ℝ := fun ω =>
    Real.exp ((h / b) * C_step * (SB ω.1 + SJ ω.1) +
      h * (C_H - (bexp : ℝ) / 2) * P.dampCharge Dp rb t ω.1)
  have hF1_nn : ∀ ω, 0 ≤ F1 ω := fun ω =>
    mul_nonneg (Real.rpow_nonneg (hL_nn ω) _) (Real.exp_pos _).le
  have hF2_nn : ∀ ω, 0 ≤ F2 ω := fun ω => (Real.exp_pos _).le
  have hpt_H : ∀ ω : Ω, P.live ω.1 →
      ‖Hlab P Dp rb bexp ω.1 (fun _ _ => (p0 d : ℂ))‖ ^ h ≤ p0 d ^ (-h) * (F1 ω * F2 ω) := by
    intro ω hlv
    have hH := i4_Hlab_le_i4L hd P Dp (fun v => (hDp_bd v).1)
      (fun v => (hDp_bd v).2.trans (by norm_num)) rb bexp Qd 0 0 0 (p0 d) hp0
      (by rw [hm0]) (by rw [hm0]; linarith) ω.1 ω.2.1 ω.2.2
      (fun k s => by rw [sideLab_zero]) (fun k s => by rw [sideLab_zero]; linarith) hlv
    rw [lab_zero] at hH
    have hU := (P.dampU_bounds Dp hDp_bd rb bexp ω.1 hlv).2
    have hH2 : ‖Hlab P Dp rb bexp ω.1 (fun _ _ => (p0 d : ℂ))‖ ≤
        (p0 d)⁻¹ * Real.exp ((C_H - (bexp : ℝ) / 2) * P.dampCharge Dp rb t ω.1) * LL ω := by
      calc _ ≤ (p0 d)⁻¹ * Real.exp (C_H * P.dampCharge Dp rb t ω.1) *
            Real.exp (-(bexp : ℝ) * P.dampCharge Dp rb t ω.1 / 2) * LL ω :=
          hH.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hU (mul_nonneg (inv_pos.2 hp0).le (Real.exp_pos _).le))
            (hL_nn ω))
        _ = _ := by
          rw [mul_assoc ((p0 d)⁻¹), ← Real.exp_add]; congr 2; ring_nf
    have hrp := Real.rpow_le_rpow (norm_nonneg _) hH2 hh.le
    rw [Real.mul_rpow (mul_nonneg (inv_pos.2 hp0).le (Real.exp_pos _).le) (hL_nn ω),
      Real.mul_rpow (inv_pos.2 hp0).le (Real.exp_pos _).le,
      Real.inv_rpow hp0.le, ← Real.rpow_neg hp0.le, ← Real.exp_mul] at hrp
    refine hrp.trans (le_of_eq ?_)
    dsimp only [F1, F2]
    have hexp : Real.exp (-(h / b) * C_step * (SB ω.1 + SJ ω.1)) *
        Real.exp ((h / b) * C_step * (SB ω.1 + SJ ω.1) +
          h * (C_H - (bexp : ℝ) / 2) * P.dampCharge Dp rb t ω.1) =
        Real.exp ((C_H - (bexp : ℝ) / 2) * P.dampCharge Dp rb t ω.1 * h) := by
      rw [← Real.exp_add]; congr 1; ring
    calc p0 d ^ (-h) * Real.exp ((C_H - (bexp : ℝ) / 2) * P.dampCharge Dp rb t ω.1 * h) *
          LL ω ^ h
        = p0 d ^ (-h) * (LL ω ^ h *
            Real.exp ((C_H - (bexp : ℝ) / 2) * P.dampCharge Dp rb t ω.1 * h)) := by ring
      _ = p0 d ^ (-h) * (LL ω ^ h *
            (Real.exp (-(h / b) * C_step * (SB ω.1 + SJ ω.1)) *
              Real.exp ((h / b) * C_step * (SB ω.1 + SJ ω.1) +
                h * (C_H - (bexp : ℝ) / 2) * P.dampCharge Dp rb t ω.1))) := by rw [hexp]
      _ = _ := by ring
  have hlhs_eq : (∑ w : Word d t, if P.live w then
        mass d t * ‖Hlab P Dp rb bexp w (fun _ _ => (p0 d : ℂ))‖ ^ h else 0) =
      ∑ ω : Ω, W ω * ‖Hlab P Dp rb bexp ω.1 (fun _ _ => (p0 d : ℂ))‖ ^ h := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun w _ => ?_
    rw [Fintype.sum_prod_type]
    by_cases hlv : P.live w
    · rw [if_pos hlv]
      have hρ : ∀ ρ : Fin t → Fin m, ∑ ε : Fin t → Fin d → Bool,
          W (w, ρ, ε) * ‖Hlab P Dp rb bexp w (fun _ _ => (p0 d : ℂ))‖ ^ h =
          postW Qd w ρ * (mass d t * ‖Hlab P Dp rb bexp w (fun _ _ => (p0 d : ℂ))‖ ^ h) := by
        intro ρ
        have hWε : ∀ ε : Fin t → Fin d → Bool,
            W (w, ρ, ε) * ‖Hlab P Dp rb bexp w (fun _ _ => (p0 d : ℂ))‖ ^ h =
            mass d t * postW Qd w ρ * ((2 : ℝ)⁻¹) ^ (t * d) *
              ‖Hlab P Dp rb bexp w (fun _ _ => (p0 d : ℂ))‖ ^ h :=
          fun ε => by dsimp only [W]; rw [if_pos hlv]
        rw [Finset.sum_congr rfl fun ε _ => hWε ε, Finset.sum_const, card_univ, Fintype.card_fun,
          Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
        have hpow : (((2 ^ d) ^ t : ℕ) : ℝ) * ((2 : ℝ)⁻¹) ^ (t * d) = 1 := by
          push_cast; rw [← pow_mul, mul_comm d t, ← mul_pow]; norm_num
        calc (((2 ^ d) ^ t : ℕ) : ℝ) * (mass d t * postW Qd w ρ * ((2 : ℝ)⁻¹) ^ (t * d) *
                ‖Hlab P Dp rb bexp w (fun _ _ => (p0 d : ℂ))‖ ^ h)
            = ((((2 ^ d) ^ t : ℕ) : ℝ) * ((2 : ℝ)⁻¹) ^ (t * d)) *
                (postW Qd w ρ * (mass d t * ‖Hlab P Dp rb bexp w (fun _ _ => (p0 d : ℂ))‖ ^ h)) := by
              ring
          _ = _ := by rw [hpow, one_mul]
      rw [Finset.sum_congr rfl fun ρ _ => hρ ρ, ← Finset.sum_mul, postW_sum Qd hd, one_mul]
    · rw [if_neg hlv]
      symm
      refine sum_eq_zero fun ρ _ => sum_eq_zero fun ε _ => ?_
      dsimp only [W]; rw [if_neg hlv, zero_mul]
  rw [hlhs_eq]
  have hsum1 : h / (b : ℝ) + ((b : ℝ) - h) / b = 1 := by
    rw [← add_div, div_eq_one_iff_eq hb0]; ring
  have hWsplit : ∀ ω : Ω, W ω ^ (h / b) * W ω ^ (((b : ℝ) - h) / b) = W ω := fun ω => by
    rw [← Real.rpow_add' (hW_nn ω) (by rw [hsum1]; norm_num), hsum1, Real.rpow_one]
  have hsum_H : ∑ ω : Ω, W ω * ‖Hlab P Dp rb bexp ω.1 (fun _ _ => (p0 d : ℂ))‖ ^ h ≤
      p0 d ^ (-h) * ∑ ω : Ω, (W ω ^ (h / b) * F1 ω) * (W ω ^ (((b : ℝ) - h) / b) * F2 ω) := by
    rw [Finset.mul_sum]
    refine sum_le_sum fun ω _ => ?_
    by_cases hlv : P.live ω.1
    · calc W ω * _ ≤ W ω * (p0 d ^ (-h) * (F1 ω * F2 ω)) :=
            mul_le_mul_of_nonneg_left (hpt_H ω hlv) (hW_nn ω)
        _ = p0 d ^ (-h) * ((W ω ^ (h / b) * W ω ^ (((b : ℝ) - h) / b)) * (F1 ω * F2 ω)) := by
            rw [hWsplit]; ring
        _ = p0 d ^ (-h) * ((W ω ^ (h / b) * F1 ω) * (W ω ^ (((b : ℝ) - h) / b) * F2 ω)) := by ring
    · have hW0 : W ω = 0 := by dsimp only [W]; rw [if_neg hlv]
      rw [hW0, zero_mul, Real.zero_rpow (div_pos hh hb_pos).ne', zero_mul, zero_mul, mul_zero]
  have hHolder_tr : Real.HolderTriple ((b : ℝ) / h) ((b : ℝ) / ((b : ℝ) - h)) 1 :=
    ⟨by rw [inv_div, inv_div, inv_one, hsum1],
      div_pos hb_pos hh, div_pos hb_pos hbh_pos⟩
  have hHol := Real.Lr_rpow_le_Lp_mul_Lq_of_nonneg (univ : Finset Ω) hHolder_tr
    (f := fun ω => W ω ^ (h / b) * F1 ω) (g := fun ω => W ω ^ (((b : ℝ) - h) / b) * F2 ω)
    (fun ω _ => mul_nonneg (Real.rpow_nonneg (hW_nn ω) _) (hF1_nn ω))
    (fun ω _ => mul_nonneg (Real.rpow_nonneg (hW_nn ω) _) (hF2_nn ω))
  simp only [Real.rpow_one] at hHol
  rw [one_div_div, one_div_div] at hHol
  have e1 : h / b * (b / h) = 1 := by field_simp
  have e2 : h * (b / h) = ((b : ℕ) : ℝ) := by field_simp
  have e3 : ((b : ℝ) - h) / b * (b / ((b : ℝ) - h)) = 1 := by field_simp
  have hFac1 : ∑ ω : Ω, (W ω ^ (h / b) * F1 ω) ^ ((b : ℝ) / h) ≤ C_iter := by
    have hterm : ∀ ω : Ω, (W ω ^ (h / b) * F1 ω) ^ ((b : ℝ) / h) =
        W ω * (LL ω ^ b * Real.exp (-C_step * (SB ω.1 + SJ ω.1))) := fun ω => by
      dsimp only [F1]
      rw [Real.mul_rpow (Real.rpow_nonneg (hW_nn ω) _)
          (mul_nonneg (Real.rpow_nonneg (hL_nn ω) _) (Real.exp_pos _).le),
        ← Real.rpow_mul (hW_nn ω), Real.mul_rpow (Real.rpow_nonneg (hL_nn ω) _) (Real.exp_pos _).le,
        ← Real.rpow_mul (hL_nn ω), ← Real.exp_mul, e1, e2, Real.rpow_one, Real.rpow_natCast]
      congr 3
      field_simp
    simp_rw [hterm]
    rw [Fintype.sum_prod_type]
    refine le_trans ?_ hIter_t
    refine sum_le_sum fun w _ => ?_
    rw [Fintype.sum_prod_type]
    by_cases hlv : P.live w
    · refine le_of_eq ?_
      unfold avgSgnT
      rw [Finset.mul_sum]
      refine sum_congr rfl fun ρ _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine sum_congr rfl fun ε _ => by dsimp only [W, LL]; rw [if_pos hlv]; ring
    · have hz : ∑ ρ : Fin t → Fin m, ∑ ε : Fin t → Fin d → Bool,
          W (w, ρ, ε) * (LL (w, ρ, ε) ^ b * Real.exp (-C_step * (SB w + SJ w))) = 0 :=
        sum_eq_zero fun ρ _ => sum_eq_zero fun ε _ => by dsimp only [W]; rw [if_neg hlv, zero_mul]
      rw [hz]
      exact mul_nonneg (by unfold mass; positivity) (sum_nonneg fun ρ _ =>
        mul_nonneg (postW_nonneg Qd w ρ) (by
          unfold avgSgnT
          exact sum_nonneg fun ε _ => mul_nonneg (by positivity)
            (mul_nonneg (pow_nonneg (hL_nn (w, ρ, ε)) b) (Real.exp_pos _).le)))
  have hκb : 0 < κ * b := mul_pos hκ hb_pos
  have hbexp_ge : 2 * C_step + 2 * C_H + 2 * C_C3 / (κ * b) + 1 ≤ (bexp : ℝ) := by
    have h1 : (bexp₀ : ℝ) ≤ (bexp : ℝ) := by exact_mod_cast hbexp
    exact (Nat.le_ceil _).trans h1
  have hcoef : κ * C_step + κ * b * C_H + C_C3 ≤ κ * b * ((bexp : ℝ) / 2) := by
    have h1 := mul_le_mul_of_nonneg_left hbexp_ge (by positivity : (0 : ℝ) ≤ κ * b / 2)
    have h2 : κ * b / 2 * (2 * C_step + 2 * C_H + 2 * C_C3 / (κ * b) + 1) =
        κ * b * C_step + κ * b * C_H + C_C3 + κ * b / 2 := by
      field_simp
    rw [h2] at h1
    have h3 : κ * C_step ≤ κ * b * C_step := by
      have := mul_le_mul_of_nonneg_left hb1 (mul_nonneg hκ.le hC_step)
      linarith only [this]
    linarith only [h1, h3, hκb]
  have hFac2 : ∑ ω : Ω, (W ω ^ (((b : ℝ) - h) / b) * F2 ω) ^ ((b : ℝ) / ((b : ℝ) - h)) ≤
      max 1 C_C3 := by
    have hterm : ∀ ω : Ω, (W ω ^ (((b : ℝ) - h) / b) * F2 ω) ^ ((b : ℝ) / ((b : ℝ) - h)) ≤
        mass d t * postW Qd ω.1 ω.2.1 * ((2 : ℝ)⁻¹) ^ (t * d) *
          Real.exp (A_C3 * SB ω.1 - C_C3 * SCClkSib.sibR P r_C3 t ω.1) := fun ω => by
      by_cases hlv : P.live ω.1
      · have hWpos : 0 ≤ W ω := hW_nn ω
        rw [Real.mul_rpow (Real.rpow_nonneg hWpos _) (Real.exp_pos _).le, ← Real.rpow_mul hWpos,
          e3, Real.rpow_one]
        dsimp only [W, F2]; rw [if_pos hlv, ← Real.exp_mul]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
          (mul_nonneg (mul_nonneg (by unfold mass; positivity) (postW_nonneg Qd ω.1 ω.2.1))
            (by positivity))
        have hr1 : r_step ≤ rb + 1 := by have : r_step ≤ rb₀ := le_max_left _ _; omega
        have hr2 : r_C3 ≤ rb + 1 := by have : r_C3 ≤ rb₀ := le_max_right _ _; omega
        have hch1 := (i4_charges_le_dampCharge P hD hr1 ω.1 hlv).2
        have hch2 := (i4_charges_le_dampCharge P hD hr2 ω.1 hlv).1
        have hRnn : 0 ≤ P.dampCharge Dp rb t ω.1 :=
          sdl_cumSum_nonneg _ _ (P.sdl_charge_nonneg Dp (fun v => (hDp_bd v).1) rb) t ω.1
        set R := P.dampCharge Dp rb t ω.1
        set S1 := SB ω.1
        set S2 := SJ ω.1
        have eX : ((h / b) * C_step * (S1 + S2) + h * (C_H - (bexp : ℝ) / 2) * R) *
            ((b : ℝ) / ((b : ℝ) - h)) =
            κ * C_step * (S1 + S2) + κ * b * (C_H - (bexp : ℝ) / 2) * R := by
          rw [hκdef]; field_simp
        rw [eX]
        have hS1 : 0 ≤ S1 := hSB_nn ω.1
        have i1 : κ * C_step * S2 ≤ κ * C_step * R :=
          mul_le_mul_of_nonneg_left hch1 (mul_nonneg hκ.le hC_step)
        have i2 : C_C3 * SCClkSib.sibR P r_C3 t ω.1 ≤ C_C3 * R :=
          mul_le_mul_of_nonneg_left hch2 hC_C3
        have i3 := mul_le_mul_of_nonneg_right hcoef hRnn
        have eA : A_C3 * S1 = κ * C_step * S1 + S1 := by ring
        nlinarith only [i1, i2, i3, eA, hS1]
      · dsimp only [W]
        rw [if_neg hlv, Real.zero_rpow (div_pos hbh_pos hb_pos).ne', zero_mul,
          Real.zero_rpow (div_pos hb_pos hbh_pos).ne']
        exact mul_nonneg (mul_nonneg (mul_nonneg (by unfold mass; positivity)
          (postW_nonneg Qd ω.1 ω.2.1)) (by positivity)) (Real.exp_pos _).le
    calc ∑ ω : Ω, (W ω ^ (((b : ℝ) - h) / b) * F2 ω) ^ ((b : ℝ) / ((b : ℝ) - h))
        ≤ ∑ ω : Ω, mass d t * postW Qd ω.1 ω.2.1 * ((2 : ℝ)⁻¹) ^ (t * d) *
            Real.exp (A_C3 * SB ω.1 - C_C3 * SCClkSib.sibR P r_C3 t ω.1) :=
          sum_le_sum fun ω _ => hterm ω
      _ = ∑ w : Word d t, mass d t * Real.exp (A_C3 * SB w - C_C3 * SCClkSib.sibR P r_C3 t w) := by
          rw [Fintype.sum_prod_type]
          refine sum_congr rfl fun w _ => ?_
          rw [Fintype.sum_prod_type]
          have hε : ∀ ρ : Fin t → Fin m,
              ∑ _ε : Fin t → Fin d → Bool, mass d t * postW Qd w ρ * ((2 : ℝ)⁻¹) ^ (t * d) *
                Real.exp (A_C3 * SB w - C_C3 * SCClkSib.sibR P r_C3 t w) =
              postW Qd w ρ * (mass d t * Real.exp (A_C3 * SB w - C_C3 * SCClkSib.sibR P r_C3 t w)) :=
            fun ρ => by
            rw [Finset.sum_const, card_univ, Fintype.card_fun, Fintype.card_fun, Fintype.card_bool,
              Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
            have hpow : (((2 ^ d) ^ t : ℕ) : ℝ) * ((2 : ℝ)⁻¹) ^ (t * d) = 1 := by
              push_cast; rw [← pow_mul, mul_comm d t, ← mul_pow]; norm_num
            calc (((2 ^ d) ^ t : ℕ) : ℝ) * (mass d t * postW Qd w ρ * ((2 : ℝ)⁻¹) ^ (t * d) *
                    Real.exp (A_C3 * SB w - C_C3 * SCClkSib.sibR P r_C3 t w))
                = ((((2 ^ d) ^ t : ℕ) : ℝ) * ((2 : ℝ)⁻¹) ^ (t * d)) *
                    (postW Qd w ρ * (mass d t *
                      Real.exp (A_C3 * SB w - C_C3 * SCClkSib.sibR P r_C3 t w))) := by ring
              _ = postW Qd w ρ * (mass d t *
                    Real.exp (A_C3 * SB w - C_C3 * SCClkSib.sibR P r_C3 t w)) := by
                  rw [hpow, one_mul]
          simp_rw [hε, ← Finset.sum_mul, postW_sum Qd hd, one_mul]
      _ ≤ nomE (SCClkSib.preMax (fun s u =>
            Real.exp (A_C3 * cumSum P.bareLiveP (SCClkSib.sibB P) s u -
              C_C3 * SCClkSib.sibR P r_C3 s u))) t := by
          unfold nomE
          refine sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_ (by unfold mass; positivity)
          have hmem : t ∈ Finset.range (t + 1) := Finset.mem_range.2 (Nat.lt_succ_self t)
          have hle := Finset.le_sup' (f := fun k => SCGreen.preVal
            (fun s u => Real.exp (A_C3 * cumSum P.bareLiveP (SCClkSib.sibB P) s u -
              C_C3 * SCClkSib.sibR P r_C3 s u)) w k) hmem
          have hpre : SCGreen.preVal (fun s u =>
              Real.exp (A_C3 * cumSum P.bareLiveP (SCClkSib.sibB P) s u -
                C_C3 * SCClkSib.sibR P r_C3 s u)) w t =
              Real.exp (A_C3 * SB w - C_C3 * SCClkSib.sibR P r_C3 t w) := by
            unfold SCGreen.preVal; rw [dif_pos le_rfl, wpre_self]
          rwa [hpre] at hle
      _ ≤ C_C3 := hC3_t
      _ ≤ max 1 C_C3 := le_max_right _ _
  have hS1_nn : 0 ≤ ∑ ω : Ω, (W ω ^ (h / b) * F1 ω) ^ ((b : ℝ) / h) :=
    sum_nonneg fun ω _ => Real.rpow_nonneg (mul_nonneg (Real.rpow_nonneg (hW_nn ω) _) (hF1_nn ω)) _
  have hS2_nn : 0 ≤ ∑ ω : Ω, (W ω ^ (((b : ℝ) - h) / b) * F2 ω) ^ ((b : ℝ) / ((b : ℝ) - h)) :=
    sum_nonneg fun ω _ => Real.rpow_nonneg (mul_nonneg (Real.rpow_nonneg (hW_nn ω) _) (hF2_nn ω)) _
  have h1p : (∑ ω : Ω, (W ω ^ (h / b) * F1 ω) ^ ((b : ℝ) / h)) ^ (h / b) ≤ C_iter ^ (h / b) :=
    Real.rpow_le_rpow hS1_nn hFac1 (div_pos hh hb_pos).le
  have h2p : (∑ ω : Ω, (W ω ^ (((b : ℝ) - h) / b) * F2 ω) ^ ((b : ℝ) / ((b : ℝ) - h))) ^
      (((b : ℝ) - h) / b) ≤ (max 1 C_C3) ^ (((b : ℝ) - h) / b) :=
    Real.rpow_le_rpow hS2_nn hFac2 (div_pos hbh_pos hb_pos).le
  have hHol' : ∑ ω : Ω, (W ω ^ (h / b) * F1 ω) * (W ω ^ (((b : ℝ) - h) / b) * F2 ω) ≤
      C_iter ^ (h / b) * (max 1 C_C3) ^ (((b : ℝ) - h) / b) :=
    hHol.trans (mul_le_mul h1p h2p (Real.rpow_nonneg hS2_nn _) (Real.rpow_nonneg hC_iter.le _))
  calc _ ≤ p0 d ^ (-h) * ∑ ω : Ω, (W ω ^ (h / b) * F1 ω) * (W ω ^ (((b : ℝ) - h) / b) * F2 ω) :=
        hsum_H
    _ ≤ p0 d ^ (-h) * (C_iter ^ (h / b) * (max 1 C_C3) ^ (((b : ℝ) - h) / b)) :=
        mul_le_mul_of_nonneg_left hHol' (Real.rpow_nonneg hp0.le _)
    _ = M_const := by dsimp only [M_const]; ring

end Main

end CompT13
end CritFPTAS
