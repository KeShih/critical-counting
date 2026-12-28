import CritFPTAS.SCStopsLib

/-!
# scstops node `u3_path` (proved)

Frozen statement: `SCStopsNodes.lean`, `CritFPTAS.SCStops.Sys.u3_path`; proved here as
`CritFPTAS.SCStops.N.u3_path` with the verbatim type. Source `stops.md:38, 42`. Proof:
* low: `C^lo ≠ 0` forces `ρ_i < S_i`, hence `F_i = ρ_i < N_g` (`F_eq_of_rho_lt_S`), and
  `|C^lo| ≤ 2B_m ≤ B_m e^{βm} d_lo` (the `m`-term of `d_lo`);
* high: `|C^hi_r| ≤ B_m L_{ig,r}` by (U1), then `wcs_exp` and the `m`-term of `hiSq`.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS.SCStops.N

open Finset Real
open CritFPTAS.Probe3LEVELS (ind ind_nonneg ind_le_one ind_true ind_false)

variable {Ω ι Λ Y Ex P K : Type} [Fintype Ω]

theorem u3_path [Fintype Λ] (X : Sys Ω ι Λ Y Ex P K) (d CB M Nst : ℕ) (Ce eps β κ κ₁ : ℝ)
    (hβ : 0 ≤ β) (hκ : 2 * κ < κ₁) (hK6 : X.K6Bd d Ce eps) (hU1 : X.U1Diff d CB M Nst Ce eps)
    (Γ : Λ) (σ : Ω) :
    |X.Clo CB M Nst Γ σ| + ∑ r ∈ Ico (X.NL CB M Nst Γ) (X.R (X.slot Γ)),
        Real.exp (κ * r) * |X.Chi CB M Nst Γ r σ| ≤
      Bm d Ce eps (X.m Γ) * Real.exp (β * X.m Γ) * X.dsc CB M Nst β κ κ₁ (X.slot Γ) σ := by
  have hB0 : 0 ≤ Bm d Ce eps (X.m Γ) := (abs_nonneg _).trans (hK6 Γ 0 σ)
  have hem : 1 ≤ Real.exp (β * X.m Γ) := Real.one_le_exp (mul_nonneg hβ (Nat.cast_nonneg _))
  have hmem : X.m Γ ∈ X.sizes := mem_image_of_mem _ (mem_univ Γ)
  -- the low term
  have hlo : |X.Clo CB M Nst Γ σ| ≤
      2 * Bm d Ce eps (X.m Γ) * ind (X.F (X.slot Γ) < ((X.NL CB M Nst Γ : ℕ) : ℕ∞)) := by
    unfold Sys.Clo
    by_cases hρ : X.rho (X.slot Γ) < X.NL CB M Nst Γ
    · rw [ind_true hρ, one_mul]
      by_cases hF : X.F (X.slot Γ) < ((X.NL CB M Nst Γ : ℕ) : ℕ∞)
      · rw [ind_true hF, mul_one]
        have hA : |X.Aref CB M Nst Γ σ| ≤ Bm d Ce eps (X.m Γ) := by
          unfold Sys.Aref; split_ifs <;> exact hK6 Γ _ σ
        calc |X.A Γ (X.rho (X.slot Γ)) σ - X.Aref CB M Nst Γ σ|
            ≤ |X.A Γ (X.rho (X.slot Γ)) σ| + |X.Aref CB M Nst Γ σ| := abs_sub _ _
          _ ≤ Bm d Ce eps (X.m Γ) + Bm d Ce eps (X.m Γ) := add_le_add (hK6 Γ _ σ) hA
          _ = 2 * Bm d Ce eps (X.m Γ) := by ring
      · rw [ind_false hF, mul_zero]
        have hρS : X.rho (X.slot Γ) = X.S (X.slot Γ) := by
          by_contra hne
          have hlt : X.rho (X.slot Γ) < X.S (X.slot Γ) := lt_of_le_of_ne (X.rho_le_S _) hne
          apply hF; rw [X.F_eq_of_rho_lt_S _ hlt]; exact_mod_cast hρ
        have hSN : X.S (X.slot Γ) < X.NL CB M Nst Γ := hρS ▸ hρ
        unfold Sys.Aref; rw [if_pos hSN, hρS, sub_self, abs_zero]
    · rw [ind_false hρ, zero_mul, abs_zero]
      exact mul_nonneg (mul_nonneg (by norm_num) hB0) (ind_nonneg _)
  have hlo2 : 2 * ind (X.F (X.slot Γ) < ((X.NL CB M Nst Γ : ℕ) : ℕ∞)) ≤
      Real.exp (β * X.m Γ) * X.dlo CB M Nst β (X.slot Γ) := by
    by_cases hF : X.F (X.slot Γ) < ((X.NL CB M Nst Γ : ℕ) : ℕ∞)
    · rw [ind_true hF]
      have hterm : Real.exp (-(2 * β * X.m Γ)) ≤ ∑ m ∈ X.sizes, Real.exp (-(2 * β * m)) *
          ind (X.F (X.slot Γ) < ((Ng M Nst (gOf CB m) : ℕ) : ℕ∞)) := by
        have h1 := single_le_sum (f := fun m : ℕ => Real.exp (-(2 * β * m)) *
          ind (X.F (X.slot Γ) < ((Ng M Nst (gOf CB m) : ℕ) : ℕ∞)))
          (fun m _ => mul_nonneg (Real.exp_pos _).le (ind_nonneg _)) hmem
        have hF' : X.F (X.slot Γ) < ((Ng M Nst (gOf CB (X.m Γ)) : ℕ) : ℕ∞) := hF
        rwa [ind_true hF', mul_one] at h1
      have hsq : Real.exp (-(β * X.m Γ)) ≤ Real.sqrt (∑ m ∈ X.sizes, Real.exp (-(2 * β * m)) *
          ind (X.F (X.slot Γ) < ((Ng M Nst (gOf CB m) : ℕ) : ℕ∞))) := by
        have e : Real.exp (-(2 * β * X.m Γ)) = Real.exp (-(β * X.m Γ)) ^ 2 := by
          rw [← Real.exp_nat_mul]; ring_nf
        rw [e] at hterm
        calc Real.exp (-(β * X.m Γ)) = Real.sqrt (Real.exp (-(β * X.m Γ)) ^ 2) :=
              (Real.sqrt_sq (Real.exp_pos _).le).symm
          _ ≤ _ := Real.sqrt_le_sqrt hterm
      unfold Sys.dlo
      have : Real.exp (β * X.m Γ) * Real.exp (-(β * X.m Γ)) = 1 := by
        rw [← Real.exp_add]; simp
      nlinarith [Real.exp_pos (β * X.m Γ)]
    · rw [ind_false hF, mul_zero]
      exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
  -- the high terms
  have hChi : ∀ r ∈ Ico (X.NL CB M Nst Γ) (X.R (X.slot Γ)), |X.Chi CB M Nst Γ r σ| ≤
      Bm d Ce eps (X.m Γ) * X.Lsc (X.slot Γ) (gOf CB (X.m Γ)) r σ := by
    intro r hr
    obtain ⟨hNr, hrR⟩ := mem_Ico.1 hr
    have hd := hU1 Γ r σ hNr hrR
    unfold Sys.Chi Sys.Lsc
    rw [abs_mul, abs_mul]
    have hi0 : |ind (X.NL CB M Nst Γ ≤ X.rho (X.slot Γ))| ≤ 1 := by
      rw [abs_of_nonneg (ind_nonneg _)]; exact ind_le_one _
    have hg0 := abs_nonneg (X.gate (X.slot Γ) (gOf CB (X.m Γ)) r σ)
    have hA0 := abs_nonneg (X.A Γ r σ - X.A Γ (r + 1) σ)
    calc |ind (X.NL CB M Nst Γ ≤ X.rho (X.slot Γ))| * |X.gate (X.slot Γ) (gOf CB (X.m Γ)) r σ| *
          |X.A Γ r σ - X.A Γ (r + 1) σ|
        ≤ 1 * |X.gate (X.slot Γ) (gOf CB (X.m Γ)) r σ| * |X.A Γ r σ - X.A Γ (r + 1) σ| := by
          gcongr
      _ ≤ 1 * |X.gate (X.slot Γ) (gOf CB (X.m Γ)) r σ| * (Bm d Ce eps (X.m Γ) *
            ∑ y ∈ X.obs (X.slot Γ) (gOf CB (X.m Γ)), |X.dt y r σ|) := by gcongr
      _ = _ := by ring
  have hLs0 : ∀ r, 0 ≤ X.Lsc (X.slot Γ) (gOf CB (X.m Γ)) r σ := fun r =>
    mul_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (abs_nonneg _)
  have hwcs := wcs_exp (Ico (X.NL CB M Nst Γ) (X.R (X.slot Γ)))
    (fun r => X.Lsc (X.slot Γ) (gOf CB (X.m Γ)) r σ) hLs0 hκ
  have hhi : ∑ r ∈ Ico (X.NL CB M Nst Γ) (X.R (X.slot Γ)),
      Real.exp (κ₁ * r) * X.Lsc (X.slot Γ) (gOf CB (X.m Γ)) r σ ^ 2 ≤
      X.hiSq CB M Nst κ₁ (X.slot Γ) σ := by
    unfold Sys.hiSq
    exact single_le_sum (f := fun m : ℕ => ∑ r ∈ Ico (Ng M Nst (gOf CB m)) (X.R (X.slot Γ)),
      Real.exp (κ₁ * r) * X.Lsc (X.slot Γ) (gOf CB m) r σ ^ 2)
      (fun m _ => sum_nonneg fun r _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) hmem
  have hhigh : ∑ r ∈ Ico (X.NL CB M Nst Γ) (X.R (X.slot Γ)),
      Real.exp (κ * r) * |X.Chi CB M Nst Γ r σ| ≤
      Bm d Ce eps (X.m Γ) * X.dhi CB M Nst κ κ₁ (X.slot Γ) σ := by
    calc ∑ r ∈ Ico (X.NL CB M Nst Γ) (X.R (X.slot Γ)), Real.exp (κ * r) * |X.Chi CB M Nst Γ r σ|
        ≤ ∑ r ∈ Ico (X.NL CB M Nst Γ) (X.R (X.slot Γ)), Real.exp (κ * r) *
            (Bm d Ce eps (X.m Γ) * X.Lsc (X.slot Γ) (gOf CB (X.m Γ)) r σ) :=
          sum_le_sum fun r hr => mul_le_mul_of_nonneg_left (hChi r hr) (Real.exp_pos _).le
      _ = Bm d Ce eps (X.m Γ) * ∑ r ∈ Ico (X.NL CB M Nst Γ) (X.R (X.slot Γ)),
            Real.exp (κ * r) * X.Lsc (X.slot Γ) (gOf CB (X.m Γ)) r σ := by
          rw [mul_sum]; exact sum_congr rfl fun r _ => by ring
      _ ≤ Bm d Ce eps (X.m Γ) * (cKap κ κ₁ * Real.sqrt (X.hiSq CB M Nst κ₁ (X.slot Γ) σ)) := by
          refine mul_le_mul_of_nonneg_left (hwcs.trans ?_) hB0
          exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hhi) (cKap_nonneg κ κ₁)
      _ = Bm d Ce eps (X.m Γ) * X.dhi CB M Nst κ κ₁ (X.slot Γ) σ := rfl
  have hdhi0 : 0 ≤ X.dhi CB M Nst κ κ₁ (X.slot Γ) σ :=
    mul_nonneg (cKap_nonneg κ κ₁) (Real.sqrt_nonneg _)
  have h1 : 2 * Bm d Ce eps (X.m Γ) * ind (X.F (X.slot Γ) < ((X.NL CB M Nst Γ : ℕ) : ℕ∞)) ≤
      Bm d Ce eps (X.m Γ) * (Real.exp (β * X.m Γ) * X.dlo CB M Nst β (X.slot Γ)) := by
    have := mul_le_mul_of_nonneg_left hlo2 hB0
    linarith
  have h2 : Bm d Ce eps (X.m Γ) * X.dhi CB M Nst κ κ₁ (X.slot Γ) σ ≤
      Bm d Ce eps (X.m Γ) * (Real.exp (β * X.m Γ) * X.dhi CB M Nst κ κ₁ (X.slot Γ) σ) := by
    refine mul_le_mul_of_nonneg_left ?_ hB0
    nlinarith
  unfold Sys.dsc
  nlinarith [hlo, hhigh, h1, h2]

end CritFPTAS.SCStops.N
