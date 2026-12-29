import CritFPTAS.SCB26Defs

/-!
# SC-B26 node proof: `b26_tot_bare`

Proves `SCB26.N.b26_tot_bare` (`SCB26Nodes.lean:32`, `combination.md:23-28`, `PARAMS-SC.md` row 60).
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CritFPTAS.SCB26.N

open Finset Real
open CritFPTAS.SCB26
open CritFPTAS.Probe2A5 (cstar b26K Q1Word biasBare)

/-- Node proof for `b26_tot_bare` (`combination.md:23-28`, `PARAMS-SC.md` row 60). -/
theorem b26_tot_bare_proof {d : ℕ} (hd : 2 ≤ d) (hR : RObsQ1Stmt d) : B26TotBareStmt d := by
  obtain ⟨ha, hRobs⟩ := hR 2 (by omega)
  constructor
  · intro cU CU cQ KQ C₀ CQ hcU hCU hcQ hKQ hC₀
    have hcU' : 0 < cstar cU CU cQ := Probe2A5.cstar_pos hcU hCU hcQ
    have hcD : 0 < cTotRouteD d cU CU cQ C₀ := by
      unfold cTotRouteD; exact div_pos (lt_min hcU' (div_pos ha hC₀)) (by norm_num)
    refine ⟨hcD, fun V _ _ m P Qd n T t Sp St _ μ Zw ℰU hμ0 hμ1 hZw0 hℰ0 hU7 hQ1 τ => ?_⟩
    set K := b26K (max KQ (2 * Real.exp (aObs d))) CQ cQ
    have hK0 : 0 ≤ K := le_trans hcQ.le (le_max_right _ _)
    have hRHS0 : 0 ≤ K * (2 * (n : ℝ) + 2) ^ K * Real.exp (K * T) := by positivity
    rcases lt_or_ge T 0 with hT | hT
    · rw [AH.bareE_eq_zero_of_neg' P Qd n hT]; exact hRHS0
    · obtain ⟨hR0, -, -, h1R⟩ := hRobs V P t
      have hU := Probe2A5.b26_bare hd P Qd n T t μ hμ0 hμ1 Zw hZw0 ℰU hcU hCU hcQ hU7 hQ1 τ
      rw [Probe2A5.bareE_free hd] at hU ⊢
      let wt : Word d t → ℝ := fun w => if (P.bareRun w).isSome then mass d t else 0
      let M : Word d t → ℝ := fun w => AH.maskBare P n T w
      let E1 : Word d t → Sp → ℝ := fun w σ => if (P.bareRun w).isSome then ℰU w σ τ else 0
      let E2 : Word d t → Sp → ℝ := fun w _ => C₀ * (1 + rObs P t w)
      have hR_bound : ∑ w : Word d t, wt w * M w * ∑ σ, μ τ σ *
          Real.exp ((aObs d / C₀) * E2 w σ) ≤ 2 * Real.exp (aObs d) := by
        calc ∑ w : Word d t, wt w * M w * ∑ σ, μ τ σ * Real.exp ((aObs d / C₀) * E2 w σ)
            ≤ ∑ w : Word d t, (if (P.bareRun w).isSome then
                mass d t * Real.exp (aObs d * (1 + rObs P t w)) else 0) := by
              refine sum_le_sum fun w _ => ?_
              have e' : ∀ σ, aObs d / C₀ * E2 w σ = aObs d * (1 + rObs P t w) := fun _ => by
                dsimp only [E2]; field_simp
              simp_rw [e', ← sum_mul]
              dsimp only [wt, M]
              split_ifs
              · have h1 := Probe2A5.maskBare_le_one P n T w
                have h2 := Probe2A5.maskBare_nonneg P n T w
                have h3 := hμ1 τ
                have h4 : 0 ≤ ∑ σ, μ τ σ := sum_nonneg fun σ _ => hμ0 τ σ
                have h5 : 0 ≤ Real.exp (aObs d * (1 + rObs P t w)) := (Real.exp_pos _).le
                have h6 := Probe2A5.mass_nonneg d t
                calc mass d t * AH.maskBare P n T w *
                      ((∑ σ, μ τ σ) * Real.exp (aObs d * (1 + rObs P t w)))
                    ≤ mass d t * 1 * (1 * Real.exp (aObs d * (1 + rObs P t w))) := by gcongr
                  _ = mass d t * Real.exp (aObs d * (1 + rObs P t w)) := by ring
              · simp
          _ ≤ 2 * Real.exp (aObs d) := h1R
      have hsum := Probe2A5.adm_finsum (Ω := Word d t) (Sp := Sp)
        (Finset.univ : Finset (Fin 2)) Finset.univ_nonempty wt M (fun _ => μ τ)
        ![E1, E2] ![cstar cU CU cQ, aObs d / C₀]
        ![KQ * (2 * (n : ℝ) + 2) ^ CQ * Real.exp (cQ * T), 2 * Real.exp (aObs d)]
        (c₀ := cTotRouteD d cU CU cQ C₀)
        (fun w => by dsimp only [wt]; split_ifs <;> simp [Probe2A5.mass_nonneg])
        (Probe2A5.maskBare_nonneg P n T) (fun _ => hμ0 τ)
        (fun k _ w σ => by
          fin_cases k
          · simp only [Fin.zero_eta, Matrix.cons_val_zero, E1]
            split_ifs with hw
            · exact hℰ0 w hw σ τ
            · exact le_rfl
          · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, E2]
            exact mul_nonneg hC₀.le (add_nonneg zero_le_one (hR0 w)))
        hcD.le
        (fun k _ => by
          simp only [card_univ, Fintype.card_fin, Nat.cast_ofNat]
          fin_cases k
          · simp only [Fin.zero_eta, Matrix.cons_val_zero]
            unfold cTotRouteD; linarith [min_le_left (cstar cU CU cQ) (aObs d / C₀)]
          · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
            unfold cTotRouteD; linarith [min_le_right (cstar cU CU cQ) (aObs d / C₀)])
        (fun k _ => by
          fin_cases k
          · refine le_trans (le_of_eq ?_) hU
            refine sum_congr rfl fun w _ => ?_
            dsimp only [wt, M, E1]; split_ifs with hw <;> simp [hw]
          · exact hR_bound)
      simp only [Fin.sum_univ_two, card_univ, Fintype.card_fin, Nat.cast_ofNat,
        Matrix.cons_val_zero, Matrix.cons_val_one] at hsum
      have hlhs : ∑ w : Word d t, (if (P.bareRun w).isSome then mass d t else 0) *
          AH.maskBare P n T w * ∑ σ, μ τ σ * Real.exp (cTotRouteD d cU CU cQ C₀ *
            (ℰU w σ τ + C₀ * (1 + rObs P t w))) =
          ∑ w : Word d t, wt w * M w * ∑ σ, μ τ σ * Real.exp (cTotRouteD d cU CU cQ C₀ *
            (E1 w σ + E2 w σ)) := by
        refine sum_congr rfl fun w _ => ?_
        dsimp only [wt, M, E1, E2]; split_ifs <;> simp
      rw [hlhs]
      refine hsum.trans ?_
      have hpow1 : (1 : ℝ) ≤ (2 * (n : ℝ) + 2) ^ CQ :=
        one_le_pow₀ (by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith)
      have hexp1 : (1 : ℝ) ≤ Real.exp (cQ * T) := Real.one_le_exp (mul_nonneg hcQ.le hT)
      have hprod1 : (1 : ℝ) ≤ (2 * (n : ℝ) + 2) ^ CQ * Real.exp (cQ * T) :=
        one_le_mul_of_one_le_of_one_le hpow1 hexp1
      have hM0 : 0 ≤ max KQ (2 * Real.exp (aObs d)) := le_trans hKQ (le_max_left _ _)
      have h1 : KQ * (2 * (n : ℝ) + 2) ^ CQ * Real.exp (cQ * T) ≤
          max KQ (2 * Real.exp (aObs d)) * (2 * (n : ℝ) + 2) ^ CQ * Real.exp (cQ * T) := by
        have hp : 0 ≤ (2 * (n : ℝ) + 2) ^ CQ * Real.exp (cQ * T) := by positivity
        nlinarith [le_max_left KQ (2 * Real.exp (aObs d))]
      have h2 : 2 * Real.exp (aObs d) ≤
          max KQ (2 * Real.exp (aObs d)) * (2 * (n : ℝ) + 2) ^ CQ * Real.exp (cQ * T) := by
        have h2a : 2 * Real.exp (aObs d) ≤ max KQ (2 * Real.exp (aObs d)) := le_max_right _ _
        have h2b : 0 ≤ 2 * Real.exp (aObs d) := by positivity
        calc 2 * Real.exp (aObs d)
            = (2 * Real.exp (aObs d)) * 1 := (mul_one _).symm
          _ ≤ max KQ (2 * Real.exp (aObs d)) * ((2 * (n : ℝ) + 2) ^ CQ * Real.exp (cQ * T)) :=
              mul_le_mul h2a hprod1 zero_le_one hM0
          _ = max KQ (2 * Real.exp (aObs d)) * (2 * (n : ℝ) + 2) ^ CQ * Real.exp (cQ * T) := by ring
      have havg : (KQ * (2 * (n : ℝ) + 2) ^ CQ * Real.exp (cQ * T) + 2 * Real.exp (aObs d)) / 2 ≤
          max KQ (2 * Real.exp (aObs d)) * (2 * (n : ℝ) + 2) ^ CQ * Real.exp (cQ * T) := by linarith
      exact havg.trans (Probe2A5.shape_le hM0 hT)
  · intro cU CU cQ KQ cRO KRO cQRO C₀ CQ CRO hcU hCU hcQ hKQ hcRO hKRO hcQRO hC₀
    have hcU' : 0 < cstar cU CU cQ := Probe2A5.cstar_pos hcU hCU hcQ
    have hcE : 0 < cTotRouteE d cU CU cQ cRO C₀ := by
      unfold cTotRouteE; exact div_pos (lt_min (lt_min hcU' hcRO) (div_pos ha hC₀)) (by norm_num)
    refine ⟨hcE, fun V _ _ m P Qd n T t Sp St _ μ Zw ℰU ℰRO hμ0 hμ1 hZw0 hℰU0 hℰRO0 hU7 hRO hQ1 τ => ?_⟩
    set Mmax := max (max KQ KRO) (2 * Real.exp (aObs d))
    set Cmax := max CQ CRO
    set cmax := max cQ cQRO
    set K := b26K Mmax Cmax cmax
    have hK0 : 0 ≤ K := le_trans (le_trans hcQ.le (le_max_left _ _)) (le_max_right _ _)
    have hRHS0 : 0 ≤ K * (2 * (n : ℝ) + 2) ^ K * Real.exp (K * T) := by positivity
    rcases lt_or_ge T 0 with hT | hT
    · rw [AH.bareE_eq_zero_of_neg' P Qd n hT]; exact hRHS0
    · obtain ⟨hR0, -, hQ1R, -⟩ := hRobs V P t
      have hU := Probe2A5.b26_bare hd P Qd n T t μ hμ0 hμ1 Zw hZw0 ℰU hcU hCU hcQ hU7 hQ1 τ
      have hROτ := hRO τ
      rw [Probe2A5.bareE_free hd] at hU hROτ ⊢
      let wt : Word d t → ℝ := fun w => if (P.bareRun w).isSome then mass d t else 0
      let M : Word d t → ℝ := fun w => AH.maskBare P n T w
      let E1 : Word d t → Sp → ℝ := fun w σ => if (P.bareRun w).isSome then ℰU w σ τ else 0
      let E3 : Word d t → Sp → ℝ := fun w σ => if (P.bareRun w).isSome then ℰRO w σ τ else 0
      have h3 := Probe2A5.b26_tot (Ω := Word d t) (Sp := Sp) wt M (fun _ => μ τ) E1 E3 (rObs P t)
        (fun w => by dsimp only [wt]; split_ifs <;> simp [Probe2A5.mass_nonneg])
        (Probe2A5.maskBare_nonneg P n T) (Probe2A5.maskBare_le_one P n T)
        (fun _ => hμ0 τ) (fun _ => hμ1 τ)
        (fun w σ => by dsimp only [E1]; split_ifs with hw; exact hℰU0 w hw σ τ; exact le_rfl)
        (fun w σ => by dsimp only [E3]; split_ifs with hw; exact hℰRO0 w hw σ τ; exact le_rfl)
        hR0 hC₀ hcU' hcRO ha
        (by
          refine le_trans (le_of_eq ?_) hU
          refine sum_congr rfl fun w _ => ?_
          dsimp only [wt, M, E1]; split_ifs <;> simp)
        (by
          refine le_trans (le_of_eq ?_) hROτ
          refine sum_congr rfl fun w _ => ?_
          dsimp only [wt, M, E3]; split_ifs <;> simp)
        (by
          refine le_trans (le_of_eq ?_) hQ1R
          refine sum_congr rfl fun w _ => ?_
          dsimp only [wt]; split_ifs <;> simp [rObs])
      have hlhs : ∑ w : Word d t, (if (P.bareRun w).isSome then mass d t else 0) *
          AH.maskBare P n T w * ∑ σ, μ τ σ * Real.exp (cTotRouteE d cU CU cQ cRO C₀ *
            (ℰU w σ τ + C₀ * (1 + rObs P t w) + ℰRO w σ τ)) =
          ∑ w : Word d t, wt w * M w * ∑ σ, μ τ σ *
            Real.exp (min (min (cstar cU CU cQ) cRO) (aObs d / C₀) / 3 *
              (E1 w σ + C₀ * (1 + rObs P t w) + E3 w σ)) := by
        refine sum_congr rfl fun w _ => ?_
        dsimp only [wt, M, E1, E3, cTotRouteE]; split_ifs <;> simp
      rw [hlhs]
      refine h3.trans ?_
      have hb1 : (1 : ℝ) ≤ 2 * (n : ℝ) + 2 := by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith
      have hM0 : 0 ≤ Mmax := le_trans hKQ (le_trans (le_max_left _ _) (le_max_left _ _))
      have hbound1 : KQ * (2 * (n : ℝ) + 2) ^ CQ * Real.exp (cQ * T) ≤
          Mmax * (2 * (n : ℝ) + 2) ^ Cmax * Real.exp (cmax * T) := by
        have h1 : KQ ≤ Mmax := le_trans (le_max_left _ _) (le_max_left _ _)
        have h2 : (2 * (n : ℝ) + 2) ^ CQ ≤ (2 * (n : ℝ) + 2) ^ Cmax :=
          pow_le_pow_right₀ hb1 (le_max_left _ _)
        have h3' : Real.exp (cQ * T) ≤ Real.exp (cmax * T) :=
          Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_max_left _ _) hT)
        exact mul_le_mul (mul_le_mul h1 h2 (by positivity) hM0) h3' (Real.exp_pos _).le (by positivity)
      have hbound2 : Real.exp (aObs d) * 2 ≤
          Mmax * (2 * (n : ℝ) + 2) ^ Cmax * Real.exp (cmax * T) := by
        have h1 : Real.exp (aObs d) * 2 ≤ Mmax := by
          have := le_max_right (max KQ KRO) (2 * Real.exp (aObs d)); linarith
        have h2 : (1 : ℝ) ≤ (2 * (n : ℝ) + 2) ^ Cmax * Real.exp (cmax * T) :=
          one_le_mul_of_one_le_of_one_le (one_le_pow₀ hb1)
            (Real.one_le_exp (mul_nonneg (le_trans hcQ.le (le_max_left _ _)) hT))
        calc Real.exp (aObs d) * 2 = (Real.exp (aObs d) * 2) * 1 := (mul_one _).symm
          _ ≤ Mmax * ((2 * (n : ℝ) + 2) ^ Cmax * Real.exp (cmax * T)) :=
              mul_le_mul h1 h2 zero_le_one hM0
          _ = Mmax * (2 * (n : ℝ) + 2) ^ Cmax * Real.exp (cmax * T) := by ring
      have hbound3 : KRO * (2 * (n : ℝ) + 2) ^ CRO * Real.exp (cQRO * T) ≤
          Mmax * (2 * (n : ℝ) + 2) ^ Cmax * Real.exp (cmax * T) := by
        have h1 : KRO ≤ Mmax := le_trans (le_max_right _ _) (le_max_left _ _)
        have h2 : (2 * (n : ℝ) + 2) ^ CRO ≤ (2 * (n : ℝ) + 2) ^ Cmax :=
          pow_le_pow_right₀ hb1 (le_max_right _ _)
        have h3' : Real.exp (cQRO * T) ≤ Real.exp (cmax * T) :=
          Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_max_right _ _) hT)
        exact mul_le_mul (mul_le_mul h1 h2 (by positivity) hM0) h3' (Real.exp_pos _).le (by positivity)
      have havg : (KQ * (2 * (n : ℝ) + 2) ^ CQ * Real.exp (cQ * T) +
            Real.exp (aObs d) * 2 +
            KRO * (2 * (n : ℝ) + 2) ^ CRO * Real.exp (cQRO * T)) / 3 ≤
          Mmax * (2 * (n : ℝ) + 2) ^ Cmax * Real.exp (cmax * T) := by linarith
      exact havg.trans (Probe2A5.shape_le hM0 hT)

end CritFPTAS.SCB26.N
