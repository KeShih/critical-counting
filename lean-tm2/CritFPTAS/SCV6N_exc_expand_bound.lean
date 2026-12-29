import CritFPTAS.SCV6Defs

/-!
# SC-V6 node `exc_expand_bound`: `(V7)` substitution, exceptional factor bounds, and `{1, ℓ_{ε₀}}` expansion (`proof/pivots.md:78–81`)
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CritFPTAS
namespace SCV6
namespace N

open Finset AH MvPolynomial

private lemma cstar_pos_exc {d : ℕ} (hd : 2 ≤ d) : 0 < AH.cstar d := by
  have h := AH.cstar_mul_eq hd
  have h1 : 0 < (1 - AH.p0 d)⁻¹ := inv_pos.2 (by linarith [AH.p0_lt_one (d := d) (by omega)])
  have h2 : 0 < qd d := qd_pos hd
  by_contra hc
  push Not at hc
  have : AH.cstar d * (1 - AH.p0 d)⁻¹ * qd d ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hc h1.le) h2.le
  linarith

private lemma norm_sideFacC_le {d : ℕ} (hd : 2 ≤ d) (W : ℝ) (hW : 1 ≤ W)
    {Bk ak σ D E x y : ℂ} (hBk : ‖Bk‖ ≤ W) (hak : ‖ak‖ ≤ 1 + W) (hσ : ‖σ‖ ≤ 1 + W)
    (hD : ‖D‖ ≤ 1) (hE : ‖E‖ ≤ 1) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ‖sideFacC d Bk ak D E σ x y‖ ≤
      1 + (W * (1 + 2) + (1 + W) * ((1 - AH.p0 d)⁻¹ * 2)) *
        ((AH.pd d * (2 + W) + (1 + W)) * (qd d)⁻¹) := by
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hp0 : 0 ≤ AH.p0 d := (AH.p0_pos d).le
  have hp01 : AH.p0 d < 1 := AH.p0_lt_one (d := d) (by omega)
  have h1p0 : 0 < 1 - AH.p0 d := by linarith
  have hpd0 : 0 ≤ AH.pd d := by unfold AH.pd; positivity
  have hq0 : 0 < qd d := qd_pos hd
  have hv' : ‖x * D + y * E‖ ≤ 2 := by
    calc ‖x * D + y * E‖ ≤ ‖x * D‖ + ‖y * E‖ := norm_add_le _ _
      _ = ‖x‖ * ‖D‖ + ‖y‖ * ‖E‖ := by rw [norm_mul, norm_mul]
      _ ≤ 1 * 1 + 1 * 1 := add_le_add (mul_le_mul hx hD (norm_nonneg _) zero_le_one)
            (mul_le_mul hy hE (norm_nonneg _) zero_le_one)
      _ = 2 := by ring
  have h1Bk : ‖1 - Bk‖ ≤ 1 + W :=
    (norm_sub_le 1 Bk).trans (by rw [norm_one]; linarith)
  have h1ak : ‖1 - ak‖ ≤ 2 + W :=
    (norm_sub_le 1 ak).trans (by rw [norm_one]; linarith)
  have hp0v : ‖(AH.p0 d : ℂ) + (x * D + y * E)‖ ≤ 1 + 2 := by
    refine (norm_add_le _ _).trans (add_le_add ?_ hv')
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hp0]; exact hp01.le
  have hinv_v : ‖(((1 - AH.p0 d)⁻¹ : ℝ) : ℂ) * (x * D + y * E)‖ ≤ (1 - AH.p0 d)⁻¹ * 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 h1p0.le)]
    exact mul_le_mul_of_nonneg_left hv' (inv_nonneg.2 h1p0.le)
  have hfac1 : ‖Bk * ((AH.p0 d : ℂ) + (x * D + y * E)) +
      (1 - Bk) * ((((1 - AH.p0 d)⁻¹ : ℝ) : ℂ) * (x * D + y * E))‖ ≤
      W * (1 + 2) + (1 + W) * ((1 - AH.p0 d)⁻¹ * 2) := by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul]
      exact mul_le_mul hBk hp0v (norm_nonneg _) (by linarith)
    · rw [norm_mul]
      exact mul_le_mul h1Bk hinv_v (norm_nonneg _) (by linarith)
  have hfac2 : ‖((AH.pd d : ℂ) * (1 - ak) - σ) / (qd d : ℂ)‖ ≤
      (AH.pd d * (2 + W) + (1 + W)) * (qd d)⁻¹ := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq0, div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.2 hq0.le)
    refine (norm_sub_le _ _).trans (add_le_add ?_ hσ)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hpd0]
    exact mul_le_mul_of_nonneg_left h1ak hpd0
  unfold sideFacC
  dsimp only
  refine (norm_add_le 1 _).trans ?_
  rw [norm_one, norm_mul]
  exact add_le_add le_rfl (mul_le_mul hfac1 hfac2 (norm_nonneg _) (by positivity))

private lemma norm_hcEC_le {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (b : V → ℝ) (hb : ∀ v, 0 ≤ b v) (T : Finset V) (f : Finset V → ℂ) :
    ‖hcEC G b T f‖ ≤ SCClock.hcE G b T (fun J => ‖f J‖) := by
  have hZw : 0 < SCClock.Zw G b T := SCClock.Zw_pos hb T
  unfold hcEC SCClock.hcE
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hZw]
  refine div_le_div_of_nonneg_right ?_ hZw.le
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun J _ => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Finset.prod_nonneg fun v _ => hb v)]

private lemma extAct_omitLab_nn_exc {V : Type*} [DecidableEq V] {d : ℕ} (hd : 2 ≤ d)
    (ε0 : ℝ) (hε0 : 0 < ε0) (hε0' : ε0 ≤ 1 / 2) (X Y' S : Finset V) (v : V) :
    0 ≤ SCArms.extAct d X (omitLab d ε0 Y' S) v := by
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hlam : 0 ≤ lamc d := (lamc_pos hd).le
  unfold SCArms.extAct SCArms.rootAct omitLab
  split_ifs
  · have hp0 : AH.p0 d ≤ 1 / 2 := by
      unfold AH.p0; rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    have hden : 0 < 1 + AH.p0 d / ((d : ℝ) - 1) := by
      have : 0 ≤ AH.p0 d / ((d : ℝ) - 1) := div_nonneg (AH.p0_pos d).le (by linarith)
      linarith
    exact div_nonneg (mul_nonneg hlam (by linarith)) hden.le
  · have hden : 0 < 1 + ε0 / ((d : ℝ) - 1) := by
      have : 0 ≤ ε0 / ((d : ℝ) - 1) := div_nonneg hε0.le (by linarith)
      linarith
    exact div_nonneg (mul_nonneg hlam (by linarith)) hden.le
  · simp [hlam]
  · exact hlam

private lemma norm_eval_maskSpinP_le {t R : ℕ} (W : ℝ) (hW : 1 ≤ W)
    {z : Fin (t + R) → ℂ} (hz : ∀ k : Fin t, ‖winC R z k‖ ≤ W)
    (k : Fin t) (Ik : Bool) :
    ‖MvPolynomial.eval z (maskSpinP t R k Ik)‖ ≤ 1 + W := by
  unfold maskSpinP
  rw [map_mul, map_sub, map_one, eval_C, norm_mul]
  have hwin : MvPolynomial.eval z (winMonom t R k) = winC R z k := by
    unfold winMonom winC; simp [map_prod]
  rw [hwin]
  have h1 : ‖1 - winC R z k‖ ≤ 1 + W := (norm_sub_le 1 _).trans (by rw [norm_one]; linarith [hz k])
  have h2 : ‖AH.b2c Ik‖ ≤ 1 := by cases Ik <;> simp [AH.b2c]
  exact (mul_le_mul h1 h2 (norm_nonneg _) (by linarith)).trans (by linarith)

private lemma eval_sideFacP_exc (d M : ℕ) (BkP akP σP : MvPolynomial (Fin M) ℂ)
    (D E x y : ℂ) (z : Fin M → ℂ) :
    MvPolynomial.eval z (sideFacP d BkP akP σP D E x y) =
      sideFacC d (MvPolynomial.eval z BkP) (MvPolynomial.eval z akP) D E (MvPolynomial.eval z σP) x y := by
  unfold sideFacP sideFacC
  simp only [map_add, map_mul, map_sub, map_one, eval_C]
  ring

private lemma excPureEval_norm_le {d m t R : ℕ} (hd : 2 ≤ d)
    {V : Type*} [Fintype V] [DecidableEq V] (P : DirectedProblem V d)
    (Qd : AH.Quadrature d m) (w : Word d t) (ρ : Fin t → Fin m) (Y' : Finset V)
    {x y : ℂ} (hx1 : ‖x‖ ≤ 1) (hy1 : ‖y‖ ≤ 1)
    {z : Fin (t + R) → ℂ} {W : ℝ} (hW1 : 1 ≤ W) (hwin : ∀ k : Fin t, ‖winC R z k‖ ≤ W)
    {bN : ℕ} (hbN1 : 1 ≤ bN)
    (hdef_le : ∑ k : Fin t, pivDeficit P w Y' k ≤ 2 * bN)
    (hchords_le : (pivChords P w).card ≤ bN)
    (hterm_le : (termPivEdges P w).card ≤ bN)
    (hexc_le : (excSideSlots P w Y').card ≤ bN)
    (I_piv : Fin t → Bool) (σ_term : Bool) :
    let A : ℝ := 1 + W
    let M_side : ℝ := 1 + (W * (1 + 2) + A * ((1 - AH.p0 d)⁻¹ * 2)) *
        ((AH.pd d * (2 + W) + A) * (qd d)⁻¹)
    let M_def : ℝ := (qd d)⁻¹ * (2 + W)
    let M_pure : ℝ := max 1 (lamc d) * M_def ^ 2 * (1 + A ^ 2) * (1 + A) * M_side
    ‖excPureEval P Qd R w ρ Y' x y z I_piv σ_term‖ ≤ M_pure ^ bN := by
  dsimp only
  have hq0 : 0 < qd d := qd_pos hd
  have hq1 : qd d < 1 := qd_lt_one hd
  have hqinv1 : 1 ≤ (qd d)⁻¹ := (one_le_inv₀ hq0).2 hq1.le
  have h1p0 : 0 < 1 - AH.p0 d := by linarith [AH.p0_lt_one (d := d) (by omega)]
  set A : ℝ := 1 + W
  set M_side : ℝ := 1 + (W * (1 + 2) + A * ((1 - AH.p0 d)⁻¹ * 2)) *
      ((AH.pd d * (2 + W) + A) * (qd d)⁻¹)
  have hM_side1 : 1 ≤ M_side := by
    have hpd0 : 0 ≤ AH.pd d := by unfold AH.pd; positivity
    have : 0 ≤ (W * (1 + 2) + A * ((1 - AH.p0 d)⁻¹ * 2)) *
        ((AH.pd d * (2 + W) + A) * (qd d)⁻¹) := by positivity
    linarith
  set M_def : ℝ := (qd d)⁻¹ * (2 + W)
  have hM_def1 : 1 ≤ M_def := by nlinarith
  unfold excPureEval excPureP
  simp only [map_mul, map_prod, norm_mul, norm_prod]
  have hf1 : ‖MvPolynomial.eval z (MvPolynomial.C (if σ_term then (lamc d : ℂ) else 1))‖ ≤
      max 1 (lamc d) := by
    rw [eval_C]; cases σ_term
    · simp
    · simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (lamc_pos hd)]
  have hf2 : ∏ k : Fin t, ‖MvPolynomial.eval z
        (1 + MvPolynomial.C ((((qd d)⁻¹ ^ pivDeficit P w Y' k - 1 : ℝ) : ℂ)) *
          maskSpinP t R k (I_piv k))‖ ≤ (M_def ^ 2) ^ bN := by
    have hk : ∀ k : Fin t, ‖MvPolynomial.eval z
          (1 + MvPolynomial.C ((((qd d)⁻¹ ^ pivDeficit P w Y' k - 1 : ℝ) : ℂ)) *
            maskSpinP t R k (I_piv k))‖ ≤ M_def ^ pivDeficit P w Y' k := by
      intro k
      rw [map_add, map_one, map_mul, eval_C]
      cases hm : pivDeficit P w Y' k with
      | zero => simp
      | succ m' =>
        have hqpow : 1 ≤ (qd d)⁻¹ ^ (m' + 1) := one_le_pow₀ hqinv1
        have hsub_nn : 0 ≤ (qd d)⁻¹ ^ (m' + 1) - 1 := by linarith
        have hmask := norm_eval_maskSpinP_le W hW1 hwin k (I_piv k)
        have hnorm : ‖(1 : ℂ) + (((qd d)⁻¹ ^ (m' + 1) - 1 : ℝ) : ℂ) *
              MvPolynomial.eval z (maskSpinP t R k (I_piv k))‖ ≤
            1 + ((qd d)⁻¹ ^ (m' + 1) - 1) * (1 + W) := by
          refine (norm_add_le 1 _).trans ?_
          rw [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hsub_nn]
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hmask hsub_nn)
        refine hnorm.trans ?_
        have hpow2 : (2 + W) ^ 1 ≤ (2 + W) ^ (m' + 1) :=
          pow_le_pow_right₀ (by linarith) (Nat.succ_pos m')
        rw [pow_one] at hpow2
        have h1 : 1 + ((qd d)⁻¹ ^ (m' + 1) - 1) * (1 + W) ≤ (qd d)⁻¹ ^ (m' + 1) * (2 + W) := by
          nlinarith
        calc _ ≤ (qd d)⁻¹ ^ (m' + 1) * (2 + W) := h1
          _ ≤ (qd d)⁻¹ ^ (m' + 1) * (2 + W) ^ (m' + 1) :=
              mul_le_mul_of_nonneg_left hpow2 (by positivity)
          _ = M_def ^ (m' + 1) := (mul_pow _ _ _).symm
    calc _ ≤ ∏ k : Fin t, M_def ^ pivDeficit P w Y' k :=
          Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun k _ => hk k)
      _ = M_def ^ ∑ k : Fin t, pivDeficit P w Y' k := Finset.prod_pow_eq_pow_sum _ _ _
      _ ≤ M_def ^ (2 * bN) := pow_le_pow_right₀ hM_def1 hdef_le
      _ = (M_def ^ 2) ^ bN := pow_mul M_def 2 bN
  have hf3 : ∏ kk ∈ pivChords P w, ‖MvPolynomial.eval z
        (1 - maskSpinP t R kk.1 (I_piv kk.1) * maskSpinP t R kk.2 (I_piv kk.2))‖ ≤
      (1 + A ^ 2) ^ bN := by
    calc _ ≤ ∏ _kk ∈ pivChords P w, (1 + A ^ 2) := by
          refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun kk _ => ?_
          rw [map_sub, map_one, map_mul]
          refine (norm_sub_le 1 _).trans ?_
          rw [norm_one, norm_mul, sq]
          exact add_le_add le_rfl (mul_le_mul (norm_eval_maskSpinP_le W hW1 hwin _ _)
            (norm_eval_maskSpinP_le W hW1 hwin _ _) (norm_nonneg _) (by linarith))
      _ = (1 + A ^ 2) ^ (pivChords P w).card := by simp
      _ ≤ (1 + A ^ 2) ^ bN := pow_le_pow_right₀ (by nlinarith) hchords_le
  have hf4 : ∏ k ∈ termPivEdges P w, ‖MvPolynomial.eval z
        (1 - MvPolynomial.C (AH.b2c σ_term) * maskSpinP t R k (I_piv k))‖ ≤
      (1 + A) ^ bN := by
    calc _ ≤ ∏ _k ∈ termPivEdges P w, (1 + A) := by
          refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun k _ => ?_
          rw [map_sub, map_one, map_mul, eval_C]
          refine (norm_sub_le 1 _).trans ?_
          rw [norm_one, norm_mul]
          have hst1 : ‖AH.b2c σ_term‖ ≤ 1 := by cases σ_term <;> simp [AH.b2c]
          have hmk := norm_eval_maskSpinP_le W hW1 hwin k (I_piv k)
          exact add_le_add le_rfl ((mul_le_mul hst1 hmk (norm_nonneg _) zero_le_one).trans (by linarith))
      _ = (1 + A) ^ (termPivEdges P w).card := by simp
      _ ≤ (1 + A) ^ bN := pow_le_pow_right₀ (by linarith) hterm_le
  have hf5 : ∏ ks ∈ excSideSlotsPure P w Y', ‖MvPolynomial.eval z
        (sideFacP d (winMonom t R ks.1) (maskSpinP t R ks.1 (I_piv ks.1))
          (pureSlotSpinP P w R I_piv σ_term ks.1 ks.2)
          (SCInterp.dirDs Qd ρ ks.1 : ℂ) (SCInterp.dirEs Qd w ρ ks.1 ks.2 : ℂ) x y)‖ ≤
      M_side ^ bN := by
    have hcard_pure : (excSideSlotsPure P w Y').card ≤ bN :=
      (Finset.card_le_card (Finset.filter_subset _ (excSideSlots P w Y'))).trans hexc_le
    calc _ ≤ ∏ _ks ∈ excSideSlotsPure P w Y', M_side := by
          refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun ks _ => ?_
          rw [eval_sideFacP_exc]
          have hwin_eq : MvPolynomial.eval z (winMonom t R ks.1) = winC R z ks.1 := by
            unfold winMonom winC; simp [map_prod]
          have hσ : ‖MvPolynomial.eval z (pureSlotSpinP P w R I_piv σ_term ks.1 ks.2)‖ ≤ 1 + W := by
            unfold pureSlotSpinP
            cases AH.slotAt P w ks.1 ks.2 with
            | none => simp; linarith
            | some v =>
              dsimp only; split_ifs
              · exact norm_eval_maskSpinP_le W hW1 hwin _ _
              · rw [eval_C]; cases σ_term <;> simp [AH.b2c] <;> linarith
              · simp; linarith
          have hD1 : ‖(SCInterp.dirDs Qd ρ ks.1 : ℂ)‖ ≤ 1 := by
            rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_dirDs_le_one hd Qd ρ ks.1
          have hE1 : ‖(SCInterp.dirEs Qd w ρ ks.1 ks.2 : ℂ)‖ ≤ 1 := by
            rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_dirEs_le_one Qd w ρ ks.1 ks.2
          exact norm_sideFacC_le hd W hW1 (hwin_eq ▸ hwin ks.1)
            (norm_eval_maskSpinP_le W hW1 hwin ks.1 (I_piv ks.1)) hσ hD1 hE1 hx1 hy1
      _ = M_side ^ (excSideSlotsPure P w Y').card := by simp
      _ ≤ M_side ^ bN := pow_le_pow_right₀ hM_side1 hcard_pure
  have hf1' : ‖MvPolynomial.eval z (MvPolynomial.C (if σ_term then (lamc d : ℂ) else 1))‖ ≤
      (max 1 (lamc d)) ^ bN :=
    hf1.trans (le_self_pow₀ (le_max_left _ _) (by omega))
  have hprod_le : ‖MvPolynomial.eval z (MvPolynomial.C (if σ_term then (lamc d : ℂ) else 1))‖ *
        (∏ k : Fin t, ‖MvPolynomial.eval z (1 + MvPolynomial.C ((((qd d)⁻¹ ^ pivDeficit P w Y' k - 1 : ℝ) : ℂ)) *
          maskSpinP t R k (I_piv k))‖) *
        (∏ kk ∈ pivChords P w, ‖MvPolynomial.eval z (1 - maskSpinP t R kk.1 (I_piv kk.1) *
          maskSpinP t R kk.2 (I_piv kk.2))‖) *
        (∏ k ∈ termPivEdges P w, ‖MvPolynomial.eval z (1 - MvPolynomial.C (AH.b2c σ_term) *
          maskSpinP t R k (I_piv k))‖) *
        (∏ ks ∈ excSideSlotsPure P w Y', ‖MvPolynomial.eval z
          (sideFacP d (winMonom t R ks.1) (maskSpinP t R ks.1 (I_piv ks.1))
            (pureSlotSpinP P w R I_piv σ_term ks.1 ks.2)
            (SCInterp.dirDs Qd ρ ks.1 : ℂ) (SCInterp.dirEs Qd w ρ ks.1 ks.2 : ℂ) x y)‖) ≤
      (max 1 (lamc d)) ^ bN * (M_def ^ 2) ^ bN * (1 + A ^ 2) ^ bN * (1 + A) ^ bN * M_side ^ bN := by
    refine mul_le_mul ?_ hf5 (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
    refine mul_le_mul ?_ hf4 (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
    refine mul_le_mul ?_ hf3 (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
    exact mul_le_mul hf1' hf2 (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
  refine hprod_le.trans (le_of_eq ?_)
  simp only [mul_pow]

private lemma excSiteEval_norm_le {d m t R : ℕ} (hd : 2 ≤ d)
    {V : Type*} [Fintype V] [DecidableEq V] (P : DirectedProblem V d)
    (Qd : AH.Quadrature d m) (w : Word d t) (ρ : Fin t → Fin m) (Y' : Finset V)
    (hpiv_inj : Function.Injective (AH.pivAt P w)) (hpiv_mem : ∀ k : Fin t, AH.pivAt P w k ∈ P.S)
    {x y : ℂ} (hx1 : ‖x‖ ≤ 1) (hy1 : ‖y‖ ≤ 1)
    {z : Fin (t + R) → ℂ} {W : ℝ} (hW1 : 1 ≤ W) (hwin : ∀ k : Fin t, ‖winC R z k‖ ≤ W)
    (I_piv : Fin t → Bool) (σ_term : Bool) {v : V} (hvS : v ∈ P.S) (σ_v : Bool) :
    let A : ℝ := 1 + W
    let M_side : ℝ := 1 + (W * (1 + 2) + A * ((1 - AH.p0 d)⁻¹ * 2)) *
        ((AH.pd d * (2 + W) + A) * (qd d)⁻¹)
    ‖excSiteEval P Qd R w ρ Y' x y z I_piv σ_term v σ_v‖ ≤ (1 + A) ^ (d + 1) * M_side ^ (d + 1) := by
  dsimp only
  have hq0 : 0 < qd d := qd_pos hd
  have h1p0 : 0 < 1 - AH.p0 d := by linarith [AH.p0_lt_one (d := d) (by omega)]
  set A : ℝ := 1 + W
  set M_side : ℝ := 1 + (W * (1 + 2) + A * ((1 - AH.p0 d)⁻¹ * 2)) *
      ((AH.pd d * (2 + W) + A) * (qd d)⁻¹)
  have hM_side1 : 1 ≤ M_side := by
    have hpd0 : 0 ≤ AH.pd d := by unfold AH.pd; positivity
    have : 0 ≤ (W * (1 + 2) + A * ((1 - AH.p0 d)⁻¹ * 2)) *
        ((AH.pd d * (2 + W) + A) * (qd d)⁻¹) := by positivity
    linarith
  unfold excSiteEval excSiteP
  simp only [map_mul, map_prod, norm_mul, norm_prod]
  have hs1 : ‖MvPolynomial.eval z (1 - if P.GS.Adj (SCInterp.termV P w) v then
      MvPolynomial.C (AH.b2c σ_term) * MvPolynomial.C (AH.b2c σ_v) else 0)‖ ≤ 1 := by
    split_ifs
    · rw [map_sub, map_one, map_mul, eval_C, eval_C]
      cases σ_term <;> cases σ_v <;> simp [AH.b2c]
    · simp
  have hdeg_piv : ((univ : Finset (Fin t)).filter (fun k => P.GS.Adj (AH.pivAt P w k) v)).card ≤ d + 1 := by
    have hinj : ((univ : Finset (Fin t)).filter (fun k => P.GS.Adj (AH.pivAt P w k) v)).card ≤
        (P.S.filter (fun u => P.GS.Adj v u)).card :=
      Finset.card_le_card_of_injOn (AH.pivAt P w)
        (fun k hk => Finset.mem_filter.2 ⟨hpiv_mem k, (Finset.mem_filter.1 hk).2.symm⟩)
        (fun _ _ _ _ h => hpiv_inj h)
    exact hinj.trans (deg_GS_le P v)
  have hs2 : ∏ k ∈ univ.filter (fun k : Fin t => P.GS.Adj (AH.pivAt P w k) v),
      ‖MvPolynomial.eval z (1 - maskSpinP t R k (I_piv k) * MvPolynomial.C (AH.b2c σ_v))‖ ≤
      (1 + A) ^ (d + 1) := by
    calc _ ≤ ∏ _k ∈ univ.filter (fun k : Fin t => P.GS.Adj (AH.pivAt P w k) v), (1 + A) := by
          refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun k _ => ?_
          rw [map_sub, map_one, map_mul, eval_C]
          refine (norm_sub_le 1 _).trans ?_
          rw [norm_one, norm_mul]
          have hσ1 : ‖AH.b2c σ_v‖ ≤ 1 := by cases σ_v <;> simp [AH.b2c]
          have hmk := norm_eval_maskSpinP_le W hW1 hwin k (I_piv k)
          exact add_le_add le_rfl ((mul_le_mul hmk hσ1 (norm_nonneg _) (by linarith)).trans (by linarith))
      _ = (1 + A) ^ ((univ : Finset (Fin t)).filter (fun k => P.GS.Adj (AH.pivAt P w k) v)).card := by simp
      _ ≤ (1 + A) ^ (d + 1) := pow_le_pow_right₀ (by linarith) hdeg_piv
  have hcard_at : (excSideSlotsAt P w Y' v).card ≤ d + 1 := by
    have hinj : (excSideSlotsAt P w Y' v).card ≤ (P.S.filter (fun u => P.GS.Adj v u)).card := by
      refine Finset.card_le_card_of_injOn (fun ks => AH.pivAt P w ks.1) (fun ks hks => ?_)
        (fun a ha b hb heq => ?_)
      · have hsat := (Finset.mem_filter.1 hks).2
        unfold AH.slotAt at hsat
        cases hba : AH.bareAt P w ks.1 with
        | none => simp [hba] at hsat
        | some bsk =>
          rw [hba] at hsat
          have hcur : bsk.cur = AH.pivAt P w ks.1 := by unfold AH.pivAt; rw [hba]
          have hadj : P.GS.Adj v (AH.pivAt P w ks.1) :=
            ⟨hcur ▸ (P.slot_adj bsk.cur bsk.pred ks.2 v hsat).1.symm, hvS, hpiv_mem ks.1⟩
          exact Finset.mem_filter.2 ⟨hpiv_mem ks.1, hadj⟩
      · have hk : a.1 = b.1 := hpiv_inj heq
        have ha' := (Finset.mem_filter.1 ha).2
        have hb' := (Finset.mem_filter.1 hb).2
        rw [hk] at ha'
        unfold AH.slotAt at ha' hb'
        cases hba : AH.bareAt P w b.1 with
        | none => simp [hba] at ha'
        | some bsk =>
          rw [hba] at ha' hb'
          exact Prod.ext hk (P.slot_inj bsk.cur bsk.pred a.2 b.2 v ha' hb')
    exact hinj.trans (deg_GS_le P v)
  have hs3 : ∏ ks ∈ excSideSlotsAt P w Y' v,
      ‖MvPolynomial.eval z (sideFacP d (winMonom t R ks.1) (maskSpinP t R ks.1 (I_piv ks.1))
        (MvPolynomial.C (AH.b2c σ_v))
        (SCInterp.dirDs Qd ρ ks.1 : ℂ) (SCInterp.dirEs Qd w ρ ks.1 ks.2 : ℂ) x y)‖ ≤
      M_side ^ (d + 1) := by
    calc _ ≤ ∏ _ks ∈ excSideSlotsAt P w Y' v, M_side := by
          refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun ks _ => ?_
          rw [eval_sideFacP_exc, eval_C]
          have hwin_eq : MvPolynomial.eval z (winMonom t R ks.1) = winC R z ks.1 := by
            unfold winMonom winC; simp [map_prod]
          have hσ : ‖AH.b2c σ_v‖ ≤ 1 + W := by cases σ_v <;> simp [AH.b2c] <;> linarith
          have hD1 : ‖(SCInterp.dirDs Qd ρ ks.1 : ℂ)‖ ≤ 1 := by
            rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_dirDs_le_one hd Qd ρ ks.1
          have hE1 : ‖(SCInterp.dirEs Qd w ρ ks.1 ks.2 : ℂ)‖ ≤ 1 := by
            rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_dirEs_le_one Qd w ρ ks.1 ks.2
          exact norm_sideFacC_le hd W hW1 (hwin_eq ▸ hwin ks.1)
            (norm_eval_maskSpinP_le W hW1 hwin ks.1 (I_piv ks.1)) hσ hD1 hE1 hx1 hy1
      _ = M_side ^ (excSideSlotsAt P w Y' v).card := by simp
      _ ≤ M_side ^ (d + 1) := pow_le_pow_right₀ hM_side1 hcard_at
  calc _ ≤ 1 * (1 + A) ^ (d + 1) * M_side ^ (d + 1) :=
        mul_le_mul (mul_le_mul hs1 hs2 (Finset.prod_nonneg fun _ _ => norm_nonneg _) zero_le_one)
          hs3 (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
    _ = (1 + A) ^ (d + 1) * M_side ^ (d + 1) := by ring

set_option maxHeartbeats 550000 in
/-- Substituting `(V7)` into `pivPoly`, bounding exceptional factors, and expanding in `{1, ℓ_{ε₀}}` (`proof/pivots.md:78–81`). -/
theorem exc_expand_bound_proof {d : ℕ} (hd : 2 ≤ d)
    (hWin : WinPerturbBoundStmt) (hBasis : BasisExpand1dStmt d) (hMv : MvV7CouplingStmt)
    (hDecomp : BarePathDecompStmt d) (hExt : ExtGibbsFwStmt d) (hPoly : CpolyV4V5PolyStmt d) :
    ExcExpandBoundStmt d := by
  intro R hR ε0 hε0 hε0'
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hq0 : 0 < qd d := qd_pos hd
  have hq1 : qd d < 1 := qd_lt_one hd
  have hqinv1 : 1 ≤ (qd d)⁻¹ := (one_le_inv₀ hq0).2 hq1.le
  have h1p0 : 0 < 1 - AH.p0 d := by linarith [AH.p0_lt_one (d := d) (by omega)]
  set W : ℝ := (3 / 2 : ℝ) ^ R
  have hW1 : 1 ≤ W := one_le_pow₀ (by norm_num)
  set A : ℝ := 1 + W
  have hA1 : 1 ≤ A := by linarith
  set M_side : ℝ := 1 + (W * (1 + 2) + A * ((1 - AH.p0 d)⁻¹ * 2)) *
      ((AH.pd d * (2 + W) + A) * (qd d)⁻¹)
  have hM_side1 : 1 ≤ M_side := by
    have hpd0 : 0 ≤ AH.pd d := by unfold AH.pd; positivity
    have : 0 ≤ (W * (1 + 2) + A * ((1 - AH.p0 d)⁻¹ * 2)) *
        ((AH.pd d * (2 + W) + A) * (qd d)⁻¹) := by positivity
    linarith
  set M_site : ℝ := (1 + A) ^ (d + 1) * M_side ^ (d + 1)
  have hM_site1 : 1 ≤ M_site :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) (one_le_pow₀ hM_side1)
  set M_def : ℝ := (qd d)⁻¹ * (2 + W)
  have hM_def1 : 1 ≤ M_def := by nlinarith
  set M_pure : ℝ := max 1 (lamc d) * M_def ^ 2 * (1 + A ^ 2) * (1 + A) * M_side
  have hM_pure1 : 1 ≤ M_pure := by
    have h1 : 1 ≤ max 1 (lamc d) := le_max_left _ _
    have h2 : 1 ≤ M_def ^ 2 := one_le_pow₀ hM_def1
    have h3 : 1 ≤ 1 + A ^ 2 := by nlinarith
    have h4 : 1 ≤ 1 + A := by linarith
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) h3) h4) hM_side1
  set M_exp : ℝ := 2 * (1 + 2 / ε0) * M_site
  have hM_exp1 : 1 ≤ M_exp := by
    have h1 : 1 ≤ 1 + 2 / ε0 := by
      have hpos : 0 < 2 / ε0 := by positivity
      linarith
    nlinarith
  set C_exp : ℝ := Real.log (2 * M_pure) + Real.log M_exp
  have hC_exp : 0 ≤ C_exp := add_nonneg (Real.log_nonneg (by linarith)) (Real.log_nonneg hM_exp1)
  refine ⟨C_exp, hC_exp, ?_⟩
  intro m Qd V _ _ P t ht w hlive ρ Y' D hY'ord
  dsimp only
  intro hFar ε ζ x y hε0p hεhalf hx1 hy1 N wt b bt hwt0 hwt1 hbt_err hQ
  set l := SCGreen.barePath P w
  set vs := l.toFinset
  set H := SCForest.exH P l
  set X := SCForest.exX P l
  have hY'X : Y' ⊆ X := hY'ord.trans (SCInterp.ordRoots_subset P w)
  have hD := hDecomp V P ht w hlive
  have hpiv_inj := hD.1
  have hvs_eq := hD.2.2.1
  have hvs_sub := hD.2.2.2.1
  have hDY' := hD.2.2.2.2.2.1 Y' hY'ord
  have hdef_le : ∑ k : Fin t, pivDeficit P w Y' k ≤ 2 + SCInterp.nExc P w + (X \ Y').card :=
    hDY'.2.2.2.2.1
  have hchords_le : (pivChords P w).card ≤ SCInterp.nExc P w := hDY'.2.2.2.2.2.1
  have hterm_le : (termPivEdges P w).card ≤ 1 + SCInterp.nExc P w := hDY'.2.2.2.2.2.2.1
  have hexc_le : (excSideSlots P w Y').card ≤ SCInterp.nExc P w + (X \ Y').card :=
    hDY'.2.2.2.2.2.2.2.1
  have hpiv_mem : ∀ k : Fin t, AH.pivAt P w k ∈ P.S := fun k =>
    hvs_sub (by rw [hvs_eq]; exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ k)))
  have hX_S : ∀ v ∈ X, v ∈ P.S := fun v hv => by
    obtain ⟨-, u, -, hadj⟩ := (Finset.mem_filter.1 hv).2; exact hadj.2.2
  have hν : IsProbFamily (fun _ : Fin (t + R) => wt) := ⟨fun _ => hwt0, fun _ => hwt1⟩
  -- Step 1: Apply `hPoly` and `hMv` to substitute `(V7)`.
  obtain ⟨hCpoly_eq, hDeg, hEvalFac⟩ := hPoly Qd R hR V P ht w hlive ρ Y' hY'ord ζ x y
  have hMv_sub : ∀ (I_piv : Fin t → Bool) (σ_term : Bool) (J : Finset V),
      ∑ β : Fin (t + R) → Bool, (∏ q : Fin (t + R), if β q then ζ else 1 - ζ) *
          MvPolynomial.eval (fun q => AH.b2c (β q)) (pivPoly P Qd R w ht ρ Y' x y I_piv σ_term J) =
        ∑ ξ : Fin (t + R) → Fin N, ((indepLaw (fun _ => wt) ξ : ℝ) : ℂ) *
          MvPolynomial.eval (fun q => bt (ξ q)) (pivPoly P Qd R w ht ρ Y' x y I_piv σ_term J) :=
    fun I_piv σ_term J =>
      (hMv (t + R) (bitDegBound d R) N wt bt ζ hQ _ (hDeg I_piv σ_term J)).symm
  -- Step 2: Uniform window norm bound `‖winC R (bt ∘ ξ) k‖ ≤ W`.
  have hwin_bd : ∀ (ξ : Fin (t + R) → Fin N) (k : Fin t),
      ‖winC R (fun q => bt (ξ q)) k‖ ≤ W := by
    intro ξ k
    unfold winC
    have hw := (hWin R hR ε hε0p.le (fun r => bt (ξ ⟨k.1 + r.1, by omega⟩))
      (fun r => b (ξ ⟨k.1 + r.1, by omega⟩)) (fun r => hbt_err _)).1
    exact hw.trans (pow_le_pow_left₀ (by linarith) (by linarith) R)
  -- Step 3: Uniform bound `‖excPureEval‖ ≤ M_pure ^ bStar`.
  have hpure_bd : ∀ (ξ : Fin (t + R) → Fin N) (I_piv : Fin t → Bool) (σ_term : Bool),
      ‖excPureEval P Qd R w ρ Y' x y (fun q => bt (ξ q)) I_piv σ_term‖ ≤
        M_pure ^ (1 + SCInterp.nExc P w + (X \ Y').card) :=
    fun ξ I_piv σ_term =>
      excPureEval_norm_le hd P Qd w ρ Y' hx1 hy1 hW1 (hwin_bd ξ)
        (by omega : 1 ≤ 1 + SCInterp.nExc P w + (X \ Y').card)
        (by omega) (by omega) (by omega) (by omega) I_piv σ_term
  -- Step 4: Uniform bound `‖excSiteEval v σ_v‖ ≤ M_site` for `v ∈ X \ Y'`.
  have hsite_bd : ∀ (ξ : Fin (t + R) → Fin N) (I_piv : Fin t → Bool) (σ_term : Bool)
      (v : V), v ∈ X \ Y' → ∀ σ_v : Bool,
      ‖excSiteEval P Qd R w ρ Y' x y (fun q => bt (ξ q)) I_piv σ_term v σ_v‖ ≤ M_site :=
    fun ξ I_piv σ_term v hv σ_v =>
      excSiteEval_norm_le hd P Qd w ρ Y' hpiv_inj hpiv_mem hx1 hy1 hW1 (hwin_bd ξ)
        I_piv σ_term (hX_S v (Finset.mem_sdiff.1 hv).1) σ_v
  -- Step 5: Rewrite `evalC3 ζ x y (Cpoly)` by swapping `J` inside `(I_piv, ξ, σ_term)` and expanding in `{1, ℓ_{ε₀}}`.
  have hY'_eq : ∀ (I_piv : Fin t → Bool) (ξ : Fin (t + R) → Fin N) (i : V), i ∈ Y' →
      yTildeAt d (winC R (fun q => bt (ξ q)) (ordOwnerFin P w ht i)) (I_piv (ordOwnerFin P w ht i))
        (SCInterp.dirD P Qd w ρ i) (SCInterp.dirE P Qd w ρ i) x y =
      yTildeFromPair P Qd w ρ bt x y (I_piv, ξ) i := by
    intro I_piv ξ i hi
    have hlt := hDY'.1 i hi
    unfold yTildeFromPair ordOwnerFin
    rw [dif_pos hlt, dif_pos hlt]
  have hCpoly_rew : AH.evalC3 ζ x y (AH.Cpoly P Qd R t w ρ) =
      (((qd d)⁻¹ ^ t / (AH.cstar d * Z P.G (lamc d) P.S) : ℝ) : ℂ) *
        ∑ I_piv : Fin t → Bool, (AH.statLaw d t I_piv : ℂ) *
          ∑ ξ : Fin (t + R) → Fin N, ((indepLaw (fun _ => wt) ξ : ℝ) : ℂ) *
            ∑ σ_term : Bool,
              excPureEval P Qd R w ρ Y' x y (fun q => bt (ξ q)) I_piv σ_term *
              ∑ S ∈ (X \ Y').powerset,
                tensorCoeff d ε0 (X \ Y')
                  (excSiteEval P Qd R w ρ Y' x y (fun q => bt (ξ q)) I_piv σ_term) S *
                ((Ze P w (omitLab d ε0 Y' S) : ℂ) *
                  hcEC H (SCArms.extAct d X (omitLab d ε0 Y' S)) univ
                    (fun J => SCSparse.Fw H X d (omitLab d ε0 Y' S) Y' D (J ∩ D)
                      (yTildeFromPair P Qd w ρ bt x y (I_piv, ξ)))) := by
    rw [hCpoly_eq]
    congr 1
    refine Finset.sum_congr rfl fun I_piv _ => ?_
    congr 1
    simp_rw [hMv_sub]
    -- Swap `∑ J` inside `∑ ξ, ∑ σ_term`.
    have hswap : (∑ J ∈ indepSets H (P.S \ vs), ((lamc d ^ J.card : ℝ) : ℂ) *
          ∑ σ_term : Bool, ∑ ξ : Fin (t + R) → Fin N, ((indepLaw (fun _ => wt) ξ : ℝ) : ℂ) *
            MvPolynomial.eval (fun q => bt (ξ q)) (pivPoly P Qd R w ht ρ Y' x y I_piv σ_term J)) =
        ∑ ξ : Fin (t + R) → Fin N, ((indepLaw (fun _ => wt) ξ : ℝ) : ℂ) *
          ∑ σ_term : Bool, ∑ J ∈ indepSets H (P.S \ vs), ((lamc d ^ J.card : ℝ) : ℂ) *
            MvPolynomial.eval (fun q => bt (ξ q)) (pivPoly P Qd R w ht ρ Y' x y I_piv σ_term J) := by
      have h1 : ∀ J : Finset V,
          ∑ σ_term : Bool, ∑ ξ : Fin (t + R) → Fin N, ((indepLaw (fun _ => wt) ξ : ℝ) : ℂ) *
            MvPolynomial.eval (fun q => bt (ξ q)) (pivPoly P Qd R w ht ρ Y' x y I_piv σ_term J) =
          ∑ ξ : Fin (t + R) → Fin N, ((indepLaw (fun _ => wt) ξ : ℝ) : ℂ) *
            ∑ σ_term : Bool, MvPolynomial.eval (fun q => bt (ξ q)) (pivPoly P Qd R w ht ρ Y' x y I_piv σ_term J) := fun J => by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun ξ _ => (Finset.mul_sum _ _ _).symm
      simp_rw [h1, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ξ _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun σ_term _ => Finset.sum_congr rfl fun J _ => by ring
    rw [hswap]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun σ_term _ => ?_
    -- Expand `∏_{X \ Y'} excSiteEval` via `hBasis.2` and apply `hExt`.
    have hB := (hBasis.2 V (X \ Y') ε0 hε0 hε0'
      (excSiteEval P Qd R w ρ Y' x y (fun q => bt (ξ q)) I_piv σ_term)
      M_site (by linarith) (fun v hv σ_v => hsite_bd ξ I_piv σ_term v hv σ_v)).1
    have hJsum : (∑ J ∈ indepSets H (P.S \ vs), ((lamc d ^ J.card : ℝ) : ℂ) *
          MvPolynomial.eval (fun q => bt (ξ q)) (pivPoly P Qd R w ht ρ Y' x y I_piv σ_term J)) =
        excPureEval P Qd R w ρ Y' x y (fun q => bt (ξ q)) I_piv σ_term *
          ∑ S ∈ (X \ Y').powerset,
            tensorCoeff d ε0 (X \ Y')
              (excSiteEval P Qd R w ρ Y' x y (fun q => bt (ξ q)) I_piv σ_term) S *
            ∑ J ∈ indepSets H (P.S \ vs), ((lamc d ^ J.card : ℝ) : ℂ) *
              (∏ i ∈ Y', SCSparse.ellC d (yTildeFromPair P Qd w ρ bt x y (I_piv, ξ) i) (decide (i ∈ J))) *
              (∏ v ∈ X \ Y', SCSparse.ellC d ((omitLab d ε0 Y' S v : ℝ) : ℂ) (decide (v ∈ J))) := by
      have hterm : ∀ J ∈ indepSets H (P.S \ vs),
          ((lamc d ^ J.card : ℝ) : ℂ) *
            MvPolynomial.eval (fun q => bt (ξ q)) (pivPoly P Qd R w ht ρ Y' x y I_piv σ_term J) =
          excPureEval P Qd R w ρ Y' x y (fun q => bt (ξ q)) I_piv σ_term *
            ∑ S ∈ (X \ Y').powerset,
              tensorCoeff d ε0 (X \ Y')
                (excSiteEval P Qd R w ρ Y' x y (fun q => bt (ξ q)) I_piv σ_term) S *
              (((lamc d ^ J.card : ℝ) : ℂ) *
                (∏ i ∈ Y', SCSparse.ellC d (yTildeFromPair P Qd w ρ bt x y (I_piv, ξ) i) (decide (i ∈ J))) *
                (∏ v ∈ X \ Y', SCSparse.ellC d ((omitLab d ε0 Y' S v : ℝ) : ℂ) (decide (v ∈ J)))) := by
        intro J _
        rw [hEvalFac I_piv σ_term J (fun q => bt (ξ q)), hB J]
        have hY_congr : (∏ i ∈ Y', SCSparse.ellC d
              (yTildeAt d (winC R (fun q => bt (ξ q)) (ordOwnerFin P w ht i))
                (I_piv (ordOwnerFin P w ht i)) (SCInterp.dirD P Qd w ρ i) (SCInterp.dirE P Qd w ρ i) x y)
              (decide (i ∈ J))) =
            ∏ i ∈ Y', SCSparse.ellC d (yTildeFromPair P Qd w ρ bt x y (I_piv, ξ) i) (decide (i ∈ J)) :=
          Finset.prod_congr rfl fun i hi => by rw [hY'_eq I_piv ξ i hi]
        rw [hY_congr, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun S _ => ?_
        have hS_congr : (∏ v ∈ X \ Y', SCSparse.ellC d (if v ∈ S then (ε0 : ℂ) else 0) (decide (v ∈ J))) =
            ∏ v ∈ X \ Y', SCSparse.ellC d ((omitLab d ε0 Y' S v : ℝ) : ℂ) (decide (v ∈ J)) :=
          Finset.prod_congr rfl fun v hv => by
            have hnv : v ∉ Y' := (Finset.mem_sdiff.1 hv).2
            unfold omitLab; rw [if_neg hnv]
            by_cases hvS : v ∈ S <;> simp [hvS]
        rw [hS_congr]; ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun S _ => by rw [← Finset.mul_sum]
    rw [hJsum]
    congr 1
    refine Finset.sum_congr rfl fun S hS => ?_
    congr 1
    exact (hExt V P w hlive Y' D S ε0 hY'X hFar (Finset.mem_powerset.1 hS) hε0 hε0').2.2
      (yTildeFromPair P Qd w ρ bt x y (I_piv, ξ))
  -- Step 6: Take norms and apply triangle inequality.
  have hpref_nn : 0 ≤ (qd d)⁻¹ ^ t / (AH.cstar d * Z P.G (lamc d) P.S) :=
    div_nonneg (pow_nonneg (inv_nonneg.2 hq0.le) t)
      (mul_pos (cstar_pos_exc hd) (Z_pos (G := P.G) (lamc_pos hd).le P.S)).le
  set bN : ℕ := 1 + SCInterp.nExc P w + (X \ Y').card
  have hCpoly_norm : ‖AH.evalC3 ζ x y (AH.Cpoly P Qd R t w ρ)‖ ≤
      ((2 : ℝ) * M_pure ^ bN * ((1 + 2 / ε0) * M_site) ^ (X \ Y').card) *
        ∑ S ∈ (X \ Y').powerset,
          ((qd d)⁻¹ ^ t * Ze P w (omitLab d ε0 Y' S) / (AH.cstar d * Z P.G (lamc d) P.S)) *
            SCClock.hcE H (SCArms.extAct d X (omitLab d ε0 Y' S)) univ
              (fun J => prodChainExp d t R (fun _ => wt)
                (fun p => ‖SCSparse.Fw H X d (omitLab d ε0 Y' S) Y' D (J ∩ D)
                  (yTildeFromPair P Qd w ρ bt x y p)‖)) := by
    rw [hCpoly_rew, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hpref_nn]
    have hsum_norm : ‖∑ I_piv : Fin t → Bool, (AH.statLaw d t I_piv : ℂ) *
          ∑ ξ : Fin (t + R) → Fin N, ((indepLaw (fun _ => wt) ξ : ℝ) : ℂ) *
            ∑ σ_term : Bool,
              excPureEval P Qd R w ρ Y' x y (fun q => bt (ξ q)) I_piv σ_term *
              ∑ S ∈ (X \ Y').powerset,
                tensorCoeff d ε0 (X \ Y')
                  (excSiteEval P Qd R w ρ Y' x y (fun q => bt (ξ q)) I_piv σ_term) S *
                ((Ze P w (omitLab d ε0 Y' S) : ℂ) *
                  hcEC H (SCArms.extAct d X (omitLab d ε0 Y' S)) univ
                    (fun J => SCSparse.Fw H X d (omitLab d ε0 Y' S) Y' D (J ∩ D)
                      (yTildeFromPair P Qd w ρ bt x y (I_piv, ξ))))‖ ≤
        ∑ I_piv : Fin t → Bool, AH.statLaw d t I_piv *
          ∑ ξ : Fin (t + R) → Fin N, indepLaw (fun _ => wt) ξ *
            ((2 : ℝ) * M_pure ^ bN * ((1 + 2 / ε0) * M_site) ^ (X \ Y').card) *
              ∑ S ∈ (X \ Y').powerset,
                Ze P w (omitLab d ε0 Y' S) *
                  SCClock.hcE H (SCArms.extAct d X (omitLab d ε0 Y' S)) univ
                    (fun J => ‖SCSparse.Fw H X d (omitLab d ε0 Y' S) Y' D (J ∩ D)
                      (yTildeFromPair P Qd w ρ bt x y (I_piv, ξ))‖) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun I_piv _ => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (AH.statLaw_nonneg hd t I_piv)]
      refine mul_le_mul_of_nonneg_left ?_ (AH.statLaw_nonneg hd t I_piv)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ξ _ => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (indepLaw_nonneg hν ξ), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (indepLaw_nonneg hν ξ)
      have hσ_bd : ∀ σ_term : Bool,
          ‖excPureEval P Qd R w ρ Y' x y (fun q => bt (ξ q)) I_piv σ_term *
            ∑ S ∈ (X \ Y').powerset,
              tensorCoeff d ε0 (X \ Y')
                (excSiteEval P Qd R w ρ Y' x y (fun q => bt (ξ q)) I_piv σ_term) S *
              ((Ze P w (omitLab d ε0 Y' S) : ℂ) *
                hcEC H (SCArms.extAct d X (omitLab d ε0 Y' S)) univ
                  (fun J => SCSparse.Fw H X d (omitLab d ε0 Y' S) Y' D (J ∩ D)
                    (yTildeFromPair P Qd w ρ bt x y (I_piv, ξ))))‖ ≤
          M_pure ^ bN * ((1 + 2 / ε0) * M_site) ^ (X \ Y').card *
            ∑ S ∈ (X \ Y').powerset,
              Ze P w (omitLab d ε0 Y' S) *
                SCClock.hcE H (SCArms.extAct d X (omitLab d ε0 Y' S)) univ
                  (fun J => ‖SCSparse.Fw H X d (omitLab d ε0 Y' S) Y' D (J ∩ D)
                    (yTildeFromPair P Qd w ρ bt x y (I_piv, ξ))‖) := by
        intro σ_term
        have hB2 := (hBasis.2 V (X \ Y') ε0 hε0 hε0'
          (excSiteEval P Qd R w ρ Y' x y (fun q => bt (ξ q)) I_piv σ_term)
          M_site (by linarith) (fun v hv σ_v => hsite_bd ξ I_piv σ_term v hv σ_v)).2
        rw [norm_mul, mul_assoc]
        refine mul_le_mul (hpure_bd ξ I_piv σ_term) ?_ (norm_nonneg _) (by positivity)
        rw [Finset.mul_sum]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun S hS => ?_)
        have hZePos := (hExt V P w hlive Y' D S ε0 hY'X hFar (Finset.mem_powerset.1 hS) hε0 hε0').1
        have hact_nn := extAct_omitLab_nn_exc hd ε0 hε0 hε0' X Y' S
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hZePos]
        exact mul_le_mul (hB2 S hS)
          (mul_le_mul_of_nonneg_left (norm_hcEC_le H _ hact_nn univ _) hZePos.le)
          (mul_nonneg hZePos.le (norm_nonneg _)) (by positivity)
      calc ‖∑ σ_term : Bool, _‖
          ≤ ∑ σ_term : Bool, ‖_‖ := norm_sum_le _ _
        _ ≤ ∑ _σ_term : Bool, (M_pure ^ bN * ((1 + 2 / ε0) * M_site) ^ (X \ Y').card *
              ∑ S ∈ (X \ Y').powerset, Ze P w (omitLab d ε0 Y' S) *
                SCClock.hcE H (SCArms.extAct d X (omitLab d ε0 Y' S)) univ
                  (fun J => ‖SCSparse.Fw H X d (omitLab d ε0 Y' S) Y' D (J ∩ D)
                    (yTildeFromPair P Qd w ρ bt x y (I_piv, ξ))‖)) := Finset.sum_le_sum fun σ _ => hσ_bd σ
        _ = (2 : ℝ) * M_pure ^ bN * ((1 + 2 / ε0) * M_site) ^ (X \ Y').card * _ := by
              rw [Fintype.sum_bool]; ring
    refine (mul_le_mul_of_nonneg_left hsum_norm hpref_nn).trans (le_of_eq ?_)
    -- Swap `∑ S` outside `∑ I_piv, ∑ ξ` and swap `hcE` with `prodChainExp`.
    have hswapS : ∀ (I_piv : Fin t → Bool),
        ∑ ξ : Fin (t + R) → Fin N, indepLaw (fun _ => wt) ξ *
            ((2 : ℝ) * M_pure ^ bN * ((1 + 2 / ε0) * M_site) ^ (X \ Y').card) *
              ∑ S ∈ (X \ Y').powerset,
                Ze P w (omitLab d ε0 Y' S) *
                  SCClock.hcE H (SCArms.extAct d X (omitLab d ε0 Y' S)) univ
                    (fun J => ‖SCSparse.Fw H X d (omitLab d ε0 Y' S) Y' D (J ∩ D)
                      (yTildeFromPair P Qd w ρ bt x y (I_piv, ξ))‖) =
          ((2 : ℝ) * M_pure ^ bN * ((1 + 2 / ε0) * M_site) ^ (X \ Y').card) *
            ∑ S ∈ (X \ Y').powerset, Ze P w (omitLab d ε0 Y' S) *
              ∑ ξ : Fin (t + R) → Fin N, indepLaw (fun _ => wt) ξ *
                SCClock.hcE H (SCArms.extAct d X (omitLab d ε0 Y' S)) univ
                  (fun J => ‖SCSparse.Fw H X d (omitLab d ε0 Y' S) Y' D (J ∩ D)
                    (yTildeFromPair P Qd w ρ bt x y (I_piv, ξ))‖) := fun I_piv => by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun S _ => ?_
      exact Finset.sum_congr rfl fun ξ _ => by ring
    simp_rw [hswapS]
    have hpull : (qd d)⁻¹ ^ t / (AH.cstar d * Z P.G (lamc d) P.S) *
          ∑ I_piv : Fin t → Bool, AH.statLaw d t I_piv *
            (((2 : ℝ) * M_pure ^ bN * ((1 + 2 / ε0) * M_site) ^ (X \ Y').card) *
              ∑ S ∈ (X \ Y').powerset, Ze P w (omitLab d ε0 Y' S) *
                ∑ ξ : Fin (t + R) → Fin N, indepLaw (fun _ => wt) ξ *
                  SCClock.hcE H (SCArms.extAct d X (omitLab d ε0 Y' S)) univ
                    (fun J => ‖SCSparse.Fw H X d (omitLab d ε0 Y' S) Y' D (J ∩ D)
                      (yTildeFromPair P Qd w ρ bt x y (I_piv, ξ))‖)) =
        ((2 : ℝ) * M_pure ^ bN * ((1 + 2 / ε0) * M_site) ^ (X \ Y').card) *
          ∑ S ∈ (X \ Y').powerset,
            ((qd d)⁻¹ ^ t * Ze P w (omitLab d ε0 Y' S) / (AH.cstar d * Z P.G (lamc d) P.S)) *
              ∑ I_piv : Fin t → Bool, AH.statLaw d t I_piv *
                ∑ ξ : Fin (t + R) → Fin N, indepLaw (fun _ => wt) ξ *
                  SCClock.hcE H (SCArms.extAct d X (omitLab d ε0 Y' S)) univ
                    (fun J => ‖SCSparse.Fw H X d (omitLab d ε0 Y' S) Y' D (J ∩ D)
                      (yTildeFromPair P Qd w ρ bt x y (I_piv, ξ))‖) := by
      have h1 : ∀ I_piv : Fin t → Bool,
          AH.statLaw d t I_piv *
            (((2 : ℝ) * M_pure ^ bN * ((1 + 2 / ε0) * M_site) ^ (X \ Y').card) *
              ∑ S ∈ (X \ Y').powerset, Ze P w (omitLab d ε0 Y' S) *
                ∑ ξ : Fin (t + R) → Fin N, indepLaw (fun _ => wt) ξ *
                  SCClock.hcE H (SCArms.extAct d X (omitLab d ε0 Y' S)) univ
                    (fun J => ‖SCSparse.Fw H X d (omitLab d ε0 Y' S) Y' D (J ∩ D)
                      (yTildeFromPair P Qd w ρ bt x y (I_piv, ξ))‖)) =
          ((2 : ℝ) * M_pure ^ bN * ((1 + 2 / ε0) * M_site) ^ (X \ Y').card) *
            ∑ S ∈ (X \ Y').powerset, Ze P w (omitLab d ε0 Y' S) *
              (AH.statLaw d t I_piv *
                ∑ ξ : Fin (t + R) → Fin N, indepLaw (fun _ => wt) ξ *
                  SCClock.hcE H (SCArms.extAct d X (omitLab d ε0 Y' S)) univ
                    (fun J => ‖SCSparse.Fw H X d (omitLab d ε0 Y' S) Y' D (J ∩ D)
                      (yTildeFromPair P Qd w ρ bt x y (I_piv, ξ))‖)) := fun I_piv => by
        rw [← mul_assoc, mul_comm (AH.statLaw d t I_piv), mul_assoc, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun S _ => by ring
      simp_rw [h1, ← Finset.mul_sum]
      rw [Finset.sum_comm, ← mul_assoc, mul_comm ((qd d)⁻¹ ^ t / _), mul_assoc, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [← Finset.mul_sum, ← mul_assoc]
      congr 1; ring
    rw [hpull]
    congr 1
    refine Finset.sum_congr rfl fun S _ => ?_
    congr 1
    -- Swap `prodChainExp` and `SCClock.hcE`.
    unfold prodChainExp SCClock.hcE
    simp_rw [Finset.sum_div, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner_sw : ∀ I_piv : Fin t → Bool,
        ∑ ξ : Fin (t + R) → Fin N, ∑ J ∈ indepSets H univ,
            AH.statLaw d t I_piv * (indepLaw (fun _ => wt) ξ *
              ((∏ v ∈ J, SCArms.extAct d X (omitLab d ε0 Y' S) v) *
                ‖SCSparse.Fw H X d (omitLab d ε0 Y' S) Y' D (J ∩ D)
                  (yTildeFromPair P Qd w ρ bt x y (I_piv, ξ))‖ /
                SCClock.Zw H (SCArms.extAct d X (omitLab d ε0 Y' S)) univ)) =
          ∑ J ∈ indepSets H univ, ∑ ξ : Fin (t + R) → Fin N,
            AH.statLaw d t I_piv * (indepLaw (fun _ => wt) ξ *
              ((∏ v ∈ J, SCArms.extAct d X (omitLab d ε0 Y' S) v) *
                ‖SCSparse.Fw H X d (omitLab d ε0 Y' S) Y' D (J ∩ D)
                  (yTildeFromPair P Qd w ρ bt x y (I_piv, ξ))‖ /
                SCClock.Zw H (SCArms.extAct d X (omitLab d ε0 Y' S)) univ)) := fun _ => Finset.sum_comm
    have hinner_l : ∑ I_piv : Fin t → Bool, ∑ ξ : Fin (t + R) → Fin N, ∑ J ∈ indepSets H univ,
          AH.statLaw d t I_piv * (indepLaw (fun _ => wt) ξ *
            ((∏ v ∈ J, SCArms.extAct d X (omitLab d ε0 Y' S) v) *
              ‖SCSparse.Fw H X d (omitLab d ε0 Y' S) Y' D (J ∩ D)
                (yTildeFromPair P Qd w ρ bt x y (I_piv, ξ))‖ /
              SCClock.Zw H (SCArms.extAct d X (omitLab d ε0 Y' S)) univ)) =
        ∑ J ∈ indepSets H univ, ∑ I_piv : Fin t → Bool, ∑ ξ : Fin (t + R) → Fin N,
          ((∏ v ∈ J, SCArms.extAct d X (omitLab d ε0 Y' S) v) *
            (AH.statLaw d t I_piv * (indepLaw (fun _ => wt) ξ *
              ‖SCSparse.Fw H X d (omitLab d ε0 Y' S) Y' D (J ∩ D)
                (yTildeFromPair P Qd w ρ bt x y (I_piv, ξ))‖)) /
            SCClock.Zw H (SCArms.extAct d X (omitLab d ε0 Y' S)) univ) := by
      simp_rw [hinner_sw]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun J _ => Finset.sum_congr rfl fun I_piv _ =>
        Finset.sum_congr rfl fun ξ _ => by ring
    calc ∑ ξ : Fin (t + R) → Fin N, ∑ I_piv : Fin t → Bool, ∑ J ∈ indepSets H univ,
            AH.statLaw d t I_piv * (indepLaw (fun _ => wt) ξ *
              ((∏ v ∈ J, SCArms.extAct d X (omitLab d ε0 Y' S) v) *
                ‖SCSparse.Fw H X d (omitLab d ε0 Y' S) Y' D (J ∩ D)
                  (yTildeFromPair P Qd w ρ bt x y (I_piv, ξ))‖ /
                SCClock.Zw H (SCArms.extAct d X (omitLab d ε0 Y' S)) univ))
        = ∑ I_piv : Fin t → Bool, ∑ ξ : Fin (t + R) → Fin N, ∑ J ∈ indepSets H univ,
            AH.statLaw d t I_piv * (indepLaw (fun _ => wt) ξ *
              ((∏ v ∈ J, SCArms.extAct d X (omitLab d ε0 Y' S) v) *
                ‖SCSparse.Fw H X d (omitLab d ε0 Y' S) Y' D (J ∩ D)
                  (yTildeFromPair P Qd w ρ bt x y (I_piv, ξ))‖ /
                SCClock.Zw H (SCArms.extAct d X (omitLab d ε0 Y' S)) univ)) := Finset.sum_comm
      _ = ∑ J ∈ indepSets H univ, ∑ I_piv : Fin t → Bool, ∑ ξ : Fin (t + R) → Fin N,
            ((∏ v ∈ J, SCArms.extAct d X (omitLab d ε0 Y' S) v) *
              (AH.statLaw d t I_piv * (indepLaw (fun _ => wt) ξ *
                ‖SCSparse.Fw H X d (omitLab d ε0 Y' S) Y' D (J ∩ D)
                  (yTildeFromPair P Qd w ρ bt x y (I_piv, ξ))‖)) /
              SCClock.Zw H (SCArms.extAct d X (omitLab d ε0 Y' S)) univ) := hinner_l
      _ = ∑ J ∈ indepSets H univ, (∑ I_piv : Fin t → Bool, ∑ ξ : Fin (t + R) → Fin N,
            ((∏ v ∈ J, SCArms.extAct d X (omitLab d ε0 Y' S) v) *
              (AH.statLaw d t I_piv * (indepLaw (fun _ => wt) ξ *
                ‖SCSparse.Fw H X d (omitLab d ε0 Y' S) Y' D (J ∩ D)
                  (yTildeFromPair P Qd w ρ bt x y (I_piv, ξ))‖)))) /
            SCClock.Zw H (SCArms.extAct d X (omitLab d ε0 Y' S)) univ := by
          refine Finset.sum_congr rfl fun J _ => ?_
          simp_rw [← Finset.sum_div]
  -- Step 7: Bound `2 * M_pure ^ bN * ((1 + 2/ε0) * M_site) ^ |X \ Y'| ≤ exp(C_exp * bStar) / 2 ^ |X \ Y'|`.
  have hpref_bd : (2 : ℝ) * M_pure ^ bN * ((1 + 2 / ε0) * M_site) ^ (X \ Y').card ≤
      Real.exp (C_exp * bStar P w Y') / (2 : ℝ) ^ (X \ Y').card := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (X \ Y').card)]
    have hbStar_eq : bStar P w Y' = (bN : ℝ) := by unfold bStar; push_cast [bN]; ring
    have h2_le : (2 : ℝ) ≤ (2 : ℝ) ^ bN := le_self_pow₀ (by norm_num) (by omega)
    have h1 : (2 : ℝ) * M_pure ^ bN * ((1 + 2 / ε0) * M_site) ^ (X \ Y').card * (2 : ℝ) ^ (X \ Y').card =
        ((2 : ℝ) * M_pure ^ bN) * M_exp ^ (X \ Y').card := by
      dsimp only [M_exp]
      rw [mul_assoc, ← mul_pow]; ring
    rw [h1]
    have hA_le : (2 : ℝ) * M_pure ^ bN ≤ (2 * M_pure) ^ bN := by
      rw [mul_pow 2 M_pure bN]; exact mul_le_mul_of_nonneg_right h2_le (pow_nonneg (zero_le_one.trans hM_pure1) bN)
    have hB_le : M_exp ^ (X \ Y').card ≤ M_exp ^ bN := pow_le_pow_right₀ hM_exp1 (by omega)
    have hlog1 : (2 * M_pure) ^ bN = Real.exp ((bN : ℝ) * Real.log (2 * M_pure)) := by
      rw [Real.exp_natCast_mul, Real.exp_log (mul_pos zero_lt_two (zero_lt_one.trans_le hM_pure1))]
    have hlog2 : M_exp ^ bN = Real.exp ((bN : ℝ) * Real.log M_exp) := by
      rw [Real.exp_natCast_mul, Real.exp_log (zero_lt_one.trans_le hM_exp1)]
    calc ((2 : ℝ) * M_pure ^ bN) * M_exp ^ (X \ Y').card
        ≤ (2 * M_pure) ^ bN * M_exp ^ bN := mul_le_mul hA_le hB_le (by positivity) (by positivity)
      _ = Real.exp ((bN : ℝ) * Real.log (2 * M_pure) + (bN : ℝ) * Real.log M_exp) := by
          rw [hlog1, hlog2, ← Real.exp_add]
      _ = Real.exp (C_exp * bStar P w Y') := by rw [hbStar_eq]; dsimp only [C_exp]; congr 1; ring
  have hsum_nn : 0 ≤ ∑ S ∈ (X \ Y').powerset,
      ((qd d)⁻¹ ^ t * Ze P w (omitLab d ε0 Y' S) / (AH.cstar d * Z P.G (lamc d) P.S)) *
        SCClock.hcE H (SCArms.extAct d X (omitLab d ε0 Y' S)) univ
          (fun J => prodChainExp d t R (fun _ => wt)
            (fun p => ‖SCSparse.Fw H X d (omitLab d ε0 Y' S) Y' D (J ∩ D)
              (yTildeFromPair P Qd w ρ bt x y p)‖)) := by
    refine Finset.sum_nonneg fun S hS => ?_
    have hZePos := (hExt V P w hlive Y' D S ε0 hY'X hFar (Finset.mem_powerset.1 hS) hε0 hε0').1
    have hact_nn := extAct_omitLab_nn_exc hd ε0 hε0 hε0' X Y' S
    refine mul_nonneg (div_nonneg (mul_nonneg (pow_nonneg (inv_nonneg.2 hq0.le) t) hZePos.le)
      (mul_pos (cstar_pos_exc hd) (Z_pos (G := P.G) (lamc_pos hd).le P.S)).le) ?_
    unfold SCClock.hcE
    refine div_nonneg (Finset.sum_nonneg fun J _ => mul_nonneg
      (Finset.prod_nonneg fun v _ => hact_nn v)
      (prodChainExp_nonneg hd t R hν fun _ => norm_nonneg _)) (SCClock.Zw_pos hact_nn univ).le
  exact hCpoly_norm.trans (mul_le_mul_of_nonneg_right hpref_bd hsum_nn)

end N
end SCV6
end CritFPTAS
