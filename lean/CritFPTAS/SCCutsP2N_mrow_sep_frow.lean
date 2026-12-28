import CritFPTAS.SCCutsP2Defs
import CritFPTAS.SCCutsPreFinal

/-!
# CUTS-P2 node `mrow_sep_frow`: proof (`mrow_sep_frow_proof`, type `MrowSepFrowStmt`)

Separation identity `M_i = (1 - E[σ_a | σ_{B_i}]) F_i` with vacancy lower bound `(1 + λ_c)⁻¹`
when `a ∉ bdry d T` (`proof/cuts.md:22`).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset

namespace CritFPTAS.SCCutsP2.N

open CritFPTAS.SCCutsP2

section helpers

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private lemma hcWeight_nonneg {lam : V → ℝ} (hlam : ∀ v, 0 ≤ lam v) (σ : V → Bool) :
    0 ≤ SCProb.hcWeight G lam σ := by
  unfold SCProb.hcWeight
  split_ifs
  · exact Finset.prod_nonneg fun z _ => hlam z
  · exact le_rfl

private lemma hcWeight_false (lam : V → ℝ) : SCProb.hcWeight G lam (fun _ => false) = 1 := by
  unfold SCProb.hcWeight
  have hocc : SCProb.occSet (fun _ : V => false) = ∅ := by
    ext z; simp [SCProb.occSet]
  rw [hocc, if_pos (by intro u hu; exact (notMem_empty u hu).elim), Finset.prod_empty]

private lemma hcZ_pos {lam : V → ℝ} (hlam : ∀ v, 0 ≤ lam v) :
    0 < ∑ τ, SCProb.hcWeight G lam τ := by
  have hle : SCProb.hcWeight G lam (fun _ => false) ≤ ∑ τ, SCProb.hcWeight G lam τ :=
    Finset.single_le_sum (fun τ _ => hcWeight_nonneg G hlam τ) (mem_univ _)
  rw [hcWeight_false] at hle
  linarith

private lemma isIndep_of_hcMu_pos {lam : V → ℝ} (hlam : ∀ v, 0 ≤ lam v) {σ : V → Bool}
    (hσ : 0 < SCProb.hcMu G lam σ) : IsIndep G (SCProb.occSet σ) := by
  by_contra hni
  have hw0 : SCProb.hcWeight G lam σ = 0 := by unfold SCProb.hcWeight; rw [if_neg hni]
  unfold SCProb.hcMu at hσ
  rw [hw0, zero_div] at hσ
  exact lt_irrefl 0 hσ

private lemma occSet_update_false (σ : V → Bool) (a : V) :
    SCProb.occSet (Function.update σ a false) = (SCProb.occSet σ).erase a := by
  ext z
  simp only [SCProb.occSet, mem_filter, mem_univ, true_and, mem_erase]
  by_cases hza : z = a
  · subst hza; simp
  · simp [hza]

private lemma isIndep_update_false {σ : V → Bool} (h : IsIndep G (SCProb.occSet σ)) (a : V) :
    IsIndep G (SCProb.occSet (Function.update σ a false)) := by
  rw [occSet_update_false]
  intro u hu v hv
  exact h u (mem_of_mem_erase hu) v (mem_of_mem_erase hv)

private lemma muC_update_false_pos {d : ℕ} (hd : 2 ≤ d) {σ : V → Bool}
    (hσ : 0 < SCCutsPre.muC G d σ) (a : V) :
    0 < SCCutsPre.muC G d (Function.update σ a false) := by
  have hlam : ∀ _ : V, 0 ≤ lamc d := fun _ => (lamc_pos hd).le
  have hind := isIndep_update_false G (isIndep_of_hcMu_pos G hlam hσ) a
  unfold SCCutsPre.muC SCProb.hcMu
  refine div_pos ?_ (hcZ_pos G hlam)
  unfold SCProb.hcWeight
  rw [if_pos hind]
  exact Finset.prod_pos fun _ _ => lamc_pos hd

private lemma muC_le_lamc_mul_update_false {d : ℕ} (hd : 2 ≤ d) (τ : V → Bool) (a : V)
    (hta : τ a = true) :
    SCCutsPre.muC G d τ ≤ lamc d * SCCutsPre.muC G d (Function.update τ a false) := by
  have hlam : ∀ _ : V, 0 ≤ lamc d := fun _ => (lamc_pos hd).le
  have hZ := hcZ_pos G hlam
  unfold SCCutsPre.muC SCProb.hcMu
  rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ hZ.le
  by_cases hind : IsIndep G (SCProb.occSet τ)
  · have hind' := isIndep_update_false G hind a
    have ha_mem : a ∈ SCProb.occSet τ := by simp [SCProb.occSet, hta]
    unfold SCProb.hcWeight
    rw [if_pos hind, if_pos hind', occSet_update_false]
    rw [← Finset.mul_prod_erase (SCProb.occSet τ) (fun _ => lamc d) ha_mem]
  · have hw0 : SCProb.hcWeight G (fun _ => lamc d) τ = 0 := by
      unfold SCProb.hcWeight; rw [if_neg hind]
    rw [hw0]
    exact mul_nonneg (lamc_pos hd).le (hcWeight_nonneg G hlam _)

end helpers

/-- Separation identity `M_i = (1 - E[σ_a|σ_{B_i}]) F_i` and vacancy lower bound (`proof/cuts.md:22`). -/
theorem mrow_sep_frow_proof {d : ℕ} (hd : 2 ≤ d) : MrowSepFrowStmt d := by
  intro V _ _ G _ a x T hax haB σ hσ
  set μ := SCCutsPre.muC G d with hμdef
  set B := SCCutsPre.bdry d T with hBdef
  have hprob := SCProb.hcMu_prob G (fun _ => lamc d) (fun _ => (lamc_pos hd).le)
  have hμ0 : ∀ τ, 0 ≤ μ τ := hprob.1
  set A : Finset (V → Bool) := univ.filter (fun τ => ∀ z ∈ B, τ z = σ z) with hAdef
  set A0 : Finset (V → Bool) := A.filter (fun τ => τ a = false) with hA0def
  set A1 : Finset (V → Bool) := A.filter (fun τ => τ a = true) with hA1def
  have hdisj : Disjoint A0 A1 := by
    rw [Finset.disjoint_left]
    intro τ h0 h1
    have e0 : τ a = false := (mem_filter.1 h0).2
    have e1 : τ a = true := (mem_filter.1 h1).2
    rw [e0] at e1; exact Bool.false_ne_true e1
  have hunion : A0 ∪ A1 = A := by
    ext τ
    simp only [A0, A1, mem_union, mem_filter]
    cases hta : τ a <;> simp
  have hA0_eq : A0 = univ.filter (fun τ => ∀ z ∈ insert a B, τ z = Function.update σ a false z) := by
    ext τ
    simp only [A0, A, mem_filter, mem_univ, true_and, mem_insert]
    constructor
    · rintro ⟨hBτ, hta⟩ z (rfl | hzB)
      · simpa using hta
      · have hza : z ≠ a := fun h => haB (h ▸ hzB)
        rw [Function.update_of_ne hza]
        exact hBτ z hzB
    · intro h
      refine ⟨fun z hzB => ?_, ?_⟩
      · have hza : z ≠ a := fun h' => haB (h' ▸ hzB)
        have := h z (Or.inr hzB)
        rwa [Function.update_of_ne hza] at this
      · simpa using h a (Or.inl rfl)
  set mA : ℝ := ∑ τ ∈ A, μ τ with hmAdef
  set mA0 : ℝ := ∑ τ ∈ A0, μ τ with hmA0def
  set mA1 : ℝ := ∑ τ ∈ A1, μ τ with hmA1def
  have hmA_split : mA = mA0 + mA1 := by
    rw [hmAdef, ← hunion, Finset.sum_union hdisj]
  have hσ0_mem : Function.update σ a false ∈ A0 := by
    rw [hA0_eq]
    simp
  have hmA0_pos : 0 < mA0 :=
    lt_of_lt_of_le (muC_update_false_pos G hd hσ a)
      (Finset.single_le_sum (fun τ _ => hμ0 τ) hσ0_mem)
  have hmA1_nn : 0 ≤ mA1 := Finset.sum_nonneg fun τ _ => hμ0 τ
  have hmA_pos : 0 < mA := by linarith
  -- Bound `mA1 ≤ lamc d * mA0` via injection `τ ↦ update τ a false` from `A1` into `A0`
  have hmA1_le : mA1 ≤ lamc d * mA0 := by
    let φ : (V → Bool) → (V → Bool) := fun τ => Function.update τ a false
    have hmaps : ∀ τ ∈ A1, φ τ ∈ A0 := fun τ hτ => by
      have hτA := (mem_filter.1 hτ).1
      rw [hA0_eq]
      simp only [mem_filter, mem_univ, true_and, mem_insert]
      intro z hz
      rcases hz with rfl | hzB
      · simp [φ]
      · have hza : z ≠ a := fun h => haB (h ▸ hzB)
        dsimp only [φ]
        rw [Function.update_of_ne hza, Function.update_of_ne hza]
        exact (mem_filter.1 hτA).2 z hzB
    have hinj : Set.InjOn φ (A1 : Set (V → Bool)) := by
      intro τ₁ h₁ τ₂ h₂ heq
      funext z
      by_cases hza : z = a
      · subst hza
        rw [(mem_filter.1 h₁).2, (mem_filter.1 h₂).2]
      · have := congr_fun heq z
        simpa [φ, Function.update_of_ne hza] using this
    calc mA1 = ∑ τ ∈ A1, μ τ := rfl
      _ ≤ ∑ τ ∈ A1, lamc d * μ (φ τ) :=
          Finset.sum_le_sum fun τ hτ => muC_le_lamc_mul_update_false G hd τ a (mem_filter.1 hτ).2
      _ = lamc d * ∑ τ ∈ A1, μ (φ τ) := (Finset.mul_sum _ _ _).symm
      _ = lamc d * ∑ τ' ∈ A1.image φ, μ τ' := by
          rw [Finset.sum_image hinj]
      _ ≤ lamc d * ∑ τ' ∈ A0, μ τ' :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.image_subset_iff.2 hmaps) (fun τ _ _ => hμ0 τ))
            (lamc_pos hd).le
  -- Compute `1 - condE μ B (occB a) σ = mA0 / mA`
  have hcond_a : SCCutsPre.condE μ B (SCCutsPre.occB a) σ = mA1 / mA := by
    unfold SCCutsPre.condE
    have hden : (∑ τ, if (∀ z ∈ B, τ z = σ z) then μ τ else 0) = mA := by
      rw [← Finset.sum_filter]
    have hnum : (∑ τ, if (∀ z ∈ B, τ z = σ z) then μ τ * SCCutsPre.occB a τ else 0) = mA1 := by
      rw [← Finset.sum_filter]
      change ∑ τ ∈ A, μ τ * SCCutsPre.occB a τ = mA1
      rw [← hunion, Finset.sum_union hdisj]
      have h0 : ∑ τ ∈ A0, μ τ * SCCutsPre.occB a τ = 0 :=
        Finset.sum_eq_zero fun τ hτ => by simp [SCCutsPre.occB, (mem_filter.1 hτ).2]
      have h1 : ∑ τ ∈ A1, μ τ * SCCutsPre.occB a τ = mA1 :=
        Finset.sum_congr rfl fun τ hτ => by simp [SCCutsPre.occB, (mem_filter.1 hτ).2]
      rw [h0, zero_add, h1]
    rw [hnum, hden]
  have hvac : 1 - SCCutsPre.condE μ B (SCCutsPre.occB a) σ = mA0 / mA := by
    rw [hcond_a]
    field_simp [hmA_pos.ne']
    linarith [hmA_split]
  -- Lower bound `1 / (1 + lamc d) ≤ mA0 / mA`
  have h1lam : 0 < 1 + lamc d := by linarith [lamc_pos hd]
  have hvac_lb : 1 / (1 + lamc d) ≤ 1 - SCCutsPre.condE μ B (SCCutsPre.occB a) σ := by
    rw [hvac, div_le_div_iff₀ h1lam hmA_pos]
    linarith [hmA_split, hmA1_le]
  -- Compute `Mrow = (mA0 / mA) * Frow`
  have hM_eq : SCCutsPre.Mrow μ a x T σ = (mA0 / mA) * SCCutsPre.Frow μ a x T σ := by
    set s := SCCutsPre.sRow μ a x with hsdef
    have hF_eq : SCCutsPre.Frow μ a x T σ =
        s - (∑ τ ∈ A0, μ τ * SCCutsPre.occB x τ) / mA0 := by
      unfold SCCutsPre.Frow SCCutsPre.condE
      rw [← Finset.sum_filter, ← Finset.sum_filter, ← hA0_eq]
    have hM_num : ∑ τ ∈ A, μ τ * SCCutsPre.Yrow μ a x τ =
        s * mA0 - ∑ τ ∈ A0, μ τ * SCCutsPre.occB x τ := by
      rw [← hunion, Finset.sum_union hdisj]
      have h1 : ∑ τ ∈ A1, μ τ * SCCutsPre.Yrow μ a x τ = 0 := by
        refine Finset.sum_eq_zero fun τ hτ => ?_
        rcases (hμ0 τ).eq_or_lt with h0 | hpos
        · simp [← h0]
        · have hind := isIndep_of_hcMu_pos G (fun _ => (lamc_pos hd).le) hpos
          have hta : τ a = true := (mem_filter.1 hτ).2
          have htx : τ x = false := by
            by_contra htx1
            have htx' : τ x = true := by simpa using htx1
            exact hind a (by simp [SCProb.occSet, hta]) x (by simp [SCProb.occSet, htx']) hax
          simp [SCCutsPre.Yrow, SCCutsPre.occB, hta, htx]
      have h0 : ∑ τ ∈ A0, μ τ * SCCutsPre.Yrow μ a x τ =
          s * mA0 - ∑ τ ∈ A0, μ τ * SCCutsPre.occB x τ := by
        have hstep : ∀ τ ∈ A0, μ τ * SCCutsPre.Yrow μ a x τ =
            s * μ τ - μ τ * SCCutsPre.occB x τ := fun τ hτ => by
          simp only [SCCutsPre.Yrow, SCCutsPre.occB, (mem_filter.1 hτ).2, Bool.false_eq_true,
            ↓reduceIte, sub_zero, mul_one]
          ring
        rw [Finset.sum_congr rfl hstep, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [h1, add_zero, h0]
    have hM_val : SCCutsPre.Mrow μ a x T σ =
        (s * mA0 - ∑ τ ∈ A0, μ τ * SCCutsPre.occB x τ) / mA := by
      unfold SCCutsPre.Mrow SCCutsPre.Mcut SCCutsPre.condE
      rw [← Finset.sum_filter, ← Finset.sum_filter]
      change (∑ τ ∈ A, μ τ * SCCutsPre.Yrow μ a x τ) / mA = _
      rw [hM_num]
    rw [hM_val, hF_eq]
    field_simp [hmA0_pos.ne', hmA_pos.ne']
  -- Deduce `|Frow| ≤ (1 + lamc d) * |Mrow|`
  have hF_abs : |SCCutsPre.Frow μ a x T σ| ≤ (1 + lamc d) * |SCCutsPre.Mrow μ a x T σ| := by
    have hvac_pos : 0 < mA0 / mA := div_pos hmA0_pos hmA_pos
    rw [hM_eq, abs_mul, abs_of_pos hvac_pos]
    rw [hvac] at hvac_lb
    have h1 : 1 ≤ (1 + lamc d) * (mA0 / mA) := by
      have := mul_le_mul_of_nonneg_left hvac_lb h1lam.le
      rwa [mul_one_div_cancel h1lam.ne'] at this
    calc |SCCutsPre.Frow μ a x T σ|
        = 1 * |SCCutsPre.Frow μ a x T σ| := (one_mul _).symm
      _ ≤ ((1 + lamc d) * (mA0 / mA)) * |SCCutsPre.Frow μ a x T σ| :=
          mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
      _ = (1 + lamc d) * (mA0 / mA * |SCCutsPre.Frow μ a x T σ|) := by ring
  exact ⟨by rw [hvac]; exact hM_eq, hvac_lb, hF_abs⟩

end CritFPTAS.SCCutsP2.N
