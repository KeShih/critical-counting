import CritFPTAS.SCPlaceDefs

/-!
# Node proof `b21_marker_poly_bounds` (`SCPlaceN_b21_marker_poly_bounds`)

Proves `SCPlace.N.b21_marker_poly_bounds` verbatim (`placement.md:45`).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCPlace.N

open Finset Real

private lemma norm_prod_sub_prod_le {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f g : ι → ℂ) (M δ : ι → ℝ)
    (hf : ∀ j ∈ s, ‖f j‖ ≤ M j) (hg : ∀ j ∈ s, ‖g j‖ ≤ M j)
    (hd : ∀ j ∈ s, ‖f j - g j‖ ≤ M j * δ j)
    (hM : ∀ j ∈ s, 0 ≤ M j) (hδ : ∀ j ∈ s, 0 ≤ δ j) :
    ‖∏ j ∈ s, f j - ∏ j ∈ s, g j‖ ≤ (∏ j ∈ s, M j) * ∑ j ∈ s, δ j := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hf' : ∀ j ∈ s, ‖f j‖ ≤ M j := fun j hj => hf j (mem_insert_of_mem hj)
    have hg' : ∀ j ∈ s, ‖g j‖ ≤ M j := fun j hj => hg j (mem_insert_of_mem hj)
    have hd' : ∀ j ∈ s, ‖f j - g j‖ ≤ M j * δ j := fun j hj => hd j (mem_insert_of_mem hj)
    have hM' : ∀ j ∈ s, 0 ≤ M j := fun j hj => hM j (mem_insert_of_mem hj)
    have hδ' : ∀ j ∈ s, 0 ≤ δ j := fun j hj => hδ j (mem_insert_of_mem hj)
    have ihs := ih hf' hg' hd' hM' hδ'
    rw [prod_insert ha, prod_insert ha, prod_insert ha, sum_insert ha]
    have hsplit : f a * ∏ j ∈ s, f j - g a * ∏ j ∈ s, g j =
        (f a - g a) * ∏ j ∈ s, f j + g a * (∏ j ∈ s, f j - ∏ j ∈ s, g j) := by ring
    rw [hsplit]
    have hprod_f : ‖∏ j ∈ s, f j‖ ≤ ∏ j ∈ s, M j := by
      rw [norm_prod]
      exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) hf'
    have hMa : 0 ≤ M a := hM a (mem_insert_self a s)
    have hδa : 0 ≤ δ a := hδ a (mem_insert_self a s)
    have hprodM : 0 ≤ ∏ j ∈ s, M j := Finset.prod_nonneg hM'
    have hsumδ : 0 ≤ ∑ j ∈ s, δ j := Finset.sum_nonneg hδ'
    calc ‖(f a - g a) * ∏ j ∈ s, f j + g a * (∏ j ∈ s, f j - ∏ j ∈ s, g j)‖
        ≤ ‖(f a - g a) * ∏ j ∈ s, f j‖ + ‖g a * (∏ j ∈ s, f j - ∏ j ∈ s, g j)‖ :=
          norm_add_le _ _
      _ = ‖f a - g a‖ * ‖∏ j ∈ s, f j‖ + ‖g a‖ * ‖∏ j ∈ s, f j - ∏ j ∈ s, g j‖ := by
          rw [norm_mul, norm_mul]
      _ ≤ (M a * δ a) * (∏ j ∈ s, M j) + M a * ((∏ j ∈ s, M j) * ∑ j ∈ s, δ j) :=
          add_le_add
            (mul_le_mul (hd a (mem_insert_self a s)) hprod_f (norm_nonneg _) (mul_nonneg hMa hδa))
            (mul_le_mul (hg a (mem_insert_self a s)) ihs (norm_nonneg _) hMa)
      _ = (M a * ∏ j ∈ s, M j) * (δ a + ∑ j ∈ s, δ j) := by ring

/-- Multi-issuance `(B21)` marker polynomial recovery, polydisk bound, FIX-6′ difference, and degree (`placement.md:45`). -/
theorem b21_marker_poly_bounds_proof {Site Iss : Type*} [Fintype Site] [DecidableEq Site]
    (S_C : Finset Site) (α : ℝ) (hα : 0 < α) (H : Site → ℝ) (hH : ∀ i, 0 ≤ H i)
    (c0 : ℂ) (iss : Finset Iss) (siteOf : Iss → Site) (u e : Iss → ℂ) (U E : Iss → ℝ)
    (hsupp : ∀ j ∈ iss, siteOf j ∈ S_C) (hinj : Set.InjOn siteOf iss)
    (hU : ∀ j ∈ iss, 0 ≤ U j ∧ ‖u j‖ ≤ U j)
    (hE : ∀ j ∈ iss, 0 ≤ E j ∧ ‖e j‖ ≤ E j * H (siteOf j)) :
    MvPolynomial.eval (bPt α H) (markerPoly α H c0 iss siteOf u e) =
      c0 * ∏ j ∈ iss, (u j + e j) ∧
    MvPolynomial.eval 0 (markerPoly α H c0 iss siteOf u e) =
      c0 * ∏ j ∈ iss, u j ∧
    (∀ z : Site → ℂ, (∀ i, ‖z i‖ ≤ 1) →
      ‖MvPolynomial.eval z (markerPoly α H c0 iss siteOf u e)‖ ≤ markerEnv α c0 iss U E) ∧
    (∀ z : Site → ℂ, (∀ i, ‖z i‖ ≤ 1) →
      ‖MvPolynomial.eval z (markerPoly α H c0 iss siteOf u e) -
          MvPolynomial.eval 0 (markerPoly α H c0 iss siteOf u e)‖ ≤
        markerEnv α c0 iss U E * ∑ i ∈ S_C, min 1 (α * H i)) ∧
    (∀ i : Site, MvPolynomial.degreeOf i (markerPoly α H c0 iss siteOf u e) ≤
      if ∃ j ∈ iss, siteOf j = i then 1 else 0) := by
  classical
  have hevB : MvPolynomial.eval (bPt α H) (markerPoly α H c0 iss siteOf u e) =
      c0 * ∏ j ∈ iss, (u j + e j) := by
    unfold markerPoly
    simp only [map_mul, MvPolynomial.eval_C, map_prod, map_add, MvPolynomial.eval_X]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [div_mul_cancel₀ _ (bPt_ne_zero α H (siteOf j))]
  have hev0 : MvPolynomial.eval 0 (markerPoly α H c0 iss siteOf u e) =
      c0 * ∏ j ∈ iss, u j := by
    unfold markerPoly
    simp only [map_mul, MvPolynomial.eval_C, map_prod, map_add, MvPolynomial.eval_X,
      Pi.zero_apply, mul_zero, add_zero]
  have hterm_bd : ∀ (z : Site → ℂ), (∀ i, ‖z i‖ ≤ 1) → ∀ j ∈ iss,
      ‖(e j / bPt α H (siteOf j)) * z (siteOf j)‖ ≤
        (E j / α) * min 1 (α * H (siteOf j)) := by
    intro z hz j hj
    have hbn : ‖bPt α H (siteOf j)‖ = max 1 (α * H (siteOf j)) := by
      unfold bPt
      rw [Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (le_trans zero_le_one (le_max_left _ _))]
    have hmaxpos : 0 < max 1 (α * H (siteOf j)) :=
      lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    rw [norm_mul, norm_div, hbn]
    calc ‖e j‖ / max 1 (α * H (siteOf j)) * ‖z (siteOf j)‖
        ≤ ‖e j‖ / max 1 (α * H (siteOf j)) * 1 :=
          mul_le_mul_of_nonneg_left (hz (siteOf j)) (div_nonneg (norm_nonneg _) hmaxpos.le)
      _ = ‖e j‖ / max 1 (α * H (siteOf j)) := mul_one _
      _ ≤ (E j * H (siteOf j)) / max 1 (α * H (siteOf j)) :=
          div_le_div_of_nonneg_right (hE j hj).2 hmaxpos.le
      _ = E j * (H (siteOf j) / max 1 (α * H (siteOf j))) := by ring
      _ = E j * (α⁻¹ * min 1 (α * H (siteOf j))) := by
          rw [div_max_one_eq_inv_mul_min hα (hH (siteOf j))]
      _ = (E j / α) * min 1 (α * H (siteOf j)) := by ring
  refine ⟨hevB, hev0, ?_, ?_, ?_⟩
  · intro z hz
    unfold markerPoly markerEnv
    simp only [map_mul, MvPolynomial.eval_C, map_prod, map_add, MvPolynomial.eval_X,
      norm_mul, norm_prod]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j hj => ?_
    have hmin1 : min 1 (α * H (siteOf j)) ≤ 1 := min_le_left _ _
    have hEa : 0 ≤ E j / α := div_nonneg (hE j hj).1 hα.le
    calc ‖u j + e j / bPt α H (siteOf j) * z (siteOf j)‖
        ≤ ‖u j‖ + ‖e j / bPt α H (siteOf j) * z (siteOf j)‖ := norm_add_le _ _
      _ ≤ U j + (E j / α) * min 1 (α * H (siteOf j)) :=
          add_le_add (hU j hj).2 (hterm_bd z hz j hj)
      _ ≤ U j + E j / α := by nlinarith
  · intro z hz
    rw [hev0]
    unfold markerPoly markerEnv
    simp only [map_mul, MvPolynomial.eval_C, map_prod, map_add, MvPolynomial.eval_X]
    rw [← mul_sub, norm_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    set f : Iss → ℂ := fun j => u j + e j / bPt α H (siteOf j) * z (siteOf j)
    set M : Iss → ℝ := fun j => U j + E j / α
    set δ : Iss → ℝ := fun j => min 1 (α * H (siteOf j))
    have hM0 : ∀ j ∈ iss, 0 ≤ M j := fun j hj =>
      add_nonneg (hU j hj).1 (div_nonneg (hE j hj).1 hα.le)
    have hδ0 : ∀ j ∈ iss, 0 ≤ δ j := fun j _ =>
      le_min zero_le_one (mul_nonneg hα.le (hH (siteOf j)))
    have hf : ∀ j ∈ iss, ‖f j‖ ≤ M j := fun j hj => by
      have hmin1 : δ j ≤ 1 := min_le_left _ _
      have hEa : 0 ≤ E j / α := div_nonneg (hE j hj).1 hα.le
      calc ‖f j‖ ≤ ‖u j‖ + ‖e j / bPt α H (siteOf j) * z (siteOf j)‖ := norm_add_le _ _
        _ ≤ U j + (E j / α) * δ j := add_le_add (hU j hj).2 (hterm_bd z hz j hj)
        _ ≤ M j := by dsimp [M]; nlinarith
    have hg : ∀ j ∈ iss, ‖u j‖ ≤ M j := fun j hj => by
      have hEa : 0 ≤ E j / α := div_nonneg (hE j hj).1 hα.le
      dsimp [M]; linarith [(hU j hj).2]
    have hd : ∀ j ∈ iss, ‖f j - u j‖ ≤ M j * δ j := fun j hj => by
      have hsub : f j - u j = e j / bPt α H (siteOf j) * z (siteOf j) := by dsimp [f]; ring
      rw [hsub]
      calc ‖e j / bPt α H (siteOf j) * z (siteOf j)‖
          ≤ (E j / α) * δ j := hterm_bd z hz j hj
        _ ≤ (U j + E j / α) * δ j :=
            mul_le_mul_of_nonneg_right (by linarith [(hU j hj).1]) (hδ0 j hj)
    have hdiff := norm_prod_sub_prod_le iss f u M δ hf hg hd hM0 hδ0
    have hsumδ : ∑ j ∈ iss, δ j ≤ ∑ i ∈ S_C, min 1 (α * H i) := by
      have himg : ∑ j ∈ iss, min 1 (α * H (siteOf j)) =
          ∑ i ∈ iss.image siteOf, min 1 (α * H i) :=
        (Finset.sum_image (f := fun i => min 1 (α * H i)) (fun a ha b hb hab => hinj ha hb hab)).symm
      rw [show (∑ j ∈ iss, δ j) = ∑ i ∈ iss.image siteOf, min 1 (α * H i) from himg]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ =>
        le_min zero_le_one (mul_nonneg hα.le (hH i)))
      intro i hi
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
      exact hsupp j hj
    exact hdiff.trans (mul_le_mul_of_nonneg_left hsumδ (Finset.prod_nonneg hM0))
  · intro i
    unfold markerPoly
    calc MvPolynomial.degreeOf i (MvPolynomial.C c0 *
            ∏ j ∈ iss, (MvPolynomial.C (u j) +
              MvPolynomial.C (e j / bPt α H (siteOf j)) * MvPolynomial.X (siteOf j)))
        ≤ MvPolynomial.degreeOf i (∏ j ∈ iss, (MvPolynomial.C (u j) +
            MvPolynomial.C (e j / bPt α H (siteOf j)) * MvPolynomial.X (siteOf j))) :=
          MvPolynomial.degreeOf_C_mul_le _ i c0
      _ ≤ ∑ j ∈ iss, MvPolynomial.degreeOf i (MvPolynomial.C (u j) +
            MvPolynomial.C (e j / bPt α H (siteOf j)) * MvPolynomial.X (siteOf j)) :=
          MvPolynomial.degreeOf_prod_le i iss _
      _ ≤ ∑ j ∈ iss, (if siteOf j = i then 1 else 0) := by
          refine Finset.sum_le_sum fun j _ => ?_
          refine (MvPolynomial.degreeOf_add_le i _ _).trans ?_
          rw [MvPolynomial.degreeOf_C, Nat.zero_max]
          refine (MvPolynomial.degreeOf_C_mul_le _ i _).trans ?_
          by_cases hji : siteOf j = i
          · rw [if_pos hji, hji, MvPolynomial.degreeOf_X]; simp
          · rw [if_neg hji, MvPolynomial.degreeOf_X_of_ne (Ne.symm hji)]
      _ = if ∃ j ∈ iss, siteOf j = i then 1 else 0 := by
          split_ifs with h
          · obtain ⟨j₀, hj₀, hsite⟩ := h
            rw [Finset.sum_eq_single j₀]
            · simp [hsite]
            · intro j hj hne
              have : siteOf j ≠ i := fun heq => hne (hinj hj hj₀ (heq.trans hsite.symm))
              simp [this]
            · intro hnot; exact absurd hj₀ hnot
          · push Not at h
            exact Finset.sum_eq_zero fun j hj => if_neg (h j hj)

end CritFPTAS.SCPlace.N
