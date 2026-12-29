import CritFPTAS.SCLargeDefs

/-!
# SC-LARGE node `large_L2` (large.md §1, (L2)): PROVED

Proves `large_L2_proof : LgL2Stmt d` (`SCLargeNodes.lean:34`, `proof/large.md:27–31`).
-/

noncomputable section

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace CritFPTAS.SCLarge

open Finset Walks SCPositive

/-! ## Section 1: Elementary properties of `phiA` and `fwdOcc` -/

section phi

private lemma phiA_one (u : ℝ) : phiA 1 u = u := by
  unfold phiA
  have h : (1 : ℝ) - u + 1 * u = 1 := by ring
  rw [h]; ring

private lemma phiA_zero (α : ℝ) : phiA α 0 = 0 := by
  unfold phiA; norm_num

private lemma phiA_div_one_add {α x : ℝ} (hα : 0 ≤ α) (hx : 0 ≤ x) :
    phiA α (x / (1 + x)) = (α * x) / (1 + α * x) := by
  unfold phiA
  have h1 : (1 : ℝ) + x ≠ 0 := by linarith
  have h2 : (1 : ℝ) + α * x ≠ 0 := by nlinarith
  field_simp [h1, h2]
  ring

private lemma phiA_denom_pos {α u : ℝ} (hα : 0 < α) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    0 < 1 - u + α * u := by
  rcases eq_or_lt_of_le hu1 with rfl | hlt
  · linarith
  · have : 0 ≤ α * u := mul_nonneg hα.le hu0
    linarith

private lemma phiA_denom_bounds {α u : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hu0 : 0 ≤ u)
    (hu1 : u ≤ 1) : α ≤ 1 - u + α * u ∧ 1 - u + α * u ≤ 1 := by
  constructor <;> nlinarith

private lemma phiA_sub_eq {α u v : ℝ} (hα : 0 < α) (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    phiA α u - phiA α v =
      (α / ((1 - u + α * u) * (1 - v + α * v))) * (u - v) := by
  unfold phiA
  have du : (1 - u + α * u) ≠ 0 := (phiA_denom_pos hα hu0 hu1).ne'
  have dv : (1 - v + α * v) ≠ 0 := (phiA_denom_pos hα hv0 hv1).ne'
  field_simp [du, dv]
  ring

private lemma phiA_secant_bounds {α u v : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    α ≤ α / ((1 - u + α * u) * (1 - v + α * v)) ∧
      α / ((1 - u + α * u) * (1 - v + α * v)) ≤ α⁻¹ := by
  obtain ⟨du1, du2⟩ := phiA_denom_bounds hα0 hα1 hu0 hu1
  obtain ⟨dv1, dv2⟩ := phiA_denom_bounds hα0 hα1 hv0 hv1
  have dpos : 0 < (1 - u + α * u) * (1 - v + α * v) :=
    mul_pos (lt_of_lt_of_le hα0 du1) (lt_of_lt_of_le hα0 dv1)
  have d_le_one : (1 - u + α * u) * (1 - v + α * v) ≤ 1 := by nlinarith
  have d_ge_sq : α * α ≤ (1 - u + α * u) * (1 - v + α * v) := by nlinarith
  constructor
  · rw [le_div_iff₀ dpos]; nlinarith
  · rw [div_le_iff₀ dpos, inv_mul_eq_div, le_div_iff₀ hα0]; nlinarith

private lemma fwdOcc_mem_l2 {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (hd : 2 ≤ d) (σ : V → Bool) :
    ∀ (n : ℕ) (u v : V), 0 ≤ fwdOcc G d σ n u v ∧ fwdOcc G d σ n u v ≤ 1 := by
  intro n
  induction n with
  | zero => intro u v; exact ⟨spinR_nonneg σ v, spinR_le_one σ v⟩
  | succ n ih =>
    intro u v
    have hl := (lamc_pos hd).le
    set Pr := ∏ w ∈ (G.neighborFinset v).erase u, (1 - fwdOcc G d σ n v w)
    have hP0 : 0 ≤ Pr := Finset.prod_nonneg fun w _ => by linarith [(ih v w).2]
    have hx : 0 ≤ lamc d * Pr := mul_nonneg hl hP0
    show 0 ≤ (lamc d * Pr) / (1 + lamc d * Pr) ∧ (lamc d * Pr) / (1 + lamc d * Pr) ≤ 1
    refine ⟨div_nonneg hx (by linarith), ?_⟩
    rw [div_le_one (by linarith)]; linarith

end phi

/-! ## Section 2: Hard-core weight and mean identities (Conjunct 1) -/

section mean

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private lemma hcWeight_nonneg {lam : V → ℝ} (hlam : ∀ x, 0 ≤ lam x) (σ : V → Bool) :
    0 ≤ SCProb.hcWeight G lam σ := by
  unfold SCProb.hcWeight
  split_ifs
  · exact Finset.prod_nonneg fun x _ => hlam x
  · exact le_rfl

private lemma hcWeight_false (lam : V → ℝ) : SCProb.hcWeight G lam (fun _ => false) = 1 := by
  have hemp : SCProb.occSet (fun _ : V => false) = ∅ := by
    ext x; simp [SCProb.occSet]
  unfold SCProb.hcWeight
  rw [hemp, if_pos (show IsIndep G ∅ from fun x hx => absurd hx (Finset.notMem_empty x)),
    Finset.prod_empty]

private lemma sum_hcWeight_pos {lam : V → ℝ} (hlam : ∀ x, 0 ≤ lam x) :
    0 < ∑ σ : V → Bool, SCProb.hcWeight G lam σ := by
  have h1 : (1 : ℝ) ≤ ∑ σ : V → Bool, SCProb.hcWeight G lam σ := by
    rw [← hcWeight_false G lam]
    exact Finset.single_le_sum (fun σ _ => hcWeight_nonneg G hlam σ) (Finset.mem_univ _)
  linarith

private lemma hcWeight_pos_of_hcMu_pos {lam : V → ℝ} (hlam : ∀ x, 0 ≤ lam x) {σ : V → Bool}
    (hσ : 0 < SCProb.hcMu G lam σ) : 0 < SCProb.hcWeight G lam σ := by
  unfold SCProb.hcMu at hσ
  have hZ := sum_hcWeight_pos G hlam
  exact (div_pos_iff_of_pos_right hZ).1 hσ

private lemma hcWeight_pos_subset {lam : V → ℝ} (hlam : ∀ x, 0 ≤ lam x) {σ τ : V → Bool}
    (hσ : 0 < SCProb.hcWeight G lam σ) (hsub : SCProb.occSet τ ⊆ SCProb.occSet σ) :
    0 < SCProb.hcWeight G lam τ := by
  unfold SCProb.hcWeight at hσ ⊢
  split_ifs at hσ with hI
  · have hI' : IsIndep G (SCProb.occSet τ) := fun x hx y hy => hI x (hsub hx) y (hsub hy)
    rw [if_pos hI']
    refine Finset.prod_pos fun x hx => ?_
    rcases (hlam x).lt_or_eq with hlt | heq
    · exact hlt
    · exfalso
      have := Finset.prod_eq_zero (hsub hx) heq.symm
      linarith
  · linarith

private lemma hcWeight_eq_zero_of_adj {lam : V → ℝ} {a z : V} (hadj : G.Adj a z)
    {σ : V → Bool} (ha : σ a = true) (hz : σ z = true) : SCProb.hcWeight G lam σ = 0 := by
  unfold SCProb.hcWeight
  rw [if_neg]
  intro hI
  exact hI a (by simp [SCProb.occSet, ha]) z (by simp [SCProb.occSet, hz]) hadj

private lemma hcWeight_eq_zero_of_lam_zero {lam : V → ℝ} {x : V} (hx : lam x = 0)
    {σ : V → Bool} (hσx : σ x = true) : SCProb.hcWeight G lam σ = 0 := by
  unfold SCProb.hcWeight
  split_ifs
  · exact Finset.prod_eq_zero (by simp [SCProb.occSet, hσx]) hx
  · rfl

private lemma hcWeight_update_zero (lam : V → ℝ) (a : V) (σ : V → Bool) :
    SCProb.hcWeight G (Function.update lam a 0) σ =
      if σ a = false then SCProb.hcWeight G lam σ else 0 := by
  cases hσa : σ a
  · simp only [↓reduceIte]
    unfold SCProb.hcWeight
    split_ifs
    · refine Finset.prod_congr rfl fun x hx => ?_
      have hxa : x ≠ a := by
        intro h; subst h
        simp [SCProb.occSet, hσa] at hx
      simp [Function.update, hxa]
    · rfl
  · simp only [Bool.true_eq_false, ↓reduceIte]
    exact hcWeight_eq_zero_of_lam_zero G (by simp [Function.update]) hσa

private lemma hcMean_eq_div_hcWeight {lam : V → ℝ} (x : V) :
    hcMean G lam x =
      (∑ σ, SCProb.hcWeight G lam σ * spinR σ x) / ∑ σ, SCProb.hcWeight G lam σ := by
  unfold hcMean SCPositive.expect SCProb.hcMu
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun σ _ => by ring

private lemma one_sub_hcMean_eq {lam : V → ℝ} (hlam : ∀ x, 0 ≤ lam x) (a : V) :
    1 - hcMean G lam a =
      (∑ σ, if σ a = false then SCProb.hcWeight G lam σ else 0) /
        ∑ σ, SCProb.hcWeight G lam σ := by
  have hZ := (sum_hcWeight_pos G hlam).ne'
  rw [hcMean_eq_div_hcWeight, one_sub_div hZ, ← Finset.sum_sub_distrib]
  refine congrArg (· / _) (Finset.sum_congr rfl fun σ _ => ?_)
  cases hσa : σ a <;> simp [spinR, hσa]

private lemma hcMean_eq_zero_of_lam_zero {lam : V → ℝ} {a : V} (ha : lam a = 0) :
    hcMean G lam a = 0 := by
  rw [hcMean_eq_div_hcWeight]
  have hnum : ∑ σ, SCProb.hcWeight G lam σ * spinR σ a = 0 :=
    Finset.sum_eq_zero fun σ _ => by
      cases hσa : σ a
      · simp [spinR, hσa]
      · rw [hcWeight_eq_zero_of_lam_zero G ha hσa, zero_mul]
  rw [hnum, zero_div]

private lemma hcMean_eq_one_sub_mul_update_zero {lam : V → ℝ} (hlam : ∀ x, 0 ≤ lam x)
    {a z : V} (hadj : G.Adj a z) :
    hcMean G lam z = (1 - hcMean G lam a) * hcMean G (Function.update lam a 0) z := by
  set lam' := Function.update lam a 0
  have hlam' : ∀ x, 0 ≤ lam' x := fun x => by
    by_cases h : x = a <;> simp [lam', h, hlam x]
  have hZ : 0 < ∑ σ, SCProb.hcWeight G lam σ := sum_hcWeight_pos G hlam
  have hZ' : 0 < ∑ σ, SCProb.hcWeight G lam' σ := sum_hcWeight_pos G hlam'
  have hden' : ∑ σ, SCProb.hcWeight G lam' σ =
      ∑ σ, if σ a = false then SCProb.hcWeight G lam σ else 0 :=
    Finset.sum_congr rfl fun σ _ => hcWeight_update_zero G lam a σ
  have hnum' : ∑ σ, SCProb.hcWeight G lam' σ * spinR σ z =
      ∑ σ, SCProb.hcWeight G lam σ * spinR σ z := by
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [hcWeight_update_zero]
    cases hσa : σ a
    · simp
    · cases hσz : σ z
      · simp [spinR, hσz]
      · rw [hcWeight_eq_zero_of_adj G hadj hσa hσz]; simp
  rw [hcMean_eq_div_hcWeight, one_sub_hcMean_eq G hlam a, hcMean_eq_div_hcWeight, ← hden', hnum']
  have hZ'ne : (∑ σ, SCProb.hcWeight G lam' σ) ≠ 0 := hZ'.ne'
  field_simp [hZ.ne', hZ'ne]

private lemma hcMean_update_activity {lam : V → ℝ} (hlam : ∀ x, 0 ≤ lam x)
    (z : V) {α_lam : ℝ} (hα : 0 < α_lam) :
    hcMean G lam z = phiA (lam z / α_lam) (hcMean G (Function.update lam z α_lam) z) := by
  set lam' := Function.update lam z α_lam
  set W0 : ℝ := ∑ σ, if σ z = false then SCProb.hcWeight G lam σ else 0
  set W1 : (V → Bool) → ℝ := fun σ =>
    if IsIndep G (SCProb.occSet σ) then ∏ x ∈ (SCProb.occSet σ).erase z, lam x else 0
  set S1 : ℝ := ∑ σ, if σ z = true then W1 σ else 0
  have hW0_pos : 0 < W0 := by
    have h1 : (1 : ℝ) ≤ W0 := by
      have h0 : (1 : ℝ) = (if (fun _ : V => false) z = false then
          SCProb.hcWeight G lam (fun _ => false) else 0) := by simp [hcWeight_false]
      rw [h0]
      change _ ≤ ∑ σ : V → Bool, if σ z = false then SCProb.hcWeight G lam σ else 0
      refine Finset.single_le_sum
        (f := fun σ : V → Bool => if σ z = false then SCProb.hcWeight G lam σ else 0)
        (fun σ _ => ?_) (Finset.mem_univ (fun _ : V => false))
      split_ifs
      · exact hcWeight_nonneg G hlam σ
      · exact le_rfl
    linarith
  have hS1_nn : 0 ≤ S1 := Finset.sum_nonneg fun σ _ => by
    split_ifs
    · unfold W1; split_ifs
      · exact Finset.prod_nonneg fun x _ => hlam x
      · exact le_rfl
    · exact le_rfl
  have hW_false : ∀ σ, σ z = false → SCProb.hcWeight G lam' σ = SCProb.hcWeight G lam σ := by
    intro σ hσz
    unfold SCProb.hcWeight
    split_ifs
    · refine Finset.prod_congr rfl fun x hx => ?_
      have hxz : x ≠ z := by intro h; subst h; simp [SCProb.occSet, hσz] at hx
      simp [lam', hxz]
    · rfl
  have hW_true_lam : ∀ σ, σ z = true → SCProb.hcWeight G lam σ = lam z * W1 σ := by
    intro σ hσz
    have hzmem : z ∈ SCProb.occSet σ := by simp [SCProb.occSet, hσz]
    unfold SCProb.hcWeight W1
    split_ifs
    · rw [← Finset.mul_prod_erase _ _ hzmem]
    · simp
  have hW_true_lam' : ∀ σ, σ z = true → SCProb.hcWeight G lam' σ = α_lam * W1 σ := by
    intro σ hσz
    have hzmem : z ∈ SCProb.occSet σ := by simp [SCProb.occSet, hσz]
    unfold SCProb.hcWeight W1
    split_ifs
    · rw [← Finset.mul_prod_erase _ _ hzmem]
      simp only [lam', Function.update_self]
      congr 1
      refine Finset.prod_congr rfl fun x hx => ?_
      simp [Function.update, (Finset.mem_erase.1 hx).1]
    · simp
  have hZ_lam : ∑ σ, SCProb.hcWeight G lam σ = W0 + lam z * S1 := by
    simp only [W0, S1, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    cases hσz : σ z
    · simp
    · simp [hW_true_lam σ hσz]
  have hnum_lam : ∑ σ, SCProb.hcWeight G lam σ * spinR σ z = lam z * S1 := by
    simp only [S1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    cases hσz : σ z
    · simp [spinR, hσz]
    · simp [spinR, hσz, hW_true_lam σ hσz]
  have hZ_lam' : ∑ σ, SCProb.hcWeight G lam' σ = W0 + α_lam * S1 := by
    simp only [W0, S1, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    cases hσz : σ z
    · simp [hW_false σ hσz]
    · simp [hW_true_lam' σ hσz]
  have hnum_lam' : ∑ σ, SCProb.hcWeight G lam' σ * spinR σ z = α_lam * S1 := by
    simp only [S1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    cases hσz : σ z
    · simp [spinR, hσz]
    · simp [spinR, hσz, hW_true_lam' σ hσz]
  rw [hcMean_eq_div_hcWeight, hcMean_eq_div_hcWeight, hZ_lam, hnum_lam, hZ_lam', hnum_lam']
  set x : ℝ := α_lam * S1 / W0
  have hx0 : 0 ≤ x := div_nonneg (mul_nonneg hα.le hS1_nn) hW0_pos.le
  have hα0 : 0 ≤ lam z / α_lam := div_nonneg (hlam z) hα.le
  have h1 : α_lam * S1 / (W0 + α_lam * S1) = x / (1 + x) := by
    have hden : W0 + α_lam * S1 ≠ 0 := by nlinarith
    have h1x : 1 + x ≠ 0 := by linarith
    simp only [x]
    field_simp [hW0_pos.ne', hden]
  have h2 : lam z * S1 / (W0 + lam z * S1) = (lam z / α_lam * x) / (1 + lam z / α_lam * x) := by
    have hden : W0 + lam z * S1 ≠ 0 := by nlinarith [hlam z]
    simp only [x]
    field_simp [hW0_pos.ne', hα.ne', hden]
  rw [h1, h2, phiA_div_one_add hα0 hx0]

private lemma l2_mean_bound {d : ℕ} (hd : 2 ≤ d) {lamLo : ℝ} (hlo : 0 < lamLo)
    {lam : V → ℝ} (hlam0 : ∀ x, 0 ≤ lam x) {a z : V} (hadj : G.Adj a z)
    (hhead : lam z = lamc d ∨ (lam a = 0 ∧ lamLo ≤ lam z ∧ lam z ≤ lamc d)) :
    |SCPositive.expect (SCProb.hcMu G lam) (Yobs d lam a z)| ≤
      max 1 (lamc d / lamLo) * |dartOcc G d lam a z - (d : ℝ)⁻¹| := by
  have hlpos : 0 < lamc d := lamc_pos hd
  have hμ1 : ∑ σ, SCProb.hcMu G lam σ = 1 := hcMu_sum_one G hlam0
  have hE_Y : SCPositive.expect (SCProb.hcMu G lam) (Yobs d lam a z) =
      phiA (lam z / lamc d) (d : ℝ)⁻¹ * (1 - hcMean G lam a) - hcMean G lam z := by
    unfold hcMean SCPositive.expect Yobs
    have hsum : ∑ σ, SCProb.hcMu G lam σ *
        (phiA (lam z / lamc d) (d : ℝ)⁻¹ * (1 - spinR σ a) - spinR σ z) =
        phiA (lam z / lamc d) (d : ℝ)⁻¹ *
          (∑ σ, SCProb.hcMu G lam σ - ∑ σ, SCProb.hcMu G lam σ * spinR σ a) -
          ∑ σ, SCProb.hcMu G lam σ * spinR σ z := by
      rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun σ _ => by ring
    rw [hsum, hμ1]
  rw [hE_Y]
  have hC1 : (1 : ℝ) ≤ max 1 (lamc d / lamLo) := le_max_left _ _
  have hC2 : lamc d / lamLo ≤ max 1 (lamc d / lamLo) := le_max_right _ _
  rcases hhead with hzc | ⟨ha0, hlo_z, hz_c⟩
  · -- Case 1A: `lam z = lamc d`
    have hdiv : lam z / lamc d = 1 := by rw [hzc, div_self hlpos.ne']
    rw [hdiv, phiA_one]
    have hupd : Function.update (Function.update lam a 0) z (lamc d) = Function.update lam a 0 := by
      funext x
      by_cases hxz : x = z
      · subst x
        have hza : z ≠ a := hadj.ne.symm
        simp [Function.update, hza, hzc]
      · simp [Function.update, hxz]
    have hdart : dartOcc G d lam a z = hcMean G (Function.update lam a 0) z := by
      unfold dartOcc; rw [hupd]
    rw [hdart, hcMean_eq_one_sub_mul_update_zero G hlam0 hadj]
    have hfac : (d : ℝ)⁻¹ * (1 - hcMean G lam a) -
        (1 - hcMean G lam a) * hcMean G (Function.update lam a 0) z =
        -(1 - hcMean G lam a) * (hcMean G (Function.update lam a 0) z - (d : ℝ)⁻¹) := by ring
    rw [hfac, abs_mul, abs_neg]
    have hma0 : 0 ≤ hcMean G lam a := hcMean_nonneg G hlam0 a
    have hma1 : hcMean G lam a ≤ 1 := hcMean_le_one G hlam0 a
    rw [abs_of_nonneg (by linarith)]
    calc (1 - hcMean G lam a) * |hcMean G (Function.update lam a 0) z - (d : ℝ)⁻¹|
        ≤ 1 * |hcMean G (Function.update lam a 0) z - (d : ℝ)⁻¹| :=
          mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ ≤ max 1 (lamc d / lamLo) * |hcMean G (Function.update lam a 0) z - (d : ℝ)⁻¹| :=
          mul_le_mul_of_nonneg_right hC1 (abs_nonneg _)
  · -- Case 1B: `lam a = 0 ∧ lamLo ≤ lam z ∧ lam z ≤ lamc d`
    rw [hcMean_eq_zero_of_lam_zero G ha0, sub_zero, mul_one]
    have hupd : Function.update (Function.update lam a 0) z (lamc d) = Function.update lam z (lamc d) := by
      funext x
      by_cases hxz : x = z
      · subst hxz; simp [Function.update]
      · by_cases hxa : x = a
        · subst hxa; simp [Function.update, hxz, ha0]
        · simp [Function.update, hxz, hxa]
    have hdart : dartOcc G d lam a z = hcMean G (Function.update lam z (lamc d)) z := by
      unfold dartOcc; rw [hupd]
    rw [hdart, hcMean_update_activity G hlam0 z hlpos]
    set α : ℝ := lam z / lamc d
    have hα0 : 0 < α := div_pos (lt_of_lt_of_le hlo hlo_z) hlpos
    have hα1 : α ≤ 1 := (div_le_one hlpos).2 hz_c
    have hα_lo : lamLo / lamc d ≤ α := div_le_div_of_nonneg_right hlo_z hlpos.le
    have hp0 : (0 : ℝ) ≤ (d : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg _)
    have hp1 : (d : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ d))
    have hlam'0 : ∀ x, 0 ≤ Function.update lam z (lamc d) x := fun x => by
      by_cases h : x = z <;> simp [Function.update, h, hlpos.le, hlam0 x]
    have hu0 : 0 ≤ hcMean G (Function.update lam z (lamc d)) z := hcMean_nonneg G hlam'0 z
    have hu1 : hcMean G (Function.update lam z (lamc d)) z ≤ 1 := hcMean_le_one G hlam'0 z
    rw [phiA_sub_eq hα0 hp0 hp1 hu0 hu1, abs_mul, abs_sub_comm]
    obtain ⟨hm0, hm1⟩ := phiA_secant_bounds hα0 hα1 hp0 hp1 hu0 hu1
    rw [abs_of_nonneg (le_trans hα0.le hm0)]
    have hinv : α⁻¹ ≤ lamc d / lamLo := by
      have : α⁻¹ = lamc d / lam z := by simp [α]
      rw [this]
      exact div_le_div_of_nonneg_left hlpos.le hlo hlo_z
    exact mul_le_mul_of_nonneg_right (hm1.trans (hinv.trans hC2)) (abs_nonneg _)

end mean

/-! ## Section 3: Tree-uniqueness geometry (`TreeUniq`, `fwdInt`, `fwdFree`) -/

section geom

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Uniqueness of simple paths from `v` of length at most `n` edges (`n + 1` vertices). -/
private def TreeUniq (v : V) (n : ℕ) : Prop :=
  ∀ γ ∈ pfrom G v, ∀ γ' ∈ pfrom G v, γ.length ≤ n + 1 → γ'.length ≤ n + 1 →
    γ.getLastD v = γ'.getLastD v → γ = γ'

/-- Forward strict interior vertices of depth `< n` from the dart `u → v`. -/
private def fwdInt (u v : V) (n : ℕ) : Finset V :=
  (Finset.range n).biUnion fun j => (fwdPaths G u v j).image (fun γ => γ.getLastD u)

/-- Free interior vertices of the forward depth-`n` tree given the leaf spins of `σ`. -/
private def fwdFree (u v : V) (n : ℕ) (σ : V → Bool) : Finset V :=
  (fwdInt G u v n).filter fun x => ∀ y ∈ fwdLeaves G u v n, G.Adj x y → σ y = false

private def bsRec (w : V) (p : List V) : List V :=
  if p.tail.head? = some w then p.tail else w :: p

private lemma isChain_append_singleton {α : List V} {v y : V} (hne : α ≠ [])
    (hc : α.IsChain G.Adj) (ha : G.Adj (α.getLastD v) y) : (α ++ [y]).IsChain G.Adj := by
  induction α generalizing v with
  | nil => exact absurd rfl hne
  | cons a t ih =>
    cases t with
    | nil =>
      simp only [List.getLastD_cons, List.getLastD_nil] at ha
      exact List.isChain_cons_cons.2 ⟨ha, List.isChain_singleton y⟩
    | cons b r =>
      have ⟨hab, hbr⟩ := List.isChain_cons_cons.1 hc
      simp only [List.getLastD_cons] at ha
      exact List.isChain_cons_cons.2 ⟨hab, ih (v := a) (List.cons_ne_nil b r) hbr
        (by rw [List.getLastD_cons]; exact ha)⟩

private lemma getLastD_mem_of_ne_nil {α : List V} {v : V} (hne : α ≠ []) : α.getLastD v ∈ α := by
  induction α generalizing v with
  | nil => exact absurd rfl hne
  | cons a t ih =>
    cases t with
    | nil => simp
    | cons b r =>
      rw [List.getLastD_cons]
      exact List.mem_cons_of_mem a (ih (List.cons_ne_nil b r))

private lemma getLastD_eq_of_ne_nil {α : List V} (hne : α ≠ []) (u v : V) :
    α.getLastD u = α.getLastD v := by
  cases α with
  | nil => exact absurd rfl hne
  | cons a t => rfl

private lemma bs_shape {z w : V} {L : ℕ} (hU : TreeUniq G z L)
    (hzw : G.Adj z w) {β : List V} (hβ : β ∈ pfrom G w) (hlen : β.length ≤ L) (hz : z ∈ β) :
    ∃ ρ, β = w :: z :: ρ := by
  obtain ⟨h1, h2, h3⟩ := mem_pfrom.1 hβ
  obtain ⟨A, ρ, rfl⟩ := List.append_of_mem hz
  have hA := List.nodup_append.1 h2
  have hzA : z ∉ A := fun h => hA.2.2 z h z List.mem_cons_self rfl
  rcases A with _ | ⟨a, A'⟩
  · simp only [List.nil_append, List.head?_cons, Option.some.injEq] at h1
    exact absurd h1 hzw.ne
  · simp only [List.cons_append, List.head?_cons, Option.some.injEq] at h1
    subst h1
    have hpre : (a :: A' ++ [z]).IsChain G.Adj := h3.prefix ⟨ρ, by simp⟩
    have hrev : (a :: A' ++ [z]).reverse.IsChain G.Adj :=
      List.isChain_reverse.2 (hpre.imp fun _ _ h => h.symm)
    have e : (a :: A' ++ [z]).reverse = z :: (A'.reverse ++ [a]) := by simp
    rw [e] at hrev
    have hp : z :: (A'.reverse ++ [a]) ∈ pfrom G z := by
      refine mem_pfrom.2 ⟨rfl, ?_, hrev⟩
      refine List.nodup_cons.2 ⟨?_, ?_⟩
      · exact fun h => hzA (by simp at h ⊢; tauto)
      · have : (a :: A').reverse.Nodup := List.nodup_reverse.2 hA.1
        simpa using this
    have hq : [z, a] ∈ pfrom G z :=
      mem_pfrom.2 ⟨rfl, by simp [hzw.ne], List.isChain_cons_cons.2 ⟨hzw, List.isChain_singleton _⟩⟩
    have hlen' : (a :: A' ++ z :: ρ).length = A'.length + ρ.length + 2 := by simp; omega
    have he : (z :: (A'.reverse ++ [a])).getLastD z = [z, a].getLastD z := by
      rw [List.getLastD_cons, List.getLastD_concat]; rfl
    have := congrArg List.length (hU _ hp _ hq (by simp; omega) (by simp; omega) he)
    simp only [List.length_cons, List.length_append, List.length_reverse, List.length_nil] at this
    have hA' : A' = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hA'
    exact ⟨ρ, rfl⟩

private lemma bs_lift {z w : V} {L : ℕ} (hU : TreeUniq G z L)
    (hzw : G.Adj z w) {β : List V} (hβ : β ∈ pfrom G w) (hlen : β.length ≤ L) :
    ∃ p ∈ pfrom G z, p.length ≤ β.length + 1 ∧ p.getLastD z = β.getLastD w ∧ bsRec w p = β := by
  by_cases hz : z ∈ β
  · obtain ⟨ρ, rfl⟩ := bs_shape G hU hzw hβ hlen hz
    obtain ⟨h1, h2, h3⟩ := mem_pfrom.1 hβ
    have hwρ : w ∉ ρ := fun h => (List.nodup_cons.1 h2).1 (List.mem_cons_of_mem _ h)
    refine ⟨z :: ρ, mem_pfrom.2 ⟨rfl, h2.of_cons, h3.tail⟩, by simp,
      by simp only [List.getLastD_cons], ?_⟩
    have hn : ¬ (z :: ρ).tail.head? = some w := fun h => hwρ (List.mem_of_mem_head? h)
    unfold bsRec; rw [if_neg hn]
  · obtain ⟨h1, h2, h3⟩ := mem_pfrom.1 hβ
    rcases β with _ | ⟨b, β'⟩
    · simp at h1
    · simp only [List.head?_cons, Option.some.injEq] at h1
      subst h1
      refine ⟨z :: b :: β', mem_pfrom.2 ⟨rfl, List.nodup_cons.2 ⟨hz, h2⟩,
        List.isChain_cons_cons.2 ⟨hzw, h3⟩⟩, by simp, by simp only [List.getLastD_cons], ?_⟩
      unfold bsRec; simp

private lemma treeUniq_step {z w : V} {m : ℕ} (hU : TreeUniq G z (m + 1)) (hzw : G.Adj z w) :
    TreeUniq G w m := by
  intro β hβ β' hβ' h1 h2 he
  obtain ⟨p, hp, hpl, hpe, hpr⟩ := bs_lift G hU hzw hβ h1
  obtain ⟨p', hp', hpl', hpe', hpr'⟩ := bs_lift G hU hzw hβ' h2
  have := hU p hp p' hp' (by omega) (by omega) (by rw [hpe, hpe', he])
  rw [← hpr, ← hpr', this]

private lemma mem_fwdPaths_iff {u v : V} (huv : G.Adj u v) {j : ℕ} {γ : List V} :
    γ ∈ fwdPaths G u v j ↔ ∃ α ∈ pfrom G v, α.length = j + 1 ∧ u ∉ α ∧ γ = u :: α := by
  unfold fwdPaths
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨hγ, hlen, h1⟩
    obtain ⟨hhead, hnd, hch⟩ := mem_pfrom.1 hγ
    rcases γ with _ | ⟨a, α⟩
    · simp at hhead
    · simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      simp only [List.length_cons] at hlen
      simp only [List.getElem?_cons_succ] at h1
      have hαhead : α.head? = some v := by
        cases α with
        | nil => simp at h1
        | cons b t => simpa using h1
      have hnd' := List.nodup_cons.1 hnd
      refine ⟨α, mem_pfrom.2 ⟨hαhead, hnd'.2, hch.tail⟩, by omega, hnd'.1, rfl⟩
  · rintro ⟨α, hα, hlen, hu, rfl⟩
    obtain ⟨hhead, hnd, hch⟩ := mem_pfrom.1 hα
    rcases α with _ | ⟨b, t⟩
    · simp at hhead
    · simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      refine ⟨mem_pfrom.2 ⟨rfl, List.nodup_cons.2 ⟨hu, hnd⟩,
        List.isChain_cons_cons.2 ⟨huv, hch⟩⟩, by simp [hlen], by simp⟩

private lemma not_mem_of_treeUniq_snd {u v : V} (huv : G.Adj u v) {n : ℕ} (hU : TreeUniq G v n)
    {α : List V} (hα : α ∈ pfrom G v) (hlen : α.length ≤ n + 1) (hsnd : α[1]? ≠ some u) :
    u ∉ α := by
  intro hu
  obtain ⟨hhead, hnd, hch⟩ := mem_pfrom.1 hα
  obtain ⟨A, ρ, rfl⟩ := List.append_of_mem hu
  rcases A with _ | ⟨a, A'⟩
  · simp only [List.nil_append, List.head?_cons, Option.some.injEq] at hhead
    exact huv.ne hhead
  · simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    cases n with
    | zero =>
      simp only [List.cons_append, List.length_cons, List.length_append] at hlen
      omega
    | succ m =>
      have hA := List.nodup_append.1 hnd
      have huA : u ∉ a :: A' := fun h => hA.2.2 u h u List.mem_cons_self rfl
      have hpre_ch : (a :: A' ++ [u]).IsChain G.Adj := hch.prefix ⟨ρ, by simp⟩
      have hpre_nd : (a :: A' ++ [u]).Nodup :=
        List.nodup_append.2 ⟨hA.1, List.nodup_singleton u, fun x hx y hy => by
          rw [List.mem_singleton.1 hy]; exact fun h => huA (h ▸ hx)⟩
      have hp : a :: A' ++ [u] ∈ pfrom G a :=
        mem_pfrom.2 ⟨by simp, hpre_nd, hpre_ch⟩
      have hq : [a, u] ∈ pfrom G a :=
        mem_pfrom.2 ⟨rfl, by simp [huv.ne.symm],
          List.isChain_cons_cons.2 ⟨huv.symm, List.isChain_singleton _⟩⟩
      have hplen : (a :: A' ++ [u]).length ≤ m + 1 + 1 := by
        simp only [List.cons_append, List.length_cons, List.length_append, List.length_nil] at hlen ⊢
        omega
      have he : (a :: A' ++ [u]).getLastD a = [a, u].getLastD a := by
        rw [List.getLastD_concat]; rfl
      have heq := hU _ hp _ hq hplen (by simp) he
      have hlen_eq := congrArg List.length heq
      simp only [List.length_append, List.length_cons, List.length_nil] at hlen_eq
      have hA' : A' = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hA'
      simp at hsnd

private lemma fwdPaths_zero {u v : V} (huv : G.Adj u v) : fwdPaths G u v 0 = {[u, v]} := by
  ext γ
  rw [mem_fwdPaths_iff G huv, Finset.mem_singleton]
  constructor
  · rintro ⟨α, hα, hlen, -, rfl⟩
    obtain ⟨hhead, -, -⟩ := mem_pfrom.1 hα
    rcases α with _ | ⟨a, t⟩
    · simp at hhead
    · simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      simp only [List.length_cons] at hlen
      have ht : t = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst ht; rfl
  · rintro rfl
    exact ⟨[v], mem_pfrom.2 ⟨rfl, List.nodup_singleton v, List.isChain_singleton v⟩,
      rfl, by simp [huv.ne], rfl⟩

private lemma fwdInt_one {u v : V} (huv : G.Adj u v) : fwdInt G u v 1 = {v} := by
  unfold fwdInt
  simp [fwdPaths_zero G huv]

private lemma fwdLeaves_zero {u v : V} (huv : G.Adj u v) : fwdLeaves G u v 0 = {v} := by
  unfold fwdLeaves
  simp [fwdPaths_zero G huv]

private lemma fwdLeaves_one {u v : V} (huv : G.Adj u v) :
    fwdLeaves G u v 1 = (G.neighborFinset v).erase u := by
  ext w
  unfold fwdLeaves
  rw [Finset.mem_image, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
  constructor
  · rintro ⟨γ, hγ, rfl⟩
    obtain ⟨α, hα, hlen, hu, rfl⟩ := (mem_fwdPaths_iff G huv).1 hγ
    obtain ⟨hhead, hnd, hch⟩ := mem_pfrom.1 hα
    rcases α with _ | ⟨a, t⟩
    · simp at hhead
    · simp only [List.head?_cons, Option.some.injEq] at hhead
      subst a
      rcases t with _ | ⟨b, r⟩
      · simp at hlen
      · simp only [List.length_cons] at hlen
        have hr : r = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hr
        have hvb : G.Adj v b := (List.isChain_cons_cons.1 hch).1
        have hbu : b ≠ u := fun h => hu (by simp [h])
        exact ⟨hbu, hvb⟩
  · rintro ⟨hwu, hvw⟩
    refine ⟨[u, v, w], (mem_fwdPaths_iff G huv).2 ⟨[v, w], mem_pfrom.2 ⟨rfl,
      by simp [hvw.ne], List.isChain_cons_cons.2 ⟨hvw, List.isChain_singleton w⟩⟩,
      rfl, by simp [huv.ne, hwu.symm], rfl⟩, rfl⟩

private lemma mem_fwdInt_iff {u v : V} (huv : G.Adj u v) {n : ℕ} {x : V} :
    x ∈ fwdInt G u v n ↔ ∃ α ∈ pfrom G v, α.length ≤ n ∧ u ∉ α ∧ α.getLastD v = x := by
  unfold fwdInt
  simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
  constructor
  · rintro ⟨j, hj, γ, hγ, rfl⟩
    obtain ⟨α, hα, hlen, hu, rfl⟩ := (mem_fwdPaths_iff G huv).1 hγ
    have hne : α ≠ [] := by intro h; rw [h] at hlen; simp at hlen
    refine ⟨α, hα, by omega, hu, ?_⟩
    rw [List.getLastD_cons, getLastD_eq_of_ne_nil hne v u]
  · rintro ⟨α, hα, hlen, hu, rfl⟩
    have hne : α ≠ [] := ne_nil_of_head (mem_pfrom.1 hα).1
    have hpos : 1 ≤ α.length := List.length_pos_iff.2 hne
    refine ⟨α.length - 1, by omega, u :: α,
      (mem_fwdPaths_iff G huv).2 ⟨α, hα, by omega, hu, rfl⟩, ?_⟩
    rw [List.getLastD_cons, getLastD_eq_of_ne_nil hne u v]

private lemma mem_fwdLeaves_iff {u v : V} (huv : G.Adj u v) {n : ℕ} {x : V} :
    x ∈ fwdLeaves G u v n ↔ ∃ α ∈ pfrom G v, α.length = n + 1 ∧ u ∉ α ∧ α.getLastD v = x := by
  unfold fwdLeaves
  rw [Finset.mem_image]
  constructor
  · rintro ⟨γ, hγ, rfl⟩
    obtain ⟨α, hα, hlen, hu, rfl⟩ := (mem_fwdPaths_iff G huv).1 hγ
    have hne : α ≠ [] := by intro h; rw [h] at hlen; simp at hlen
    refine ⟨α, hα, hlen, hu, ?_⟩
    rw [List.getLastD_cons, getLastD_eq_of_ne_nil hne v u]
  · rintro ⟨α, hα, hlen, hu, rfl⟩
    have hne : α ≠ [] := by intro h; rw [h] at hlen; simp at hlen
    refine ⟨u :: α, (mem_fwdPaths_iff G huv).2 ⟨α, hα, hlen, hu, rfl⟩, ?_⟩
    rw [List.getLastD_cons, getLastD_eq_of_ne_nil hne u v]

private lemma mem_fwdInt_succ_iff {u v : V} (huv : G.Adj u v) {m : ℕ} (hU : TreeUniq G v (m + 1))
    {x : V} :
    x ∈ fwdInt G u v (m + 1) ↔
      x = v ∨ ∃ w ∈ (G.neighborFinset v).erase u, x ∈ fwdInt G v w m := by
  rw [mem_fwdInt_iff G huv]
  constructor
  · rintro ⟨α, hα, hlen, hu, rfl⟩
    obtain ⟨hhead, hnd, hch⟩ := mem_pfrom.1 hα
    rcases α with _ | ⟨a, t⟩
    · simp at hhead
    · simp only [List.head?_cons, Option.some.injEq] at hhead
      subst a
      rcases t with _ | ⟨w, r⟩
      · left; rfl
      · right
        have hvw : G.Adj v w := (List.isChain_cons_cons.1 hch).1
        have hwu : w ≠ u := fun h => hu (by simp [h])
        refine ⟨w, Finset.mem_erase.2 ⟨hwu, (SimpleGraph.mem_neighborFinset G v w).2 hvw⟩, ?_⟩
        rw [mem_fwdInt_iff G hvw]
        have hnd' := List.nodup_cons.1 hnd
        refine ⟨w :: r, mem_pfrom.2 ⟨rfl, hnd'.2, hch.tail⟩, by simp at hlen ⊢; omega, hnd'.1, ?_⟩
        simp only [List.getLastD_cons]
  · rintro (hxv | ⟨w, hw, hx⟩)
    · subst x
      exact ⟨[v], mem_pfrom.2 ⟨rfl, List.nodup_singleton v, List.isChain_singleton v⟩,
        by simp, by simp [huv.ne], rfl⟩
    · obtain ⟨hwu, hvw⟩ := Finset.mem_erase.1 hw
      rw [SimpleGraph.mem_neighborFinset] at hvw
      obtain ⟨β, hβ, hblen, hvβ, rfl⟩ := (mem_fwdInt_iff G hvw).1 hx
      obtain ⟨hhead, hnd, hch⟩ := mem_pfrom.1 hβ
      rcases β with _ | ⟨b, r⟩
      · simp at hhead
      · simp only [List.head?_cons, Option.some.injEq] at hhead
        subst b
        have hα : v :: w :: r ∈ pfrom G v :=
          mem_pfrom.2 ⟨rfl, List.nodup_cons.2 ⟨hvβ, hnd⟩, List.isChain_cons_cons.2 ⟨hvw, hch⟩⟩
        have hαlen : (v :: w :: r).length ≤ m + 1 := by simp at hblen ⊢; omega
        have huα : u ∉ v :: w :: r :=
          not_mem_of_treeUniq_snd G huv hU hα (by omega) (by simp [hwu])
        refine ⟨v :: w :: r, hα, hαlen, huα, ?_⟩
        rw [List.getLastD_cons, getLastD_eq_of_ne_nil (List.cons_ne_nil w r) v w]

private lemma mem_fwdLeaves_succ_iff {u v : V} (huv : G.Adj u v) {m : ℕ}
    (hU : TreeUniq G v (m + 1)) {x : V} :
    x ∈ fwdLeaves G u v (m + 1) ↔
      ∃ w ∈ (G.neighborFinset v).erase u, x ∈ fwdLeaves G v w m := by
  rw [mem_fwdLeaves_iff G huv]
  constructor
  · rintro ⟨α, hα, hlen, hu, rfl⟩
    obtain ⟨hhead, hnd, hch⟩ := mem_pfrom.1 hα
    rcases α with _ | ⟨a, t⟩
    · simp at hhead
    · simp only [List.head?_cons, Option.some.injEq] at hhead
      subst a
      rcases t with _ | ⟨w, r⟩
      · simp at hlen
      · have hvw : G.Adj v w := (List.isChain_cons_cons.1 hch).1
        have hwu : w ≠ u := fun h => hu (by simp [h])
        refine ⟨w, Finset.mem_erase.2 ⟨hwu, (SimpleGraph.mem_neighborFinset G v w).2 hvw⟩, ?_⟩
        rw [mem_fwdLeaves_iff G hvw]
        have hnd' := List.nodup_cons.1 hnd
        refine ⟨w :: r, mem_pfrom.2 ⟨rfl, hnd'.2, hch.tail⟩, by simp at hlen ⊢; omega, hnd'.1, ?_⟩
        simp only [List.getLastD_cons]
  · rintro ⟨w, hw, hx⟩
    obtain ⟨hwu, hvw⟩ := Finset.mem_erase.1 hw
    rw [SimpleGraph.mem_neighborFinset] at hvw
    obtain ⟨β, hβ, hblen, hvβ, rfl⟩ := (mem_fwdLeaves_iff G hvw).1 hx
    obtain ⟨hhead, hnd, hch⟩ := mem_pfrom.1 hβ
    rcases β with _ | ⟨b, r⟩
    · simp at hhead
    · simp only [List.head?_cons, Option.some.injEq] at hhead
      subst b
      have hα : v :: w :: r ∈ pfrom G v :=
        mem_pfrom.2 ⟨rfl, List.nodup_cons.2 ⟨hvβ, hnd⟩, List.isChain_cons_cons.2 ⟨hvw, hch⟩⟩
      have hαlen : (v :: w :: r).length = m + 1 + 1 := by simp at hblen ⊢; omega
      have huα : u ∉ v :: w :: r :=
        not_mem_of_treeUniq_snd G huv hU hα (by omega) (by simp [hwu])
      refine ⟨v :: w :: r, hα, hαlen, huα, ?_⟩
      rw [List.getLastD_cons, getLastD_eq_of_ne_nil (List.cons_ne_nil w r) v w]

private lemma pred_not_mem_fwdInt {u v : V} (huv : G.Adj u v) (n : ℕ) : u ∉ fwdInt G u v n := by
  intro hu
  obtain ⟨α, hα, -, huα, hlast⟩ := (mem_fwdInt_iff G huv).1 hu
  exact huα (hlast ▸ getLastD_mem_of_ne_nil (ne_nil_of_head (mem_pfrom.1 hα).1))

private lemma pred_not_mem_fwdLeaves {u v : V} (huv : G.Adj u v) (n : ℕ) :
    u ∉ fwdLeaves G u v n := by
  intro hu
  obtain ⟨α, hα, -, huα, hlast⟩ := (mem_fwdLeaves_iff G huv).1 hu
  exact huα (hlast ▸ getLastD_mem_of_ne_nil (ne_nil_of_head (mem_pfrom.1 hα).1))

private lemma fwdLeaves_subset_sphere {u v : V} (huv : G.Adj u v) (n : ℕ) :
    fwdLeaves G u v n ⊆ sphere G v n := by
  intro x hx
  obtain ⟨α, hα, hlen, -, rfl⟩ := (mem_fwdLeaves_iff G huv).1 hx
  unfold sphere
  exact Finset.mem_image.2 ⟨α, Finset.mem_filter.2 ⟨hα, hlen⟩, rfl⟩

private lemma disjoint_fwdInt_sphere {u v : V} (huv : G.Adj u v) {n : ℕ} (hU : TreeUniq G v n) :
    Disjoint (fwdInt G u v n) (sphere G v n) := by
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  obtain ⟨α, hα, hlen1, -, rfl⟩ := (mem_fwdInt_iff G huv).1 hx1
  unfold sphere at hx2
  obtain ⟨β, hβf, hlast⟩ := Finset.mem_image.1 hx2
  obtain ⟨hβ, hlen2⟩ := Finset.mem_filter.1 hβf
  have := hU α hα β hβ (by omega) (by omega) hlast.symm
  subst this
  omega

private lemma disjoint_fwdInt_fwdLeaves {u v : V} (huv : G.Adj u v) {n : ℕ}
    (hU : TreeUniq G v n) : Disjoint (fwdInt G u v n) (fwdLeaves G u v n) :=
  (disjoint_fwdInt_sphere G huv hU).mono_right (fwdLeaves_subset_sphere G huv n)

private lemma pred_not_mem_sphere {u v : V} (huv : G.Adj u v) {s : ℕ} (hs : 2 ≤ s)
    (hU : TreeUniq G v s) : u ∉ sphere G v s := by
  intro hu
  unfold sphere at hu
  obtain ⟨γ, hγf, hlast⟩ := Finset.mem_image.1 hu
  obtain ⟨hγ, hlen⟩ := Finset.mem_filter.1 hγf
  have hq : [v, u] ∈ pfrom G v :=
    mem_pfrom.2 ⟨rfl, by simp [huv.ne.symm],
      List.isChain_cons_cons.2 ⟨huv.symm, List.isChain_singleton _⟩⟩
  have he : γ.getLastD v = [v, u].getLastD v := by rw [hlast]; rfl
  have := congrArg List.length (hU γ hγ [v, u] hq (by omega) (by simp; omega) he)
  simp only [List.length_cons, List.length_nil] at this
  omega

private lemma fwdInt_adj_mem {u v : V} (huv : G.Adj u v) {n : ℕ} {x y : V}
    (hx : x ∈ fwdInt G u v n) (hxy : G.Adj x y) :
    y ∈ insert u (fwdInt G u v n ∪ fwdLeaves G u v n) := by
  obtain ⟨α, hα, hlen, huα, rfl⟩ := (mem_fwdInt_iff G huv).1 hx
  obtain ⟨hhead, hnd, hch⟩ := mem_pfrom.1 hα
  have hne : α ≠ [] := ne_nil_of_head hhead
  by_cases hy : y ∈ α
  · obtain ⟨A, B, rfl⟩ := List.append_of_mem hy
    have hA := List.nodup_append.1 hnd
    have hyA : y ∉ A := fun h => hA.2.2 y h y List.mem_cons_self rfl
    have hpre_nd : (A ++ [y]).Nodup :=
      List.nodup_append.2 ⟨hA.1, List.nodup_singleton y, fun a ha b hb => by
        rw [List.mem_singleton.1 hb]; exact fun h => hyA (h ▸ ha)⟩
    have hpre_ch : (A ++ [y]).IsChain G.Adj := hch.prefix ⟨B, by simp⟩
    have hpre_head : (A ++ [y]).head? = some v := by
      rcases A with _ | ⟨a, A'⟩
      · simpa using hhead
      · simpa using hhead
    have hu_pre : u ∉ A ++ [y] := fun h => huα (by simp at h ⊢; tauto)
    have hpre_len : (A ++ [y]).length ≤ n := by simp at hlen ⊢; omega
    have hmem : y ∈ fwdInt G u v n :=
      (mem_fwdInt_iff G huv).2 ⟨A ++ [y], mem_pfrom.2 ⟨hpre_head, hpre_nd, hpre_ch⟩,
        hpre_len, hu_pre, by rw [List.getLastD_concat]⟩
    exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hmem)
  · by_cases hyu : y = u
    · subst hyu; exact Finset.mem_insert_self _ _
    · have hαy_head : (α ++ [y]).head? = some v := by
        rcases α with _ | ⟨a, t⟩
        · exact absurd rfl hne
        · simpa using hhead
      have hαy_nd : (α ++ [y]).Nodup :=
        List.nodup_append.2 ⟨hnd, List.nodup_singleton y, fun a ha b hb => by
          rw [List.mem_singleton.1 hb]; exact fun h => hy (h ▸ ha)⟩
      have hαy_ch : (α ++ [y]).IsChain G.Adj := isChain_append_singleton G hne hch hxy
      have hαy : α ++ [y] ∈ pfrom G v := mem_pfrom.2 ⟨hαy_head, hαy_nd, hαy_ch⟩
      have hu_αy : u ∉ α ++ [y] := by simp [huα, Ne.symm hyu]
      have hαy_last : (α ++ [y]).getLastD v = y := List.getLastD_concat
      have hαy_len : (α ++ [y]).length = α.length + 1 := by simp
      rcases lt_or_eq_of_le hlen with hlt | heq
      · have hmem : y ∈ fwdInt G u v n :=
          (mem_fwdInt_iff G huv).2 ⟨α ++ [y], hαy, by omega, hu_αy, hαy_last⟩
        exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hmem)
      · have hmem : y ∈ fwdLeaves G u v n :=
          (mem_fwdLeaves_iff G huv).2 ⟨α ++ [y], hαy, by omega, hu_αy, hαy_last⟩
        exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hmem)

private lemma mem_fwdSub_path {v w : V} (hvw : G.Adj v w) {m : ℕ} {x : V}
    (hx : x ∈ fwdInt G v w m ∪ fwdLeaves G v w m) :
    ∃ α ∈ pfrom G v, α.length ≤ m + 2 ∧ α[1]? = some w ∧ α.getLastD v = x := by
  rcases Finset.mem_union.1 hx with h1 | h2
  · obtain ⟨β, hβ, hlen, hvβ, rfl⟩ := (mem_fwdInt_iff G hvw).1 h1
    obtain ⟨hhead, hnd, hch⟩ := mem_pfrom.1 hβ
    rcases β with _ | ⟨b, r⟩
    · simp at hhead
    · simp only [List.head?_cons, Option.some.injEq] at hhead
      subst b
      refine ⟨v :: w :: r, mem_pfrom.2 ⟨rfl, List.nodup_cons.2 ⟨hvβ, hnd⟩,
        List.isChain_cons_cons.2 ⟨hvw, hch⟩⟩, by simp at hlen ⊢; omega, rfl, ?_⟩
      rw [List.getLastD_cons, getLastD_eq_of_ne_nil (List.cons_ne_nil w r) v w]
  · obtain ⟨β, hβ, hlen, hvβ, rfl⟩ := (mem_fwdLeaves_iff G hvw).1 h2
    obtain ⟨hhead, hnd, hch⟩ := mem_pfrom.1 hβ
    rcases β with _ | ⟨b, r⟩
    · simp at hhead
    · simp only [List.head?_cons, Option.some.injEq] at hhead
      subst b
      refine ⟨v :: w :: r, mem_pfrom.2 ⟨rfl, List.nodup_cons.2 ⟨hvβ, hnd⟩,
        List.isChain_cons_cons.2 ⟨hvw, hch⟩⟩, by simp at hlen ⊢; omega, rfl, ?_⟩
      rw [List.getLastD_cons, getLastD_eq_of_ne_nil (List.cons_ne_nil w r) v w]

private lemma fwdSub_disjoint {v w₁ w₂ : V} {m : ℕ} (hU : TreeUniq G v (m + 1))
    (hw₁ : G.Adj v w₁) (hw₂ : G.Adj v w₂) (hne : w₁ ≠ w₂) :
    Disjoint (fwdInt G v w₁ m ∪ fwdLeaves G v w₁ m) (fwdInt G v w₂ m ∪ fwdLeaves G v w₂ m) := by
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  obtain ⟨α₁, hα₁, hl₁, hs₁, he₁⟩ := mem_fwdSub_path G hw₁ hx1
  obtain ⟨α₂, hα₂, hl₂, hs₂, he₂⟩ := mem_fwdSub_path G hw₂ hx2
  have heq := hU α₁ hα₁ α₂ hα₂ hl₁ hl₂ (he₁.trans he₂.symm)
  subst heq
  rw [hs₁] at hs₂
  exact hne (Option.some.inj hs₂)

private lemma fwdInt_no_adj_between {v w₁ w₂ : V} {m : ℕ} (hU : TreeUniq G v (m + 1))
    (hw₁ : G.Adj v w₁) (hw₂ : G.Adj v w₂) (hne : w₁ ≠ w₂)
    {x y : V} (hx : x ∈ fwdInt G v w₁ m) (hy : y ∈ fwdInt G v w₂ m) : ¬ G.Adj x y := by
  intro hxy
  have h1 := fwdInt_adj_mem G hw₁ hx hxy
  rcases Finset.mem_insert.1 h1 with rfl | hmem
  · exact pred_not_mem_fwdInt G hw₂ m hy
  · exact Finset.disjoint_left.1 (fwdSub_disjoint G hU hw₁ hw₂ hne) hmem
      (Finset.mem_union_left _ hy)

private lemma adj_root_of_mem_fwdInt {v w : V} {m : ℕ} (hU : TreeUniq G v (m + 1))
    (hvw : G.Adj v w) {x : V} (hx : x ∈ fwdInt G v w m) : G.Adj v x ↔ x = w := by
  constructor
  · intro hvx
    obtain ⟨α, hα, hlen, hsnd, hlast⟩ := mem_fwdSub_path G hvw (Finset.mem_union_left _ hx)
    have hq : [v, x] ∈ pfrom G v :=
      mem_pfrom.2 ⟨rfl, by simp [hvx.ne], List.isChain_cons_cons.2 ⟨hvx, List.isChain_singleton x⟩⟩
    have heq := hU α hα [v, x] hq hlen (by simp) (by rw [hlast]; rfl)
    subst heq
    simpa using hsnd
  · rintro rfl; exact hvw

private lemma not_adj_root_fwdLeaves {u v : V} (huv : G.Adj u v) {m : ℕ} (hm : 1 ≤ m)
    (hU : TreeUniq G v (m + 1)) {y : V} (hy : y ∈ fwdLeaves G u v (m + 1)) : ¬ G.Adj v y := by
  intro hvy
  obtain ⟨α, hα, hlen, -, rfl⟩ := (mem_fwdLeaves_iff G huv).1 hy
  have hq : [v, α.getLastD v] ∈ pfrom G v :=
    mem_pfrom.2 ⟨rfl, List.nodup_cons.2 ⟨List.mem_singleton.not.2 hvy.ne, List.nodup_singleton _⟩,
      List.isChain_cons_cons.2 ⟨hvy, List.isChain_singleton _⟩⟩
  have heq := congrArg List.length (hU α hα _ hq (by omega) (by simp) (by simp))
  simp only [List.length_cons, List.length_nil] at heq
  omega

private lemma fwdOcc_congr_leaves {d : ℕ} :
    ∀ (n : ℕ) {u v : V}, G.Adj u v → TreeUniq G v n →
      ∀ {σ₁ σ₂ : V → Bool}, (∀ y ∈ fwdLeaves G u v n, σ₁ y = σ₂ y) →
        fwdOcc G d σ₁ n u v = fwdOcc G d σ₂ n u v
  | 0, u, v, huv, _, σ₁, σ₂, h => by
    have hv : v ∈ fwdLeaves G u v 0 := by rw [fwdLeaves_zero G huv]; exact Finset.mem_singleton_self v
    simp only [fwdOcc, spinR, h v hv]
  | m + 1, u, v, huv, hU, σ₁, σ₂, h => by
    simp only [fwdOcc]
    have hprod : ∏ w ∈ (G.neighborFinset v).erase u, (1 - fwdOcc G d σ₁ m v w) =
        ∏ w ∈ (G.neighborFinset v).erase u, (1 - fwdOcc G d σ₂ m v w) := by
      refine Finset.prod_congr rfl fun w hw => ?_
      have hvw : G.Adj v w := (SimpleGraph.mem_neighborFinset G v w).1 (Finset.mem_erase.1 hw).2
      have hUw : TreeUniq G w m := treeUniq_step G hU hvw
      have hsub : ∀ y ∈ fwdLeaves G v w m, σ₁ y = σ₂ y := fun y hy =>
        h y ((mem_fwdLeaves_succ_iff G huv hU).2 ⟨w, hw, hy⟩)
      rw [fwdOcc_congr_leaves m hvw hUw hsub]
    rw [hprod]

end geom

/-! ## Section 4: `SCClock.Zw` factorization and tree-recursion lemma -/

section tree_rec

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private lemma Zw_union_disjoint_noAdj (b : V → ℝ) {A B : Finset V}
    (hd : Disjoint A B) (hno : ∀ x ∈ A, ∀ y ∈ B, ¬ G.Adj x y) :
    SCClock.Zw G b (A ∪ B) = SCClock.Zw G b A * SCClock.Zw G b B := by
  unfold SCClock.Zw
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_bij' (fun K _ => (K ∩ A, K ∩ B)) (fun p _ => p.1 ∪ p.2) ?_ ?_ ?_ ?_ ?_
  · intro K hK
    obtain ⟨hKAB, hKI⟩ := SCClock.mem_indepSets.1 hK
    rw [Finset.mem_product, SCClock.mem_indepSets, SCClock.mem_indepSets]
    refine ⟨⟨Finset.inter_subset_right, fun x hx y hy =>
      hKI x (Finset.mem_inter.1 hx).1 y (Finset.mem_inter.1 hy).1⟩,
      ⟨Finset.inter_subset_right, fun x hx y hy =>
      hKI x (Finset.mem_inter.1 hx).1 y (Finset.mem_inter.1 hy).1⟩⟩
  · intro p hp
    rw [Finset.mem_product, SCClock.mem_indepSets, SCClock.mem_indepSets] at hp
    obtain ⟨⟨h1A, h1I⟩, ⟨h2B, h2I⟩⟩ := hp
    rw [SCClock.mem_indepSets]
    refine ⟨Finset.union_subset_union h1A h2B, fun x hx y hy => ?_⟩
    rcases Finset.mem_union.1 hx with hx1 | hx2 <;> rcases Finset.mem_union.1 hy with hy1 | hy2
    · exact h1I x hx1 y hy1
    · exact hno x (h1A hx1) y (h2B hy2)
    · exact fun h => hno y (h1A hy1) x (h2B hx2) h.symm
    · exact h2I x hx2 y hy2
  · intro K hK
    have hKAB := (SCClock.mem_indepSets.1 hK).1
    ext x
    simp only [Finset.mem_union, Finset.mem_inter]
    constructor
    · rintro (⟨hx, -⟩ | ⟨hx, -⟩) <;> exact hx
    · intro hx
      rcases Finset.mem_union.1 (hKAB hx) with hA | hB
      · exact Or.inl ⟨hx, hA⟩
      · exact Or.inr ⟨hx, hB⟩
  · intro p hp
    rw [Finset.mem_product, SCClock.mem_indepSets, SCClock.mem_indepSets] at hp
    obtain ⟨⟨h1A, -⟩, ⟨h2B, -⟩⟩ := hp
    have hdisj1 : Disjoint p.1 B := hd.mono_left h1A
    have hdisj2 : Disjoint p.2 A := hd.symm.mono_left h2B
    ext x
    · simp only [Finset.mem_inter, Finset.mem_union]
      exact ⟨fun ⟨h, hxA⟩ => h.elim id (fun hx2 => absurd hxA (Finset.disjoint_left.1 hdisj2 hx2)),
        fun hx1 => ⟨Or.inl hx1, h1A hx1⟩⟩
    · simp only [Finset.mem_inter, Finset.mem_union]
      exact ⟨fun ⟨h, hxB⟩ => h.elim (fun hx1 => absurd hxB (Finset.disjoint_left.1 hdisj1 hx1)) id,
        fun hx2 => ⟨Or.inr hx2, h2B hx2⟩⟩
  · intro K hK
    have hKAB := (SCClock.mem_indepSets.1 hK).1
    have hdisj : Disjoint (K ∩ A) (K ∩ B) :=
      hd.mono Finset.inter_subset_right Finset.inter_subset_right
    have hunion : K = (K ∩ A) ∪ (K ∩ B) := by
      ext x
      simp only [Finset.mem_union, Finset.mem_inter]
      constructor
      · intro hx
        rcases Finset.mem_union.1 (hKAB hx) with hA | hB
        · exact Or.inl ⟨hx, hA⟩
        · exact Or.inr ⟨hx, hB⟩
      · rintro (⟨hx, -⟩ | ⟨hx, -⟩) <;> exact hx
    conv_lhs => rw [hunion]
    exact Finset.prod_union hdisj

private lemma Zw_biUnion_disjoint_noAdj {ι : Type*} [DecidableEq ι] (b : V → ℝ)
    (C : Finset ι) (T : ι → Finset V)
    (hdisj : ∀ i ∈ C, ∀ j ∈ C, i ≠ j → Disjoint (T i) (T j))
    (hno : ∀ i ∈ C, ∀ j ∈ C, i ≠ j → ∀ x ∈ T i, ∀ y ∈ T j, ¬ G.Adj x y) :
    SCClock.Zw G b (C.biUnion T) = ∏ i ∈ C, SCClock.Zw G b (T i) := by
  induction C using Finset.induction_on with
  | empty =>
    simp only [Finset.biUnion_empty, Finset.prod_empty]
    unfold SCClock.Zw
    have : indepSets G (∅ : Finset V) = {∅} := by
      ext I; rw [SCClock.mem_indepSets, Finset.mem_singleton]
      exact ⟨fun h => Finset.subset_empty.1 h.1, by
        rintro rfl
        exact ⟨Finset.Subset.refl _, fun _ hx => absurd hx (Finset.notMem_empty _)⟩⟩
    rw [this]; simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.prod_insert ha]
    have hda : Disjoint (T a) (s.biUnion T) := by
      rw [Finset.disjoint_biUnion_right]
      intro j hj
      exact hdisj a (Finset.mem_insert_self _ _) j (Finset.mem_insert_of_mem hj)
        (fun h => ha (h ▸ hj))
    have hnoa : ∀ x ∈ T a, ∀ y ∈ s.biUnion T, ¬ G.Adj x y := by
      intro x hx y hy
      obtain ⟨j, hj, hyj⟩ := Finset.mem_biUnion.1 hy
      exact hno a (Finset.mem_insert_self _ _) j (Finset.mem_insert_of_mem hj)
        (fun h => ha (h ▸ hj)) x hx y hyj
    rw [Zw_union_disjoint_noAdj G b hda hnoa]
    congr 1
    exact ih
      (fun i hi j hj => hdisj i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj))
      (fun i hi j hj => hno i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj))

private lemma one_sub_hcOcc_eq_Zw_erase {lam : V → ℝ} (hlam : ∀ x, 0 ≤ lam x)
    (T : Finset V) (w : V) :
    1 - SCClock.hcOcc G lam T w = SCClock.Zw G lam (T.erase w) / SCClock.Zw G lam T := by
  have hZpos : 0 < SCClock.Zw G lam T := SCClock.Zw_pos hlam T
  by_cases hw : w ∈ T
  · rw [SCClock.hcOcc_eq hlam hw, one_sub_div hZpos.ne']
    have hdel := SCClock.Zw_delete (G := G) lam hw
    congr 1; linarith
  · rw [SCClock.hcOcc_of_notMem lam hw, sub_zero, Finset.erase_eq_of_notMem hw,
      div_self hZpos.ne']

private lemma hcOcc_singleton {lam : V → ℝ} (hlam : ∀ x, 0 ≤ lam x) (v : V) :
    SCClock.hcOcc G lam {v} v = lam v / (1 + lam v) := by
  have hv : v ∈ ({v} : Finset V) := Finset.mem_singleton_self v
  rw [SCClock.hcOcc_eq hlam hv, SCClock.Zw_delete (G := G) lam hv]
  have he : ({v} : Finset V).erase v = ∅ := by simp
  have hd : delN G {v} v = ∅ := by unfold delN; simp
  have hZ0 : SCClock.Zw G lam ∅ = 1 := by
    unfold SCClock.Zw
    have : indepSets G (∅ : Finset V) = {∅} := by
      ext I; rw [SCClock.mem_indepSets, Finset.mem_singleton]
      exact ⟨fun h => Finset.subset_empty.1 h.1, by
        rintro rfl
        exact ⟨Finset.Subset.refl _, fun _ hx => absurd hx (Finset.notMem_empty _)⟩⟩
    rw [this]; simp
  rw [he, hd, hZ0]; ring

private lemma hcOcc_fwdFree_eq {d : ℕ} (hd : 2 ≤ d) {lam : V → ℝ} (hlam : ∀ x, 0 ≤ lam x) :
    ∀ (n : ℕ), 1 ≤ n → ∀ {u v : V}, G.Adj u v → TreeUniq G v n →
      (∀ x ∈ fwdInt G u v n, x ≠ v → lam x = lamc d) → ∀ (σ : V → Bool),
        SCClock.hcOcc G lam (fwdFree G u v n σ) v =
          phiA (lam v / lamc d) (fwdOcc G d σ n u v) := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ m ih =>
    intro _ u v huv hU hcrit σ
    have hlpos : 0 < lamc d := lamc_pos hd
    cases m with
    | zero =>
      -- Base case `n = 1`
      have hint1 : fwdInt G u v 1 = {v} := fwdInt_one G huv
      have hlvs1 : fwdLeaves G u v 1 = (G.neighborFinset v).erase u := fwdLeaves_one G huv
      by_cases hall : ∀ w ∈ (G.neighborFinset v).erase u, σ w = false
      · have hfree : fwdFree G u v 1 σ = {v} := by
          unfold fwdFree; rw [hint1, hlvs1]
          ext x
          simp only [Finset.mem_filter, Finset.mem_singleton]
          exact ⟨fun h => h.1, fun h => ⟨h, fun y hy _ => hall y hy⟩⟩
        rw [hfree, hcOcc_singleton G hlam v]
        have hprod : ∏ w ∈ (G.neighborFinset v).erase u, (1 - spinR σ w) = 1 :=
          Finset.prod_eq_one fun w hw => by simp [spinR, hall w hw]
        simp only [fwdOcc, hprod, mul_one]
        rw [phiA_div_one_add (div_nonneg (hlam v) hlpos.le) hlpos.le]
        have : lam v / lamc d * lamc d = lam v := div_mul_cancel₀ _ hlpos.ne'
        rw [this]
      · push Not at hall
        obtain ⟨w₀, hw₀, hσw₀⟩ := hall
        have hσw₀' : σ w₀ = true := by cases h : σ w₀ <;> simp_all
        have hfree : fwdFree G u v 1 σ = ∅ := by
          unfold fwdFree; rw [hint1, hlvs1]
          ext x
          simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
          rintro ⟨hxv, h⟩
          subst x
          have hvw₀ : G.Adj v w₀ := (SimpleGraph.mem_neighborFinset G v w₀).1 (Finset.mem_erase.1 hw₀).2
          have := h w₀ hw₀ hvw₀
          rw [hσw₀'] at this; exact Bool.noConfusion this
        rw [hfree, SCClock.hcOcc_of_notMem lam (Finset.notMem_empty v)]
        have hprod : ∏ w ∈ (G.neighborFinset v).erase u, (1 - spinR σ w) = 0 :=
          Finset.prod_eq_zero hw₀ (by simp [spinR, hσw₀'])
        simp only [fwdOcc, hprod, mul_zero, zero_div, phiA_zero]
    | succ k =>
      -- Inductive step `n = k + 2` (so `k + 1 ≥ 1`)
      set C := (G.neighborFinset v).erase u with hC
      set T := fwdFree G u v (k + 2) σ with hT
      have hv_in_int : v ∈ fwdInt G u v (k + 2) := (mem_fwdInt_succ_iff G huv hU).2 (Or.inl rfl)
      have hv_in_T : v ∈ T := by
        refine Finset.mem_filter.2 ⟨hv_in_int, fun y hy hvy => ?_⟩
        exact absurd hvy (not_adj_root_fwdLeaves G huv (by omega) hU hy)
      -- Child free sets match intersection
      have hchild_free : ∀ w ∈ C, ∀ x ∈ fwdInt G v w (k + 1),
          x ∈ T ↔ x ∈ fwdFree G v w (k + 1) σ := by
        intro w hw x hx
        have hvw : G.Adj v w := (SimpleGraph.mem_neighborFinset G v w).1 (Finset.mem_erase.1 hw).2
        unfold fwdFree
        simp only [hT, fwdFree, Finset.mem_filter]
        constructor
        · rintro ⟨-, h⟩
          exact ⟨hx, fun y hy hxy => h y ((mem_fwdLeaves_succ_iff G huv hU).2 ⟨w, hw, hy⟩) hxy⟩
        · rintro ⟨-, h⟩
          refine ⟨(mem_fwdInt_succ_iff G huv hU).2 (Or.inr ⟨w, hw, hx⟩), fun y hy hxy => ?_⟩
          have h1 := fwdInt_adj_mem G hvw hx hxy
          rcases Finset.mem_insert.1 h1 with rfl | hmem
          · exact absurd hy (Finset.disjoint_left.1 (disjoint_fwdInt_fwdLeaves G huv hU) hv_in_int)
          · rcases Finset.mem_union.1 hmem with hyint | hylv
            · exact absurd hy (Finset.disjoint_left.1 (disjoint_fwdInt_fwdLeaves G huv hU)
                ((mem_fwdInt_succ_iff G huv hU).2 (Or.inr ⟨w, hw, hyint⟩)))
            · exact h y hylv hxy
      -- `T.erase v = C.biUnion (fun w => fwdFree G v w (k + 1) σ)`
      have herase : T.erase v = C.biUnion (fun w => fwdFree G v w (k + 1) σ) := by
        ext x
        rw [Finset.mem_erase, Finset.mem_biUnion]
        constructor
        · rintro ⟨hxv, hxT⟩
          have hxint := (Finset.mem_filter.1 hxT).1
          rcases (mem_fwdInt_succ_iff G huv hU).1 hxint with rfl | ⟨w, hw, hx⟩
          · exact absurd rfl hxv
          · exact ⟨w, hw, (hchild_free w hw x hx).1 hxT⟩
        · rintro ⟨w, hw, hxF⟩
          have hvw : G.Adj v w := (SimpleGraph.mem_neighborFinset G v w).1 (Finset.mem_erase.1 hw).2
          have hx := (Finset.mem_filter.1 hxF).1
          have hxv : x ≠ v := fun h => pred_not_mem_fwdInt G hvw (k + 1) (h ▸ hx)
          exact ⟨hxv, (hchild_free w hw x hx).2 hxF⟩
      -- `delN G T v = C.biUnion (fun w => (fwdFree G v w (k + 1) σ).erase w)`
      have hdelN : delN G T v = C.biUnion (fun w => (fwdFree G v w (k + 1) σ).erase w) := by
        ext x
        unfold delN
        rw [Finset.mem_filter, herase, Finset.mem_biUnion, Finset.mem_biUnion]
        constructor
        · rintro ⟨⟨w, hw, hxF⟩, hnvx⟩
          have hvw : G.Adj v w := (SimpleGraph.mem_neighborFinset G v w).1 (Finset.mem_erase.1 hw).2
          have hxw : x ≠ w := fun h => hnvx (h ▸ hvw)
          exact ⟨w, hw, Finset.mem_erase.2 ⟨hxw, hxF⟩⟩
        · rintro ⟨w, hw, hxE⟩
          have hvw : G.Adj v w := (SimpleGraph.mem_neighborFinset G v w).1 (Finset.mem_erase.1 hw).2
          obtain ⟨hxw, hxF⟩ := Finset.mem_erase.1 hxE
          have hxint := (Finset.mem_filter.1 hxF).1
          refine ⟨⟨w, hw, hxF⟩, fun hvx => hxw ((adj_root_of_mem_fwdInt G hU hvw hxint).1 hvx)⟩
      -- Disjointness and no-adjacency across children
      have hdisj : ∀ w₁ ∈ C, ∀ w₂ ∈ C, w₁ ≠ w₂ →
          Disjoint (fwdFree G v w₁ (k + 1) σ) (fwdFree G v w₂ (k + 1) σ) := by
        intro w₁ hw₁ w₂ hw₂ hne
        have h1 : G.Adj v w₁ := (SimpleGraph.mem_neighborFinset G v w₁).1 (Finset.mem_erase.1 hw₁).2
        have h2 : G.Adj v w₂ := (SimpleGraph.mem_neighborFinset G v w₂).1 (Finset.mem_erase.1 hw₂).2
        refine (fwdSub_disjoint G hU h1 h2 hne).mono ?_ ?_
        · exact (Finset.filter_subset _ _).trans Finset.subset_union_left
        · exact (Finset.filter_subset _ _).trans Finset.subset_union_left
      have hno : ∀ w₁ ∈ C, ∀ w₂ ∈ C, w₁ ≠ w₂ →
          ∀ x ∈ fwdFree G v w₁ (k + 1) σ, ∀ y ∈ fwdFree G v w₂ (k + 1) σ, ¬ G.Adj x y := by
        intro w₁ hw₁ w₂ hw₂ hne x hx y hy
        have h1 : G.Adj v w₁ := (SimpleGraph.mem_neighborFinset G v w₁).1 (Finset.mem_erase.1 hw₁).2
        have h2 : G.Adj v w₂ := (SimpleGraph.mem_neighborFinset G v w₂).1 (Finset.mem_erase.1 hw₂).2
        exact fwdInt_no_adj_between G hU h1 h2 hne
          (Finset.mem_filter.1 hx).1 (Finset.mem_filter.1 hy).1
      have hZw_erase : SCClock.Zw G lam (T.erase v) =
          ∏ w ∈ C, SCClock.Zw G lam (fwdFree G v w (k + 1) σ) := by
        rw [herase]
        exact Zw_biUnion_disjoint_noAdj G lam C _ hdisj hno
      have hZw_delN : SCClock.Zw G lam (delN G T v) =
          ∏ w ∈ C, SCClock.Zw G lam ((fwdFree G v w (k + 1) σ).erase w) := by
        rw [hdelN]
        exact Zw_biUnion_disjoint_noAdj G lam C _
          (fun w₁ hw₁ w₂ hw₂ hne => (hdisj w₁ hw₁ w₂ hw₂ hne).mono
            (Finset.erase_subset _ _) (Finset.erase_subset _ _))
          (fun w₁ hw₁ w₂ hw₂ hne x hx y hy => hno w₁ hw₁ w₂ hw₂ hne x
            (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy))
      -- Child ratio = `1 - fwdOcc`
      have hratio : ∀ w ∈ C,
          SCClock.Zw G lam ((fwdFree G v w (k + 1) σ).erase w) /
            SCClock.Zw G lam (fwdFree G v w (k + 1) σ) =
            1 - fwdOcc G d σ (k + 1) v w := by
        intro w hw
        have hvw : G.Adj v w := (SimpleGraph.mem_neighborFinset G v w).1 (Finset.mem_erase.1 hw).2
        have hUw : TreeUniq G w (k + 1) := treeUniq_step G hU hvw
        have hcrit_w : ∀ x ∈ fwdInt G v w (k + 1), lam x = lamc d := fun x hx =>
          hcrit x ((mem_fwdInt_succ_iff G huv hU).2 (Or.inr ⟨w, hw, hx⟩))
            (fun h => pred_not_mem_fwdInt G hvw (k + 1) (h ▸ hx))
        have hw_in : w ∈ fwdInt G v w (k + 1) :=
          (mem_fwdInt_succ_iff G hvw hUw).2 (Or.inl rfl)
        have hlam_w : lam w = lamc d := hcrit_w w hw_in
        rw [← one_sub_hcOcc_eq_Zw_erase G hlam]
        rw [ih (by omega) hvw hUw (fun x hx _ => hcrit_w x hx) σ]
        rw [hlam_w, div_self hlpos.ne', phiA_one]
      -- Combine via `hcOcc_eq` and `Zw_delete`
      set Pr := ∏ w ∈ C, (1 - fwdOcc G d σ (k + 1) v w) with hPr
      have hP_eq : SCClock.Zw G lam (delN G T v) / SCClock.Zw G lam (T.erase v) = Pr := by
        rw [hZw_delN, hZw_erase, ← Finset.prod_div_distrib]
        exact Finset.prod_congr rfl hratio
      have hZe_pos : 0 < SCClock.Zw G lam (T.erase v) := SCClock.Zw_pos hlam (T.erase v)
      have hZd_eq : SCClock.Zw G lam (delN G T v) = Pr * SCClock.Zw G lam (T.erase v) :=
        (div_eq_iff hZe_pos.ne').1 hP_eq
      have hPr0 : 0 ≤ Pr := Finset.prod_nonneg fun w _ => by
        linarith [(fwdOcc_mem_l2 G hd σ (k + 1) v w).2]
      rw [SCClock.hcOcc_eq hlam hv_in_T, SCClock.Zw_delete (G := G) lam hv_in_T, hZd_eq]
      have hstep : lam v * (Pr * SCClock.Zw G lam (T.erase v)) /
          (SCClock.Zw G lam (T.erase v) + lam v * (Pr * SCClock.Zw G lam (T.erase v))) =
          (lam v * Pr) / (1 + lam v * Pr) := by
        have hden : 1 + lam v * Pr ≠ 0 := by nlinarith [hlam v]
        field_simp [hZe_pos.ne', hden]
      rw [hstep]
      show (lam v * Pr) / (1 + lam v * Pr) =
        phiA (lam v / lamc d) ((lamc d * Pr) / (1 + lamc d * Pr))
      rw [phiA_div_one_add (div_nonneg (hlam v) hlpos.le) (mul_nonneg hlpos.le hPr0)]
      have : lam v / lamc d * (lamc d * Pr) = lam v * Pr := by field_simp [hlpos.ne']
      rw [this]

end tree_rec

/-! ## Section 5: Spatial Markov factorization and proof of `large_L2_proof` -/

section markov

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private lemma condE_hcMu_eq_hcWeight {lam : V → ℝ} (hlam : ∀ x, 0 ≤ lam x)
    (B : Finset V) (f : (V → Bool) → ℝ) (σ : V → Bool) :
    SCCutsPre.condE (SCProb.hcMu G lam) B f σ =
      (∑ τ ∈ univ.filter (fun τ : V → Bool => ∀ x ∈ B, τ x = σ x),
        SCProb.hcWeight G lam τ * f τ) /
      (∑ τ ∈ univ.filter (fun τ : V → Bool => ∀ x ∈ B, τ x = σ x),
        SCProb.hcWeight G lam τ) := by
  have hZ := (sum_hcWeight_pos G hlam).ne'
  unfold SCCutsPre.condE SCProb.hcMu
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  have h1 : ∑ τ ∈ univ.filter (fun τ : V → Bool => ∀ x ∈ B, τ x = σ x),
      SCProb.hcWeight G lam τ / (∑ τ', SCProb.hcWeight G lam τ') * f τ =
      (∑ τ ∈ univ.filter (fun τ : V → Bool => ∀ x ∈ B, τ x = σ x),
        SCProb.hcWeight G lam τ * f τ) / ∑ τ', SCProb.hcWeight G lam τ' := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun τ _ => by ring
  have h2 : ∑ τ ∈ univ.filter (fun τ : V → Bool => ∀ x ∈ B, τ x = σ x),
      SCProb.hcWeight G lam τ / ∑ τ', SCProb.hcWeight G lam τ' =
      (∑ τ ∈ univ.filter (fun τ : V → Bool => ∀ x ∈ B, τ x = σ x),
        SCProb.hcWeight G lam τ) / ∑ τ', SCProb.hcWeight G lam τ' := by
    rw [Finset.sum_div]
  rw [h1, h2, div_div_div_cancel_right₀ hZ]

private lemma condE_spatial_markov {lam : V → ℝ} (hlam : ∀ x, 0 ≤ lam x)
    (I_int S : Finset V) (hdisj : Disjoint I_int S)
    (hsep : ∀ x ∈ I_int, ∀ y, G.Adj x y → y ∈ I_int ∨ y ∈ S)
    {v : V} (hv : v ∈ I_int) {σ : V → Bool} (hσ : 0 < SCProb.hcMu G lam σ) :
    SCCutsPre.condE (SCProb.hcMu G lam) S (fun τ => spinR τ v) σ =
      SCClock.hcOcc G lam (I_int.filter fun x => ∀ y ∈ S, G.Adj x y → σ y = false) v := by
  set T_free := I_int.filter fun x => ∀ y ∈ S, G.Adj x y → σ y = false
  set FS := univ.filter (fun τ : V → Bool => ∀ x ∈ S, τ x = σ x)
  set OutSet := univ.filter (fun τ : V → Bool => (∀ x ∈ I_int, τ x = false) ∧ (∀ x ∈ S, τ x = σ x))
  let split_out : (V → Bool) → (V → Bool) := fun τ x => if x ∈ I_int then false else τ x
  let split_in : (V → Bool) → Finset V := fun τ => SCProb.occSet τ ∩ I_int
  let merge : (V → Bool) → Finset V → (V → Bool) :=
    fun τ_out J x => if x ∈ I_int then decide (x ∈ J) else τ_out x
  -- Factorize `∑ τ ∈ FS, hcWeight τ * g (occSet τ ∩ I_int)`
  have hfac : ∀ g : Finset V → ℝ,
      ∑ τ ∈ FS, SCProb.hcWeight G lam τ * g (split_in τ) =
        (∑ τ_out ∈ OutSet, SCProb.hcWeight G lam τ_out) *
          ∑ J ∈ indepSets G T_free, (∏ x ∈ J, lam x) * g J := by
    intro g
    have hbij : ∑ τ ∈ FS, SCProb.hcWeight G lam τ * g (split_in τ) =
        ∑ p ∈ OutSet ×ˢ I_int.powerset,
          SCProb.hcWeight G lam (merge p.1 p.2) * g p.2 := by
      refine Finset.sum_bij' (fun τ _ => (split_out τ, split_in τ)) (fun p _ => merge p.1 p.2)
        ?_ ?_ ?_ ?_ ?_
      · intro τ hτ
        rw [Finset.mem_product, Finset.mem_filter, Finset.mem_powerset]
        refine ⟨⟨Finset.mem_univ _, fun x hx => by simp [split_out, hx], fun x hx => ?_⟩,
          Finset.inter_subset_right⟩
        have hxI : x ∉ I_int := Finset.disjoint_right.1 hdisj hx
        simp [split_out, hxI, (Finset.mem_filter.1 hτ).2 x hx]
      · intro p hp
        rw [Finset.mem_product, Finset.mem_filter] at hp
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, fun x hx => ?_⟩
        have hxI : x ∉ I_int := Finset.disjoint_right.1 hdisj hx
        simp [merge, hxI, hp.1.2.2 x hx]
      · intro τ _
        funext x
        by_cases hxI : x ∈ I_int
        · cases hτx : τ x <;> simp [merge, split_in, SCProb.occSet, hxI, hτx]
        · simp [merge, split_out, hxI]
      · intro p hp
        rw [Finset.mem_product, Finset.mem_filter, Finset.mem_powerset] at hp
        refine Prod.ext ?_ ?_
        · funext x
          by_cases hxI : x ∈ I_int
          · simp [split_out, hxI, hp.1.2.1 x hxI]
          · simp [split_out, merge, hxI]
        · ext x
          simp only [split_in, Finset.mem_inter, SCProb.occSet, Finset.mem_filter, Finset.mem_univ,
            true_and, merge]
          by_cases hxI : x ∈ I_int
          · simp [hxI]
          · exact ⟨fun h => absurd h.2 hxI, fun h => absurd (hp.2 h) hxI⟩
      · intro τ _
        have hmerg : merge (split_out τ) (split_in τ) = τ := by
          funext x
          by_cases hxI : x ∈ I_int
          · cases hτx : τ x <;> simp [merge, split_in, SCProb.occSet, hxI, hτx]
          · simp [merge, split_out, hxI]
        rw [hmerg]
    rw [hbij, Finset.sum_product, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun τ_out hτ_out => ?_
    obtain ⟨-, hτI, hτS⟩ := Finset.mem_filter.1 hτ_out
    have hdisj_occ : Disjoint (SCProb.occSet τ_out) I_int := by
      rw [Finset.disjoint_right]
      intro x hxI hxocc
      have := (Finset.mem_filter.1 hxocc).2
      rw [hτI x hxI] at this; exact Bool.noConfusion this
    have hsub_ind : indepSets G T_free ⊆ I_int.powerset := fun J hJ =>
      Finset.mem_powerset.2 ((SCClock.mem_indepSets.1 hJ).1.trans (Finset.filter_subset _ _))
    rw [← Finset.sum_subset hsub_ind]
    · refine Finset.sum_congr rfl fun J hJ => ?_
      have hJI : J ⊆ I_int := Finset.mem_powerset.1 (hsub_ind hJ)
      have hocc : SCProb.occSet (merge τ_out J) = SCProb.occSet τ_out ∪ J := by
        ext x
        simp only [SCProb.occSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          merge]
        by_cases hxI : x ∈ I_int
        · simp [hxI, hτI x hxI]
        · simp only [hxI, ↓reduceIte]
          exact ⟨Or.inl, fun h => h.elim id (fun hxJ => absurd (hJI hxJ) hxI)⟩
      have hind_iff : IsIndep G (SCProb.occSet τ_out ∪ J) ↔ IsIndep G (SCProb.occSet τ_out) := by
        obtain ⟨hJT, hJind⟩ := SCClock.mem_indepSets.1 hJ
        constructor
        · intro h x hx y hy; exact h x (Finset.mem_union_left _ hx) y (Finset.mem_union_left _ hy)
        · intro hout x hx y hy hxy
          rcases Finset.mem_union.1 hx with hx1 | hx2 <;> rcases Finset.mem_union.1 hy with hy1 | hy2
          · exact hout x hx1 y hy1 hxy
          · have hyI : y ∈ I_int := hJI hy2
            have hx_notI : x ∉ I_int := fun h => Finset.disjoint_left.1 hdisj_occ hx1 h
            have hxS : x ∈ S := (hsep y hyI x hxy.symm).resolve_left hx_notI
            have hσx : σ x = false := (Finset.mem_filter.1 (hJT hy2)).2 x hxS hxy.symm
            have hτx : τ_out x = true := (Finset.mem_filter.1 hx1).2
            rw [hτS x hxS, hσx] at hτx; exact Bool.noConfusion hτx
          · have hxI : x ∈ I_int := hJI hx2
            have hy_notI : y ∉ I_int := fun h => Finset.disjoint_left.1 hdisj_occ hy1 h
            have hyS : y ∈ S := (hsep x hxI y hxy).resolve_left hy_notI
            have hσy : σ y = false := (Finset.mem_filter.1 (hJT hx2)).2 y hyS hxy
            have hτy : τ_out y = true := (Finset.mem_filter.1 hy1).2
            rw [hτS y hyS, hσy] at hτy; exact Bool.noConfusion hτy
          · exact hJind x hx2 y hy2 hxy
      unfold SCProb.hcWeight
      rw [hocc, if_congr hind_iff rfl rfl]
      split_ifs
      · rw [Finset.prod_union (hdisj_occ.mono_right hJI)]; ring
      · simp
    · intro J hJpow hJnot
      have hJI : J ⊆ I_int := Finset.mem_powerset.1 hJpow
      have hocc : SCProb.occSet (merge τ_out J) = SCProb.occSet τ_out ∪ J := by
        ext x
        simp only [SCProb.occSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          merge]
        by_cases hxI : x ∈ I_int
        · simp [hxI, hτI x hxI]
        · simp only [hxI, ↓reduceIte]
          exact ⟨Or.inl, fun h => h.elim id (fun hxJ => absurd (hJI hxJ) hxI)⟩
      suffices h0 : SCProb.hcWeight G lam (merge τ_out J) = 0 by rw [h0, zero_mul]
      unfold SCProb.hcWeight
      rw [hocc, if_neg]
      intro hI
      apply hJnot
      rw [SCClock.mem_indepSets]
      refine ⟨fun x hxJ => Finset.mem_filter.2 ⟨hJI hxJ, fun y hyS hxy => ?_⟩,
        fun x hx y hy => hI x (Finset.mem_union_right _ hx) y (Finset.mem_union_right _ hy)⟩
      by_contra hσy
      have hσy' : σ y = true := by cases h : σ y <;> simp_all
      have hy_occ : y ∈ SCProb.occSet τ_out := by
        simp [SCProb.occSet, hτS y hyS, hσy']
      exact hI x (Finset.mem_union_right _ hxJ) y (Finset.mem_union_left _ hy_occ) hxy
  -- Apply `hfac` to numerator (`g = SCClock.occ v`) and denominator (`g = 1`)
  have hZout_pos : 0 < ∑ τ_out ∈ OutSet, SCProb.hcWeight G lam τ_out := by
    have hmem : split_out σ ∈ OutSet := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun x hx => by simp [split_out, hx], fun x hx => ?_⟩
      simp [split_out, Finset.disjoint_right.1 hdisj hx]
    have hsub : SCProb.occSet (split_out σ) ⊆ SCProb.occSet σ := by
      intro x hx
      by_cases hxI : x ∈ I_int <;> simp [SCProb.occSet, split_out, hxI] at hx ⊢
      exact hx
    have hwpos : 0 < SCProb.hcWeight G lam (split_out σ) :=
      hcWeight_pos_subset G hlam (hcWeight_pos_of_hcMu_pos G hlam hσ) hsub
    exact lt_of_lt_of_le hwpos (Finset.single_le_sum (fun τ _ => hcWeight_nonneg G hlam τ) hmem)
  have hnum_eq : ∑ τ ∈ FS, SCProb.hcWeight G lam τ * spinR τ v =
      ∑ τ ∈ FS, SCProb.hcWeight G lam τ * SCClock.occ v (split_in τ) := by
    refine Finset.sum_congr rfl fun τ _ => ?_
    congr 1
    unfold spinR SCClock.occ split_in SCProb.occSet
    cases hτv : τ v <;> simp [hv, hτv]
  have hden_eq : ∑ τ ∈ FS, SCProb.hcWeight G lam τ =
      ∑ τ ∈ FS, SCProb.hcWeight G lam τ * (fun _ => (1 : ℝ)) (split_in τ) := by
    simp
  rw [condE_hcMu_eq_hcWeight G hlam, hnum_eq, hden_eq, hfac (SCClock.occ v), hfac (fun _ => 1)]
  simp only [mul_one]
  unfold SCClock.hcOcc SCClock.hcE SCClock.Zw
  rw [mul_div_mul_left _ _ hZout_pos.ne']

private lemma ball_markov_l2 {d : ℕ} (hd : 2 ≤ d) {lam : V → ℝ} (hlam : ∀ x, 0 ≤ lam x)
    {a z : V} {s : ℕ} (hadj : G.Adj a z) (hs : 1 ≤ s) (hU : TreeUniq G z s)
    (hcrit : ∀ j, 1 ≤ j → j < s → ∀ γ ∈ fwdPaths G a z j, lam (γ.getLastD a) = lamc d)
    {σ : V → Bool} (hσ : 0 < SCProb.hcMu G lam σ) (hσa : σ a = false) :
    SCCutsPre.condE (SCProb.hcMu G lam) (insert a (sphere G z s)) (fun τ => spinR τ z) σ =
      phiA (lam z / lamc d) (fwdOcc G d σ s a z) := by
  have hdisj : Disjoint (fwdInt G a z s) (insert a (sphere G z s)) := by
    rw [Finset.disjoint_insert_right]
    exact ⟨pred_not_mem_fwdInt G hadj s, disjoint_fwdInt_sphere G hadj hU⟩
  have hsep : ∀ x ∈ fwdInt G a z s, ∀ y, G.Adj x y →
      y ∈ fwdInt G a z s ∨ y ∈ insert a (sphere G z s) := by
    intro x hx y hxy
    have h := fwdInt_adj_mem G hadj hx hxy
    rcases Finset.mem_insert.1 h with rfl | hmem
    · exact Or.inr (Finset.mem_insert_self _ _)
    · rcases Finset.mem_union.1 hmem with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (Finset.mem_insert_of_mem (fwdLeaves_subset_sphere G hadj s h2))
  have hz_in : z ∈ fwdInt G a z s := by
    rw [mem_fwdInt_iff G hadj]
    exact ⟨[z], mem_pfrom.2 ⟨rfl, List.nodup_singleton z, List.isChain_singleton z⟩,
      hs, by simp [hadj.ne], rfl⟩
  rw [condE_spatial_markov G hlam (fwdInt G a z s) (insert a (sphere G z s)) hdisj hsep hz_in hσ]
  -- Identify the filtered free set with `fwdFree G a z s σ`
  have hfree_eq : (fwdInt G a z s).filter
      (fun x => ∀ y ∈ insert a (sphere G z s), G.Adj x y → σ y = false) =
      fwdFree G a z s σ := by
    ext x
    unfold fwdFree
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hx, h⟩
      exact ⟨hx, fun y hy hxy => h y (Finset.mem_insert_of_mem (fwdLeaves_subset_sphere G hadj s hy)) hxy⟩
    · rintro ⟨hx, h⟩
      refine ⟨hx, fun y hy hxy => ?_⟩
      rcases Finset.mem_insert.1 hy with rfl | hys
      · exact hσa
      · have h1 := fwdInt_adj_mem G hadj hx hxy
        rcases Finset.mem_insert.1 h1 with rfl | hmem
        · exact hσa
        · rcases Finset.mem_union.1 hmem with hyint | hylv
          · exact absurd hys (Finset.disjoint_left.1 (disjoint_fwdInt_sphere G hadj hU) hyint)
          · exact h y hylv hxy
  rw [hfree_eq]
  have hcrit' : ∀ x ∈ fwdInt G a z s, x ≠ z → lam x = lamc d := by
    intro x hx hxz
    unfold fwdInt at hx
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_image] at hx
    obtain ⟨j, hj, γ, hγ, rfl⟩ := hx
    by_cases hj0 : j = 0
    · subst hj0
      rw [fwdPaths_zero G hadj, Finset.mem_singleton] at hγ
      subst hγ; exact absurd rfl hxz
    · exact hcrit j (by omega) hj γ hγ
  exact hcOcc_fwdFree_eq G hd hlam s hs hadj hU hcrit' σ

private lemma l2_factorization {d : ℕ} (hd : 2 ≤ d) {lamLo : ℝ} (hlo : 0 < lamLo)
    {lam : V → ℝ} (hlam : SCCutsPre.LamOK d lamLo lam)
    {a z : V} {s : ℕ} (hadj : G.Adj a z) (hs : 2 ≤ s)
    (hball : SCCutsPre.FullBall G d z s) (hcrit : CritBranch G d lamLo lam a z s)
    {σ : V → Bool} (hσ : 0 < SCProb.hcMu G lam σ) :
    ∃ m : ℝ, min (1 / (1 + lamc d)) (lamLo / lamc d) ≤ m ∧
      m ≤ max 1 (lamc d / lamLo) ∧ Mproj G d lam a z s σ = m * fwdF G d σ s a z := by
  have hlpos : 0 < lamc d := lamc_pos hd
  have hlam0 : ∀ x, 0 ≤ lam x := fun x => by
    rcases hlam x with h0 | ⟨h1, -⟩
    · rw [h0]
    · linarith
  have hlam_le : ∀ x, lam x ≤ lamc d := fun x => by
    rcases hlam x with h0 | ⟨-, h2⟩
    · rw [h0]; exact hlpos.le
    · exact h2
  have hU : TreeUniq G z s := hball.2
  have hμ0 : ∀ τ, 0 ≤ SCProb.hcMu G lam τ := hcMu_nonneg G hlam0
  set B := sphere G z s with hB
  set FB := univ.filter (fun τ : V → Bool => ∀ x ∈ B, τ x = σ x) with hFB
  have hσ_mem : σ ∈ FB := Finset.mem_filter.2 ⟨Finset.mem_univ _, fun _ _ => rfl⟩
  have hD_pos : 0 < ∑ τ ∈ FB, SCProb.hcMu G lam τ :=
    lt_of_lt_of_le hσ (Finset.single_le_sum (fun τ _ => hμ0 τ) hσ_mem)
  rcases hcrit.1 with hzc | ⟨ha0, hlo_z, hz_c⟩
  · -- Case 2A: `lam z = lamc d`
    have ha_not_B : a ∉ B := pred_not_mem_sphere G hadj hs hU
    set σ' : V → Bool := Function.update σ a false with hσ'
    have hσ'_sub : SCProb.occSet σ' ⊆ SCProb.occSet σ := by
      intro x hx
      simp only [SCProb.occSet, Finset.mem_filter, Finset.mem_univ, true_and, hσ'] at hx ⊢
      by_cases hxa : x = a
      · subst hxa; simp at hx
      · simpa [Function.update, hxa] using hx
    have hσ'_pos : 0 < SCProb.hcMu G lam σ' := by
      unfold SCProb.hcMu
      exact div_pos (hcWeight_pos_subset G hlam0 (hcWeight_pos_of_hcMu_pos G hlam0 hσ) hσ'_sub)
        (sum_hcWeight_pos G hlam0)
    have hσ'_a : σ' a = false := by simp [hσ']
    have hσ'_B : ∀ x ∈ B, σ' x = σ x := fun x hx => by
      have hxa : x ≠ a := fun h => ha_not_B (h ▸ hx)
      simp [hσ', hxa]
    -- Split `FB` into `F0` (`τ a = false`) and `F1` (`τ a = true`)
    set F0 := FB.filter (fun τ => τ a = false) with hF0
    set F1 := FB.filter (fun τ => τ a = true) with hF1
    set D := ∑ τ ∈ FB, SCProb.hcMu G lam τ
    set D0 := ∑ τ ∈ F0, SCProb.hcMu G lam τ
    set D1 := ∑ τ ∈ F1, SCProb.hcMu G lam τ
    have hF0_eq : F0 = univ.filter (fun τ : V → Bool => ∀ x ∈ insert a B, τ x = σ' x) := by
      ext τ
      simp only [hF0, hFB, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · rintro ⟨hτB, hτa⟩ x (rfl | hxB)
        · rw [hτa, hσ'_a]
        · rw [hτB x hxB, hσ'_B x hxB]
      · intro h
        exact ⟨fun x hxB => (h x (Or.inr hxB)).trans (hσ'_B x hxB),
          (h a (Or.inl rfl)).trans hσ'_a⟩
    have hσ'_F0 : σ' ∈ F0 := by
      rw [hF0_eq]; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, fun _ _ => rfl⟩
    have hD0_pos : 0 < D0 :=
      lt_of_lt_of_le hσ'_pos (Finset.single_le_sum (fun τ _ => hμ0 τ) hσ'_F0)
    have hD_split : D = D0 + D1 := by
      have hnot : F1 = FB.filter (fun τ => ¬ τ a = false) := by
        ext τ; simp only [hF1, Finset.mem_filter]; cases τ a <;> simp
      rw [show D0 + D1 = ∑ τ ∈ F0, SCProb.hcMu G lam τ + ∑ τ ∈ F1, SCProb.hcMu G lam τ from rfl,
        hnot]
      exact (Finset.sum_filter_add_sum_filter_not FB (fun τ => τ a = false) _).symm
    -- Upper bound `D1 ≤ lamc d * D0` via injection `τ ↦ update τ a false`
    have hD1_le : D1 ≤ lamc d * D0 := by
      have hterm : ∀ τ ∈ F1, SCProb.hcMu G lam τ ≤ lamc d * SCProb.hcMu G lam (Function.update τ a false) := by
        intro τ hτ
        have hτa : τ a = true := (Finset.mem_filter.1 hτ).2
        unfold SCProb.hcMu
        rw [mul_div_assoc']
        refine div_le_div_of_nonneg_right ?_ (sum_hcWeight_pos G hlam0).le
        have hocc_er : SCProb.occSet (Function.update τ a false) = (SCProb.occSet τ).erase a := by
          ext x
          simp only [SCProb.occSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
          by_cases hxa : x = a
          · subst hxa; simp
          · simp [Function.update, hxa]
        unfold SCProb.hcWeight
        rw [hocc_er]
        split_ifs with hI hI'
        · have hamem : a ∈ SCProb.occSet τ := by simp [SCProb.occSet, hτa]
          rw [← Finset.mul_prod_erase _ _ hamem]
          exact mul_le_mul_of_nonneg_right (hlam_le a)
            (Finset.prod_nonneg fun x _ => hlam0 x)
        · exfalso
          exact hI' (fun x hx y hy => hI x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy))
        · exact mul_nonneg hlpos.le (Finset.prod_nonneg fun x _ => hlam0 x)
        · simp
      have hinj : Set.InjOn (fun τ : V → Bool => Function.update τ a false) (F1 : Set (V → Bool)) := by
        intro τ₁ hτ₁ τ₂ hτ₂ heq
        have h1 : τ₁ a = true := (Finset.mem_filter.1 hτ₁).2
        have h2 : τ₂ a = true := (Finset.mem_filter.1 hτ₂).2
        funext x
        by_cases hxa : x = a
        · subst hxa; rw [h1, h2]
        · have := congrFun heq x
          simpa [Function.update, hxa] using this
      have hmaps : ∀ τ ∈ F1, Function.update τ a false ∈ F0 := by
        intro τ hτ
        have hτFB := (Finset.mem_filter.1 hτ).1
        rw [hF0, Finset.mem_filter, hFB, Finset.mem_filter]
        refine ⟨⟨Finset.mem_univ _, fun x hxB => ?_⟩, by simp⟩
        have hxa : x ≠ a := fun h => ha_not_B (h ▸ hxB)
        simp [Function.update, hxa, (Finset.mem_filter.1 hτFB).2 x hxB]
      calc D1 ≤ ∑ τ ∈ F1, lamc d * SCProb.hcMu G lam (Function.update τ a false) :=
            Finset.sum_le_sum hterm
        _ = lamc d * ∑ τ ∈ F1, SCProb.hcMu G lam (Function.update τ a false) := by
            rw [← Finset.mul_sum]
        _ = lamc d * ∑ τ₀ ∈ F1.image (fun τ => Function.update τ a false), SCProb.hcMu G lam τ₀ := by
            rw [Finset.sum_image (fun τ₁ h1 τ₂ h2 heq => hinj h1 h2 heq)]
        _ ≤ lamc d * D0 := by
            refine mul_le_mul_of_nonneg_left ?_ hlpos.le
            exact Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.image_subset_iff.2 hmaps) (fun τ _ _ => hμ0 τ)
    -- Bounds on `m = D0 / D`
    set m : ℝ := D0 / D with hm
    have hm_lb : 1 / (1 + lamc d) ≤ m := by
      rw [hm, div_le_div_iff₀ (by linarith) hD_pos, one_mul]
      linarith
    have hm_ub : m ≤ 1 := by
      rw [hm, div_le_one hD_pos]
      have hD1_nn : 0 ≤ D1 := Finset.sum_nonneg fun τ _ => hμ0 τ
      linarith
    -- Algebraic identity `Mproj = m * fwdF`
    have hBM := ball_markov_l2 G hd hlam0 hadj (by omega) hU hcrit.2 hσ'_pos hσ'_a
    rw [hzc, div_self hlpos.ne', phiA_one] at hBM
    have hfwd_eq : fwdOcc G d σ' s a z = fwdOcc G d σ s a z :=
      fwdOcc_congr_leaves G s hadj hU fun y hy =>
        hσ'_B y (fwdLeaves_subset_sphere G hadj s hy)
    rw [hfwd_eq] at hBM
    have hcond_a : ∑ τ ∈ FB, SCProb.hcMu G lam τ * (1 - spinR τ a) = D0 := by
      change ∑ τ ∈ FB, SCProb.hcMu G lam τ * (1 - spinR τ a) = ∑ τ ∈ F0, SCProb.hcMu G lam τ
      conv_rhs => rw [hF0, Finset.sum_filter]
      refine Finset.sum_congr rfl fun τ _ => ?_
      cases hτa : τ a <;> simp [spinR, hτa]
    have hcond_z : ∑ τ ∈ FB, SCProb.hcMu G lam τ * spinR τ z =
        ∑ τ ∈ F0, SCProb.hcMu G lam τ * spinR τ z := by
      conv_rhs => rw [hF0, Finset.sum_filter]
      refine Finset.sum_congr rfl fun τ _ => ?_
      cases hτa : τ a
      · simp
      · simp only [Bool.true_eq_false, ↓reduceIte]
        cases hτz : τ z
        · simp [spinR, hτz]
        · unfold SCProb.hcMu
          rw [hcWeight_eq_zero_of_adj G hadj hτa hτz, zero_div, zero_mul]
    have hBM_sum : ∑ τ ∈ F0, SCProb.hcMu G lam τ * spinR τ z = D0 * fwdOcc G d σ s a z := by
      unfold SCCutsPre.condE at hBM
      rw [← Finset.sum_filter, ← Finset.sum_filter, ← hF0_eq] at hBM
      rw [mul_comm]
      exact (div_eq_iff hD0_pos.ne').1 hBM
    have hM_eq : Mproj G d lam a z s σ = m * fwdF G d σ s a z := by
      unfold Mproj SCCutsPre.condE Yobs fwdF
      rw [hzc, div_self hlpos.ne', phiA_one, ← Finset.sum_filter, ← Finset.sum_filter]
      have hnum : ∑ τ ∈ FB, SCProb.hcMu G lam τ * ((d : ℝ)⁻¹ * (1 - spinR τ a) - spinR τ z) =
          (d : ℝ)⁻¹ * D0 - D0 * fwdOcc G d σ s a z := by
        have hsp : ∑ τ ∈ FB, SCProb.hcMu G lam τ * ((d : ℝ)⁻¹ * (1 - spinR τ a) - spinR τ z) =
            ∑ τ ∈ FB, SCProb.hcMu G lam τ * ((d : ℝ)⁻¹ * (1 - spinR τ a)) -
              ∑ τ ∈ FB, SCProb.hcMu G lam τ * spinR τ z := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun τ _ => by ring
        rw [hsp]
        congr 1
        · rw [show ∑ τ ∈ FB, SCProb.hcMu G lam τ * ((d : ℝ)⁻¹ * (1 - spinR τ a)) =
              (d : ℝ)⁻¹ * ∑ τ ∈ FB, SCProb.hcMu G lam τ * (1 - spinR τ a) by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun τ _ => by ring, hcond_a]
        · rw [hcond_z, hBM_sum]
      rw [hnum, hm]
      ring
    exact ⟨m, (min_le_left _ _).trans hm_lb, hm_ub.trans (le_max_left _ _), hM_eq⟩
  · -- Case 2B: `lam a = 0 ∧ lamLo ≤ lam z ∧ lam z ≤ lamc d`
    have hσa : σ a = false := by
      cases h : σ a
      · rfl
      · exfalso
        have hpos := hcWeight_pos_of_hcMu_pos G hlam0 hσ
        rw [hcWeight_eq_zero_of_lam_zero G ha0 h] at hpos
        linarith
    have hμ_zero_a : ∀ τ, τ a = true → SCProb.hcMu G lam τ = 0 := fun τ hτa => by
      unfold SCProb.hcMu
      rw [hcWeight_eq_zero_of_lam_zero G ha0 hτa, zero_div]
    -- Conditioning on `B` equals conditioning on `insert a B`
    have hcond_eq : ∀ f : (V → Bool) → ℝ,
        SCCutsPre.condE (SCProb.hcMu G lam) B f σ =
          SCCutsPre.condE (SCProb.hcMu G lam) (insert a B) f σ := by
      intro f
      unfold SCCutsPre.condE
      congr 1
      · refine Finset.sum_congr rfl fun τ _ => ?_
        by_cases hτB : ∀ x ∈ B, τ x = σ x
        · cases hτa : τ a
          · have h1 : ∀ x ∈ insert a B, τ x = σ x := fun x hx =>
              (Finset.mem_insert.1 hx).elim (fun h => h ▸ hτa.trans hσa.symm) (hτB x)
            simp [h1]
          · simp [hμ_zero_a τ hτa]
        · simp [hτB]
      · refine Finset.sum_congr rfl fun τ _ => ?_
        by_cases hτB : ∀ x ∈ B, τ x = σ x
        · cases hτa : τ a
          · have h1 : ∀ x ∈ insert a B, τ x = σ x := fun x hx =>
              (Finset.mem_insert.1 hx).elim (fun h => h ▸ hτa.trans hσa.symm) (hτB x)
            simp [h1]
          · simp [hμ_zero_a τ hτa]
        · simp [hτB]
    have hBM := ball_markov_l2 G hd hlam0 hadj (by omega) hU hcrit.2 hσ hσa
    rw [← hcond_eq (fun τ => spinR τ z)] at hBM
    have hM_phi : Mproj G d lam a z s σ =
        phiA (lam z / lamc d) (d : ℝ)⁻¹ - phiA (lam z / lamc d) (fwdOcc G d σ s a z) := by
      rw [← hBM]
      unfold Mproj SCCutsPre.condE Yobs
      simp only [← Finset.sum_filter, ← hB, ← hFB]
      have hnum : ∑ τ ∈ FB, SCProb.hcMu G lam τ *
          (phiA (lam z / lamc d) (d : ℝ)⁻¹ * (1 - spinR τ a) - spinR τ z) =
          phiA (lam z / lamc d) (d : ℝ)⁻¹ * (∑ τ ∈ FB, SCProb.hcMu G lam τ) -
            ∑ τ ∈ FB, SCProb.hcMu G lam τ * spinR τ z := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun τ _ => ?_
        cases hτa : τ a
        · have h0 : spinR τ a = 0 := by simp [spinR, hτa]
          rw [h0]; ring
        · rw [hμ_zero_a τ hτa]; simp
      rw [hnum, sub_div, mul_div_cancel_right₀ _ hD_pos.ne']
    set α : ℝ := lam z / lamc d
    have hα0 : 0 < α := div_pos (lt_of_lt_of_le hlo hlo_z) hlpos
    have hα1 : α ≤ 1 := (div_le_one hlpos).2 hz_c
    have hp0 : (0 : ℝ) ≤ (d : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg _)
    have hp1 : (d : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ d))
    obtain ⟨hu0, hu1⟩ := fwdOcc_mem_l2 G hd σ s a z
    set m : ℝ := α / ((1 - (d : ℝ)⁻¹ + α * (d : ℝ)⁻¹) *
      (1 - fwdOcc G d σ s a z + α * fwdOcc G d σ s a z))
    obtain ⟨hm0, hm1⟩ := phiA_secant_bounds hα0 hα1 hp0 hp1 hu0 hu1
    have hα_lo : lamLo / lamc d ≤ α := div_le_div_of_nonneg_right hlo_z hlpos.le
    have hα_inv : α⁻¹ ≤ lamc d / lamLo := by
      have : α⁻¹ = lamc d / lam z := by simp [α]
      rw [this]
      exact div_le_div_of_nonneg_left hlpos.le hlo hlo_z
    refine ⟨m, (min_le_right _ _).trans (hα_lo.trans hm0),
      (hm1.trans hα_inv).trans (le_max_right _ _), ?_⟩
    rw [hM_phi, phiA_sub_eq hα0 hp0 hp1 hu0 hu1]
    rfl

end markov

/-- **[L2] PROVED.** `SCLargeNodes.lean:34`, `proof/large.md:27–31`. -/
theorem large_L2_proof {d : ℕ} (hd : 2 ≤ d) : LgL2Stmt d := by
  intro lamLo hlo
  have hlpos : 0 < lamc d := lamc_pos hd
  refine ⟨min (1 / (1 + lamc d)) (lamLo / lamc d), max 1 (lamc d / lamLo),
    lt_min (by positivity) (div_pos hlo hlpos), le_trans zero_le_one (le_max_left _ _), ?_⟩
  intro V _ _ G _ hdeg lam hlam a z s hadj hs hhead
  have hlam0 : ∀ x, 0 ≤ lam x := fun x => by
    rcases hlam x with h0 | ⟨h1, -⟩
    · rw [h0]
    · linarith
  refine ⟨l2_mean_bound G hd hlo hlam0 hadj hhead, fun hball hcrit σ hσ => ?_⟩
  exact l2_factorization G hd hlo hlam hadj hs hball hcrit hσ

end CritFPTAS.SCLarge
