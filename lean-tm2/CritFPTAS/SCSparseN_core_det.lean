import CritFPTAS.SCSparseDefsNodes

/-!
# SPARSE-CORE node [CORE-DET] `core_det`

Proves `CoreDetStmt d` (`SCSparseDefsNodes.lean:232`, `SCSparseNodes.lean:185`; `proof/sparse.md` §§1–6).
-/

set_option linter.unusedSectionVars false
set_option autoImplicit false

noncomputable section

namespace CritFPTAS
namespace SCSparse

open Finset Walks SimpleGraph SCGreen SCForest SCObs SCClock SCArms

section

private lemma core_det_inDom_mono {V : Type*} {τ₁ τ₂ : ℝ} (hτ : τ₁ ≤ τ₂) {Y' : Finset V}
    {y : V → ℂ} (hy : InDom τ₁ Y' y) : InDom τ₂ Y' y := by
  intro i hi
  obtain ⟨x, hx0, hx1, hxy⟩ := hy i hi
  exact ⟨x, hx0, hx1, hxy.trans hτ⟩

private lemma core_det_inDom_cl {V : Type*} {τ : ℝ} (hτ : 0 ≤ τ) {Y' : Finset V} {u : V → ℝ}
    (hu : ∀ i ∈ Y', 0 ≤ u i ∧ u i ≤ 1) : InDom τ Y' (cl u) := by
  intro i hi
  obtain ⟨hu0, hu1⟩ := hu i hi
  refine ⟨u i, hu0, hu1, ?_⟩
  simpa [cl] using hτ

private lemma core_det_extAct_nonneg {V : Type*} [DecidableEq V] {d : ℕ} (hd : 2 ≤ d)
    {a : ℝ} (ha : 0 < a) {X Y' Y : Finset V} {u : V → ℝ}
    (hu : LabelsAdm a X Y' Y u) (v : V) : 0 ≤ extAct d X u v := by
  have hlam : 0 ≤ lamc d := (lamc_pos hd).le
  unfold extAct
  split_ifs with hvX
  · have huv : 0 ≤ u v ∧ u v ≤ 1 := by
      by_cases hvY' : v ∈ Y'
      · have h := hu.1 v hvY'
        exact ⟨h.1, by linarith⟩
      · by_cases hvY : v ∈ Y
        · have h := hu.2.1 v (mem_sdiff.2 ⟨hvY, hvY'⟩)
          exact ⟨by linarith, by linarith⟩
        · rcases hu.2.2 v (mem_sdiff.2 ⟨hvX, hvY⟩) with h | h
          · exact ⟨h.1, by linarith⟩
          · exact ⟨by linarith, by linarith⟩
    unfold rootAct
    have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
      have : (2 : ℝ) ≤ d := by exact_mod_cast hd
      linarith
    have hnum : 0 ≤ lamc d * (1 - u v) := mul_nonneg hlam (by linarith [huv.2])
    have hden : 0 ≤ 1 + u v / ((d : ℝ) - 1) := by
      have : 0 ≤ u v / ((d : ℝ) - 1) := div_nonneg huv.1 hd1.le
      linarith
    exact div_nonneg hnum hden
  · exact hlam

private lemma core_det_crowdW_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) (X : Finset V) (d : ℕ) (par : V → Option V) (t : ℕ) :
    0 ≤ crowdW H X d par t := by
  unfold crowdW
  refine sum_nonneg fun _ _ => ?_
  split_ifs
  · exact pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) _
  · exact le_rfl

private lemma core_det_peBudget_le_of_kappa_le {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (X : Finset V) (d : ℕ) (par : V → Option V)
    (u : V → ℝ) (Y' Y D : Finset V) (A δ κ₁ κ₂ : ℝ) (ω : Finset V) (hκ : κ₁ ≤ κ₂) :
    peBudget H X d par u Y' Y D A δ κ₂ ω ≤ peBudget H X d par u Y' Y D A δ κ₁ ω := by
  unfold peBudget
  refine add_le_add le_rfl (sum_le_sum fun t _ => ?_)
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (core_det_crowdW_nonneg H X d par t)
  have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  nlinarith

private lemma core_det_KMat_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) (X : Finset V) (d : ℕ) (par : V → Option V) (m : ℕ) (i j : V) :
    0 ≤ KMat H X d par m i j := by
  unfold KMat
  split_ifs
  · exact le_rfl
  · refine mul_nonneg ?_ (sum_nonneg fun _ _ => pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) _)
    refine inv_nonneg.2 (mul_nonneg (mul_nonneg (sq_nonneg _) ?_) ?_)
    · positivity
    · rw [sub_nonneg, div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]

private lemma core_det_KMat_symm {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) (X : Finset V) (d : ℕ) (par : V → Option V) (m : ℕ) (i j : V) :
    KMat H X d par m i j = KMat H X d par m j i := by
  unfold KMat
  by_cases hij : i = j
  · subst hij; simp
  · rw [if_neg hij, if_neg (Ne.symm hij)]
    congr 1
    refine sum_bij (fun xy _ => xy.swap) ?_ ?_ ?_ ?_
    · intro xy hxy
      simp only [mem_filter, mem_univ, true_and] at hxy ⊢
      rw [Prod.fst_swap, Prod.snd_swap, Sym2.eq_swap]
      exact ⟨hxy.1, hxy.2.2.1, hxy.2.1, hxy.2.2.2⟩
    · intro xy₁ _ xy₂ _ h
      exact Prod.swap_injective h
    · intro xy hxy
      refine ⟨xy.swap, ?_, Prod.swap_swap xy⟩
      simp only [mem_filter, mem_univ, true_and] at hxy ⊢
      rw [Prod.fst_swap, Prod.snd_swap, Sym2.eq_swap]
      exact ⟨hxy.1, hxy.2.2.1, hxy.2.1, hxy.2.2.2⟩
    · intro xy _
      simp only [Prod.fst_swap, Prod.snd_swap, Nat.add_comm (depth H X xy.2)]

private lemma core_det_NMat_symm {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) (X : Finset V) (d : ℕ) (par : V → Option V) (i j : V) :
    NMat H X d par i j = NMat H X d par j i := by
  unfold NMat
  by_cases hij : i = j
  · subst hij; simp
  · rw [if_neg hij, if_neg (Ne.symm hij)]
    congr 1
    refine sum_bij (fun xy _ => xy.swap) ?_ ?_ ?_ ?_
    · intro xy hxy
      simp only [mem_filter, mem_univ, true_and] at hxy ⊢
      rw [Prod.fst_swap, Prod.snd_swap, Sym2.eq_swap]
      exact ⟨hxy.1, hxy.2.2, hxy.2.1⟩
    · intro xy₁ _ xy₂ _ h
      exact Prod.swap_injective h
    · intro xy hxy
      refine ⟨xy.swap, ?_, Prod.swap_swap xy⟩
      simp only [mem_filter, mem_univ, true_and] at hxy ⊢
      rw [Prod.fst_swap, Prod.snd_swap, Sym2.eq_swap]
      exact ⟨hxy.1, hxy.2.2, hxy.2.1⟩
    · intro xy _
      simp only [Prod.fst_swap, Prod.snd_swap, Nat.add_comm (depth H X xy.2)]

private lemma core_det_abs_NMat_le_KMat {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) (X : Finset V) (d : ℕ) (par : V → Option V) (i j : V) :
    |NMat H X d par i j| ≤ KMat H X d par 0 i j := by
  classical
  unfold NMat KMat
  split_ifs with hij
  · simp
  · have hc : 0 ≤ (((d : ℝ) ^ 2 * (1 / ((d : ℝ) + 1)) * (1 - 1 / ((d : ℝ) + 1)))⁻¹) := by
      refine inv_nonneg.2 (mul_nonneg (mul_nonneg (sq_nonneg _) ?_) ?_)
      · positivity
      · rw [sub_nonneg, div_le_one (by positivity)]
        linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
    rw [abs_mul, abs_of_nonneg hc]
    refine mul_le_mul_of_nonneg_left ?_ hc
    refine le_trans (abs_sum_le_sum_abs _ _) (le_of_eq ?_)
    refine sum_congr ?_ fun xy _ => ?_
    · ext xy
      simp only [mem_filter, mem_univ, true_and, Nat.zero_le, and_true]
    · rw [abs_pow, abs_neg, abs_inv, Nat.abs_cast]

private lemma core_det_d2Part_symm {V : Type*} [DecidableEq V] (F : (V → ℂ) → ℂ)
    {i j : V} (hij : i ≠ j) (y : V → ℂ) : d2Part F i j y = d2Part F j i y := by
  unfold d2Part dPart
  rw [Function.update_comm hij 1 1 y, Function.update_comm hij 1 0 y,
      Function.update_comm hij 0 1 y, Function.update_comm hij 0 0 y]
  ring

private lemma core_det_hessLog_symm {V : Type*} [DecidableEq V] (F : (V → ℂ) → ℂ)
    (i j : V) (y : V → ℂ) : hessLog F i j y = hessLog F j i y := by
  unfold hessLog
  by_cases hij : i = j
  · subst hij; rfl
  · rw [if_neg hij, if_neg (Ne.symm hij), core_det_d2Part_symm F hij y, mul_comm (dPart F i y)]

private lemma core_det_s4_mono {V : Type*} [DecidableEq V] {Y' : Finset V} {F : (V → ℂ) → ℂ}
    {u : V → ℂ} {N K : V → V → ℝ} {τ C₁ C₂ Bω : ℝ} {E : V → V → ℝ} {s : V → ℝ}
    (hB : 0 ≤ Bω) (hC : C₁ ≤ C₂) (h : S4Shape Y' F u N K τ C₁ Bω E s) :
    S4Shape Y' F u N K τ C₂ Bω E s := by
  have hA : 0 ≤ Bω + ∑ i ∈ Y', ‖gradLog F i u‖ ^ 2 :=
    add_nonneg hB (sum_nonneg fun _ _ => sq_nonneg _)
  refine ⟨h.1, h.2.1, fun i hi => (h.2.2.1 i hi).trans hC,
    h.2.2.2.1.trans (mul_le_mul_of_nonneg_right hC hA),
    h.2.2.2.2.1, h.2.2.2.2.2.1,
    fun i hi => (h.2.2.2.2.2.2.1 i hi).trans hC,
    h.2.2.2.2.2.2.2.trans (mul_le_mul_of_nonneg_right hC hA)⟩

private lemma core_det_s5_mono {V : Type*} [DecidableEq V] {Y' : Finset V} {F : (V → ℂ) → ℂ}
    {u : V → ℂ} {N : V → V → ℝ} {τ C₁ C₂ A : ℝ}
    (hA : 0 ≤ A) (hC : C₁ ≤ C₂) (h : S5Shape Y' F u N τ C₁ A) :
    S5Shape Y' F u N τ C₂ A := by
  intro y hy
  obtain ⟨hexp, hrem⟩ := h y hy
  refine ⟨hexp, fun ρ hρ hbound => ?_⟩
  obtain ⟨h1, h2⟩ := hrem ρ hρ hbound
  exact ⟨h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC hA) (sq_nonneg ρ)),
    h2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC hA) hρ)⟩

private lemma core_det_inv_pow_eq_exp {d : ℕ} (hd : 2 ≤ d) (m : ℕ) :
    ((d : ℝ)⁻¹) ^ m = Real.exp (-(Real.log (d : ℝ) * (m : ℝ))) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have h : Real.exp (-(Real.log (d : ℝ) * (m : ℝ))) = (Real.exp (Real.log (d : ℝ)))⁻¹ ^ m := by
    rw [← Real.exp_neg, ← Real.exp_nat_mul]
    congr 1; ring
  rw [h, Real.exp_log hd0]

private lemma core_det_poly_inv_pow_le {d : ℕ} (hd : 2 ≤ d) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (h2α : 2 * α ≤ Real.log (d : ℝ)) (m : ℕ) :
    ((m : ℝ) + 1) ^ 2 * ((d : ℝ)⁻¹) ^ m ≤ (2 / α) ^ 2 * Real.exp (-(α * (m : ℝ))) := by
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hlin : (α / 2) * ((m : ℝ) + 1) ≤ α * (m : ℝ) / 2 + 1 := by linarith
  have hexp1 : (α / 2) * ((m : ℝ) + 1) ≤ Real.exp (α * (m : ℝ) / 2) :=
    hlin.trans (Real.add_one_le_exp _)
  have hsq : ((α / 2) * ((m : ℝ) + 1)) ^ 2 ≤ Real.exp (α * (m : ℝ)) := by
    have hnn : 0 ≤ (α / 2) * ((m : ℝ) + 1) := by positivity
    calc ((α / 2) * ((m : ℝ) + 1)) ^ 2
        ≤ (Real.exp (α * (m : ℝ) / 2)) ^ 2 := pow_le_pow_left₀ hnn hexp1 2
      _ = Real.exp (α * (m : ℝ)) := by rw [sq, ← Real.exp_add]; congr 1; ring
  have hexp2 : Real.exp (-(Real.log (d : ℝ) * (m : ℝ))) ≤ Real.exp (-(2 * α * (m : ℝ))) :=
    Real.exp_le_exp.2 (by nlinarith)
  calc ((m : ℝ) + 1) ^ 2 * ((d : ℝ)⁻¹) ^ m
      = (2 / α) ^ 2 * ((α / 2) * ((m : ℝ) + 1)) ^ 2 * Real.exp (-(Real.log (d : ℝ) * (m : ℝ))) := by
        rw [core_det_inv_pow_eq_exp hd m]; field_simp [hα0.ne']
    _ ≤ (2 / α) ^ 2 * Real.exp (α * (m : ℝ)) * Real.exp (-(2 * α * (m : ℝ))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hsq (sq_nonneg _)) hexp2
          (Real.exp_pos _).le (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
    _ = (2 / α) ^ 2 * Real.exp (-(α * (m : ℝ))) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring

private lemma core_det_exp_neg_le {c₁ c₂ : ℝ} (hc : c₁ ≤ c₂) (m : ℕ) :
    Real.exp (-(c₂ * (m : ℝ))) ≤ Real.exp (-(c₁ * (m : ℝ))) :=
  Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg m)))

end

/-- **[CORE-DET]** (`SCSparseNodes.lean:185`, `proof/sparse.md` §§1–6). -/
theorem core_det_proof {d : ℕ} (hd : 2 ≤ d) (hR : RestoreStmt) (hT : TaylorStmt) (hO : OneSiteStmt d)
    (hPR : PERefStmt d) (hPV : PEVarStmt d) (hPW : PERowStmt d) (hK : KRowStmt d) (hKF : KFarStmt d)
    (hA : FwAffStmt d) : CoreDetStmt d := by
  intro a ha
  obtain ⟨A₀r, δ₀r, hA₀r, hδ₀r, HPR_A⟩ := hPR a ha
  obtain ⟨A₀v, δ₀v, hA₀v, hδ₀v, HPV_A⟩ := hPV a ha
  set A : ℝ := max A₀r A₀v with hAdef
  set δ : ℝ := min δ₀r δ₀v with hδdef
  have hApos : 0 < A := lt_of_lt_of_le hA₀r (le_max_left _ _)
  have hδpos : 0 < δ := lt_min hδ₀r hδ₀v
  obtain ⟨κr, hκr, L₀r, HPR_L⟩ := HPR_A A δ (le_max_left _ _) hδpos (min_le_left _ _)
  obtain ⟨κv, hκv, L₀v, HPV_L⟩ := HPV_A A δ (le_max_right _ _) hδpos (min_le_right _ _)
  obtain ⟨L₀o, HO_L⟩ := hO a ha
  obtain ⟨L₀w, HPW_L⟩ := hPW a ha
  obtain ⟨CK, hCK, HK⟩ := hK
  set κ : ℝ := min κr κv with hκdef
  have hκpos : 0 < κ := lt_min hκr hκv
  refine ⟨A, δ, κ, hApos, hδpos, hκpos, max (max L₀r L₀v) (max L₀o L₀w), fun L hL M hM => ?_⟩
  obtain ⟨Cr, hCr, HPR⟩ := HPR_L L (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL)
  obtain ⟨τv, cv, Cv, hτv, hcv, hCv, HPV⟩ :=
    HPV_L L (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL)
  obtain ⟨τo, Co, hτo, hCo, HO⟩ :=
    HO_L L (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL)
  obtain ⟨τw, cw, Cw, hτw, hcw, hCw, HPW⟩ :=
    HPW_L L (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL)
  set τ : ℝ := min τo (min τv τw) with hτdef
  have hτpos : 0 < τ := lt_min hτo (lt_min hτv hτw)
  have hτ_le_o : τ ≤ τo := min_le_left _ _
  have hτ_le_v : τ ≤ τv := le_trans (min_le_right _ _) (min_le_left _ _)
  have hτ_le_w : τ ≤ τw := le_trans (min_le_right _ _) (min_le_right _ _)
  have hlogd_pos : 0 < Real.log (d : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < d by omega))
  set α : ℝ := min (Real.log (d : ℝ) / 2) 1 with hαdef
  have hαpos : 0 < α := lt_min (div_pos hlogd_pos zero_lt_two) zero_lt_one
  have hα1 : α ≤ 1 := min_le_right _ _
  have h2α : 2 * α ≤ Real.log (d : ℝ) := by linarith only [min_le_left (Real.log (d : ℝ) / 2) 1]
  set c : ℝ := min α (min cv cw) with hcdef
  have hcpos : 0 < c := lt_min hαpos (lt_min hcv hcw)
  have hc_le_α : c ≤ α := min_le_left _ _
  have hc_le_v : c ≤ cv := le_trans (min_le_right _ _) (min_le_left _ _)
  have hc_le_w : c ≤ cw := le_trans (min_le_right _ _) (min_le_right _ _)
  have hc_le_logd : c ≤ Real.log (d : ℝ) := by linarith only [hc_le_α, hαpos, h2α]
  set C₀ : ℝ := max (max Co (2 * CK + Cw)) (max M ((Cv + Cr) * M)) with hC₀def
  have hC₀ : 0 ≤ C₀ := le_trans hCo (le_trans (le_max_left _ _) (le_max_left _ _))
  obtain ⟨CR, hCR, HR⟩ := hR τ C₀ hτpos hC₀
  obtain ⟨CT, hCT, HT⟩ := hT τ CR hτpos hCR
  set Ksep : ℝ := max 1 (max (2 * CK + Cw) (M * (2 / α) ^ 2)) with hKsepdef
  have hKsep1 : 1 ≤ Ksep := le_max_left _ _
  have hKsep0 : 0 ≤ Ksep := zero_le_one.trans hKsep1
  set C : ℝ := max (max Co (max (CR * Ksep) CT)) (max (max (Cr * M) (Cv * M)) (2 * Cw)) with hCdef
  have hCoC : Co ≤ C := le_trans (le_max_left _ _) (le_max_left _ _)
  have hCRKsepC : CR * Ksep ≤ C :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))
  have hCRC : CR ≤ C := le_trans (le_mul_of_one_le_right hCR hKsep1) hCRKsepC
  have hCTC : CT ≤ C :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))
  have hCrMC : Cr * M ≤ C :=
    le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
  have hCvMC : Cv * M ≤ C :=
    le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
  have h2CwC : 2 * Cw ≤ C := le_trans (le_max_right _ _) (le_max_right _ _)
  have hC0 : 0 ≤ C := le_trans hCo hCoC
  refine ⟨τ, C, c, hτpos, hC0, hcpos, ?_⟩
  intro V _ _ H _ X par hdeg hpar Y' Y hY' hY hFar u hu ω Bω hB1 hbud hKsq
  have hB0 : 0 ≤ Bω := zero_le_one.trans hB1
  have hY'X : Y' ⊆ X := hY'.trans hY
  set D : Finset V := crowdSet H X par L
  set F : (V → ℂ) → ℂ := Fw H X d u Y' D ω
  set N : V → V → ℝ := NMat H X d par
  set K : V → V → ℝ := KMat H X d par 0
  have hu_lt : ∀ i ∈ Y', 0 ≤ u i ∧ u i < 1 := fun i hi =>
    ⟨(hu.1 i hi).1, by linarith only [ha, (hu.1 i hi).2]⟩
  have hu01 : ∀ i ∈ Y', 0 ≤ u i ∧ u i ≤ 1 := fun i hi =>
    ⟨(hu_lt i hi).1, (hu_lt i hi).2.le⟩
  have hact : ∀ v, 0 ≤ extAct d X u v := core_det_extAct_nonneg hd ha hu
  have haff := hA V H X u Y' D ω
  have hMA : IsMultiAffine Y' F := haff.1
  have hFu1 : F (cl u) = 1 := haff.2 hact hu_lt
  obtain ⟨hOne_ne, hOne_rat, hOne_grad⟩ := HO V H X par hdeg hpar Y' Y hY' hY hFar u hu ω
  have hFne : ∀ y, InDom τ Y' y → F y ≠ 0 :=
    fun y hy => hOne_ne y (core_det_inDom_mono hτ_le_o hy)
  have hFrat_Co : ∀ y y' : V → ℂ, InDom τ Y' y → InDom τ Y' y' → ∀ i ∈ Y',
      (∀ v ∈ Y', v ≠ i → y' v = y v) → ‖F y'‖ ≤ Co * ‖F y‖ :=
    fun y y' hy hy' i hi hEq =>
      hOne_rat y y' (core_det_inDom_mono hτ_le_o hy) (core_det_inDom_mono hτ_le_o hy') i hi hEq
  have hFgrad_Co : ∀ y, InDom τ Y' y → ∀ i ∈ Y', ‖gradLog F i y‖ ≤ Co :=
    fun y hy i hi => hOne_grad y (core_det_inDom_mono hτ_le_o hy) i hi
  have hPEb_raw := HPR V H X par hdeg hpar Y' Y hY' hY hFar u hu ω
  have hbud_r : peBudget H X d par u Y' Y D A δ κr ω ≤ M * Bω :=
    (core_det_peBudget_le_of_kappa_le H X d par u Y' Y D A δ κ κr ω (min_le_left _ _)).trans hbud
  have hbud_v : peBudget H X d par u Y' Y D A δ κv ω ≤ M * Bω :=
    (core_det_peBudget_le_of_kappa_le H X d par u Y' Y D A δ κ κv ω (min_le_right _ _)).trans hbud
  have hPEb_Cr : ∑ i ∈ Y', ∑ j ∈ Y'.erase i, ‖hessLog F i j (cl u) - (N i j : ℂ)‖ ≤
      Cr * M * Bω := by
    calc ∑ i ∈ Y', ∑ j ∈ Y'.erase i, ‖hessLog F i j (cl u) - (N i j : ℂ)‖
        ≤ Cr * peBudget H X d par u Y' Y D A δ κr ω := hPEb_raw
      _ ≤ Cr * (M * Bω) := mul_le_mul_of_nonneg_left hbud_r hCr
      _ = Cr * M * Bω := by ring
  have hCF0 : ChordFar H X par Y' 0 := fun _ _ _ _ _ _ _ => Nat.zero_le _
  -- Decay helpers for `m : ℕ`
  have hinv_exp : ∀ m : ℕ, ((d : ℝ)⁻¹) ^ m ≤ Real.exp (-(c * (m : ℝ))) := fun m => by
    rw [core_det_inv_pow_eq_exp hd m]
    exact core_det_exp_neg_le hc_le_logd m
  have hpoly_exp : ∀ m : ℕ, ((m : ℝ) + 1) ^ 2 * ((d : ℝ)⁻¹) ^ m ≤
      (2 / α) ^ 2 * Real.exp (-(c * (m : ℝ))) := fun m =>
    (core_det_poly_inv_pow_le hd hαpos hα1 h2α m).trans
      (mul_le_mul_of_nonneg_left (core_det_exp_neg_le hc_le_α m) (sq_nonneg _))
  have hexp_v : ∀ m : ℕ, Real.exp (-(cv * (m : ℝ))) ≤ Real.exp (-(c * (m : ℝ))) :=
    core_det_exp_neg_le hc_le_v
  have hexp_w : ∀ m : ℕ, Real.exp (-(cw * (m : ℝ))) ≤ Real.exp (-(c * (m : ℝ))) :=
    core_det_exp_neg_le hc_le_w
  -- K row and square bounds under `ChordFar m`
  have hKrow_far : ∀ m : ℕ, ChordFar H X par Y' m →
      ∀ i ∈ Y', ∑ j ∈ Y'.erase i, K i j ≤ kStar H X d par m i := by
    intro m hm i hi
    calc ∑ j ∈ Y'.erase i, KMat H X d par 0 i j
        = ∑ j ∈ Y'.erase i, KMat H X d par m i j :=
          sum_congr rfl fun j hj => hKF V H X par hpar Y' hY'X m hm i hi j (mem_of_mem_erase hj)
      _ ≤ ∑ j ∈ X, KMat H X d par m i j :=
          sum_le_sum_of_subset_of_nonneg ((erase_subset i Y').trans hY'X)
            fun j _ _ => core_det_KMat_nonneg H X d par m i j
      _ = kStar H X d par m i := rfl
  have hKrow_bd : ∀ m : ℕ, ChordFar H X par Y' m →
      ∀ i ∈ Y', ∑ j ∈ Y'.erase i, K i j ≤ CK * ((d : ℝ)⁻¹) ^ m := fun m hm i hi =>
    (hKrow_far m hm i hi).trans (HK V H X par hdeg hpar m i)
  have hKsq_bd : ∀ m : ℕ, ChordFar H X par Y' m →
      ∑ i ∈ Y', (∑ j ∈ Y'.erase i, K i j) ^ 2 ≤
        M * ((m : ℝ) + 1) ^ 2 * ((d : ℝ)⁻¹) ^ m * Bω := by
    intro m hm
    calc ∑ i ∈ Y', (∑ j ∈ Y'.erase i, K i j) ^ 2
        ≤ ∑ i ∈ Y', kStar H X d par m i ^ 2 := by
          refine sum_le_sum fun i hi => ?_
          have hnn : 0 ≤ ∑ j ∈ Y'.erase i, K i j :=
            sum_nonneg fun j _ => core_det_KMat_nonneg H X d par 0 i j
          exact pow_le_pow_left₀ hnn (hKrow_far m hm i hi) 2
      _ ≤ ∑ i ∈ X, kStar H X d par m i ^ 2 :=
          sum_le_sum_of_subset_of_nonneg hY'X fun _ _ _ => sq_nonneg _
      _ ≤ M * ((m : ℝ) + 1) ^ 2 * ((d : ℝ)⁻¹) ^ m * Bω := hKsq m
  -- Build `E'` as the pointwise supremum over `y ∈ InDom τ` with `y_i = u_i, y_j = u_j`
  let Sij : V → V → Set ℝ := fun i j =>
    {r : ℝ | ∃ y : V → ℂ, InDom τ Y' y ∧ y i = cl u i ∧ y j = cl u j ∧
      r = ‖hessLog F i j y - (N i j : ℂ)‖}
  let E' : V → V → ℝ := fun i j =>
    if i ∈ Y' ∧ j ∈ Y' ∧ i ≠ j then sSup (Sij i j) else 0
  have hSij_mem_u : ∀ i j, ‖hessLog F i j (cl u) - (N i j : ℂ)‖ ∈ Sij i j := fun i j =>
    ⟨cl u, core_det_inDom_cl hτpos.le hu01, rfl, rfl, rfl⟩
  have hSij_ne : ∀ i j, (Sij i j).Nonempty := fun i j => ⟨_, hSij_mem_u i j⟩
  have hNsymm : ∀ i j, N i j = N j i := core_det_NMat_symm H X d par
  have hSij_symm : ∀ i j, Sij i j = Sij j i := by
    intro i j; ext r
    simp only [Sij, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨y, hy, hyi, hyj, rfl⟩
      exact ⟨y, hy, hyj, hyi, by rw [core_det_hessLog_symm F i j y, hNsymm i j]⟩
    · rintro ⟨y, hy, hyj, hyi, rfl⟩
      exact ⟨y, hy, hyi, hyj, by rw [core_det_hessLog_symm F j i y, hNsymm j i]⟩
  obtain ⟨Rw₀, hRw₀_nn, hRw₀_dom, hRw₀_row⟩ :=
    HPW V H X par hdeg hpar Y' Y hY' hY hFar u hu ω 0 hCF0
  obtain ⟨Ev₀, hEv₀_nn, hEv₀_dom, hEv₀_sum⟩ :=
    HPV V H X par hdeg hpar Y' Y hY' hY hFar u hu ω 0 hCF0
  have hSij_le_Rw : ∀ (Rw : V → V → ℝ),
      (∀ i ∈ Y', ∀ j ∈ Y', i ≠ j → ∀ y, InDom τw Y' y → y i = cl u i → y j = cl u j →
        ‖hessLog F i j y‖ ≤ Rw i j) →
      ∀ {i j}, i ∈ Y' → j ∈ Y' → i ≠ j → ∀ r ∈ Sij i j, r ≤ Rw i j + K i j := by
    intro Rw hRw i j hi hj hij r hr
    obtain ⟨y, hy, hyi, hyj, rfl⟩ := hr
    have htri : ‖hessLog F i j y - (N i j : ℂ)‖ ≤ ‖hessLog F i j y‖ + |N i j| := by
      simpa [Complex.norm_real] using norm_sub_le (hessLog F i j y) (N i j : ℂ)
    exact htri.trans (add_le_add (hRw i hi j hj hij y (core_det_inDom_mono hτ_le_w hy) hyi hyj)
      (core_det_abs_NMat_le_KMat H X d par i j))
  have hSij_bdd : ∀ {i j}, i ∈ Y' → j ∈ Y' → i ≠ j → BddAbove (Sij i j) :=
    fun {i j} hi hj hij => ⟨Rw₀ i j + K i j, hSij_le_Rw Rw₀ hRw₀_dom hi hj hij⟩
  have hE'_nn : ∀ i j, 0 ≤ E' i j := by
    intro i j; dsimp only [E']
    split_ifs with h
    · exact le_trans (norm_nonneg _)
        (le_csSup (hSij_bdd h.1 h.2.1 h.2.2) (hSij_mem_u i j))
    · exact le_rfl
  have hE'_symm : ∀ i j, E' i j = E' j i := by
    intro i j; dsimp only [E']
    by_cases h : i ∈ Y' ∧ j ∈ Y' ∧ i ≠ j
    · rw [if_pos h, if_pos ⟨h.2.1, h.1, h.2.2.symm⟩, hSij_symm]
    · have h' : ¬ (j ∈ Y' ∧ i ∈ Y' ∧ j ≠ i) := fun ⟨hj, hi, hji⟩ => h ⟨hi, hj, hji.symm⟩
      rw [if_neg h, if_neg h']
  have hE'_dom : ∀ i ∈ Y', ∀ j ∈ Y', i ≠ j → ∀ y, InDom τ Y' y → y i = cl u i → y j = cl u j →
      ‖hessLog F i j y - (N i j : ℂ)‖ ≤ E' i j := by
    intro i hi j hj hij y hy hyi hyj
    dsimp only [E']
    rw [if_pos ⟨hi, hj, hij⟩]
    exact le_csSup (hSij_bdd hi hj hij) ⟨y, hy, hyi, hyj, rfl⟩
  have hKE'_row_far : ∀ m : ℕ, ChordFar H X par Y' m →
      ∀ i ∈ Y', ∑ j ∈ Y'.erase i, (K i j + E' i j) ≤
        2 * CK * ((d : ℝ)⁻¹) ^ m + Cw * Real.exp (-(cw * (m : ℝ))) := by
    intro m hm i hi
    obtain ⟨Rw, -, hRw_dom, hRw_row⟩ :=
      HPW V H X par hdeg hpar Y' Y hY' hY hFar u hu ω m hm
    have hpt : ∀ j ∈ Y'.erase i, K i j + E' i j ≤ 2 * K i j + Rw i j := by
      intro j hj
      have hjY' : j ∈ Y' := mem_of_mem_erase hj
      have hij : i ≠ j := (ne_of_mem_erase hj).symm
      have hEj : E' i j ≤ Rw i j + K i j := by
        dsimp only [E']
        rw [if_pos ⟨hi, hjY', hij⟩]
        exact csSup_le (hSij_ne i j) (hSij_le_Rw Rw hRw_dom hi hjY' hij)
      linarith only [hEj]
    calc ∑ j ∈ Y'.erase i, (K i j + E' i j)
        ≤ ∑ j ∈ Y'.erase i, (2 * K i j + Rw i j) := sum_le_sum hpt
      _ = 2 * (∑ j ∈ Y'.erase i, K i j) + ∑ j ∈ Y'.erase i, Rw i j := by
          rw [sum_add_distrib, mul_sum]
      _ ≤ 2 * (CK * ((d : ℝ)⁻¹) ^ m) + Cw * Real.exp (-(cw * (m : ℝ))) :=
          add_le_add (mul_le_mul_of_nonneg_left (hKrow_bd m hm i hi) zero_le_two) (hRw_row i hi)
      _ = 2 * CK * ((d : ℝ)⁻¹) ^ m + Cw * Real.exp (-(cw * (m : ℝ))) := by ring
  have hE'_sum : ∑ i ∈ Y', ∑ j ∈ Y'.erase i, E' i j ≤ (Cv + Cr) * M * Bω := by
    have hpt : ∀ i ∈ Y', ∀ j ∈ Y'.erase i,
        E' i j ≤ Ev₀ i j + ‖hessLog F i j (cl u) - (N i j : ℂ)‖ := by
      intro i hi j hj
      have hjY' : j ∈ Y' := mem_of_mem_erase hj
      have hij : i ≠ j := (ne_of_mem_erase hj).symm
      dsimp only [E']
      rw [if_pos ⟨hi, hjY', hij⟩]
      refine csSup_le (hSij_ne i j) fun r hr => ?_
      obtain ⟨y, hy, hyi, hyj, rfl⟩ := hr
      have htri : ‖hessLog F i j y - (N i j : ℂ)‖ ≤
          ‖hessLog F i j y - hessLog F i j (cl u)‖ +
            ‖hessLog F i j (cl u) - (N i j : ℂ)‖ := by
        have h := norm_add_le (hessLog F i j y - hessLog F i j (cl u))
          (hessLog F i j (cl u) - (N i j : ℂ))
        simpa [sub_add_sub_cancel] using h
      exact htri.trans (add_le_add
        (hEv₀_dom i hi j hjY' hij y (core_det_inDom_mono hτ_le_v hy) hyi hyj) le_rfl)
    have hEv₀_bd : ∑ i ∈ Y', ∑ j ∈ Y'.erase i, Ev₀ i j ≤ Cv * M * Bω := by
      have h0 : ∑ i ∈ Y', ∑ j ∈ Y'.erase i, Ev₀ i j ≤
          Cv * peBudget H X d par u Y' Y D A δ κv ω := by
        simpa using hEv₀_sum
      calc ∑ i ∈ Y', ∑ j ∈ Y'.erase i, Ev₀ i j
          ≤ Cv * peBudget H X d par u Y' Y D A δ κv ω := h0
        _ ≤ Cv * (M * Bω) := mul_le_mul_of_nonneg_left hbud_v hCv
        _ = Cv * M * Bω := by ring
    calc ∑ i ∈ Y', ∑ j ∈ Y'.erase i, E' i j
        ≤ ∑ i ∈ Y', ∑ j ∈ Y'.erase i,
            (Ev₀ i j + ‖hessLog F i j (cl u) - (N i j : ℂ)‖) :=
          sum_le_sum fun i hi => sum_le_sum fun j hj => hpt i hi j hj
      _ = (∑ i ∈ Y', ∑ j ∈ Y'.erase i, Ev₀ i j) +
            ∑ i ∈ Y', ∑ j ∈ Y'.erase i, ‖hessLog F i j (cl u) - (N i j : ℂ)‖ := by
          simp_rw [sum_add_distrib]
      _ ≤ Cv * M * Bω + Cr * M * Bω := add_le_add hEv₀_bd hPEb_Cr
      _ = (Cv + Cr) * M * Bω := by ring
  -- Pay `RestoreStmt` at `C₀`
  have hCoC₀ : Co ≤ C₀ := le_trans (le_max_left _ _) (le_max_left _ _)
  have hRowC₀ : 2 * CK + Cw ≤ C₀ := le_trans (le_max_right _ _) (le_max_left _ _)
  have hMC₀ : M ≤ C₀ := le_trans (le_max_left _ _) (le_max_right _ _)
  have hSumC₀ : (Cv + Cr) * M ≤ C₀ := le_trans (le_max_right _ _) (le_max_right _ _)
  obtain ⟨E, s, hS4_CR, hSep_CR⟩ := HR Y' F u N K E' Bω hMA hFu1 hu01 hFne
    (fun y y' hy hy' i hi hEq =>
      (hFrat_Co y y' hy hy' i hi hEq).trans (mul_le_mul_of_nonneg_right hCoC₀ (norm_nonneg _)))
    (fun y hy i hi => (hFgrad_Co y hy i hi).trans hCoC₀)
    (core_det_KMat_nonneg H X d par 0)
    (core_det_KMat_symm H X d par 0)
    (core_det_abs_NMat_le_KMat H X d par)
    (fun i => by unfold N NMat; simp)
    hE'_nn hE'_symm hE'_dom
    (fun i hi => by
      have h0 := hKE'_row_far 0 hCF0 i hi
      simp only [pow_zero, Nat.cast_zero, mul_zero, neg_zero, Real.exp_zero, mul_one] at h0
      exact h0.trans hRowC₀)
    hB0
    (hE'_sum.trans (mul_le_mul_of_nonneg_right hSumC₀ hB0))
    (by
      have h0 := hKsq_bd 0 hCF0
      simp only [Nat.cast_zero, zero_add, one_pow, pow_zero, mul_one] at h0
      exact h0.trans (mul_le_mul_of_nonneg_right hMC₀ hB0))
  -- Pay `TaylorStmt` at `CR`
  have hS5_CT := HT Y' F u N K Bω E s hMA hFu1 hu01 hFne hS4_CR
  have hAω0 : 0 ≤ Bω + ∑ i ∈ Y', ‖gradLog F i (cl u)‖ ^ 2 :=
    add_nonneg hB0 (sum_nonneg fun _ _ => sq_nonneg _)
  -- Assemble all seven clauses of `CoreAt`
  refine ⟨hFne,
    fun y y' hy hy' i hi hEq =>
      (hFrat_Co y y' hy hy' i hi hEq).trans (mul_le_mul_of_nonneg_right hCoC (norm_nonneg _)),
    fun y hy i hi => (hFgrad_Co y hy i hi).trans hCoC,
    ⟨E, s, core_det_s4_mono hB0 hCRC hS4_CR, fun m hm => ?_⟩,
    core_det_s5_mono hAω0 hCTC hS5_CT,
    hPEb_Cr.trans (mul_le_mul_of_nonneg_right hCrMC hB0),
    fun m hm => ?_⟩
  · -- Separated form of (S4) under `ChordFar m`
    set ε : ℝ := Ksep * Real.exp (-(c * (m : ℝ))) with hεdef
    have hε0 : 0 ≤ ε := mul_nonneg hKsep0 (Real.exp_pos _).le
    have hRow_ε : ∀ i ∈ Y', ∑ j ∈ Y'.erase i, (K i j + E' i j) ≤ ε := by
      intro i hi
      have h1 : 2 * CK * ((d : ℝ)⁻¹) ^ m ≤ 2 * CK * Real.exp (-(c * (m : ℝ))) :=
        mul_le_mul_of_nonneg_left (hinv_exp m) (mul_nonneg zero_le_two hCK)
      have h2 : Cw * Real.exp (-(cw * (m : ℝ))) ≤ Cw * Real.exp (-(c * (m : ℝ))) :=
        mul_le_mul_of_nonneg_left (hexp_w m) hCw
      have h3 : 2 * CK + Cw ≤ Ksep := le_trans (le_max_left _ _) (le_max_right _ _)
      calc ∑ j ∈ Y'.erase i, (K i j + E' i j)
          ≤ 2 * CK * ((d : ℝ)⁻¹) ^ m + Cw * Real.exp (-(cw * (m : ℝ))) := hKE'_row_far m hm i hi
        _ ≤ (2 * CK + Cw) * Real.exp (-(c * (m : ℝ))) := by linarith only [h1, h2]
        _ ≤ Ksep * Real.exp (-(c * (m : ℝ))) :=
            mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
    have hKsq_ε : ∑ i ∈ Y', (∑ j ∈ Y'.erase i, K i j) ^ 2 ≤ ε * Bω := by
      have h3 : M * (2 / α) ^ 2 ≤ Ksep := le_trans (le_max_right _ _) (le_max_right _ _)
      calc ∑ i ∈ Y', (∑ j ∈ Y'.erase i, K i j) ^ 2
          ≤ M * (((m : ℝ) + 1) ^ 2 * ((d : ℝ)⁻¹) ^ m) * Bω := by
            have := hKsq_bd m hm; linarith only [this]
        _ ≤ M * ((2 / α) ^ 2 * Real.exp (-(c * (m : ℝ)))) * Bω :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hpoly_exp m) hM) hB0
        _ = (M * (2 / α) ^ 2) * Real.exp (-(c * (m : ℝ))) * Bω := by ring
        _ ≤ Ksep * Real.exp (-(c * (m : ℝ))) * Bω :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le) hB0
    obtain ⟨hb_sep, hs_sep, hb2_sep⟩ := hSep_CR ε hε0 hRow_ε hKsq_ε
    refine ⟨fun i hi => ?_, fun i hi => ?_, ?_⟩
    · calc ∑ j ∈ Y'.erase i, (K i j + E i j)
          ≤ CR * (Ksep * Real.exp (-(c * (m : ℝ)))) := hb_sep i hi
        _ = (CR * Ksep) * Real.exp (-(c * (m : ℝ))) := by ring
        _ ≤ C * Real.exp (-(c * (m : ℝ))) :=
            mul_le_mul_of_nonneg_right hCRKsepC (Real.exp_pos _).le
    · have hmu : ‖gradLog F i (cl u)‖ + Ksep * Real.exp (-(c * (m : ℝ))) ≤
          Ksep * (‖gradLog F i (cl u)‖ + Real.exp (-(c * (m : ℝ)))) := by
        have h1 : ‖gradLog F i (cl u)‖ ≤ Ksep * ‖gradLog F i (cl u)‖ :=
          le_mul_of_one_le_left (norm_nonneg _) hKsep1
        linarith only [h1]
      calc s i ≤ CR * (‖gradLog F i (cl u)‖ + Ksep * Real.exp (-(c * (m : ℝ)))) := hs_sep i hi
        _ ≤ CR * (Ksep * (‖gradLog F i (cl u)‖ + Real.exp (-(c * (m : ℝ))))) :=
            mul_le_mul_of_nonneg_left hmu hCR
        _ = (CR * Ksep) * (‖gradLog F i (cl u)‖ + Real.exp (-(c * (m : ℝ)))) := by ring
        _ ≤ C * (‖gradLog F i (cl u)‖ + Real.exp (-(c * (m : ℝ)))) :=
            mul_le_mul_of_nonneg_right hCRKsepC (add_nonneg (norm_nonneg _) (Real.exp_pos _).le)
    · calc ∑ i ∈ Y', (∑ j ∈ Y'.erase i, (K i j + E i j)) ^ 2
          ≤ CR * (Ksep * Real.exp (-(c * (m : ℝ)))) *
              (Bω + ∑ i ∈ Y', ‖gradLog F i (cl u)‖ ^ 2) := hb2_sep
        _ = (CR * Ksep) * Real.exp (-(c * (m : ℝ))) *
              (Bω + ∑ i ∈ Y', ‖gradLog F i (cl u)‖ ^ 2) := by ring
        _ ≤ C * Real.exp (-(c * (m : ℝ))) * (Bω + ∑ i ∈ Y', ‖gradLog F i (cl u)‖ ^ 2) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hCRKsepC (Real.exp_pos _).le) hAω0
  · -- PE(a) under `ChordFar m`: `Ev := min Ev₁ (2 * Rw)`
    obtain ⟨Ev₁, hEv₁_nn, hEv₁_dom, hEv₁_sum⟩ :=
      HPV V H X par hdeg hpar Y' Y hY' hY hFar u hu ω m hm
    obtain ⟨Rw, hRw_nn, hRw_dom, hRw_row⟩ :=
      HPW V H X par hdeg hpar Y' Y hY' hY hFar u hu ω m hm
    refine ⟨fun i j => min (Ev₁ i j) (2 * Rw i j), ?_, ?_, ?_, ?_⟩
    · intro i j
      exact le_min (hEv₁_nn i j) (mul_nonneg zero_le_two (hRw_nn i j))
    · intro i hi j hj hij y hy hyi hyj
      refine le_min (hEv₁_dom i hi j hj hij y (core_det_inDom_mono hτ_le_v hy) hyi hyj) ?_
      have h1 := hRw_dom i hi j hj hij y (core_det_inDom_mono hτ_le_w hy) hyi hyj
      have h2 := hRw_dom i hi j hj hij (cl u) (core_det_inDom_cl hτw.le hu01) rfl rfl
      have htri := norm_sub_le (hessLog F i j y) (hessLog F i j (cl u))
      linarith only [h1, h2, htri]
    · calc ∑ i ∈ Y', ∑ j ∈ Y'.erase i, min (Ev₁ i j) (2 * Rw i j)
          ≤ ∑ i ∈ Y', ∑ j ∈ Y'.erase i, Ev₁ i j :=
            sum_le_sum fun i _ => sum_le_sum fun j _ => min_le_left _ _
        _ ≤ Cv * Real.exp (-(cv * (m : ℝ))) * peBudget H X d par u Y' Y D A δ κv ω := hEv₁_sum
        _ ≤ Cv * Real.exp (-(cv * (m : ℝ))) * (M * Bω) :=
            mul_le_mul_of_nonneg_left hbud_v (mul_nonneg hCv (Real.exp_pos _).le)
        _ ≤ Cv * Real.exp (-(c * (m : ℝ))) * (M * Bω) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hexp_v m) hCv)
              (mul_nonneg hM hB0)
        _ = (Cv * M) * Real.exp (-(c * (m : ℝ))) * Bω := by ring
        _ ≤ C * Real.exp (-(c * (m : ℝ))) * Bω :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hCvMC (Real.exp_pos _).le) hB0
    · intro i hi
      calc ∑ j ∈ Y'.erase i, min (Ev₁ i j) (2 * Rw i j)
          ≤ ∑ j ∈ Y'.erase i, (2 * Rw i j) := sum_le_sum fun j _ => min_le_right _ _
        _ = 2 * ∑ j ∈ Y'.erase i, Rw i j := by rw [← mul_sum]
        _ ≤ 2 * (Cw * Real.exp (-(cw * (m : ℝ)))) :=
            mul_le_mul_of_nonneg_left (hRw_row i hi) zero_le_two
        _ = (2 * Cw) * Real.exp (-(cw * (m : ℝ))) := by ring
        _ ≤ (2 * Cw) * Real.exp (-(c * (m : ℝ))) :=
            mul_le_mul_of_nonneg_left (hexp_w m) (mul_nonneg zero_le_two hCw)
        _ ≤ C * Real.exp (-(c * (m : ℝ))) :=
            mul_le_mul_of_nonneg_right h2CwC (Real.exp_pos _).le

namespace N

/-- **[CORE-DET]** `N.core_det` (`SCSparseNodes.lean:185`, `PlanSigs.lean:133`). -/
theorem core_det {d : ℕ} (hd : 2 ≤ d) (hR : RestoreStmt) (hT : TaylorStmt) (hO : OneSiteStmt d)
    (hPR : PERefStmt d) (hPV : PEVarStmt d) (hPW : PERowStmt d) (hK : KRowStmt d) (hKF : KFarStmt d)
    (hA : FwAffStmt d) :
    CoreDetStmt d :=
  core_det_proof hd hR hT hO hPR hPV hPW hK hKF hA

end N

end SCSparse
end CritFPTAS
