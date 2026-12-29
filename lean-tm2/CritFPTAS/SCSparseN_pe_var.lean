import CritFPTAS.SCSparseDefsPlan
import CritFPTAS.SCSparseN_pv_single
import CritFPTAS.SCSparseN_pv_multi
import CritFPTAS.SCArmsAssembly
import CritFPTAS.SCArmsN_a7_unus
import CritFPTAS.SCForestCharge
import CritFPTAS.SCGenOrdPath
import CritFPTAS.SCGenAPI

/-!
# SPARSE-CORE node [PE-VAR] `pe_var` (`SCSparseNodes.lean:166`, `SCSparseDefsNodes.lean:194`)
-/

set_option linter.unusedSectionVars false
set_option autoImplicit false

noncomputable section

namespace CritFPTAS
namespace SCSparse

open Finset SimpleGraph SCForest SCArms

section glue

private lemma pe_var_peBudget_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (X : Finset V) (d : ℕ) (par : V → Option V)
    (u : V → ℝ) (Y' Y D : Finset V) {A : ℝ} (hA : 0 ≤ A) (δ κ : ℝ) (ω : Finset V) :
    0 ≤ peBudget H X d par u Y' Y D A δ κ ω := by
  unfold peBudget
  refine add_nonneg (SCArms.s9Lhs_nonneg H X d par u Y' Y D hA δ ω)
    (sum_nonneg fun t _ => mul_nonneg (Real.exp_pos _).le (SCForest.crowdW_nonneg H X d par t))

private lemma pe_var_peBudget_anti_kappa {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (X : Finset V) (d : ℕ) (par : V → Option V)
    (u : V → ℝ) (Y' Y D : Finset V) (A δ : ℝ) {κ₁ κ₂ : ℝ} (hκ : κ₁ ≤ κ₂) (ω : Finset V) :
    peBudget H X d par u Y' Y D A δ κ₂ ω ≤ peBudget H X d par u Y' Y D A δ κ₁ ω := by
  unfold peBudget
  refine add_le_add le_rfl (sum_le_sum fun t _ => ?_)
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (SCForest.crowdW_nonneg H X d par t)
  have ht : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg _
  nlinarith

private lemma pe_var_mem_jSet_of_Y' {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ} (hd : 2 ≤ d)
    {H : SimpleGraph V} [DecidableRel H.Adj] {a : ℝ} (ha : 0 < a)
    {X Y' Y D ω : Finset V} (hY' : Y' ⊆ Y) (hY : Y ⊆ X) (hFar : FarFromD H D Y')
    {u : V → ℝ} (hu : LabelsAdm a X Y' Y u) {i : V} (hi : i ∈ Y') :
    i ∈ jSet H (extAct d X u) D ω := by
  unfold jSet
  rw [mem_filter]
  exact ⟨mem_univ i, fun hiD => (hFar i hi i hiD).1 rfl,
    SCArms.N.a7_unus_act_ne_zero hd ha (hY (hY' hi)) (hu.1 i hi).1 (hu.1 i hi).2,
    fun z hz _ => (hFar i hi z hz).2⟩

private lemma pe_var_ellC_false_ne_zero {d : ℕ} (hd : 2 ≤ d) {τ : ℝ} (hτ : τ ≤ 1 / 2)
    {z : ℂ} (hz : z ∈ InterpLog.tube τ) : ellC d z false ≠ 0 := by
  obtain ⟨r, hr0, hr1, hzr⟩ := hz
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd1 : (1 : ℝ) ≤ (d : ℝ) - 1 := by linarith
  have hd1p : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hre_sub : -τ ≤ (z - (r : ℂ)).re := by
    have := Complex.abs_re_le_norm (z - (r : ℂ))
    linarith [neg_abs_le (z - (r : ℂ)).re]
  have hzre : -τ ≤ z.re := by
    simp only [Complex.sub_re, Complex.ofReal_re] at hre_sub
    linarith
  have hre : 0 < (ellC d z false).re := by
    unfold ellC xSpin
    simp only [Bool.false_eq_true, ↓reduceIte, one_div]
    rw [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero]
    have h1 : (-τ) * ((d : ℝ) - 1)⁻¹ ≤ z.re * ((d : ℝ) - 1)⁻¹ :=
      mul_le_mul_of_nonneg_right hzre (inv_nonneg.2 hd1p.le)
    have h2 : τ * ((d : ℝ) - 1)⁻¹ ≤ 1 / 2 := by
      have : ((d : ℝ) - 1)⁻¹ ≤ 1 := by rw [inv_le_one_iff₀]; right; exact hd1
      have hτ0 : 0 ≤ τ := le_trans (norm_nonneg _) hzr
      nlinarith
    linarith
  intro h0
  rw [h0, Complex.zero_re] at hre
  linarith

private lemma pe_var_rootActC_ofReal (d : ℕ) (r : ℝ) :
    rootActC d (r : ℂ) = ((rootAct d r : ℝ) : ℂ) := by
  unfold rootActC rootAct
  push_cast
  rfl

private lemma pe_var_actLab_eq_actC {V : Type*} [DecidableEq V] (X : Finset V) (d : ℕ)
    (u : V → ℝ) (Y' : Finset V) (y : V → ℂ) :
    actLab X d u Y' y = actC d (extAct d X u) Y' y := rfl

private lemma pe_var_actLab_cl_eq_ofReal {V : Type*} [DecidableEq V] {X Y' : Finset V}
    (hY'X : Y' ⊆ X) (d : ℕ) (u : V → ℝ) :
    actLab X d u Y' (cl u) = fun v => ((extAct d X u v : ℝ) : ℂ) := by
  funext v
  unfold actLab cl extAct
  by_cases hv : v ∈ Y'
  · rw [if_pos hv, if_pos (hY'X hv), pe_var_rootActC_ofReal]
  · rw [if_neg hv]

private lemma pe_var_Zf_ofReal {V : Type*} [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (b : V → ℝ) (R : Finset V) :
    SCGen.Zf H (fun v => (b v : ℂ)) R = ((SCGen.Zf H b R : ℝ) : ℂ) := by
  unfold SCGen.Zf
  push_cast
  rfl

private lemma pe_var_tube_mono {τ₁ τ₂ : ℝ} (h : τ₁ ≤ τ₂) {z : ℂ}
    (hz : z ∈ InterpLog.tube τ₁) : z ∈ InterpLog.tube τ₂ := by
  obtain ⟨r, hr0, hr1, hzr⟩ := hz
  exact ⟨r, hr0, hr1, hzr.trans h⟩

private lemma pe_var_list_sum_filter_split {α : Type*} (L : List α) (p : α → Bool) (f : α → ℂ) :
    (L.map f).sum = ((L.filter p).map f).sum + ((L.filter (fun x => !p x)).map f).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    cases hpa : p a <;> simp [hpa, ih] <;> ring

namespace N

/-- **[PE-VAR]** plan-signature glue (`PlanSigs.lean:123`, `SCSparseDefsNodes.lean:194`). -/
theorem pe_var {d : ℕ} (hd : 2 ≤ d)
    (H_pv_single : PVSingleStmt d)
    (H_pv_multi : PVMultiStmt d)
    (H_hess_cov : HessCovStmt d)
    (H_zf_near : ZFStmt d) :
    PEVarStmt d := by
  intro a ha
  obtain ⟨A₀s, δ₀s, hA₀s, hδ₀s, hPVs⟩ := H_pv_single a ha
  obtain ⟨A₀m, δ₀m, hA₀m, hδ₀m, hPVm⟩ := H_pv_multi a ha
  obtain ⟨L₀zf, hZF⟩ := H_zf_near 1 one_pos
  refine ⟨max A₀s A₀m, min δ₀s δ₀m, lt_of_lt_of_le hA₀s (le_max_left _ _),
    lt_min hδ₀s hδ₀m, fun A δ hA hδ hδ₀ => ?_⟩
  obtain ⟨κs, hκs, L₀s, hLs⟩ := hPVs A δ (le_trans (le_max_left _ _) hA) hδ
    (hδ₀.trans (min_le_left _ _))
  obtain ⟨κm, hκm, L₀m, hLm⟩ := hPVm A δ (le_trans (le_max_right _ _) hA) hδ
    (hδ₀.trans (min_le_right _ _))
  refine ⟨min κs κm, lt_min hκs hκm, max (max L₀s L₀m) L₀zf, fun L hL => ?_⟩
  obtain ⟨τs, cs, Cs, hτs, hcs, hCs, Hsv⟩ := hLs L
    ((le_max_left _ _).trans ((le_max_left _ _).trans hL))
  obtain ⟨τm, cm, Cm, hτm, hcm, hCm, Hmv⟩ := hLm L
    ((le_max_right _ _).trans ((le_max_left _ _).trans hL))
  obtain ⟨τz, hτz, Hzf⟩ := hZF L ((le_max_right _ _).trans hL)
  set τ := min (min τs τm) (min τz (1 / 2)) with hτdef
  have hτpos : 0 < τ := lt_min (lt_min hτs hτm) (lt_min hτz (by norm_num))
  refine ⟨τ, min cs cm, Cs + Cm, hτpos, lt_min hcs hcm, add_nonneg hCs hCm, ?_⟩
  intro V _ _ H _ X par hdeg hpar Y' Y hY' hY hFar u hu ω m hm
  let ord : Finset V → V → List V := fun T v => ((T.erase v).filter (H.Adj v)).toList
  have hord : SCGen.IsSlotOrder H ord := SCGen.isSlotOrder_canon
  obtain ⟨Evs, hEvs0, hEvs_bd, hEvs_sum⟩ :=
    Hsv V H X par hdeg hpar Y' Y hY' hY hFar u hu ω ord hord m hm
  obtain ⟨Evm, hEvm0, hEvm_bd, hEvm_sum⟩ :=
    Hmv V H X par hdeg hpar Y' Y hY' hY hFar u hu ω ord hord m hm
  refine ⟨fun i j => Evs i j + Evm i j, fun i j => add_nonneg (hEvs0 i j) (hEvm0 i j), ?_, ?_⟩
  · intro i hi j hj hij y hy hyi hyj
    set D := crowdSet H X par L
    set J := jSet H (extAct d X u) D ω
    have hY'X : Y' ⊆ X := hY'.trans hY
    have hb_bd : ∀ v, 0 ≤ extAct d X u v ∧ extAct d X u v ≤ lamc d :=
      SCArms.extAct_mem hd ha hu
    have hJ_D : ∀ v ∈ J, v ∉ D := fun v hv => (mem_filter.1 hv).2.1
    have hu_Y' : ∀ k ∈ Y', k ∈ X ∧ 0 ≤ u k ∧ u k < 1 := fun k hk =>
      ⟨hY'X hk, (hu.1 k hk).1, by linarith [(hu.1 k hk).2]⟩
    have hY'_J : ∀ k ∈ Y', k ∈ J := fun k hk =>
      pe_var_mem_jSet_of_Y' hd ha hY' hY hFar hu hk
    have hy_s : InDom τs Y' y := fun k hk =>
      pe_var_tube_mono ((min_le_left _ _).trans (min_le_left _ _)) (hy k hk)
    have hy_m : InDom τm Y' y := fun k hk =>
      pe_var_tube_mono ((min_le_left _ _).trans (min_le_right _ _)) (hy k hk)
    have hy_z : InDom τz Y' y := fun k hk =>
      pe_var_tube_mono ((min_le_right _ _).trans (min_le_left _ _)) (hy k hk)
    have hy_half : InDom (1 / 2) Y' y := fun k hk =>
      pe_var_tube_mono ((min_le_right _ _).trans (min_le_right _ _)) (hy k hk)
    have hu_half : InDom (1 / 2) Y' (cl u) := fun k hk =>
      ⟨u k, (hu_Y' k hk).2.1, (hu_Y' k hk).2.2.le, by simp [cl]⟩
    have hZy : ∀ R ⊆ J, SCGen.Zf H (actLab X d u Y' y) R ≠ 0 := by
      have := (Hzf V H X par hdeg hpar J hJ_D (extAct d X u) hb_bd Y' hY'X y hy_z).1
      simpa [pe_var_actLab_eq_actC] using this
    have hZu : ∀ R ⊆ J, SCGen.Zf H (actLab X d u Y' (cl u)) R ≠ 0 := by
      intro R _
      rw [pe_var_actLab_cl_eq_ofReal hY'X, pe_var_Zf_ofReal]
      exact Complex.ofReal_ne_zero.2
        (lt_of_lt_of_le one_pos (SCGen.one_le_Zf (G := H) (fun v => (hb_bd v).1) R)).ne'
    have hsplit_eq : ∀ z : V → ℂ, (∀ k ∈ Y', ellC d (z k) false ≠ 0) →
        (∀ R ⊆ J, SCGen.Zf H (actLab X d u Y' z) R ≠ 0) → z i ≠ 1 → z j ≠ 1 →
        hessLog (Fw H X d u Y' D ω) i j z =
          covSingle H X d par (actLab X d u Y' z) ord J z i j +
            covMulti H X d par (actLab X d u Y' z) ord J z i j := by
      intro z hz_ell hZz hzi hzj
      rw [H_hess_cov V H X u Y' D ω hu_Y' (fun v => (hb_bd v).1) hY'_J z hz_ell
        (hZz J subset_rfl) i hi j hj hij hzi hzj]
      rw [SCGen.op_cov (G := H) (actLab X d u Y' z) hord (hY'_J i hi) j hZz]
      unfold covSingle covMulti
      rw [← mul_add, ← mul_assoc]
      congr 1
      have hsp := pe_var_list_sum_filter_split (SCGen.opaths ord J i j)
        (fun Γ => decide (nChords H X par i Γ = 1)) (SCGen.opathW H (actLab X d u Y' z))
      simpa [Bool.not_eq_true'] using hsp
    have hne1 : ∀ k ∈ Y', cl u k ≠ 1 := fun k hk h => by
      have : u k = 1 := Complex.ofReal_inj.1 (by simpa [cl] using h)
      linarith [(hu_Y' k hk).2.2]
    have hhy := hsplit_eq y (fun k hk => pe_var_ellC_false_ne_zero hd le_rfl (hy_half k hk))
      hZy (hyi.symm ▸ hne1 i hi) (hyj.symm ▸ hne1 j hj)
    have hhu := hsplit_eq (cl u) (fun k hk => pe_var_ellC_false_ne_zero hd le_rfl (hu_half k hk))
      hZu (hne1 i hi) (hne1 j hj)
    rw [hhy, hhu]
    have hrearr : (covSingle H X d par (actLab X d u Y' y) ord J y i j +
          covMulti H X d par (actLab X d u Y' y) ord J y i j) -
        (covSingle H X d par (actLab X d u Y' (cl u)) ord J (cl u) i j +
          covMulti H X d par (actLab X d u Y' (cl u)) ord J (cl u) i j) =
        (covSingle H X d par (actLab X d u Y' y) ord J y i j -
          covSingle H X d par (actLab X d u Y' (cl u)) ord J (cl u) i j) +
        (covMulti H X d par (actLab X d u Y' y) ord J y i j -
          covMulti H X d par (actLab X d u Y' (cl u)) ord J (cl u) i j) := by ring
    rw [hrearr]
    exact (norm_add_le _ _).trans (add_le_add
      (hEvs_bd i hi j hj hij y hy_s hyi hyj)
      (hEvm_bd i hi j hj hij y hy_m hyi hyj))
  · have hsum_add : ∑ i ∈ Y', ∑ j ∈ Y'.erase i, (Evs i j + Evm i j) =
        (∑ i ∈ Y', ∑ j ∈ Y'.erase i, Evs i j) + (∑ i ∈ Y', ∑ j ∈ Y'.erase i, Evm i j) := by
      simp_rw [sum_add_distrib]
    rw [hsum_add]
    have hbud_s := pe_var_peBudget_anti_kappa H X d par u Y' Y (crowdSet H X par L) A δ
      (min_le_left κs κm) ω
    have hbud_m := pe_var_peBudget_anti_kappa H X d par u Y' Y (crowdSet H X par L) A δ
      (min_le_right κs κm) ω
    have hexp_s : Real.exp (-(cs * (m : ℝ))) ≤ Real.exp (-(min cs cm * (m : ℝ))) :=
      Real.exp_le_exp.2 (by
        have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _
        nlinarith [min_le_left cs cm])
    have hexp_m : Real.exp (-(cm * (m : ℝ))) ≤ Real.exp (-(min cs cm * (m : ℝ))) :=
      Real.exp_le_exp.2 (by
        have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _
        nlinarith [min_le_right cs cm])
    have hA0 : 0 ≤ A := le_trans (lt_of_lt_of_le hA₀s (le_max_left _ _)).le hA
    have hs' : ∑ i ∈ Y', ∑ j ∈ Y'.erase i, Evs i j ≤
        Cs * Real.exp (-(min cs cm * (m : ℝ))) *
          peBudget H X d par u Y' Y (crowdSet H X par L) A δ (min κs κm) ω :=
      hEvs_sum.trans (mul_le_mul (mul_le_mul_of_nonneg_left hexp_s hCs) hbud_s
        (pe_var_peBudget_nonneg H X d par u Y' Y _ hA0 δ κs ω) (by positivity))
    have hm' : ∑ i ∈ Y', ∑ j ∈ Y'.erase i, Evm i j ≤
        Cm * Real.exp (-(min cs cm * (m : ℝ))) *
          peBudget H X d par u Y' Y (crowdSet H X par L) A δ (min κs κm) ω :=
      hEvm_sum.trans (mul_le_mul (mul_le_mul_of_nonneg_left hexp_m hCm) hbud_m
        (pe_var_peBudget_nonneg H X d par u Y' Y _ hA0 δ κm ω) (by positivity))
    linarith

end N

/-- **[PE-VAR]** (`SCSparseNodes.lean:166`, `SCSparseDefsNodes.lean:194`; `proof/sparse.md:206-245`, `proof/chain.md:29-50`). -/
theorem pe_var_proof {d : ℕ} (hd : 2 ≤ d)
    (H_s7_nb : S7Stmt d)
    (H_root_paths : RPCStmt d)
    (H_zf_near : ZFStmt d)
    (H_s8_decay : S8Stmt d)
    (H_hess_cov : HessCovStmt d) :
    PEVarStmt d :=
  N.pe_var hd
    (pv_single_proof hd H_s8_decay H_s7_nb)
    (pv_multi_proof hd H_s8_decay H_zf_near H_root_paths H_s7_nb)
    H_hess_cov H_zf_near

end glue

end SCSparse
end CritFPTAS
