import CritFPTAS.SCSparseDefsPlan
import CritFPTAS.SCArmsAssembly
import CritFPTAS.SCArmsN_geo_space
import CritFPTAS.SCArmsN_a7_unus
import CritFPTAS.SCArmsN_geo_cnt
import CritFPTAS.SCGenAPI
import CritFPTAS.snangFinal
import Mathlib.Analysis.MeanInequalities

/-!
# SPARSE-CORE sub-node [PE-MULTI] `pe_multi`

Proves `PEMultiStmt d` (`SCSparseDefsPlan.lean:137`; `proof/sparse.md` §§4–5) from `S7Stmt d`,
together with `N.pe_multi` matching `PlanSigs.lean:87`.
-/

set_option linter.unusedSectionVars false
set_option autoImplicit false

noncomputable section

namespace CritFPTAS
namespace SCSparse

open Finset Walks SimpleGraph SCGreen SCForest SCObs SCClock SCArms SCArms.N

/-! ## Section 1: Elementary algebra, occupancy bounds, (S10), and NBW bridges -/

section alg

/-- Real conversion factor `κ(u) = -1/(1 - u) - 1/(d - 1 + u)` (`proof/sparse.md:206`). -/
private def pm_kappaR (d : ℕ) (u : ℝ) : ℝ :=
  -(1 / (1 - u)) - 1 / (((d : ℝ) - 1) + u)

private lemma pm_kappaC_ofReal (d : ℕ) (u : ℝ) :
    kappaC d (u : ℂ) = (pm_kappaR d u : ℂ) := by
  unfold kappaC pm_kappaR
  push_cast
  rfl

private lemma pm_abs_kappaR_le {d : ℕ} (hd : 2 ≤ d) {a u : ℝ} (ha : 0 < a) (hu0 : 0 ≤ u)
    (hu1 : u ≤ 1 - a) : |pm_kappaR d u| ≤ 1 / a + 1 := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h1u : a ≤ 1 - u := by linarith
  have hdu : 1 ≤ ((d : ℝ) - 1) + u := by linarith
  have h1u_pos : 0 < 1 - u := by linarith
  have hdu_pos : 0 < ((d : ℝ) - 1) + u := by linarith
  unfold pm_kappaR
  rw [show -(1 / (1 - u)) - 1 / (((d : ℝ) - 1) + u) =
      -(1 / (1 - u) + 1 / (((d : ℝ) - 1) + u)) by ring, abs_neg,
    abs_of_nonneg (by positivity)]
  have h1 : 1 / (1 - u) ≤ 1 / a := one_div_le_one_div_of_le ha h1u
  have h2 : 1 / (((d : ℝ) - 1) + u) ≤ 1 := by
    rw [div_le_one hdu_pos]; exact hdu
  linarith

private lemma pm_varB_pZero_pos {d : ℕ} (hd : 2 ≤ d) : 0 < varB (pZero d) := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  unfold varB pZero
  have h1 : 0 < 1 / ((d : ℝ) + 1) := by positivity
  have h2 : 0 < 1 - 1 / ((d : ℝ) + 1) := by
    rw [sub_pos, div_lt_one (by linarith)]; linarith
  exact mul_pos h1 h2

private lemma pm_cRef_sq_le {d : ℕ} (hd : 2 ≤ d) {a u : ℝ} (ha : 0 < a) (hu0 : 0 ≤ u)
    (hu1 : u ≤ 1 - a) : cRef d u ^ 2 ≤ 1 / varB (pZero d) := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hVp0 := pm_varB_pZero_pos hd
  have hb0 : 0 ≤ bRef d u := div_nonneg (by linarith) hd0.le
  have hb1 : bRef d u ≤ 1 := by
    unfold bRef; rw [div_le_one hd0]; linarith
  have hV0 : 0 ≤ varB (bRef d u) := mul_nonneg hb0 (by linarith)
  have hV1 : varB (bRef d u) ≤ 1 := by unfold varB; nlinarith
  unfold cRef
  rw [Real.sq_sqrt (div_nonneg hV0 hVp0.le)]
  exact div_le_div_of_nonneg_right hV1 hVp0.le

/-- Minimum positive activity on `J` (`proof/sparse.md:13`). -/
private def pm_lmin (d : ℕ) (a : ℝ) : ℝ := lamc d * min 1 (a / 2)

private lemma pm_lmin_pos {d : ℕ} (hd : 2 ≤ d) {a : ℝ} (ha : 0 < a) : 0 < pm_lmin d a :=
  mul_pos (lamc_pos hd) (lt_min one_pos (by positivity))

private lemma pm_rootAct_pos_of_le {d : ℕ} (hd : 2 ≤ d) {a u : ℝ} (ha : 0 < a)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1 - a) : pm_lmin d a ≤ rootAct d u := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hden_pos : 0 < 1 + u / ((d : ℝ) - 1) := by positivity
  have hden_le : 1 + u / ((d : ℝ) - 1) ≤ 2 := by
    have : u / ((d : ℝ) - 1) ≤ 1 := by rw [div_le_one hd1]; linarith
    linarith
  have hlam := (lamc_pos hd).le
  calc pm_lmin d a = lamc d * min 1 (a / 2) := rfl
    _ ≤ lamc d * (a / 2) := mul_le_mul_of_nonneg_left (min_le_right _ _) hlam
    _ = lamc d * a / 2 := by ring
    _ ≤ lamc d * (1 - u) / (1 + u / ((d : ℝ) - 1)) := by
        rw [div_le_div_iff₀ (by norm_num) hden_pos]
        have : lamc d * a ≤ lamc d * (1 - u) := mul_le_mul_of_nonneg_left (by linarith) hlam
        nlinarith [mul_nonneg hlam ha.le]

private lemma pm_extAct_ge_lmin {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V}
    [DecidableRel H.Adj] {X Y' Y D ω : Finset V} {d : ℕ} (hd : 2 ≤ d) {a : ℝ} (ha : 0 < a)
    {u : V → ℝ} (hu : LabelsAdm a X Y' Y u) {v : V} (hv : v ∈ jSet H (extAct d X u) D ω) :
    pm_lmin d a ≤ extAct d X u v := by
  have hne : extAct d X u v ≠ 0 := (mem_filter.1 hv).2.2.1
  unfold extAct at hne ⊢
  split_ifs with hvX
  · rw [if_pos hvX] at hne
    obtain ⟨h1, h2, h3⟩ := hu
    by_cases hvY : v ∈ Y
    · by_cases hvY' : v ∈ Y'
      · exact pm_rootAct_pos_of_le hd ha (h1 v hvY').1 (h1 v hvY').2
      · exfalso; apply hne
        rw [h2 v (mem_sdiff.2 ⟨hvY, hvY'⟩)]; simp [rootAct]
    · rcases h3 v (mem_sdiff.2 ⟨hvX, hvY⟩) with ⟨h0, hle⟩ | h1'
      · exact pm_rootAct_pos_of_le hd ha h0 hle
      · exfalso; apply hne; rw [h1']; simp [rootAct]
  · calc pm_lmin d a = lamc d * min 1 (a / 2) := rfl
      _ ≤ lamc d * 1 := mul_le_mul_of_nonneg_left (min_le_left _ _) (lamc_pos hd).le
      _ = lamc d := mul_one _

private lemma pm_mem_jSet_of_Y' {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V}
    [DecidableRel H.Adj] {X Y' Y D ω : Finset V} {d : ℕ} (hd : 2 ≤ d) {a : ℝ} (ha : 0 < a)
    (hY'Y : Y' ⊆ Y) (hYX : Y ⊆ X) (hfar : FarFromD H D Y')
    {u : V → ℝ} (hu : LabelsAdm a X Y' Y u) {i : V} (hi : i ∈ Y') :
    i ∈ jSet H (extAct d X u) D ω := by
  simp only [jSet, mem_filter, mem_univ, true_and]
  refine ⟨fun hD => (hfar i hi i hD).1 rfl, ?_, fun z hz _ hadj => (hfar i hi z hz).2 hadj⟩
  exact a7_unus_act_ne_zero hd ha (hYX (hY'Y hi)) (hu.1 i hi).1 (hu.1 i hi).2

private def pm_pmin (d : ℕ) (a : ℝ) : ℝ :=
  pm_lmin d a * (1 / (1 + lamc d)) ^ (d + 1) /
    (1 + pm_lmin d a * (1 / (1 + lamc d)) ^ (d + 1))

private def pm_pmax (d : ℕ) : ℝ := lamc d / (1 + lamc d)

private lemma pm_pmin_pos {d : ℕ} (hd : 2 ≤ d) {a : ℝ} (ha : 0 < a) : 0 < pm_pmin d a := by
  have h1 := pm_lmin_pos hd ha
  have h2 := lamc_pos hd
  unfold pm_pmin; positivity

private lemma pm_pmax_lt_one {d : ℕ} (hd : 2 ≤ d) : pm_pmax d < 1 := by
  have h := lamc_pos hd
  unfold pm_pmax; rw [div_lt_one (by linarith)]; linarith

private lemma pm_pmax_nonneg {d : ℕ} (hd : 2 ≤ d) : 0 ≤ pm_pmax d := by
  have h := lamc_pos hd
  unfold pm_pmax; positivity

private lemma pm_occf_eq_one_sub_vacf {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {K : Type*} [Field K] (b : V → K) {T : Finset V} {v : V}
    (hv : v ∈ T) (hZ : SCGen.Zf G b T ≠ 0) :
    SCGen.occf G b T v = 1 - SCGen.vacf G b T v := by
  rw [SCGen.occf_self b hv, SCGen.vacf]
  have hdel := SCGen.Zf_delete (G := G) b hv
  rw [hdel] at hZ ⊢
  field_simp; ring

private lemma pm_occf_nonneg {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {b : V → ℝ} (hb : ∀ v, 0 ≤ b v) (T : Finset V) (v : V) :
    0 ≤ SCGen.occf G b T v := by
  unfold SCGen.occf
  exact div_nonneg (sum_nonneg fun I _ => prod_nonneg fun w _ => hb w)
    (le_trans zero_le_one (SCGen.one_le_Zf hb T))

private lemma pm_occf_le_pmax {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : ℕ} (hd : 2 ≤ d) {b : V → ℝ} (hb0 : ∀ v, 0 ≤ b v)
    (hb1 : ∀ v, b v ≤ lamc d) (T : Finset V) (v : V) :
    SCGen.occf G b T v ≤ pm_pmax d := by
  by_cases hv : v ∈ T
  · have hZ : SCGen.Zf G b T ≠ 0 := (lt_of_lt_of_le one_pos (SCGen.one_le_Zf hb0 T)).ne'
    rw [pm_occf_eq_one_sub_vacf b hv hZ]
    have hvb := (SCGen.vacf_bounds (G := G) hb0 hb1 T v).1
    have hlam := lamc_pos hd
    unfold pm_pmax
    have : lamc d / (1 + lamc d) = 1 - 1 / (1 + lamc d) := by field_simp; ring
    linarith
  · rw [SCGen.occf_of_notMem b hv]; exact pm_pmax_nonneg hd

private lemma pm_occf_bounds {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V}
    [DecidableRel H.Adj] {X Y' Y D ω : Finset V} {d : ℕ} (hd : 2 ≤ d) {a : ℝ} (ha : 0 < a)
    (hdeg : ∀ v, H.degree v ≤ d + 1) {u : V → ℝ} (hu : LabelsAdm a X Y' Y u)
    {R : Finset V} (hRJ : R ⊆ jSet H (extAct d X u) D ω) {v : V} (hv : v ∈ R) :
    pm_pmin d a ≤ SCGen.occf H (extAct d X u) R v ∧
      SCGen.occf H (extAct d X u) R v ≤ pm_pmax d := by
  set b := extAct d X u
  have hb := extAct_mem (X := X) hd ha hu
  have hb0 : ∀ x, 0 ≤ b x := fun x => (hb x).1
  have hb1 : ∀ x, b x ≤ lamc d := fun x => (hb x).2
  have hZ : ∀ S ⊆ R, SCGen.Zf H b S ≠ 0 := fun S _ =>
    (lt_of_lt_of_le one_pos (SCGen.one_le_Zf hb0 S)).ne'
  refine ⟨?_, pm_occf_le_pmax hd hb0 hb1 R v⟩
  rw [pm_occf_eq_one_sub_vacf b hv (hZ R subset_rfl)]
  have hvb := SCGen.vacf_bounds (G := H) hb0 hb1 R v
  have hord := SCGen.isSlotOrder_canon (G := H)
  set l := ((R.erase v).filter (H.Adj v)).toList
  have hrec := SCGen.op_rec (G := H) b hv l (SCGen.sdiff_ord_eq_delN hord R v) hZ
  have hlen : l.length ≤ d + 1 := by
    rw [← List.toFinset_card_of_nodup (Finset.nodup_toList _)]
    have hsub : l.toFinset ⊆ H.neighborFinset v := by
      intro x hx
      simp only [l, List.mem_toFinset, Finset.mem_toList, mem_filter, mem_erase] at hx
      exact (H.mem_neighborFinset v x).2 hx.2
    exact (card_le_card hsub).trans (by rw [H.card_neighborFinset_eq_degree]; exact hdeg v)
  have hlam := lamc_pos hd
  have h1lam : 0 < 1 + lamc d := by linarith
  have hq_pos : 0 < 1 / (1 + lamc d) := one_div_pos.2 h1lam
  have hq_le1 : 1 / (1 + lamc d) ≤ 1 := by rw [div_le_one h1lam]; linarith
  have hprod_ge : (1 / (1 + lamc d)) ^ (d + 1) ≤
      ((SCGen.kids (R.erase v) l).map (fun p => SCGen.vacf H b p.1 p.2)).prod := by
    have h1 : ((1 / (1 + lamc d)) ^ l.length) ≤
        ((SCGen.kids (R.erase v) l).map (fun p => SCGen.vacf H b p.1 p.2)).prod := by
      have hlenk : ((SCGen.kids (R.erase v) l).map (fun p => SCGen.vacf H b p.1 p.2)).length =
          l.length := by rw [List.length_map, SCGen.length_kids]
      rw [← hlenk]
      generalize SCGen.kids (R.erase v) l = L
      induction L with
      | nil => simp
      | cons p L ih =>
        simp only [List.map_cons, List.length_cons, List.prod_cons, pow_succ']
        have hvp : 0 ≤ SCGen.vacf H b p.1 p.2 := le_trans hq_pos.le (SCGen.vacf_bounds hb0 hb1 p.1 p.2).1
        exact mul_le_mul (SCGen.vacf_bounds hb0 hb1 p.1 p.2).1 ih
          (pow_nonneg hq_pos.le _) hvp
    exact le_trans (pow_le_pow_of_le_one hq_pos.le hq_le1 hlen) h1
  have hbv : pm_lmin d a ≤ b v := pm_extAct_ge_lmin hd ha hu (hRJ hv)
  set t := pm_lmin d a * (1 / (1 + lamc d)) ^ (d + 1)
  have ht_pos : 0 < t := mul_pos (pm_lmin_pos hd ha) (pow_pos hq_pos _)
  have hinv_ge : 1 + t ≤ 1 / SCGen.vacf H b R v := by
    rw [hrec]
    linarith [mul_le_mul hbv hprod_ge (pow_nonneg hq_pos.le _) (hb0 v)]
  have hvac_pos : 0 < SCGen.vacf H b R v := lt_of_lt_of_le hq_pos hvb.1
  have hvac_le : SCGen.vacf H b R v ≤ 1 / (1 + t) := by
    rw [le_div_iff₀ (by linarith)]
    rw [le_div_iff₀ hvac_pos] at hinv_ge
    linarith
  unfold pm_pmin
  calc t / (1 + t) = 1 - 1 / (1 + t) := by field_simp; ring
    _ ≤ 1 - SCGen.vacf H b R v := by linarith

private lemma pm_occf_erase_adj {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (b : V → ℝ) (hb : ∀ v, 0 ≤ b v) {T : Finset V} {v w : V}
    (hv : v ∈ T) (hvw : G.Adj v w) (hp1 : SCGen.occf G b T v < 1) :
    SCGen.occf G b (T.erase v) w = SCGen.occf G b T w / (1 - SCGen.occf G b T v) := by
  have hZ : ∀ R ⊆ T, SCGen.Zf G b R ≠ 0 := fun R _ =>
    (lt_of_lt_of_le one_pos (SCGen.one_le_Zf hb R)).ne'
  have htot := SCGen.occf_total (G := G) b hv (G.ne_of_adj hvw).symm hZ
  have hnot : w ∉ delN G T v := by unfold delN; simp [hvw]
  rw [SCGen.occf_of_notMem b hnot, mul_zero, zero_add] at htot
  have hne : 1 - SCGen.occf G b T v ≠ 0 := by linarith
  rw [htot, mul_div_cancel_left₀ _ hne]

private lemma pm_actLab_cl_u {V : Type*} [DecidableEq V] {X Y' : Finset V} {d : ℕ}
    (hY' : Y' ⊆ X) (u : V → ℝ) :
    actLab X d u Y' (cl u) = fun v => (extAct d X u v : ℂ) := by
  funext v
  unfold actLab cl extAct rootActC rootAct
  by_cases hv : v ∈ Y'
  · rw [if_pos hv, if_pos (hY' hv)]; push_cast; rfl
  · rw [if_neg hv]

private lemma pm_Zf_ofReal {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (b : V → ℝ) (T : Finset V) :
    SCGen.Zf G (fun v => (b v : ℂ)) T = ((SCGen.Zf G b T : ℝ) : ℂ) := by
  unfold SCGen.Zf; push_cast; rfl

private lemma pm_occf_ofReal {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (b : V → ℝ) (T : Finset V) (j : V) :
    SCGen.occf G (fun v => (b v : ℂ)) T j = ((SCGen.occf G b T j : ℝ) : ℂ) := by
  unfold SCGen.occf; rw [pm_Zf_ofReal]; push_cast; rfl

private lemma pm_varf_ofReal {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (b : V → ℝ) (T : Finset V) (i : V) :
    SCGen.varf G (fun v => (b v : ℂ)) T i = ((SCGen.varf G b T i : ℝ) : ℂ) := by
  unfold SCGen.varf; rw [pm_occf_ofReal]; push_cast; rfl

private lemma pm_opathW_ofReal {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (b : V → ℝ) (Γ : List (Finset V × V)) :
    SCGen.opathW G (fun v => (b v : ℂ)) Γ = ((SCGen.opathW G b Γ : ℝ) : ℂ) := by
  unfold SCGen.opathW
  induction Γ with
  | nil => simp
  | cons p Γ ih =>
    simp only [List.map_cons, List.prod_cons]
    rw [pm_occf_ofReal, ih]; push_cast; rfl

/-- Unsigned ordered-path product `∏ p^{T_h}(v_h)`. -/
private def pm_absW {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (b : V → ℝ) (Γ : List (Finset V × V)) : ℝ :=
  (Γ.map (fun p => SCGen.occf G b p.1 p.2)).prod

private lemma pm_absW_nonneg {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {b : V → ℝ} (hb : ∀ v, 0 ≤ b v) (Γ : List (Finset V × V)) :
    0 ≤ pm_absW G b Γ := by
  unfold pm_absW
  induction Γ with
  | nil => simp
  | cons p Γ ih => exact mul_nonneg (pm_occf_nonneg hb p.1 p.2) ih

private lemma pm_absW_append {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (b : V → ℝ) (Γ₁ Γ₂ : List (Finset V × V)) :
    pm_absW G b (Γ₁ ++ Γ₂) = pm_absW G b Γ₁ * pm_absW G b Γ₂ := by
  unfold pm_absW; simp [List.map_append, List.prod_append]

private lemma pm_norm_opathW_eq_absW {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {b : V → ℝ} (hb : ∀ v, 0 ≤ b v) (Γ : List (Finset V × V)) :
    ‖SCGen.opathW G (fun v => (b v : ℂ)) Γ‖ = pm_absW G b Γ := by
  rw [pm_opathW_ofReal, Complex.norm_real, Real.norm_eq_abs]
  unfold SCGen.opathW pm_absW
  induction Γ with
  | nil => simp
  | cons p Γ ih =>
    simp only [List.map_cons, List.prod_cons, abs_mul, abs_neg,
      abs_of_nonneg (pm_occf_nonneg hb p.1 p.2), ih]

/-- Zeroing activities on `D` equals deleting `D` from `R`. -/
private lemma pm_Zf_zero_set {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (b : V → ℝ) (R D : Finset V) :
    SCGen.Zf G (fun w => if w ∈ D then 0 else b w) R = SCGen.Zf G b (R \ D) := by
  unfold SCGen.Zf
  have hsub : indepSets G (R \ D) ⊆ indepSets G R := fun I hI => by
    rw [SCGen.op_mem_indepSets] at hI ⊢
    exact ⟨hI.1.trans sdiff_subset, hI.2⟩
  have h1 : ∑ I ∈ indepSets G (R \ D), ∏ w ∈ I, (if w ∈ D then (0 : ℝ) else b w) =
      ∑ I ∈ indepSets G R, ∏ w ∈ I, (if w ∈ D then (0 : ℝ) else b w) := by
    refine sum_subset hsub fun I hI hnot => ?_
    rw [SCGen.op_mem_indepSets] at hI hnot
    have hex : ∃ w ∈ I, w ∈ D := by
      by_contra h
      push Not at h
      exact hnot ⟨fun w hw => mem_sdiff.2 ⟨hI.1 hw, h w hw⟩, hI.2⟩
    obtain ⟨w, hwI, hwD⟩ := hex
    exact prod_eq_zero hwI (if_pos hwD)
  rw [← h1]
  refine sum_congr rfl fun I hI => ?_
  rw [SCGen.op_mem_indepSets] at hI
  exact prod_congr rfl fun w hw => if_neg (mem_sdiff.1 (hI.1 hw)).2

private lemma pm_occf_zero_set {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (b : V → ℝ) (hb : ∀ v, 0 ≤ b v) (R D : Finset V) {v : V}
    (hv : v ∈ R \ D) :
    SCGen.occf G (fun w => if w ∈ D then 0 else b w) R v = SCGen.occf G b (R \ D) v := by
  have hb' : ∀ w, 0 ≤ (if w ∈ D then 0 else b w) := fun w => by
    split_ifs <;> [exact le_rfl; exact hb w]
  have hZ1 : SCGen.Zf G (fun w => if w ∈ D then 0 else b w) R ≠ 0 :=
    (lt_of_lt_of_le one_pos (SCGen.one_le_Zf hb' R)).ne'
  have hZ2 : SCGen.Zf G b (R \ D) ≠ 0 :=
    (lt_of_lt_of_le one_pos (SCGen.one_le_Zf hb (R \ D))).ne'
  rw [pm_occf_eq_one_sub_vacf _ (mem_sdiff.1 hv).1 hZ1, pm_occf_eq_one_sub_vacf _ hv hZ2]
  unfold SCGen.vacf
  have hcomm : (R.erase v) \ D = (R \ D).erase v := by
    ext x; simp only [mem_sdiff, mem_erase]; tauto
  rw [pm_Zf_zero_set, pm_Zf_zero_set, hcomm]

/-- `|log(x / y)| ≤ |x - y| / m` for `x, y ≥ m > 0`. -/
private lemma pm_abs_log_div_le {m x y : ℝ} (hm : 0 < m) (hx : m ≤ x) (hy : m ≤ y) :
    |Real.log (x / y)| ≤ |x - y| / m := by
  have hx0 : 0 < x := lt_of_lt_of_le hm hx
  have hy0 : 0 < y := lt_of_lt_of_le hm hy
  rw [Real.log_div hx0.ne' hy0.ne']
  have hle : ∀ a b : ℝ, m ≤ a → m ≤ b → Real.log a - Real.log b ≤ |a - b| / m := by
    intro a b ha hb
    have ha0 : 0 < a := lt_of_lt_of_le hm ha
    have hb0 : 0 < b := lt_of_lt_of_le hm hb
    rcases le_total a b with hab | hab
    · have h1 : Real.log a ≤ Real.log b := Real.log_le_log ha0 hab
      have h2 : 0 ≤ |a - b| / m := div_nonneg (abs_nonneg _) hm.le
      linarith
    · rw [← Real.log_div ha0.ne' hb0.ne', abs_of_nonneg (sub_nonneg.2 hab)]
      have h1 := Real.log_le_sub_one_of_pos (div_pos ha0 hb0)
      have h2 : a / b - 1 = (a - b) / b := by field_simp
      rw [h2] at h1
      refine h1.trans (div_le_div_of_nonneg_left (sub_nonneg.2 hab) hm hb)
  rw [abs_le]
  refine ⟨?_, hle x y hx hy⟩
  have h := hle y x hy hx
  rw [abs_sub_comm] at h
  linarith

/-- Subadditivity of `x ↦ x^α` for `0 < α ≤ 1`. -/
private lemma pm_rpow_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℝ) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∑ i ∈ s, f i) ^ α ≤ ∑ i ∈ s, f i ^ α := by
  set S := ∑ i ∈ s, f i
  have hS0 : 0 ≤ S := sum_nonneg hf
  rcases hS0.eq_or_lt with h0 | hpos
  · rw [← h0, Real.zero_rpow hα0.ne']
    exact sum_nonneg fun i hi => Real.rpow_nonneg (hf i hi) α
  · have h1 : ∑ i ∈ s, f i / S ≤ ∑ i ∈ s, (f i / S) ^ α := by
      refine sum_le_sum fun i hi => ?_
      have hfi : 0 ≤ f i / S := div_nonneg (hf i hi) hpos.le
      have hle : f i / S ≤ 1 := by
        rw [div_le_one hpos]; exact single_le_sum hf hi
      have h := Real.rpow_le_rpow_of_exponent_ge' hfi hle hα0.le hα1
      rwa [Real.rpow_one] at h
    have hlhs : ∑ i ∈ s, f i / S = 1 := by
      rw [← sum_div, div_self hpos.ne']
    have hrhs : ∑ i ∈ s, (f i / S) ^ α = (∑ i ∈ s, f i ^ α) / S ^ α := by
      rw [sum_div]
      exact sum_congr rfl fun i hi => Real.div_rpow (hf i hi) hpos.le α
    rw [hlhs, hrhs, one_le_div (Real.rpow_pos_of_pos hpos α)] at h1
    exact h1

/-- Private (S10) identity (`proof/sparse.md:150`). -/
private lemma pm_s10_sq (m : ℕ) (p : ℕ → ℝ) (hp : ∀ k ≤ m, 0 < p k ∧ p k < 1) :
    ∀ n ≤ m, varB (p n) * ∏ h ∈ range n, (p h * p (h + 1) / ((1 - p h) * (1 - p (h + 1)))) =
      varB (p 0) * ∏ h ∈ range n, (p (h + 1) / (1 - p h)) ^ 2 := by
  intro n hn
  induction n with
  | zero => simp
  | succ n ih =>
    have ih := ih (by omega)
    obtain ⟨h0, h1⟩ := hp n (by omega)
    obtain ⟨h0', h1'⟩ := hp (n + 1) hn
    have hne : (1 : ℝ) - p n ≠ 0 := by linarith
    have hne' : (1 : ℝ) - p (n + 1) ≠ 0 := by linarith
    rw [prod_range_succ, prod_range_succ]
    have hstep : varB (p (n + 1)) * (p n * p (n + 1) / ((1 - p n) * (1 - p (n + 1)))) =
        varB (p n) * (p (n + 1) / (1 - p n)) ^ 2 := by unfold varB; field_simp
    calc varB (p (n + 1)) * ((∏ h ∈ range n, p h * p (h + 1) / ((1 - p h) * (1 - p (h + 1)))) *
          (p n * p (n + 1) / ((1 - p n) * (1 - p (n + 1)))))
        = (varB (p (n + 1)) * (p n * p (n + 1) / ((1 - p n) * (1 - p (n + 1))))) *
            (∏ h ∈ range n, p h * p (h + 1) / ((1 - p h) * (1 - p (h + 1)))) := by ring
      _ = (p (n + 1) / (1 - p n)) ^ 2 *
            (varB (p n) * ∏ h ∈ range n, p h * p (h + 1) / ((1 - p h) * (1 - p (h + 1)))) := by
          rw [hstep]; ring
      _ = varB (p 0) * ((∏ h ∈ range n, (p (h + 1) / (1 - p h)) ^ 2) *
            (p (n + 1) / (1 - p n)) ^ 2) := by rw [ih]; ring

private lemma pm_s10 (m : ℕ) (p : ℕ → ℝ) (hp : ∀ k ≤ m, 0 < p k ∧ p k < 1) :
    varB (p 0) * ∏ h ∈ range m, (p (h + 1) / (1 - p h)) =
      Real.sqrt (varB (p 0) * varB (p m)) * ∏ h ∈ range m, kFac (p h) (p (h + 1)) := by
  have hpos : ∀ k ≤ m, 0 < p k ∧ 0 < 1 - p k := fun k hk => ⟨(hp k hk).1, by linarith [(hp k hk).2]⟩
  have hV : ∀ k ≤ m, 0 < varB (p k) := fun k hk => mul_pos (hpos k hk).1 (hpos k hk).2
  have hL : 0 ≤ varB (p 0) * ∏ h ∈ range m, (p (h + 1) / (1 - p h)) :=
    mul_nonneg (hV 0 (Nat.zero_le _)).le (prod_nonneg fun h hh =>
      div_nonneg (hpos (h + 1) (by have := mem_range.1 hh; omega)).1.le
        (hpos h (by have := mem_range.1 hh; omega)).2.le)
  have hR : 0 ≤ Real.sqrt (varB (p 0) * varB (p m)) * ∏ h ∈ range m, kFac (p h) (p (h + 1)) :=
    mul_nonneg (Real.sqrt_nonneg _) (prod_nonneg fun _ _ => Real.sqrt_nonneg _)
  have hq : ∀ h ∈ range m, 0 ≤ p h * p (h + 1) / ((1 - p h) * (1 - p (h + 1))) := fun h hh =>
    div_nonneg (mul_nonneg (hpos h (by have := mem_range.1 hh; omega)).1.le
        (hpos (h + 1) (by have := mem_range.1 hh; omega)).1.le)
      (mul_nonneg (hpos h (by have := mem_range.1 hh; omega)).2.le
        (hpos (h + 1) (by have := mem_range.1 hh; omega)).2.le)
  have hsqR : (Real.sqrt (varB (p 0) * varB (p m)) * ∏ h ∈ range m, kFac (p h) (p (h + 1))) ^ 2 =
      varB (p 0) * (varB (p m) *
        ∏ h ∈ range m, (p h * p (h + 1) / ((1 - p h) * (1 - p (h + 1))))) := by
    rw [mul_pow, Real.sq_sqrt (mul_nonneg (hV 0 (Nat.zero_le _)).le (hV m le_rfl).le), ← prod_pow]
    rw [show ∏ h ∈ range m, kFac (p h) (p (h + 1)) ^ 2 =
        ∏ h ∈ range m, (p h * p (h + 1) / ((1 - p h) * (1 - p (h + 1)))) from
      prod_congr rfl fun h hh => by rw [kFac, Real.sq_sqrt (hq h hh)]]
    ring
  have hsqL : (varB (p 0) * ∏ h ∈ range m, (p (h + 1) / (1 - p h))) ^ 2 =
      varB (p 0) * (varB (p 0) * ∏ h ∈ range m, (p (h + 1) / (1 - p h)) ^ 2) := by
    rw [mul_pow, prod_pow]; ring
  exact (sq_eq_sq₀ hL hR).1 (by rw [hsqL, hsqR, pm_s10_sq m p hp m le_rfl])

/-- Any nonempty `Nodup` `H`-chain with vertices in `T` is a nonbacktracking walk of `H[T]`. -/
private lemma pm_isNBW_of_nodup_chain {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V}
    [DecidableRel H.Adj] {T : Finset V} :
    ∀ (c : List V), c ≠ [] → c.Nodup → c.IsChain H.Adj → (∀ v ∈ c, v ∈ T) →
      CritFPTAS.IntersectionBound.IsNBW (SCClkRows.restr H T) c
  | [], hne, _, _, _ => absurd rfl hne
  | [_], _, _, _, _ => trivial
  | [a, b], _, _, hch, hT => by
    simp only [CritFPTAS.IntersectionBound.IsNBW, SCClkRows.restr]
    exact ⟨(List.isChain_cons_cons.1 hch).1, hT a (by simp), hT b (by simp)⟩
  | a :: b :: c :: rest, _, hnd, hch, hT => by
    simp only [CritFPTAS.IntersectionBound.IsNBW]
    obtain ⟨habH, htail_ch⟩ := List.isChain_cons_cons.1 hch
    have hab : (SCClkRows.restr H T).Adj a b := ⟨habH, hT a (by simp), hT b (by simp)⟩
    have hac : a ≠ c := by
      intro h; subst h
      exact (List.nodup_cons.1 hnd).1 (by simp)
    have htail := pm_isNBW_of_nodup_chain (b :: c :: rest) (List.cons_ne_nil _ _)
      (List.nodup_cons.1 hnd).2 htail_ch
      (fun v hv => hT v (List.mem_cons_of_mem a hv))
    exact ⟨hab, hac, htail⟩

private lemma pm_mem_nbw_of_nodup_chain {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V}
    [DecidableRel H.Adj] {T : Finset V} {l : ℕ} {c : List V} (hlen : c.length = l + 1)
    (hnd : c.Nodup) (hch : c.IsChain H.Adj) (hT : ∀ v ∈ c, v ∈ T) :
    c ∈ SCGen.nbw (SCClkRows.restr H T) l := by
  classical
  have hne : c ≠ [] := by intro h; rw [h] at hlen; simp at hlen
  unfold SCGen.nbw
  rw [mem_filter, mem_image]
  refine ⟨⟨fun i : Fin (l + 1) => c[i.1]'(by omega), mem_univ _, ?_⟩,
    pm_isNBW_of_nodup_chain c hne hnd hch hT⟩
  apply List.ext_getElem (by simp [hlen])
  intro i hi1 hi2
  rw [List.getElem_ofFn]

/-- Geometric sum bound `∑_{k ∈ range N} r^k ≤ 1 / (1 - r)` for `0 ≤ r < 1`. -/
private lemma pm_geom_range_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    ∑ k ∈ range N, r ^ k ≤ 1 / (1 - r) := by
  rw [geom_sum_eq hr1.ne]
  have h1 : 0 < 1 - r := by linarith
  have h2 : 0 ≤ r ^ N := pow_nonneg hr0 N
  have h3 : r - 1 ≠ 0 := by linarith
  rw [show (r ^ N - 1) / (r - 1) = (1 - r ^ N) / (1 - r) by field_simp; ring]
  exact div_le_div_of_nonneg_right (by linarith) h1.le

end alg

/-! ## Section 2: Forest geometry, chain shape, uniqueness, and cut-edge distance -/

section forest_geo

variable {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V} {X : Finset V}
  {par : V → Option V}

private lemma pm_par_some (hpar : IsBFSForest H X par) {x y : V} (h : par x = some y) :
    Rooted H X x ∧ x ∉ X ∧ H.Adj x y ∧ depth H X y + 1 = depth H X x := by
  have hx : Rooted H X x ∧ x ∉ X := by
    by_contra hc
    have h' : x ∈ X ∨ ¬ Rooted H X x := by tauto
    rw [(hpar x).2 h'] at h
    cases h
  obtain ⟨y', hy', hadj, hdep⟩ := (hpar x).1 hx
  obtain rfl := Option.some.inj (h.symm.trans hy')
  exact ⟨hx.1, hx.2, hadj, hdep⟩

private lemma pm_treeRoot_of_par (hpar : IsBFSForest H X par) {x y : V} (h : par x = some y) :
    treeRoot H X par x = treeRoot H X par y := by
  obtain ⟨_, _, _, hdep⟩ := pm_par_some hpar h
  unfold treeRoot
  rw [← hdep, Function.iterate_succ_apply]
  simp [h]

private lemma pm_treeRoot_of_forestAdj (hpar : IsBFSForest H X par) {x y : V}
    (h : (forestG H par).Adj x y) : treeRoot H X par x = treeRoot H X par y := by
  rcases h.2 with hp | hp
  · exact pm_treeRoot_of_par hpar hp
  · exact (pm_treeRoot_of_par hpar hp).symm

private lemma pm_treeRoot_of_mem_X (_hpar : IsBFSForest H X par) {i : V} (hi : i ∈ X) :
    treeRoot H X par i = i := by
  simp [treeRoot, a7_unus_depth_of_mem hi]

private lemma pm_depth_adj_le {x y : V} (hxy : H.Adj x y) (hx : Rooted H X x) :
    depth H X y ≤ depth H X x + 1 ∧ depth H X x ≤ depth H X y + 1 := by
  have hy : Rooted H X y := a7_unus_rooted_of_adj hx hxy.symm
  have h1 := geo_space_depth_le_walk_add hx (Walk.cons hxy.symm Walk.nil)
  have h2 := geo_space_depth_le_walk_add hy (Walk.cons hxy Walk.nil)
  simp only [Walk.length_cons, Walk.length_nil] at h1 h2
  omega

private lemma pm_forestAdj_of_not_chord {x y : V} (hxy : H.Adj x y) (hx : Rooted H X x)
    (hnc : s(x, y) ∉ chords H X par) : (forestG H par).Adj x y := by
  classical
  refine ⟨hxy, ?_⟩
  by_contra hnot
  apply hnc
  simp only [chords, mem_filter, mem_univ, true_and]
  refine ⟨H.mem_edgeSet.2 hxy, ?_, ?_⟩
  · intro z hz
    rcases Sym2.mem_iff.1 hz with rfl | rfl
    · exact hx
    · exact a7_unus_rooted_of_adj hx hxy.symm
  · rintro ⟨a, b, hab, hpa⟩
    rcases Sym2.eq_iff.1 hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hnot (Or.inl hpa)
    · exact hnot (Or.inr hpa)

/-- A vertex outside `D = crowdSet L` belongs to at most one chord. -/
private lemma pm_chord_unique_of_not_crowd {L : ℕ} {z : V}
    (hz : z ∉ crowdSet H X par L) {e f : Sym2 V} (he : e ∈ chords H X par)
    (hf : f ∈ chords H X par) (hze : z ∈ e) (hzf : z ∈ f) : e = f := by
  classical
  by_contra hne
  apply hz
  simp only [crowdSet, mem_filter, mem_univ, true_and]
  exact ⟨e, he, ⟨f, hf, Ne.symm hne, z, hze, z, hzf, Walk.nil, Nat.zero_le L⟩, hze⟩

/-- Distinct chords whose endpoint avoids `crowdSet L` are at distance `> L`. -/
private lemma pm_chord_dist_gt_L {L : ℕ} {e f : Sym2 V} (he : e ∈ chords H X par)
    (hf : f ∈ chords H X par) (hne : e ≠ f) {a b : V} (ha : a ∈ e) (hb : b ∈ f)
    (haD : a ∉ crowdSet H X par L) (p : H.Walk a b) : L < p.length := by
  classical
  by_contra hle
  push Not at hle
  apply haD
  simp only [crowdSet, mem_filter, mem_univ, true_and]
  exact ⟨e, he, ⟨f, hf, Ne.symm hne, a, ha, b, hb, p, hle⟩, ha⟩

/-- Build a walk in `H` from a nonempty `H.Adj`-chain. -/
private lemma pm_walk_of_chain : ∀ (L : List V) (a b : V), L.IsChain H.Adj →
    L.head? = some a → L.getLast? = some b → ∃ p : H.Walk a b, p.length = L.length - 1
  | [], _, _, _, hh, _ => by simp at hh
  | [x], a, b, _, hh, hl => by
    simp only [List.head?_cons, Option.some.injEq] at hh
    simp only [List.getLast?_singleton, Option.some.injEq] at hl
    subst hh; subst hl; exact ⟨Walk.nil, rfl⟩
  | x :: y :: rest, a, b, hch, hh, hl => by
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    obtain ⟨hxy, hch'⟩ := List.isChain_cons_cons.1 hch
    have hl' : (y :: rest).getLast? = some b := by simpa using hl
    obtain ⟨p, hp⟩ := pm_walk_of_chain (y :: rest) y b hch' rfl hl'
    refine ⟨Walk.cons hxy p, ?_⟩
    simp [hp]

/-- Down-direction persistence along a `Nodup` chain in `forestG`. -/
private lemma pm_forest_down_persist (_hpar : IsBFSForest H X par) :
    ∀ (L : List V), L.Nodup → L.IsChain (forestG H par).Adj →
      ∀ k₀ (hk₀ : k₀ + 1 < L.length), par L[k₀ + 1] = some L[k₀] →
        ∀ k (hk : k + 1 < L.length), k₀ ≤ k → par L[k + 1] = some L[k] := by
  intro L hnd hch k₀ hk₀ hbase k hk hle
  induction k, hle using Nat.le_induction with
  | base => exact hbase
  | succ k hle ih =>
    have hprev := ih (by omega)
    have hadj : (forestG H par).Adj L[k + 1] L[k + 2] := List.isChain_iff_getElem.1 hch (k + 1) hk
    rcases hadj.2 with hup | hdn
    · exfalso
      have heq : L[k + 2] = L[k] := Option.some.inj (hup.symm.trans hprev)
      have hfin : (⟨k + 2, hk⟩ : Fin L.length) = ⟨k, by omega⟩ :=
        List.nodup_iff_injective_getElem.1 hnd heq
      have : k + 2 = k := congrArg Fin.val hfin
      omega
    · exact hdn

/-- Up-then-down shape of a nonempty `Nodup` chain `L` in `forestG` whose vertices are rooted. -/
private lemma pm_forest_chain_shape (hpar : IsBFSForest H X par)
    {L : List V} (hne : L ≠ []) (hnd : L.Nodup) (hch : L.IsChain (forestG H par).Adj)
    (hroot : ∀ v ∈ L, Rooted H X v) :
    ∃ k₀ : ℕ, ∃ hk₀ : k₀ < L.length,
      (∀ k (hk : k < k₀), par L[k] = some L[k + 1]) ∧
      (∀ k (hk : k + 1 < L.length), k₀ ≤ k → par L[k + 1] = some L[k]) ∧
      (∀ k (hk : k < L.length),
        depth H X L[k] = depth H X L[k₀] + (if k ≤ k₀ then k₀ - k else k - k₀) ∧
        armAt H X par L[k] (if k ≤ k₀ then k₀ - k else k - k₀) = L[k₀]) := by
  have hlen : 0 < L.length := List.length_pos_of_ne_nil hne
  classical
  let S := (range (L.length - 1)).filter (fun k =>
    ∃ hk : k + 1 < L.length, par L[k + 1] = some L[k])
  let k₀ : ℕ := if hS : S.Nonempty then S.min' hS else L.length - 1
  have hk₀ : k₀ < L.length := by
    dsimp only [k₀]
    split_ifs with hS
    · have := mem_range.1 (mem_filter.1 (min'_mem S hS)).1; omega
    · omega
  have hup : ∀ k (hk : k < k₀), par L[k] = some L[k + 1] := by
    intro k hk
    have hk1 : k + 1 < L.length := by omega
    have hadj : (forestG H par).Adj L[k] L[k + 1] := List.isChain_iff_getElem.1 hch k hk1
    rcases hadj.2 with hp | hdn
    · exact hp
    · exfalso
      have hkS : k ∈ S := mem_filter.2 ⟨mem_range.2 (by omega), hk1, hdn⟩
      have hneS : S.Nonempty := ⟨k, hkS⟩
      have hle : k₀ ≤ k := by
        dsimp only [k₀]; rw [dif_pos hneS]; exact min'_le S k hkS
      omega
  have hdn : ∀ k (hk : k + 1 < L.length), k₀ ≤ k → par L[k + 1] = some L[k] := by
    intro k hk hle
    by_cases hS : S.Nonempty
    · have hk0S : k₀ ∈ S := by dsimp only [k₀]; rw [dif_pos hS]; exact min'_mem S hS
      obtain ⟨hk01, hbase⟩ := (mem_filter.1 hk0S).2
      exact pm_forest_down_persist hpar L hnd hch k₀ hk01 hbase k hk hle
    · exfalso
      have : k₀ = L.length - 1 := by dsimp only [k₀]; rw [dif_neg hS]
      omega
  have hleft : ∀ d_off : ℕ, d_off ≤ k₀ →
      depth H X (L[k₀ - d_off]'(by omega)) = depth H X L[k₀] + d_off ∧
      armAt H X par (L[k₀ - d_off]'(by omega)) d_off = L[k₀] := by
    intro d_off
    induction d_off with
    | zero => intro _; simp [armAt]
    | succ d_off ih =>
      intro hdo
      obtain ⟨hdep, harm⟩ := ih (by omega)
      have hlt : k₀ - (d_off + 1) < k₀ := by omega
      have hp := hup (k₀ - (d_off + 1)) hlt
      have hidx : k₀ - (d_off + 1) + 1 = k₀ - d_off := by omega
      simp only [hidx] at hp
      obtain ⟨hr, _, _, hdep'⟩ := pm_par_some hpar hp
      have hdep_eq : depth H X (L[k₀ - d_off]'(by omega)) = depth H X L[k₀] + d_off := hdep
      have hdep_new : depth H X (L[k₀ - (d_off + 1)]'(by omega)) = depth H X L[k₀] + (d_off + 1) := by
        omega
      refine ⟨hdep_new, ?_⟩
      have hspec1 := (geo_space_arm_spec hpar hr (d_off + 1) (by omega)).1
      have hspec0 := (geo_space_arm_spec hpar (hroot _ (List.getElem_mem (show k₀ - d_off < L.length by omega))) d_off (by omega)).1
      rw [hspec1, Function.iterate_succ_apply, hp]
      simp only [Option.getD_some]
      rw [← hspec0, harm]
  have hright : ∀ d_off : ℕ, ∀ hdo : k₀ + d_off < L.length,
      depth H X L[k₀ + d_off] = depth H X L[k₀] + d_off ∧
      armAt H X par L[k₀ + d_off] d_off = L[k₀] := by
    intro d_off
    induction d_off with
    | zero => intro _; simp [armAt]
    | succ d_off ih =>
      intro hdo
      obtain ⟨hdep, harm⟩ := ih (by omega)
      have hp := hdn (k₀ + d_off) (by omega) (by omega)
      have hidx_r : k₀ + d_off + 1 = k₀ + (d_off + 1) := by omega
      simp only [hidx_r] at hp
      obtain ⟨hr, _, _, hdep'⟩ := pm_par_some hpar hp
      have hdep_new : depth H X L[k₀ + (d_off + 1)] = depth H X L[k₀] + (d_off + 1) := by omega
      refine ⟨hdep_new, ?_⟩
      have hspec1 := (geo_space_arm_spec hpar hr (d_off + 1) (by omega)).1
      have hspec0 := (geo_space_arm_spec hpar (hroot _ (List.getElem_mem (show k₀ + d_off < L.length by omega))) d_off (by omega)).1
      rw [hspec1, Function.iterate_succ_apply, hp]
      simp only [Option.getD_some]
      rw [← hspec0, harm]
  refine ⟨k₀, hk₀, hup, hdn, fun k hk => ?_⟩
  split_ifs with hle
  · have := hleft (k₀ - k) (by omega)
    have hidx : k₀ - (k₀ - k) = k := by omega
    simpa [hidx] using this
  · have := hright (k - k₀) (by omega)
    have hidx : k₀ + (k - k₀) = k := by omega
    simpa [hidx] using this

/-- On a `Nodup` rooted forest chain, each depth occurs at most twice. -/
private lemma pm_forest_chain_depth_card_le_two (hpar : IsBFSForest H X par)
    {L : List V} (hne : L ≠ []) (hnd : L.Nodup) (hch : L.IsChain (forestG H par).Adj)
    (hroot : ∀ v ∈ L, Rooted H X v) (r : ℕ) :
    (L.toFinset.filter (fun v => depth H X v = r)).card ≤ 2 := by
  obtain ⟨k₀, hk₀, _, _, hshape⟩ := pm_forest_chain_shape hpar hne hnd hch hroot
  set d₀ := depth H X L[k₀]
  by_cases hr : r < d₀
  · have hemp : L.toFinset.filter (fun v => depth H X v = r) = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro v hv
      rw [mem_filter, List.mem_toFinset] at hv
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hv.1
      have := (hshape k hk).1
      omega
    rw [hemp]; simp
  · push Not at hr
    set s := r - d₀
    let A : Finset V := if h1 : s ≤ k₀ then {L[k₀ - s]'(by omega)} else ∅
    let B : Finset V := if h2 : k₀ + s < L.length then {L[k₀ + s]} else ∅
    have hsub : L.toFinset.filter (fun v => depth H X v = r) ⊆ A ∪ B := by
      intro v hv
      rw [mem_filter, List.mem_toFinset] at hv
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hv.1
      have hdep := (hshape k hk).1
      rw [mem_union]
      by_cases hle : k ≤ k₀
      · rw [if_pos hle] at hdep
        left
        have hs : s ≤ k₀ := by omega
        simp only [A, dif_pos hs, mem_singleton]
        congr 1; omega
      · rw [if_neg hle] at hdep
        right
        have hs : k₀ + s < L.length := by omega
        simp only [B, dif_pos hs, mem_singleton]
        congr 1; omega
    have hA : A.card ≤ 1 := by dsimp only [A]; split_ifs <;> simp
    have hB : B.card ≤ 1 := by dsimp only [B]; split_ifs <;> simp
    calc (L.toFinset.filter (fun v => depth H X v = r)).card
        ≤ (A ∪ B).card := card_le_card hsub
      _ ≤ A.card + B.card := card_union_le A B
      _ ≤ 1 + 1 := add_le_add hA hB
      _ = 2 := rfl

/-- `armAt` composes additively: `armAt (armAt x a) b = armAt x (a + b)` for `a + b ≤ r(x)`. -/
private lemma pm_armAt_add (hpar : IsBFSForest H X par) {x : V} (hx : Rooted H X x)
    {a b : ℕ} (hab : a + b ≤ depth H X x) :
    armAt H X par (armAt H X par x a) b = armAt H X par x (a + b) := by
  obtain ⟨e1, hr1, hd1⟩ := geo_space_arm_spec hpar hx a (by omega)
  obtain ⟨e2, _, _⟩ := geo_space_arm_spec hpar hr1 b (by omega)
  obtain ⟨e3, _, _⟩ := geo_space_arm_spec hpar hx (a + b) hab
  rw [e2, e1, e3, ← Function.iterate_add_apply, add_comm]

/-- Helper for `pm_forest_chain_unique`: left and right `armAt` descriptions of a forest chain. -/
private lemma pm_forest_arm_left (hpar : IsBFSForest H X par)
    {L : List V} (hne : L ≠ []) (k₀ : ℕ) (hk₀ : k₀ < L.length)
    (hup : ∀ k (hk : k < k₀), par L[k] = some L[k + 1])
    (hr0 : Rooted H X (L[0]'(List.length_pos_of_ne_nil hne)))
    (hdep0 : depth H X (L[0]'(List.length_pos_of_ne_nil hne)) = depth H X L[k₀] + k₀) :
    ∀ k (hk : k ≤ k₀), L[k]'(by omega) = armAt H X par (L[0]'(List.length_pos_of_ne_nil hne)) k := by
  intro k
  induction k with
  | zero => intro _; simp [armAt]
  | succ k ih =>
    intro hk
    have hk' : k < k₀ := by omega
    have hprev := ih (by omega)
    have hspec1 := (geo_space_arm_spec hpar hr0 (k + 1) (by omega)).1
    have hspec0 := (geo_space_arm_spec hpar hr0 k (by omega)).1
    rw [hspec1, Function.iterate_succ_apply', ← hspec0, ← hprev, hup k hk']; rfl

private lemma pm_forest_arm_right (hpar : IsBFSForest H X par)
    {L : List V} (hne : L ≠ []) (k₀ : ℕ) (hk₀ : k₀ < L.length)
    (hdn : ∀ k (hk : k + 1 < L.length), k₀ ≤ k → par L[k + 1] = some L[k])
    (hrl : Rooted H X (L[L.length - 1]'(by have := List.length_pos_of_ne_nil hne; omega)))
    (hdepl : depth H X (L[L.length - 1]'(by have := List.length_pos_of_ne_nil hne; omega)) =
      depth H X L[k₀] + (L.length - 1 - k₀)) :
    ∀ j (_hj : j ≤ L.length - 1 - k₀),
      L[L.length - 1 - j]'(by omega) =
        armAt H X par (L[L.length - 1]'(by have := List.length_pos_of_ne_nil hne; omega)) j := by
  intro j
  induction j with
  | zero => intro _; simp [armAt]
  | succ j ih =>
    intro hj
    have hprev := ih (by omega)
    have hspec1 := (geo_space_arm_spec hpar hrl (j + 1) (by omega)).1
    have hspec0 := (geo_space_arm_spec hpar hrl j (by omega)).1
    have hp := hdn (L.length - 1 - (j + 1)) (by omega) (by omega)
    have hidx : L.length - 1 - (j + 1) + 1 = L.length - 1 - j := by omega
    simp only [hidx] at hp
    rw [hspec1, Function.iterate_succ_apply', ← hspec0, ← hprev, hp]; rfl

/-- Uniqueness of simple paths in `forestG` between rooted vertices. -/
private lemma pm_forest_chain_unique (hpar : IsBFSForest H X par)
    {L₁ L₂ : List V} (hne₁ : L₁ ≠ []) (hne₂ : L₂ ≠ [])
    (hnd₁ : L₁.Nodup) (hnd₂ : L₂.Nodup)
    (hch₁ : L₁.IsChain (forestG H par).Adj) (hch₂ : L₂.IsChain (forestG H par).Adj)
    (hroot₁ : ∀ v ∈ L₁, Rooted H X v) (hroot₂ : ∀ v ∈ L₂, Rooted H X v)
    (hhead : L₁.head? = L₂.head?) (hlast : L₁.getLast? = L₂.getLast?) :
    L₁ = L₂ := by
  have hl1 : 0 < L₁.length := List.length_pos_of_ne_nil hne₁
  have hl2 : 0 < L₂.length := List.length_pos_of_ne_nil hne₂
  have hu : L₁[0] = L₂[0] := by
    cases L₁ with | nil => exact absurd rfl hne₁ | cons a _ =>
    cases L₂ with | nil => exact absurd rfl hne₂ | cons b _ =>
      simpa using hhead
  have hw : L₁[L₁.length - 1] = L₂[L₂.length - 1] := by
    rw [List.getLast?_eq_getElem?, List.getLast?_eq_getElem?,
      List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at hlast
    exact Option.some.inj hlast
  have hru₁ : Rooted H X L₁[0] := hroot₁ _ (List.getElem_mem _)
  have hrw₁ : Rooted H X L₁[L₁.length - 1] := hroot₁ _ (List.getElem_mem _)
  have hru₂ : Rooted H X L₂[0] := hroot₂ _ (List.getElem_mem _)
  have hrw₂ : Rooted H X L₂[L₂.length - 1] := hroot₂ _ (List.getElem_mem _)
  obtain ⟨k₁, hk₁, hup₁, hdn₁, hsh₁⟩ := pm_forest_chain_shape hpar hne₁ hnd₁ hch₁ hroot₁
  obtain ⟨k₂, hk₂, hup₂, hdn₂, hsh₂⟩ := pm_forest_chain_shape hpar hne₂ hnd₂ hch₂ hroot₂
  have hd0₁ : depth H X L₁[0] = depth H X L₁[k₁] + k₁ := by
    have := (hsh₁ 0 hl1).1; simpa using this
  have hd0₂ : depth H X L₂[0] = depth H X L₂[k₂] + k₂ := by
    have := (hsh₂ 0 hl2).1; simpa using this
  have hdl₁ : depth H X L₁[L₁.length - 1] = depth H X L₁[k₁] + (L₁.length - 1 - k₁) := by
    have := (hsh₁ (L₁.length - 1) (by omega)).1
    split_ifs at this with h
    · have : k₁ = L₁.length - 1 := by omega
      simp [this]
    · exact this
  have hdl₂ : depth H X L₂[L₂.length - 1] = depth H X L₂[k₂] + (L₂.length - 1 - k₂) := by
    have := (hsh₂ (L₂.length - 1) (by omega)).1
    split_ifs at this with h
    · have : k₂ = L₂.length - 1 := by omega
      simp [this]
    · exact this
  have hlt_contra : ∀ (A B : List V) (hneA : A ≠ []) (hneB : B ≠ [])
      (hndA : A.Nodup) (kA : ℕ) (hkA : kA < A.length) (kB : ℕ) (hkB : kB < B.length)
      (hupA : ∀ k (hk : k < kA), par A[k] = some A[k + 1])
      (hdnA : ∀ k (hk : k + 1 < A.length), kA ≤ k → par A[k + 1] = some A[k])
      (hshA : ∀ k (hk : k < A.length),
        depth H X A[k] = depth H X A[kA] + (if k ≤ kA then kA - k else k - kA) ∧
        armAt H X par A[k] (if k ≤ kA then kA - k else k - kA) = A[kA])
      (hshB : ∀ k (hk : k < B.length),
        depth H X B[k] = depth H X B[kB] + (if k ≤ kB then kB - k else k - kB) ∧
        armAt H X par B[k] (if k ≤ kB then kB - k else k - kB) = B[kB])
      (h0 : A[0]'(List.length_pos_of_ne_nil hneA) = B[0]'(List.length_pos_of_ne_nil hneB))
      (hl : A[A.length - 1]'(by have := List.length_pos_of_ne_nil hneA; omega) =
            B[B.length - 1]'(by have := List.length_pos_of_ne_nil hneB; omega))
      (hr0 : Rooted H X (A[0]'(List.length_pos_of_ne_nil hneA)))
      (hrl : Rooted H X (A[A.length - 1]'(by have := List.length_pos_of_ne_nil hneA; omega))),
      depth H X A[kA] < depth H X B[kB] → False := by
    intro A B hneA hneB hndA kA hkA kB hkB hupA hdnA hshA hshB h0 hl hr0 hrl hlt
    have hlA := List.length_pos_of_ne_nil hneA
    have hlB := List.length_pos_of_ne_nil hneB
    have hd0A : depth H X A[0] = depth H X A[kA] + kA := by
      have := (hshA 0 hlA).1; simpa using this
    have hd0B : depth H X A[0] = depth H X B[kB] + kB := by
      have := (hshB 0 hlB).1; rw [← h0] at this; simpa using this
    have hdlA : depth H X A[A.length - 1] = depth H X A[kA] + (A.length - 1 - kA) := by
      have := (hshA (A.length - 1) (by omega)).1
      split_ifs at this with h
      · have : kA = A.length - 1 := by omega
        simp [this]
      · exact this
    have hdlB : depth H X A[A.length - 1] = depth H X B[kB] + (B.length - 1 - kB) := by
      have := (hshB (B.length - 1) (by omega)).1
      rw [← hl] at this
      split_ifs at this with h
      · have : kB = B.length - 1 := by omega
        simp [hl, this]
      · exact this
    have ha0B : armAt H X par A[0] kB = B[kB] := by
      have := (hshB 0 hlB).2; rw [← h0] at this; simpa using this
    have halB : armAt H X par A[A.length - 1] (B.length - 1 - kB) = B[kB] := by
      have := (hshB (B.length - 1) (by omega)).2
      rw [← hl] at this
      split_ifs at this with h
      · have : kB = B.length - 1 := by omega
        simp [this, hl, armAt]
      · exact this
    have hkA_pos : 0 < kA := by omega
    have hkA_lt : kA + 1 < A.length := by omega
    set gap := depth H X B[kB] - depth H X A[kA] - 1
    have h1 : A[kA - 1] = armAt H X par B[kB] gap := by
      rw [pm_forest_arm_left hpar hneA kA hkA hupA hr0 hd0A (kA - 1) (by omega)]
      rw [show kA - 1 = kB + gap by omega, ← pm_armAt_add hpar hr0 (by omega), ha0B]
    have h2 : A[kA + 1] = armAt H X par B[kB] gap := by
      have := pm_forest_arm_right hpar hneA kA hkA hdnA hrl hdlA (A.length - 1 - (kA + 1)) (by omega)
      have hidx : A.length - 1 - (A.length - 1 - (kA + 1)) = kA + 1 := by omega
      simp only [hidx] at this
      rw [this, show A.length - 1 - (kA + 1) = (B.length - 1 - kB) + gap by omega,
        ← pm_armAt_add hpar hrl (by omega), halB]
    have heq : A[kA - 1] = A[kA + 1] := h1.trans h2.symm
    have hfin : (⟨kA - 1, by omega⟩ : Fin A.length) = ⟨kA + 1, hkA_lt⟩ :=
      List.nodup_iff_injective_getElem.1 hndA heq
    have : kA - 1 = kA + 1 := congrArg Fin.val hfin
    omega
  have hdeq : depth H X L₁[k₁] = depth H X L₂[k₂] := by
    rcases lt_trichotomy (depth H X L₁[k₁]) (depth H X L₂[k₂]) with h | h | h
    · exact absurd h (hlt_contra L₁ L₂ hne₁ hne₂ hnd₁ k₁ hk₁ k₂ hk₂ hup₁ hdn₁ hsh₁ hsh₂ hu hw hru₁ hrw₁)
    · exact h
    · exact absurd h (hlt_contra L₂ L₁ hne₂ hne₁ hnd₂ k₂ hk₂ k₁ hk₁ hup₂ hdn₂ hsh₂ hsh₁
        hu.symm hw.symm hru₂ hrw₂)
  have hk_eq : k₁ = k₂ := by
    have : depth H X L₁[0] = depth H X L₂[0] := congrArg (depth H X) hu
    omega
  have hlen_eq : L₁.length = L₂.length := by
    have : depth H X L₁[L₁.length - 1] = depth H X L₂[L₂.length - 1] := congrArg (depth H X) hw
    omega
  apply List.ext_getElem hlen_eq
  intro k hk1' hk2'
  by_cases hle : k ≤ k₁
  · rw [pm_forest_arm_left hpar hne₁ k₁ hk₁ hup₁ hru₁ hd0₁ k hle,
      pm_forest_arm_left hpar hne₂ k₂ hk₂ hup₂ hru₂ hd0₂ k (by omega), hu]
  · have h1 := pm_forest_arm_right hpar hne₁ k₁ hk₁ hdn₁ hrw₁ hdl₁ (L₁.length - 1 - k) (by omega)
    have h2 := pm_forest_arm_right hpar hne₂ k₂ hk₂ hdn₂ hrw₂ hdl₂ (L₂.length - 1 - k) (by omega)
    have hi1 : L₁.length - 1 - (L₁.length - 1 - k) = k := by omega
    have hi2 : L₂.length - 1 - (L₂.length - 1 - k) = k := by omega
    simp only [hi1] at h1; simp only [hi2] at h2
    rw [h1, h2, hw, hlen_eq]

/-- Acyclicity of `forestG` on rooted vertices. -/
private lemma pm_forest_no_cycle (hpar : IsBFSForest H X par)
    {L : List V} (hnd : L.Nodup) (hch : L.IsChain (forestG H par).Adj) (hlen : 3 ≤ L.length)
    (hroot : ∀ v ∈ L, Rooted H X v) :
    ¬ (forestG H par).Adj (L[L.length - 1]'(by omega)) (L[0]'(by omega)) := by
  intro hadj
  have hne : L ≠ [] := by intro h; rw [h] at hlen; simp at hlen
  have hne0 : L[0]'(by omega) ≠ L[L.length - 1]'(by omega) := (forestG H par).ne_of_adj hadj.symm
  let L₂ : List V := [L[0]'(by omega), L[L.length - 1]'(by omega)]
  have hnd₂ : L₂.Nodup := by simp [L₂, hne0]
  have hch₂ : L₂.IsChain (forestG H par).Adj := by
    simp only [L₂, List.isChain_cons_cons, List.isChain_singleton, and_true]; exact hadj.symm
  have hroot₂ : ∀ v ∈ L₂, Rooted H X v := by
    intro v hv; simp only [L₂, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl <;> exact hroot _ (List.getElem_mem _)
  have hhead : L.head? = L₂.head? := by
    cases L with | nil => exact absurd rfl hne | cons a _ => simp [L₂]
  have hlast : L.getLast? = L₂.getLast? := by
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]; simp [L₂]
  have heq := pm_forest_chain_unique hpar hne (by simp [L₂]) hnd hnd₂ hch hch₂ hroot hroot₂ hhead hlast
  have : L.length = L₂.length := congrArg List.length heq
  simp [L₂] at this; omega

/-- A simple path in `forestG` starting at a root `i ∈ X` is the reversed arm of its endpoint `x`. -/
private lemma pm_forest_from_root_arm (hpar : IsBFSForest H X par)
    {L : List V} (hnd : L.Nodup) (hch : L.IsChain (forestG H par).Adj)
    {i x : V} (hi : i ∈ X) (hhead : L.head? = some i) (hlast : L.getLast? = some x) :
    Rooted H X x ∧ depth H X x = L.length - 1 ∧ treeRoot H X par x = i ∧
      ∀ k (hk : k < L.length), L[k] = armAt H X par x (L.length - 1 - k) := by
  have hne : L ≠ [] := by intro h; rw [h] at hhead; simp at hhead
  have hlen : 0 < L.length := List.length_pos_of_ne_nil hne
  have hL0 : L[0] = i := by
    cases L with | nil => exact absurd rfl hne | cons a _ => simpa using hhead
  have hLast : L[L.length - 1] = x := by
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hlast
    exact Option.some.inj hlast
  have hdn : ∀ k (hk : k + 1 < L.length), par L[k + 1] = some L[k] := by
    cases L with
    | nil => exact absurd rfl hne
    | cons a rest =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      cases rest with
      | nil => intro k hk; simp at hk
      | cons b rest' =>
        have hadj : (forestG H par).Adj a b := (List.isChain_cons_cons.1 hch).1
        have hba : par b = some a := by
          rcases hadj.2 with hup | hdn
          · exfalso; rw [(hpar a).2 (Or.inl hi)] at hup; cases hup
          · exact hdn
        exact fun k hk => pm_forest_down_persist hpar (a :: b :: rest') hnd hch 0 (by simp) hba k hk (Nat.zero_le k)
  have hprop : ∀ k (hk : k < L.length),
      Rooted H X L[k] ∧ depth H X L[k] = k ∧ treeRoot H X par L[k] = i := by
    intro k
    induction k with
    | zero =>
      intro hk; rw [hL0]
      exact ⟨⟨i, hi, Reachable.refl i⟩, a7_unus_depth_of_mem hi, pm_treeRoot_of_mem_X hpar hi⟩
    | succ k ih =>
      intro hk
      obtain ⟨_, hdk, htk⟩ := ih (by omega)
      have hp := hdn k hk
      obtain ⟨hr', _, _, hdep'⟩ := pm_par_some hpar hp
      refine ⟨hr', by omega, ?_⟩
      rw [pm_treeRoot_of_par hpar hp, htk]
  obtain ⟨hrx, hdx, htx⟩ := hprop (L.length - 1) (by omega)
  rw [hLast] at hrx hdx htx
  refine ⟨hrx, hdx, htx, ?_⟩
  have harm : ∀ m (hm : m ≤ L.length - 1),
      L[L.length - 1 - m]'(by omega) = armAt H X par x m := by
    intro m
    induction m with
    | zero => intro _; simp [armAt, hLast]
    | succ m ih =>
      intro hm
      have hprev := ih (by omega)
      have hspec1 := (geo_space_arm_spec hpar hrx (m + 1) (by omega)).1
      have hspec0 := (geo_space_arm_spec hpar hrx m (by omega)).1
      rw [hspec1, Function.iterate_succ_apply', ← hspec0, ← hprev]
      have hp := hdn (L.length - 1 - (m + 1)) (by omega)
      have hidx : L.length - 1 - (m + 1) + 1 = L.length - 1 - m := by omega
      simp only [hidx] at hp
      rw [hp]; rfl
  intro k hk
  have := harm (L.length - 1 - k) (by omega)
  have hidx : L.length - 1 - (L.length - 1 - k) = k := by omega
  simpa [hidx] using this

/-- A simple path in `forestG` ending at a root `j ∈ X` is the arm of its start vertex `y`. -/
private lemma pm_forest_to_root_arm (hpar : IsBFSForest H X par)
    {L : List V} (hnd : L.Nodup) (hch : L.IsChain (forestG H par).Adj)
    {y j : V} (hj : j ∈ X) (hhead : L.head? = some y) (hlast : L.getLast? = some j) :
    Rooted H X y ∧ depth H X y = L.length - 1 ∧ treeRoot H X par y = j ∧
      ∀ k (hk : k < L.length), L[k] = armAt H X par y k := by
  have hndR : L.reverse.Nodup := List.nodup_reverse.2 hnd
  have hchR : L.reverse.IsChain (forestG H par).Adj :=
    List.isChain_reverse.2 (hch.imp fun _ _ h => h.symm)
  have hhR : L.reverse.head? = some j := by rw [List.head?_reverse]; exact hlast
  have hlR : L.reverse.getLast? = some y := by rw [List.getLast?_reverse]; exact hhead
  obtain ⟨hry, hdy, hty, harm⟩ := pm_forest_from_root_arm hpar hndR hchR hj hhR hlR
  rw [List.length_reverse] at hdy
  refine ⟨hry, hdy, hty, fun k hk => ?_⟩
  have h1 := harm (L.length - 1 - k) (by rw [List.length_reverse]; omega)
  rw [List.getElem_reverse] at h1
  have hidx1 : L.length - 1 - (L.length - 1 - k) = k := by omega
  have hidx2 : L.reverse.length - 1 - (L.length - 1 - k) = k := by rw [List.length_reverse]; omega
  simpa [hidx1, hidx2] using h1

/-- Ancestor relation in the BFS forest: `pm_IsAnc z u` means `z = armAt u (r(u) - r(z))`. -/
private def pm_IsAnc (H : SimpleGraph V) (X : Finset V) (par : V → Option V) (z u : V) : Prop :=
  Rooted H X u ∧ depth H X z ≤ depth H X u ∧ armAt H X par u (depth H X u - depth H X z) = z

private lemma pm_isAnc_trans (hpar : IsBFSForest H X par) {a b c : V}
    (hab : pm_IsAnc H X par a b) (hbc : pm_IsAnc H X par b c) : pm_IsAnc H X par a c := by
  have h1 := hab.2.1
  have h2 := hbc.2.1
  refine ⟨hbc.1, h1.trans h2, ?_⟩
  have h := pm_armAt_add hpar hbc.1 (a := depth H X c - depth H X b)
    (b := depth H X b - depth H X a) (by omega)
  rw [hbc.2.2, hab.2.2, show depth H X c - depth H X b + (depth H X b - depth H X a) =
    depth H X c - depth H X a by omega] at h
  exact h.symm

private lemma pm_isAnc_of_par_ne (hpar : IsBFSForest H X par) {z u p : V}
    (hp : par u = some p) (hz : pm_IsAnc H X par z u) (hne : z ≠ u) :
    pm_IsAnc H X par z p := by
  obtain ⟨hru, _, hadj, hdep⟩ := pm_par_some hpar hp
  have hrp : Rooted H X p := a7_unus_rooted_of_adj hru hadj.symm
  have hlt : depth H X z < depth H X u := by
    rcases hz.2.1.lt_or_eq with h | h
    · exact h
    · exfalso; apply hne
      have := hz.2.2; rw [h, Nat.sub_self, a7_unus_armAt_zero] at this; exact this.symm
  refine ⟨hrp, by omega, ?_⟩
  have h1 := (geo_space_arm_spec hpar hru (depth H X u - depth H X z) (by omega)).1
  have h2 := (geo_space_arm_spec hpar hrp (depth H X p - depth H X z) (by omega)).1
  have hsub : depth H X u - depth H X z = (depth H X p - depth H X z) + 1 := by omega
  have h3 := hz.2.2
  rw [h1, hsub, Function.iterate_succ_apply, hp] at h3
  simp only [Option.getD_some] at h3
  rw [h2, h3]

private lemma pm_isAnc_of_child (hpar : IsBFSForest H X par) {z u c : V}
    (hp : par c = some u) (hz : pm_IsAnc H X par z u) : pm_IsAnc H X par z c := by
  obtain ⟨hrc, _, _, hdep⟩ := pm_par_some hpar hp
  have huc : pm_IsAnc H X par u c := by
    refine ⟨hrc, by omega, ?_⟩
    have h1 := (geo_space_arm_spec hpar hrc 1 (by omega)).1
    rw [show depth H X c - depth H X u = 1 by omega, h1]
    simp [hp]
  exact pm_isAnc_trans hpar hz huc

/-- Cut-edge property: a chain in `forestG` starting outside `Sub(z)` and ending inside `Sub(z)`
(where `par z = some a`) must visit `a`. -/
private lemma pm_forest_chain_visits_cut (hpar : IsBFSForest H X par) {z a : V}
    (hza : par z = some a) :
    ∀ (L : List V) (u w : V), L.IsChain (forestG H par).Adj →
      L.head? = some u → L.getLast? = some w →
      ¬ pm_IsAnc H X par z u → pm_IsAnc H X par z w → a ∈ L
  | [], _, _, _, hh, _, _, _ => by simp at hh
  | [x], u, w, _, hh, hl, hnu, hnw => by
    simp only [List.head?_cons, Option.some.injEq] at hh
    simp only [List.getLast?_singleton, Option.some.injEq] at hl
    subst hh; subst hl; exact absurd hnw hnu
  | x :: y :: rest, u, w, hch, hh, hl, hnu, hnw => by
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    obtain ⟨hadj, hch'⟩ := List.isChain_cons_cons.1 hch
    by_cases hy : pm_IsAnc H X par z y
    · have hxa : x = a := by
        rcases hadj.2 with hup | hdn
        · exfalso; exact hnu (pm_isAnc_of_child hpar hup hy)
        · by_cases hyz : y = z
          · subst hyz; exact Option.some.inj (hdn.symm.trans hza)
          · exfalso; exact hnu (pm_isAnc_of_par_ne hpar hdn hy (Ne.symm hyz))
      subst hxa; exact List.mem_cons_self
    · exact List.mem_cons_of_mem x (pm_forest_chain_visits_cut hpar hza (y :: rest) y w
        hch' rfl (by simpa using hl) hy hnw)

/-- **Connector distance bound** (`proof/sparse.md:185`): given a `Nodup` rooted forest chain `Seg`
disjoint from `armSet y` in the same tree `treeRoot y`, there exist `b_q ∈ Seg` and `a_q ∈ armSet y`
such that `depth a_q < depth b_q`, every `v_r ∈ Seg` has `depth b_q ≤ depth v_r`, and every forest
chain from `v_h ∈ armSet y` to `v_r ∈ Seg` has length at least
`Int.natAbs ((depth v_h : ℤ) - depth a_q) + 1 + (depth v_r - depth b_q)`. -/
private lemma pm_forest_arm_cut_dist (hpar : IsBFSForest H X par)
    {y : V} (hry : Rooted H X y)
    {Seg : List V} (hne : Seg ≠ []) (hnd : Seg.Nodup) (hch : Seg.IsChain (forestG H par).Adj)
    (hroot : ∀ v ∈ Seg, Rooted H X v)
    (htree : ∀ v ∈ Seg, treeRoot H X par v = treeRoot H X par y)
    (hdisj : ∀ v ∈ Seg, v ∉ armSet H X par y) :
    ∃ (b_q a_q : V), b_q ∈ Seg ∧ a_q ∈ armSet H X par y ∧
      depth H X a_q < depth H X b_q ∧
      (∀ v ∈ Seg, depth H X b_q ≤ depth H X v) ∧
      ∀ (v_h : V), v_h ∈ armSet H X par y → ∀ (v_r : V), v_r ∈ Seg →
        ∀ (P : List V), P.IsChain (forestG H par).Adj →
          P.head? = some v_h → P.getLast? = some v_r →
          Int.natAbs ((depth H X v_h : ℤ) - (depth H X a_q : ℤ)) + 1 +
            (depth H X v_r - depth H X b_q) ≤ P.length - 1 := by
  obtain ⟨k₀, hk₀, _, _, hsh⟩ := pm_forest_chain_shape hpar hne hnd hch hroot
  set b_q := Seg[k₀]
  have hbq_mem : b_q ∈ Seg := List.getElem_mem hk₀
  have hrbq : Rooted H X b_q := hroot b_q hbq_mem
  have hbq_not : b_q ∉ armSet H X par y := hdisj b_q hbq_mem
  have hhit_ex : ∃ s ≤ depth H X b_q, armAt H X par b_q s ∈ armSet H X par y := by
    refine ⟨depth H X b_q, le_rfl, ?_⟩
    rw [a7_unus_armAt_depth, htree b_q hbq_mem, ← a7_unus_armAt_depth]
    exact mem_image.2 ⟨depth H X y, mem_range.2 (Nat.lt_succ_self _), rfl⟩
  classical
  let s_q := Nat.find hhit_ex
  have hsq_spec : s_q ≤ depth H X b_q ∧ armAt H X par b_q s_q ∈ armSet H X par y :=
    Nat.find_spec hhit_ex
  have hsq_pos : 1 ≤ s_q := by
    by_contra h0
    have hs0 : s_q = 0 := by omega
    have := hsq_spec.2
    rw [hs0, a7_unus_armAt_zero] at this
    exact hbq_not this
  set a_q := armAt H X par b_q s_q
  set z_q := armAt H X par b_q (s_q - 1)
  have hzq_not : z_q ∉ armSet H X par y := fun h =>
    Nat.find_min hhit_ex (show s_q - 1 < s_q by omega) ⟨by omega, h⟩
  obtain ⟨ez, hrz, hdz⟩ := geo_space_arm_spec hpar hrbq (s_q - 1) (by omega)
  obtain ⟨ea, hra, hda⟩ := geo_space_arm_spec hpar hrbq s_q hsq_spec.1
  have hdz' : depth H X z_q + (s_q - 1) = depth H X b_q := hdz
  have hda' : depth H X a_q + s_q = depth H X b_q := hda
  have hzq_notX : z_q ∉ X := fun hX => by
    rw [a7_unus_depth_of_mem hX] at hdz'; omega
  obtain ⟨p_z, hpz, _, _⟩ := (hpar z_q).1 ⟨hrz, hzq_notX⟩
  have hpz_eq : p_z = a_q := by
    have hs_eq : s_q = (s_q - 1) + 1 := by omega
    have h1 : a_q = (fun w => (par w).getD w)^[(s_q - 1) + 1] b_q := by
      dsimp only [a_q]; rw [← hs_eq]; exact ea
    rw [Function.iterate_succ_apply', ← ez, hpz] at h1
    simp only [Option.getD_some] at h1
    exact h1.symm
  rw [hpz_eq] at hpz
  have hnot_anc : ∀ v_h ∈ armSet H X par y, ¬ pm_IsAnc H X par z_q v_h := by
    intro v_h hv_h hanc
    obtain ⟨m, hm, rfl⟩ := mem_image.1 hv_h
    have hm' : m ≤ depth H X y := Nat.lt_succ_iff.1 (mem_range.1 hm)
    have hdm := (geo_space_arm_spec hpar hry m hm').2.2
    have hadd := pm_armAt_add hpar hry (a := m) (b := depth H X (armAt H X par y m) - depth H X z_q)
      (by omega)
    rw [hanc.2.2] at hadd
    apply hzq_not
    rw [hadd]
    exact mem_image.2 ⟨m + (depth H X (armAt H X par y m) - depth H X z_q),
      mem_range.2 (by omega), rfl⟩
  have hzq_anc_bq : pm_IsAnc H X par z_q b_q :=
    ⟨hrbq, by omega, by rw [show depth H X b_q - depth H X z_q = s_q - 1 by omega]⟩
  refine ⟨b_q, a_q, hbq_mem, hsq_spec.2, by omega, ?_, ?_⟩
  · intro v hv
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hv
    have := (hsh k hk).1; omega
  · intro v_h hv_h v_r hv_r P hPch hPhead hPlast
    obtain ⟨kr, hkr, rfl⟩ := List.getElem_of_mem hv_r
    obtain ⟨hdepr, harmr⟩ := hsh kr hkr
    have hdep_bq_kr : depth H X b_q ≤ depth H X Seg[kr] := by omega
    have hbq_anc_vr : pm_IsAnc H X par b_q Seg[kr] := by
      refine ⟨hroot _ (List.getElem_mem hkr), hdep_bq_kr, ?_⟩
      have hsub : depth H X Seg[kr] - depth H X b_q = if kr ≤ k₀ then k₀ - kr else kr - k₀ := by omega
      rw [hsub]; exact harmr
    have hzq_anc_vr : pm_IsAnc H X par z_q Seg[kr] := pm_isAnc_trans hpar hzq_anc_bq hbq_anc_vr
    have haq_mem : a_q ∈ P :=
      pm_forest_chain_visits_cut hpar hpz P v_h Seg[kr] hPch hPhead hPlast (hnot_anc v_h hv_h) hzq_anc_vr
    obtain ⟨idx, hidx, hPidx⟩ := List.getElem_of_mem haq_mem
    have hPchH : P.IsChain H.Adj := hPch.imp fun _ _ h => h.1
    have hpre_ch : (P.take (idx + 1)).IsChain H.Adj := hPchH.take (idx + 1)
    have hsuf_ch : (P.drop idx).IsChain H.Adj := hPchH.drop idx
    have hpre_h : (P.take (idx + 1)).head? = some v_h := by
      cases P with | nil => simp at hidx | cons c _ => simpa using hPhead
    have hpre_l : (P.take (idx + 1)).getLast? = some a_q := by
      rw [List.getLast?_eq_getElem?, List.length_take, Nat.min_eq_left (by omega),
        List.getElem?_eq_getElem (by rw [List.length_take, Nat.min_eq_left (by omega)]; omega)]
      simp [List.getElem_take, hPidx]
    have hsuf_h : (P.drop idx).head? = some a_q := by
      rw [List.head?_drop, List.getElem?_eq_getElem hidx, hPidx]
    have hsuf_l : (P.drop idx).getLast? = some Seg[kr] := by
      rw [List.getLast?_drop, if_neg (by omega)]; exact hPlast
    obtain ⟨p₁, hp₁⟩ := pm_walk_of_chain (P.take (idx + 1)) v_h a_q hpre_ch hpre_h hpre_l
    obtain ⟨p₂, hp₂⟩ := pm_walk_of_chain (P.drop idx) a_q Seg[kr] hsuf_ch hsuf_h hsuf_l
    have hp₁_len : p₁.length = idx := by
      rw [hp₁, List.length_take, Nat.min_eq_left (by omega)]; omega
    have hp₂_len : p₂.length = P.length - 1 - idx := by
      rw [hp₂, List.length_drop]; omega
    have hrvh : Rooted H X v_h := by
      obtain ⟨m, hm, rfl⟩ := mem_image.1 hv_h
      exact (geo_space_arm_spec hpar hry m (Nat.lt_succ_iff.1 (mem_range.1 hm))).2.1
    have hd1a := geo_space_depth_le_walk_add hra p₁
    have hd1b := geo_space_depth_le_walk_add hrvh p₁.reverse
    rw [Walk.length_reverse] at hd1b
    have hd2 := geo_space_depth_le_walk_add hra p₂.reverse
    rw [Walk.length_reverse] at hd2
    have hnatAbs : Int.natAbs ((depth H X v_h : ℤ) - (depth H X a_q : ℤ)) ≤ idx := by
      rw [hp₁_len] at hd1a hd1b; omega
    have h2' : depth H X Seg[kr] - depth H X a_q ≤ P.length - 1 - idx := by
      rw [hp₂_len] at hd2; omega
    omega

end forest_geo

/-! ## Section 3: Ordered paths (`IsDesc`, `opaths`, `descList`) and crossing decomposition -/

section opaths_geo

variable {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]
  {X : Finset V} {par : V → Option V}

/-- Valid ordered-descent path starting from `(S, v)` under slot order `ord`. -/
private def IsDesc (ord : Finset V → V → List V) : Finset V → V → List (Finset V × V) → Prop
  | _, _, [] => True
  | S, v, p :: rest => p ∈ SCGen.kids (S.erase v) (ord S v) ∧ IsDesc ord p.1 p.2 rest

/-- All ordered-descent paths of exact length `t` starting from `(S, v)`. -/
private def descList (ord : Finset V → V → List V) :
    ℕ → Finset V → V → List (List (Finset V × V))
  | 0, _, _ => [[]]
  | t + 1, S, v =>
      (SCGen.kids (S.erase v) (ord S v)).flatMap
        (fun p => (descList ord t p.1 p.2).map (fun γ => p :: γ))

private lemma pm_kids_unique_snd {R : Finset V} {l : List V} (hnd : l.Nodup)
    {p₁ p₂ : Finset V × V} (h₁ : p₁ ∈ SCGen.kids R l) (h₂ : p₂ ∈ SCGen.kids R l)
    (hsnd : p₁.2 = p₂.2) : p₁ = p₂ := by
  induction l generalizing R with
  | nil => simp [SCGen.kids] at h₁
  | cons u l ih =>
    simp only [SCGen.kids, List.mem_cons] at h₁ h₂
    obtain ⟨hu, hndl⟩ := List.nodup_cons.1 hnd
    rcases h₁ with rfl | h₁ <;> rcases h₂ with rfl | h₂
    · rfl
    · exfalso; dsimp only at hsnd; exact hu (hsnd ▸ (SCGen.mem_kids h₂).2)
    · exfalso; dsimp only at hsnd; exact hu (hsnd.symm ▸ (SCGen.mem_kids h₁).2)
    · exact ih hndl h₁ h₂

private lemma pm_kids_map_snd (R : Finset V) (l : List V) :
    (SCGen.kids R l).map Prod.snd = l := by
  induction l generalizing R with
  | nil => rfl
  | cons u l ih => simp [SCGen.kids, ih]

private lemma pm_kids_nodup (R : Finset V) {l : List V} (hnd : l.Nodup) :
    (SCGen.kids R l).Nodup :=
  List.Nodup.of_map Prod.snd (by rw [pm_kids_map_snd]; exact hnd)

private lemma pm_opEnd_cons (p q : Finset V × V) (Γ : List (Finset V × V)) :
    SCGen.opEnd p (q :: Γ) = SCGen.opEnd q Γ := by
  unfold SCGen.opEnd
  cases Γ with
  | nil => simp
  | cons r Γ' =>
    rw [List.getLast?_cons_cons]
    cases h : (r :: Γ').getLast? with
    | none => simp at h
    | some z => simp

private lemma pm_opEnd_append (p : Finset V × V) (Γ₁ Γ₂ : List (Finset V × V)) :
    SCGen.opEnd p (Γ₁ ++ Γ₂) = SCGen.opEnd (SCGen.opEnd p Γ₁) Γ₂ := by
  induction Γ₁ generalizing p with
  | nil => simp [SCGen.opEnd]
  | cons q Γ₁ ih => simp [pm_opEnd_cons, ih]

private lemma pm_isDesc_append {ord : Finset V → V → List V} (S : Finset V) (v : V)
    (Γ₁ Γ₂ : List (Finset V × V)) :
    IsDesc ord S v (Γ₁ ++ Γ₂) ↔
      IsDesc ord S v Γ₁ ∧ IsDesc ord (SCGen.opEnd (S, v) Γ₁).1 (SCGen.opEnd (S, v) Γ₁).2 Γ₂ := by
  induction Γ₁ generalizing S v with
  | nil => simp [IsDesc, SCGen.opEnd]
  | cons p Γ₁ ih =>
    simp only [List.cons_append, IsDesc, pm_opEnd_cons, ih]
    tauto

private lemma pm_mem_descList {ord : Finset V → V → List V} (t : ℕ) (S : Finset V) (v : V)
    (Γ : List (Finset V × V)) :
    Γ ∈ descList ord t S v ↔ IsDesc ord S v Γ ∧ Γ.length = t := by
  induction t generalizing S v Γ with
  | zero =>
    cases Γ <;> simp [descList, IsDesc]
  | succ t ih =>
    cases Γ with
    | nil => simp [descList]
    | cons p rest =>
      simp only [descList, List.mem_flatMap, List.mem_map, List.cons.injEq, IsDesc,
        List.length_cons, Nat.add_right_cancel_iff]
      constructor
      · rintro ⟨q, hq, γ, hγ, rfl, rfl⟩
        exact ⟨⟨hq, ((ih q.1 q.2 γ).1 hγ).1⟩, ((ih q.1 q.2 γ).1 hγ).2⟩
      · rintro ⟨⟨hp, hrest⟩, hlen⟩
        exact ⟨p, hp, rest, (ih p.1 p.2 rest).2 ⟨hrest, hlen⟩, rfl, rfl⟩

private lemma pm_isDesc_unique_of_verts {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder H ord) :
    ∀ (S : Finset V) (v : V) (Γ₁ Γ₂ : List (Finset V × V)),
      IsDesc ord S v Γ₁ → IsDesc ord S v Γ₂ →
      Γ₁.map Prod.snd = Γ₂.map Prod.snd → Γ₁ = Γ₂ := by
  intro S v Γ₁
  induction Γ₁ generalizing S v with
  | nil =>
    intro Γ₂ _ _ hm
    cases Γ₂ <;> simp at hm ⊢
  | cons p₁ Γ₁ ih =>
    intro Γ₂ h₁ h₂ hm
    cases Γ₂ with
    | nil => simp at hm
    | cons p₂ Γ₂ =>
      simp only [List.map_cons, List.cons.injEq] at hm
      have hp : p₁ = p₂ := pm_kids_unique_snd (hord S v).1 h₁.1 h₂.1 hm.1
      subst hp
      rw [ih p₁.1 p₁.2 Γ₂ h₁.2 h₂.2 hm.2]

private lemma pm_descList_nodup {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder H ord) :
    ∀ (t : ℕ) (S : Finset V) (v : V), (descList ord t S v).Nodup := by
  intro t
  induction t with
  | zero => intro S v; simp [descList]
  | succ t ih =>
    intro S v
    simp only [descList]
    rw [List.nodup_flatMap]
    refine ⟨fun p _ => (ih p.1 p.2).map (fun _ _ h => (List.cons.inj h).2), ?_⟩
    exact (pm_kids_nodup (S.erase v) (hord S v).1).imp_of_mem fun hp₁ hp₂ hne x hx₁ hx₂ => by
      simp only [List.mem_map] at hx₁ hx₂
      obtain ⟨_, _, rfl⟩ := hx₁
      obtain ⟨_, _, h⟩ := hx₂
      exact hne (List.cons.inj h).1.symm

private lemma pm_opathsN_mem {ord : Finset V → V → List V} :
    ∀ (n : ℕ) (T : Finset V) (i j : V) (Γ : List (Finset V × V)),
      Γ ∈ SCGen.opathsN ord n T i j →
      IsDesc ord T i Γ ∧ (SCGen.opEnd (T, i) Γ).2 = j := by
  intro n
  induction n with
  | zero => intro _ _ _ _ h; simp [SCGen.opathsN] at h
  | succ n ih =>
    intro T i j Γ h
    unfold SCGen.opathsN at h
    split_ifs at h with hij
    · subst hij
      simp only [List.mem_singleton] at h
      subst h; simp [IsDesc, SCGen.opEnd]
    · simp only [List.mem_flatMap, List.mem_map] at h
      obtain ⟨p, hp, γ, hγ, rfl⟩ := h
      obtain ⟨hdesc, hend⟩ := ih p.1 p.2 j γ hγ
      exact ⟨⟨hp, hdesc⟩, by rw [pm_opEnd_cons]; exact hend⟩

private lemma pm_opathsN_nodup {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder H ord) :
    ∀ (n : ℕ) (T : Finset V) (i j : V), (SCGen.opathsN ord n T i j).Nodup := by
  intro n
  induction n with
  | zero => intro _ _ _; simp [SCGen.opathsN]
  | succ n ih =>
    intro T i j
    unfold SCGen.opathsN
    split_ifs
    · simp
    · rw [List.nodup_flatMap]
      refine ⟨fun p _ => (ih p.1 p.2 j).map (fun _ _ h => (List.cons.inj h).2), ?_⟩
      exact (pm_kids_nodup (T.erase i) (hord T i).1).imp_of_mem fun _ _ hne x hx₁ hx₂ => by
        simp only [List.mem_map] at hx₁ hx₂
        obtain ⟨_, _, rfl⟩ := hx₁
        obtain ⟨_, _, h⟩ := hx₂
        exact hne (List.cons.inj h).1.symm

/-- Structural invariants of a valid ordered-descent path `Γ` from `(T, i)`. -/
private lemma pm_isDesc_inv {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder H ord) :
    ∀ (Γ : List (Finset V × V)) (T : Finset V) (i : V),
      i ∈ T → IsDesc ord T i Γ →
      (opVerts i Γ).Nodup ∧
      (opVerts i Γ).IsChain H.Adj ∧
      (∀ v ∈ opVerts i Γ, v ∈ T) ∧
      (∀ p ∈ Γ, p.2 ∈ p.1 ∧ p.1 ⊆ T.erase i) ∧
      (∀ k (hk : k < Γ.length),
        Γ[k].1 ⊆ T.erase ((opVerts i Γ)[k]'(by simp [opVerts]; omega)) ∧
        ∀ w ∈ T \ Γ[k].1, ∃ r : ℕ, ∃ hr : r ≤ k,
          w = (opVerts i Γ)[r]'(by simp [opVerts]; omega) ∨
          H.Adj ((opVerts i Γ)[r]'(by simp [opVerts]; omega)) w) := by
  intro Γ
  induction Γ with
  | nil =>
    intro T i hi _
    exact ⟨by simp [opVerts], by simp [opVerts], by simp [opVerts, hi],
      fun _ h => by simp at h, fun _ hk => by simp at hk⟩
  | cons p rest ih =>
    intro T i hi ⟨hp, hrest⟩
    obtain ⟨hp_sub, hp_mem⟩ := SCGen.mem_kids hp
    have hp_ord := ((hord T i).2 p.2).1 hp_mem
    have hp_root : p.2 ∈ p.1 := SCGen.kids_root_mem
      (fun x hx => by
        have := ((hord T i).2 x).1 hx; exact mem_erase.2 ⟨this.2.1, this.1⟩)
      (hord T i).1 hp
    have hp_del : ∀ w ∈ T \ p.1, w = i ∨ H.Adj i w := by
      have key : ∀ (l : List V) (R : Finset V), (∀ x ∈ l, H.Adj i x) →
          ∀ q ∈ SCGen.kids R l, ∀ w ∈ R \ q.1, H.Adj i w := by
        intro l
        induction l with
        | nil => intro _ _ _ hq; simp [SCGen.kids] at hq
        | cons u l ihl =>
          intro R hl q hq w hw
          simp only [SCGen.kids, List.mem_cons] at hq
          rcases hq with rfl | hq
          · simp at hw
          · by_cases hwu : w = u
            · subst hwu; exact hl w List.mem_cons_self
            · exact ihl (R.erase u) (fun x hx => hl x (List.mem_cons_of_mem u hx)) q hq w
                (mem_sdiff.2 ⟨mem_erase.2 ⟨hwu, (mem_sdiff.1 hw).1⟩, (mem_sdiff.1 hw).2⟩)
      intro w hw
      by_cases hwi : w = i
      · exact Or.inl hwi
      · right
        exact key (ord T i) (T.erase i) (fun x hx => (((hord T i).2 x).1 hx).2.2) p hp w
          (mem_sdiff.2 ⟨mem_erase.2 ⟨hwi, (mem_sdiff.1 hw).1⟩, (mem_sdiff.1 hw).2⟩)
    obtain ⟨hnd, hch, hmem, hsub, hdel⟩ := ih p.1 p.2 hp_root hrest
    have hi_not_p1 : i ∉ p.1 := fun h => (mem_erase.1 (hp_sub h)).1 rfl
    have hverts_eq : opVerts i (p :: rest) = i :: opVerts p.2 rest := rfl
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hverts_eq, List.nodup_cons]
      exact ⟨fun h => hi_not_p1 (hmem i h), hnd⟩
    · rw [hverts_eq]
      exact List.isChain_cons.2 ⟨by simp [opVerts, hp_ord.2.2], hch⟩
    · intro v hv
      rw [hverts_eq, List.mem_cons] at hv
      rcases hv with rfl | hv
      · exact hi
      · exact (mem_erase.1 (hp_sub (hmem v hv))).2
    · intro q hq
      simp only [List.mem_cons] at hq
      rcases hq with rfl | hq
      · exact ⟨hp_root, hp_sub⟩
      · exact ⟨(hsub q hq).1, (hsub q hq).2.trans ((erase_subset _ _).trans hp_sub)⟩
    · intro k hk
      cases k with
      | zero =>
        refine ⟨hp_sub, fun w hw => ⟨0, le_rfl, hp_del w hw⟩⟩
      | succ k =>
        have hk' : k < rest.length := by simp at hk; omega
        obtain ⟨hsubk, hdelk⟩ := hdel k hk'
        refine ⟨?_, ?_⟩
        · intro x hx
          have hx' := hsubk hx
          exact mem_erase.2 ⟨(mem_erase.1 hx').1, (mem_erase.1 (hp_sub (mem_erase.1 hx').2)).2⟩
        · intro w hw
          by_cases hwp : w ∈ p.1
          · obtain ⟨r, hr, hwr⟩ := hdelk w (mem_sdiff.2 ⟨hwp, (mem_sdiff.1 hw).2⟩)
            exact ⟨r + 1, by omega, hwr⟩
          · exact ⟨0, Nat.zero_le _, hp_del w (mem_sdiff.2 ⟨(mem_sdiff.1 hw).1, hwp⟩)⟩

/-- If `i, j ∈ X` and `i ≠ j`, any ordered path from `i` to `j` has `nChords ≠ 0`. -/
private lemma pm_nChords_ne_zero_of_ne (hpar : IsBFSForest H X par)
    {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder H ord)
    {T : Finset V} {i j : V} (hiT : i ∈ T) (hiX : i ∈ X) (hjX : j ∈ X) (hij : i ≠ j)
    {Γ : List (Finset V × V)} (hΓ : Γ ∈ SCGen.opaths ord T i j) :
    nChords H X par i Γ ≠ 0 := by
  intro h0
  obtain ⟨hdesc, hend⟩ := pm_opathsN_mem (T.card + 1) T i j Γ hΓ
  obtain ⟨_, hch, _, _, _⟩ := pm_isDesc_inv hord Γ T i hiT hdesc
  set L := opVerts i Γ
  have hno_ch : ∀ k (hk : k + 1 < L.length), s(L[k], L[k + 1]) ∉ chords H X par := by
    intro k hk hmem
    have hzip_mem : (L[k], L[k + 1]) ∈ (opVerts i Γ).zip (Γ.map Prod.snd) := by
      have hlen : k < ((opVerts i Γ).zip (Γ.map Prod.snd)).length := by
        rw [List.length_zip, List.length_map]; simp [L, opVerts] at hk ⊢; omega
      have hget : ((opVerts i Γ).zip (Γ.map Prod.snd))[k] = (L[k], L[k + 1]) := by
        rw [List.getElem_zip]; simp [L, opVerts]
      rw [← hget]
      exact List.getElem_mem hlen
    have hpos : 0 < nChords H X par i Γ := by
      unfold nChords
      exact List.countP_pos_iff.2 ⟨(L[k], L[k + 1]), hzip_mem, by simpa using hmem⟩
    omega
  have htr : ∀ k (hk : k < L.length), Rooted H X L[k] ∧ treeRoot H X par L[k] = i := by
    intro k
    induction k with
    | zero =>
      intro _; simp only [L, opVerts, List.getElem_cons_zero]
      exact ⟨⟨i, hiX, Reachable.refl i⟩, pm_treeRoot_of_mem_X hpar hiX⟩
    | succ k ih =>
      intro hk
      obtain ⟨hrk, htk⟩ := ih (by omega)
      have hadj := List.isChain_iff_getElem.1 hch k hk
      have hf := pm_forestAdj_of_not_chord hadj hrk (hno_ch k hk)
      exact ⟨a7_unus_rooted_of_adj hrk hadj.symm, (pm_treeRoot_of_forestAdj hpar hf).symm.trans htk⟩
  have hlast : L[L.length - 1]'(by simp [L, opVerts]) = j := by
    cases Γ with
    | nil => simp [SCGen.opEnd] at hend; simp [L, opVerts, hend]
    | cons p rest =>
      have : (opVerts i (p :: rest)).getLast? = some j := by
        unfold opVerts
        rw [List.map_cons, List.getLast?_cons_cons, ← List.map_cons, List.getLast?_map]
        unfold SCGen.opEnd at hend
        cases hgl : (p :: rest).getLast? with
        | none => simp at hgl
        | some q => rw [hgl] at hend; simp at hend; simp [hend]
      rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by simp [opVerts])] at this
      exact Option.some.inj this
  have hLpos : 0 < L.length := by simp [L, opVerts]
  have htj := (htr (L.length - 1) (by omega)).2
  rw [hlast, pm_treeRoot_of_mem_X hpar hjX] at htj
  exact hij htj.symm

end opaths_geo

/-! ## Section 4: (S12) deletion bound via `angF` MVT, `superMean_le`, and `SCAng.psh_hc` -/

section s12

variable {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]

/-- One-step MVT bound on `CriticalCounting.angF` in terms of `SCAng.angW` (`proof/sparse.md:162`). -/
private lemma pm_angF_diff_le {d : ℕ} (hd : 2 ≤ d) {lam : ℝ} (hl0 : 0 ≤ lam) (_hl1 : lam ≤ lamc d)
    (y y' : Fin d → ℝ) (hy0 : ∀ i, 0 ≤ y i) (hyA : ∀ i, y i ≤ am_A0 d)
    (hy'0 : ∀ i, 0 ≤ y' i) (hy'A : ∀ i, y' i ≤ am_A0 d) :
    ∃ p : Fin d → ℝ, (∀ i, 0 ≤ p i ∧ p i ≤ pm_pmax d) ∧
      |CriticalCounting.angF lam y - CriticalCounting.angF lam y'| ≤
        ∑ i, (d : ℝ)⁻¹ * SCAng.angW d lam p i * |y i - y' i| := by
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hlamc := lamc_pos hd
  set δ : Fin d → ℝ := fun i => y i - y' i
  set φ : ℝ → ℝ := fun r => CriticalCounting.angF lam (fun i => y' i + r * δ i)
  have hφ := CriticalCounting.hasDerivAt_angF_line lam y' δ
  obtain ⟨r, hr, hr_eq⟩ := exists_hasDerivAt_eq_slope φ _ zero_lt_one
    (fun s _ => (hφ s).continuousAt.continuousWithinAt) (fun s _ => hφ s)
  have hφ1 : φ 1 = CriticalCounting.angF lam y := by
    dsimp only [φ, δ]; congr 1; funext i; ring
  have hφ0 : φ 0 = CriticalCounting.angF lam y' := by
    dsimp only [φ]; congr 1; funext i; ring
  rw [hφ1, hφ0, sub_zero, div_one] at hr_eq
  set z : Fin d → ℝ := fun i => y' i + r * δ i
  have hz0 : ∀ i, 0 ≤ z i := fun i => by
    dsimp only [z, δ]; nlinarith [hy0 i, hy'0 i, hr.1, hr.2]
  have hzA : ∀ i, z i ≤ am_A0 d := fun i => by
    dsimp only [z, δ]; nlinarith [hyA i, hy'A i, hr.1, hr.2]
  set p : Fin d → ℝ := fun i => Real.tanh (z i) ^ 2
  have hp_bd : ∀ i, 0 ≤ p i ∧ p i ≤ pm_pmax d := by
    intro i
    refine ⟨sq_nonneg _, ?_⟩
    have hsinh : Real.sinh (z i) ^ 2 ≤ lamc d := by
      have h1 : Real.sinh (z i) ≤ Real.sqrt (lamc d) := by
        have := Real.sinh_le_sinh.2 (hzA i)
        rwa [am_A0, Real.sinh_arsinh] at this
      have h0 := Real.sinh_nonneg_iff.2 (hz0 i)
      calc Real.sinh (z i) ^ 2 ≤ Real.sqrt (lamc d) ^ 2 := pow_le_pow_left₀ h0 h1 2
        _ = lamc d := Real.sq_sqrt hlamc.le
    have ht2 : p i = Real.sinh (z i) ^ 2 / (1 + Real.sinh (z i) ^ 2) := by
      dsimp only [p]; rw [Real.tanh_eq_sinh_div_cosh, div_pow, Real.cosh_sq']
    rw [ht2, pm_pmax, div_le_div_iff₀ (by positivity) (by linarith)]
    nlinarith
  have h1p : ∀ i, (1 - p i)⁻¹ = Real.cosh (z i) ^ 2 := by
    intro i
    dsimp only [p]
    rw [Real.tanh_eq_sinh_div_cosh, div_pow, Real.cosh_sq']
    have : 0 < 1 + Real.sinh (z i) ^ 2 := by positivity
    field_simp; ring
  set P := ∏ i, (Real.cosh (z i))⁻¹
  have hCpos : 0 < ∏ i, Real.cosh (z i) := prod_pos fun i _ => Real.cosh_pos _
  have hP0 : 0 ≤ P := prod_nonneg fun i _ => (inv_pos.2 (Real.cosh_pos _)).le
  set S := Real.sqrt lam * P
  have hS0 : 0 ≤ S := mul_nonneg (Real.sqrt_nonneg _) hP0
  have htau_sq : (S / Real.sqrt (1 + S ^ 2)) ^ 2 = parentOcc lam p := by
    unfold parentOcc
    simp only [h1p]
    rw [Finset.prod_pow, div_pow, Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt hl0]
    have hPsq : P ^ 2 = ((∏ i, Real.cosh (z i)) ^ 2)⁻¹ := by
      dsimp only [P]; rw [prod_inv_distrib, inv_pow]
    rw [hPsq]
    have hC2 : 0 < (∏ i, Real.cosh (z i)) ^ 2 := by positivity
    field_simp
  have htau_eq : S / Real.sqrt (1 + S ^ 2) = Real.sqrt (parentOcc lam p) := by
    rw [← htau_sq, Real.sqrt_sq (div_nonneg hS0 (Real.sqrt_nonneg _))]
  refine ⟨p, hp_bd, ?_⟩
  rw [← hr_eq]
  have hder : (Real.sqrt (1 + S ^ 2))⁻¹ * (Real.sqrt lam * (P * -∑ i, Real.tanh (z i) * δ i)) =
      -(S / Real.sqrt (1 + S ^ 2) * ∑ i, Real.tanh (z i) * δ i) := by
    dsimp only [S]; ring
  rw [show (Real.sqrt (1 + (Real.sqrt lam * ∏ i, (Real.cosh (y' i + r * δ i))⁻¹) ^ 2))⁻¹ *
      (Real.sqrt lam * ((∏ i, (Real.cosh (y' i + r * δ i))⁻¹) *
        -∑ i, Real.tanh (y' i + r * δ i) * δ i)) =
      -(S / Real.sqrt (1 + S ^ 2) * ∑ i, Real.tanh (z i) * δ i) from hder]
  rw [abs_neg, abs_mul, abs_of_nonneg (div_nonneg hS0 (Real.sqrt_nonneg _)), htau_eq]
  have hsum_le : |∑ i, Real.tanh (z i) * δ i| ≤ ∑ i, Real.sqrt (p i) * |δ i| := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    rw [abs_mul, abs_of_nonneg (cs_tanh_nonneg (hz0 i))]
    have hrt : Real.sqrt (p i) = Real.tanh (z i) := Real.sqrt_sq (cs_tanh_nonneg (hz0 i))
    rw [hrt]
  calc Real.sqrt (parentOcc lam p) * |∑ i, Real.tanh (z i) * δ i|
      ≤ Real.sqrt (parentOcc lam p) * ∑ i, Real.sqrt (p i) * |δ i| :=
        mul_le_mul_of_nonneg_left hsum_le (Real.sqrt_nonneg _)
    _ = ∑ i, (d : ℝ)⁻¹ * SCAng.angW d lam p i * |y i - y' i| := by
        rw [mul_sum]
        refine sum_congr rfl fun i _ => ?_
        unfold SCAng.angW
        have hPnn : 0 ≤ parentOcc lam p :=
          SCAng.parentOcc_nonneg hl0 fun j => lt_of_le_of_lt (hp_bd j).2 (pm_pmax_lt_one hd)
        rw [Real.sqrt_mul hPnn]
        dsimp only [δ]; field_simp

/-- The vertex list traced by a slot word `γ` from `(S, v)` in the ordered-deletion tree. -/
private def pm_opWalk (ord : Finset V → V → List V) {d : ℕ} :
    Finset V × V → List (Fin d) → List V
  | p, [] => [p.2]
  | p, k :: γ =>
      match (SCGen.kids (p.1.erase p.2) (ord p.1 p.2))[(k : ℕ)]? with
      | some p' => p.2 :: pm_opWalk ord p' γ
      | none => [p.2]

private lemma pm_opState_card_add {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder H ord)
    {d : ℕ} : ∀ (γ : List (Fin d)) (p q : Finset V × V), p.2 ∈ p.1 →
      SCGen.opState ord p γ = some q → q.1.card + γ.length ≤ p.1.card := by
  intro γ
  induction γ with
  | nil =>
    intro p q _ h; simp only [SCGen.opState, Option.some.injEq] at h; subst h; simp
  | cons k γ ih =>
    intro p q hp h
    simp only [SCGen.opState] at h
    cases hk : (SCGen.kids (p.1.erase p.2) (ord p.1 p.2))[(k : ℕ)]? with
    | none => rw [hk] at h; simp at h
    | some p' =>
      rw [hk] at h
      have hmem := List.mem_of_getElem? hk
      have hp'root : p'.2 ∈ p'.1 := SCGen.kids_root_mem
        (fun x hx => by have := ((hord p.1 p.2).2 x).1 hx; exact mem_erase.2 ⟨this.2.1, this.1⟩)
        (hord p.1 p.2).1 hmem
      have h1 := ih p' q hp'root h
      have hsub := (SCGen.mem_kids hmem).1
      have hcard : p'.1.card + 1 ≤ p.1.card := by
        have := card_le_card hsub
        rw [card_erase_of_mem hp] at this
        have hpos := card_pos.2 ⟨p.2, hp⟩
        omega
      simp only [List.length_cons]; omega

private lemma pm_opState_none_of_card_le {ord : Finset V → V → List V}
    (hord : SCGen.IsSlotOrder H ord) {d : ℕ} {p : Finset V × V} (hp : p.2 ∈ p.1)
    {γ : List (Fin d)} (hlen : p.1.card ≤ γ.length) : SCGen.opState ord p γ = none := by
  cases h : SCGen.opState ord p γ with
  | none => rfl
  | some q =>
    exfalso
    have h1 := pm_opState_card_add hord γ p q hp h
    have hq := (SCGen.opState_inv hord γ p q hp h).1
    have hqpos := card_pos.2 ⟨q.2, hq⟩
    omega

private lemma pm_opWalk_spec {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder H ord)
    {d : ℕ} : ∀ (γ : List (Fin d)) (p q : Finset V × V), p.2 ∈ p.1 →
      SCGen.opState ord p γ = some q →
      (pm_opWalk ord p γ).length = γ.length + 1 ∧
      (pm_opWalk ord p γ).head? = some p.2 ∧
      (pm_opWalk ord p γ).getLast? = some q.2 ∧
      (pm_opWalk ord p γ).Nodup ∧
      (pm_opWalk ord p γ).IsChain H.Adj ∧
      (∀ v ∈ pm_opWalk ord p γ, v ∈ p.1) := by
  intro γ
  induction γ with
  | nil =>
    intro p q hp h
    simp only [SCGen.opState, Option.some.injEq] at h; subst h
    simp [pm_opWalk, hp]
  | cons k γ ih =>
    intro p q hp h
    simp only [SCGen.opState] at h
    cases hk : (SCGen.kids (p.1.erase p.2) (ord p.1 p.2))[(k : ℕ)]? with
    | none => rw [hk] at h; simp at h
    | some p' =>
      rw [hk] at h
      have hmem := List.mem_of_getElem? hk
      obtain ⟨hp'sub, hp'ord⟩ := SCGen.mem_kids hmem
      have hadj : H.Adj p.2 p'.2 := (((hord p.1 p.2).2 p'.2).1 hp'ord).2.2
      have hp'root : p'.2 ∈ p'.1 := SCGen.kids_root_mem
        (fun x hx => by have := ((hord p.1 p.2).2 x).1 hx; exact mem_erase.2 ⟨this.2.1, this.1⟩)
        (hord p.1 p.2).1 hmem
      obtain ⟨hlen, hh, hl, hnd, hch, hmemw⟩ := ih p' q hp'root h
      have hw_eq : pm_opWalk ord p (k :: γ) = p.2 :: pm_opWalk ord p' γ := by
        simp [pm_opWalk, hk]
      rw [hw_eq]
      refine ⟨by simp [hlen], rfl, ?_, ?_, ?_, ?_⟩
      · cases hw' : pm_opWalk ord p' γ with
        | nil => rw [hw'] at hh; simp at hh
        | cons a rest => rw [List.getLast?_cons_cons, ← hw']; exact hl
      · rw [List.nodup_cons]
        refine ⟨fun hm => ?_, hnd⟩
        exact (mem_erase.1 (hp'sub (hmemw p.2 hm))).1 rfl
      · rw [List.isChain_cons]
        refine ⟨fun y hy => ?_, hch⟩
        rw [hh] at hy; simp only [Option.mem_def, Option.some.injEq] at hy
        subst hy; exact hadj
      · intro v hv
        simp only [List.mem_cons] at hv
        rcases hv with rfl | hv
        · exact hp
        · exact (mem_erase.1 (hp'sub (hmemw v hv))).2

private lemma pm_opWalk_inj {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder H ord)
    {d : ℕ} : ∀ (γ₁ γ₂ : List (Fin d)) (p q₁ q₂ : Finset V × V), p.2 ∈ p.1 →
      SCGen.opState ord p γ₁ = some q₁ → SCGen.opState ord p γ₂ = some q₂ →
      pm_opWalk ord p γ₁ = pm_opWalk ord p γ₂ → γ₁ = γ₂ := by
  intro γ₁
  induction γ₁ with
  | nil =>
    intro γ₂ p q₁ q₂ hp h₁ h₂ heq
    have hl1 := (pm_opWalk_spec hord [] p q₁ hp h₁).1
    have hl2 := (pm_opWalk_spec hord γ₂ p q₂ hp h₂).1
    have : γ₂.length = 0 := by
      have := congrArg List.length heq; simp only [List.length_nil] at hl1; rw [hl1, hl2] at this; omega
    exact (List.eq_nil_of_length_eq_zero this).symm
  | cons k₁ γ₁ ih =>
    intro γ₂ p q₁ q₂ hp h₁ h₂ heq
    cases γ₂ with
    | nil =>
      have hl1 := (pm_opWalk_spec hord (k₁ :: γ₁) p q₁ hp h₁).1
      have hl2 := (pm_opWalk_spec hord [] p q₂ hp h₂).1
      have := congrArg List.length heq; rw [hl1, hl2] at this; simp at this
    | cons k₂ γ₂ =>
      simp only [SCGen.opState] at h₁ h₂
      cases hk₁ : (SCGen.kids (p.1.erase p.2) (ord p.1 p.2))[(k₁ : ℕ)]? with
      | none => rw [hk₁] at h₁; simp at h₁
      | some p₁ =>
        cases hk₂ : (SCGen.kids (p.1.erase p.2) (ord p.1 p.2))[(k₂ : ℕ)]? with
        | none => rw [hk₂] at h₂; simp at h₂
        | some p₂ =>
          rw [hk₁] at h₁; rw [hk₂] at h₂
          have hmem₁ := List.mem_of_getElem? hk₁
          have hp₁root : p₁.2 ∈ p₁.1 := SCGen.kids_root_mem
            (fun x hx => by have := ((hord p.1 p.2).2 x).1 hx; exact mem_erase.2 ⟨this.2.1, this.1⟩)
            (hord p.1 p.2).1 hmem₁
          have hmem₂ := List.mem_of_getElem? hk₂
          have hp₂root : p₂.2 ∈ p₂.1 := SCGen.kids_root_mem
            (fun x hx => by have := ((hord p.1 p.2).2 x).1 hx; exact mem_erase.2 ⟨this.2.1, this.1⟩)
            (hord p.1 p.2).1 hmem₂
          have hw₁ : pm_opWalk ord p (k₁ :: γ₁) = p.2 :: pm_opWalk ord p₁ γ₁ := by
            simp [pm_opWalk, hk₁]
          have hw₂ : pm_opWalk ord p (k₂ :: γ₂) = p.2 :: pm_opWalk ord p₂ γ₂ := by
            simp [pm_opWalk, hk₂]
          rw [hw₁, hw₂] at heq
          have htail : pm_opWalk ord p₁ γ₁ = pm_opWalk ord p₂ γ₂ := (List.cons.inj heq).2
          have hh1 := (pm_opWalk_spec hord γ₁ p₁ q₁ hp₁root h₁).2.1
          have hh2 := (pm_opWalk_spec hord γ₂ p₂ q₂ hp₂root h₂).2.1
          rw [htail] at hh1
          have hsnd : p₁.2 = p₂.2 := Option.some.inj (hh1.symm.trans hh2)
          have hlt₁ : (k₁ : ℕ) < (SCGen.kids (p.1.erase p.2) (ord p.1 p.2)).length :=
            (List.getElem?_eq_some_iff.1 hk₁).1
          have hlt₂ : (k₂ : ℕ) < (SCGen.kids (p.1.erase p.2) (ord p.1 p.2)).length :=
            (List.getElem?_eq_some_iff.1 hk₂).1
          have hp₁eq : (SCGen.kids (p.1.erase p.2) (ord p.1 p.2))[(k₁ : ℕ)] = p₁ :=
            (List.getElem?_eq_some_iff.1 hk₁).2
          have hp₂eq : (SCGen.kids (p.1.erase p.2) (ord p.1 p.2))[(k₂ : ℕ)] = p₂ :=
            (List.getElem?_eq_some_iff.1 hk₂).2
          have hmap_nd : ((SCGen.kids (p.1.erase p.2) (ord p.1 p.2)).map Prod.snd).Nodup := by
            rw [pm_kids_map_snd]; exact (hord p.1 p.2).1
          have hget_eq : ((SCGen.kids (p.1.erase p.2) (ord p.1 p.2)).map Prod.snd)[(k₁ : ℕ)]'(by simp [hlt₁]) =
              ((SCGen.kids (p.1.erase p.2) (ord p.1 p.2)).map Prod.snd)[(k₂ : ℕ)]'(by simp [hlt₂]) := by
            simp only [List.getElem_map, hp₁eq, hp₂eq, hsnd]
          have hfin : (⟨(k₁ : ℕ), by simp [hlt₁]⟩ :
              Fin ((SCGen.kids (p.1.erase p.2) (ord p.1 p.2)).map Prod.snd).length) =
              ⟨(k₂ : ℕ), by simp [hlt₂]⟩ :=
            List.nodup_iff_injective_getElem.1 hmap_nd hget_eq
          have hval : (k₁ : ℕ) = (k₂ : ℕ) :=
            congrArg (fun x : Fin ((SCGen.kids (p.1.erase p.2) (ord p.1 p.2)).map Prod.snd).length =>
              x.val) hfin
          have hk_eq : k₁ = k₂ := Fin.ext hval
          subst hk_eq
          have hp_eq : p₁ = p₂ := Option.some.inj (hk₁.symm.trans hk₂)
          subst hp_eq
          rw [ih γ₂ p₁ q₁ q₂ hp₁root h₁ h₂ htail]

/-- Finite set of all `Fin d`-words of length `≤ R`. -/
private def pm_wordsLe (d R : ℕ) : Finset (List (Fin d)) :=
  (range (R + 1)).biUnion (fun k => (univ : Finset (Fin k → Fin d)).image List.ofFn)

private lemma pm_mem_wordsLe {d R : ℕ} {γ : List (Fin d)} :
    γ ∈ pm_wordsLe d R ↔ γ.length ≤ R := by
  simp only [pm_wordsLe, mem_biUnion, mem_range, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨k, hk, f, rfl⟩; simp; omega
  · intro hlen
    refine ⟨γ.length, by omega, fun i => γ[i.1], ?_⟩
    apply List.ext_getElem (by simp)
    intro i _ _; rw [List.getElem_ofFn]

open Classical in
/-- First-hit stopping set of `D_h` in the ordered-deletion tree from `(R₀, v)`. -/
private def pm_s12Stop (ord : Finset V → V → List V) (d : ℕ) (R₀ D_h : Finset V) (v : V) :
    Finset (List (Fin d)) :=
  (pm_wordsLe d R₀.card).filter (fun σ =>
    (∃ q, SCGen.opState ord (R₀, v) σ = some q ∧ q.2 ∈ D_h) ∧
    ∀ τ, τ <+: σ → τ ≠ σ → ¬ ∃ q, SCGen.opState ord (R₀, v) τ = some q ∧ q.2 ∈ D_h)

private lemma pm_mem_s12Stop {ord : Finset V → V → List V} {d : ℕ} {R₀ D_h : Finset V} {v : V}
    {σ : List (Fin d)} :
    σ ∈ pm_s12Stop ord d R₀ D_h v ↔
      σ.length ≤ R₀.card ∧
      (∃ q, SCGen.opState ord (R₀, v) σ = some q ∧ q.2 ∈ D_h) ∧
      ∀ τ, τ <+: σ → τ ≠ σ → ¬ ∃ q, SCGen.opState ord (R₀, v) τ = some q ∧ q.2 ∈ D_h := by
  classical
  unfold pm_s12Stop
  simp only [mem_filter, pm_mem_wordsLe]

private lemma pm_s12Stop_prefixFree (ord : Finset V → V → List V) (d : ℕ) (R₀ D_h : Finset V)
    (v : V) : SCAng.PrefixFree (pm_s12Stop ord d R₀ D_h v) := by
  intro a ha b hb hab
  rw [pm_mem_s12Stop] at ha hb
  by_contra hne
  exact hb.2.2 a hab hne ha.2.1

/-- **(S12) with arbitrary split** (`proof/sparse.md:160–164`): comparing `occf H b (R₀ \ D_h) v`
and `occf H b R₀ v` using the canonical ordered-deletion tree from `(R₀, v)` (assuming at most `d`
neighbours at the root `v`), with `S_stop = pm_s12Stop` split along any predicate `P`. -/
private lemma pm_s12_split {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, H.degree v ≤ d + 1)
    {b : V → ℝ} (hb0 : ∀ v, 0 ≤ b v) (hb1 : ∀ v, b v ≤ lamc d)
    {pstar : ℝ} (_hpstar1 : 1 ≤ pstar)
    (hpsh : ∀ lam t occ : List (Fin d) → ℝ, SCAng.IsHCRows d (pm_pmax d) lam t occ →
      ∀ S : Finset (List (Fin d)), SCAng.PrefixFree S →
        ∑ γ ∈ S, SCAng.pathW (fun δ i => (d : ℝ)⁻¹ * SCAng.rowW d lam t occ δ i) γ ≤
          (∑ γ ∈ S, ((d : ℝ)⁻¹) ^ γ.length) ^ (1 - pstar⁻¹))
    {R₀ D_h : Finset V} {v : V} (hv : v ∈ R₀ \ D_h)
    {ord₀ : Finset V → V → List V} (hord₀ : SCGen.IsSlotOrder H ord₀)
    (hroot : (ord₀ R₀ v).length ≤ d)
    {pmin_val : ℝ} (hpmin_pos : 0 < pmin_val)
    (hlo0 : pmin_val ≤ SCGen.occf H b R₀ v) (hlo1 : pmin_val ≤ SCGen.occf H b (R₀ \ D_h) v)
    (P : List (Fin d) → Prop) [DecidablePred P] :
    |Real.log (SCGen.occf H b (R₀ \ D_h) v / SCGen.occf H b R₀ v)| ≤
      (2 * am_A0 d / pmin_val) *
        ((∑ σ ∈ (pm_s12Stop ord₀ d R₀ D_h v).filter P, ((d : ℝ)⁻¹) ^ σ.length) ^ (1 - pstar⁻¹) +
         (∑ σ ∈ (pm_s12Stop ord₀ d R₀ D_h v).filter (fun σ => ¬ P σ), ((d : ℝ)⁻¹) ^ σ.length) ^
           (1 - pstar⁻¹)) := by
  classical
  set b₁ : V → ℝ := fun w => if w ∈ D_h then 0 else b w
  have hb₁0 : ∀ w, 0 ≤ b₁ w := fun w => by dsimp only [b₁]; split_ifs <;> [exact le_rfl; exact hb0 w]
  have hb₁1 : ∀ w, b₁ w ≤ lamc d := fun w => by
    dsimp only [b₁]; split_ifs <;> [exact (lamc_pos hd).le; exact hb1 w]
  have hvR₀ : v ∈ R₀ := (mem_sdiff.1 hv).1
  set R := R₀.card
  set z₀ : List (Fin d) → ℝ := SCGen.opZ H b ord₀ R₀ v
  set z₁ : List (Fin d) → ℝ := SCGen.opZ H b₁ ord₀ R₀ v
  set y₀ : List (Fin d) → ℝ := fun γ => am_ang (z₀ γ)
  set y₁ : List (Fin d) → ℝ := fun γ => am_ang (z₁ γ)
  have hVT₀ : SCAng.IsVacTree d R (SCGen.opAct b ord₀ R₀ v) z₀ :=
    SCGen.op_isVacTree hd hdeg b hb0 hb1 hord₀ R₀ hvR₀ hroot R
  have hVT₁ : SCAng.IsVacTree d R (SCGen.opAct b₁ ord₀ R₀ v) z₁ :=
    SCGen.op_isVacTree hd hdeg b₁ hb₁0 hb₁1 hord₀ R₀ hvR₀ hroot R
  have hAT₀ := hVT₀.toAng hd
  have hAT₁ := hVT₁.toAng hd
  -- Choose MVT occupancy vector p_θ(γ) at every node γ of length < R where opState ≠ none and ¬hitsD
  have hstep_ex : ∀ γ : List (Fin d), ∃ p : Fin d → ℝ,
      (∀ i, 0 ≤ p i ∧ p i ≤ pm_pmax d) ∧
      (γ.length < R → (∀ σ ∈ pm_s12Stop ord₀ d R₀ D_h v, ¬ σ <+: γ) →
        |y₀ γ - y₁ γ| ≤
          ∑ i : Fin d, (d : ℝ)⁻¹ * SCAng.angW d (SCGen.opAct b ord₀ R₀ v γ) p i *
            |y₀ (γ ++ [i]) - y₁ (γ ++ [i])|) := by
    intro γ
    by_cases hcond : γ.length < R ∧ (∀ σ ∈ pm_s12Stop ord₀ d R₀ D_h v, ¬ σ <+: γ)
    · rcases hst : SCGen.opState ord₀ (R₀, v) γ with _ | q
      · refine ⟨fun _ => 0, fun _ => ⟨le_rfl, pm_pmax_nonneg hd⟩, fun _ _ => ?_⟩
        have hz0 : z₀ γ = 1 := by dsimp only [z₀, SCGen.opZ]; rw [hst]
        have hz1 : z₁ γ = 1 := by dsimp only [z₁, SCGen.opZ]; rw [hst]
        have hy_eq : y₀ γ = y₁ γ := by dsimp only [y₀, y₁]; rw [hz0, hz1]
        rw [hy_eq, sub_self, abs_zero]
        exact sum_nonneg fun i _ => mul_nonneg (mul_nonneg (by positivity)
          (by unfold SCAng.angW; positivity)) (abs_nonneg _)
      · -- q.2 ∉ D_h because otherwise a shortest hitting prefix would lie in pm_s12Stop
        have hq_notD : q.2 ∉ D_h := by
          intro hqD
          have hex : ∃ n ≤ γ.length, ∃ q', SCGen.opState ord₀ (R₀, v) (γ.take n) = some q' ∧ q'.2 ∈ D_h :=
            ⟨γ.length, le_rfl, q, by rw [List.take_length]; exact hst, hqD⟩
          let n₀ := Nat.find hex
          have hn₀ := Nat.find_spec hex
          have hσ_mem : γ.take n₀ ∈ pm_s12Stop ord₀ d R₀ D_h v := by
            rw [pm_mem_s12Stop]
            refine ⟨by rw [List.length_take]; omega, hn₀.2, fun τ hτ hne hhit => ?_⟩
            have hτ_len : τ.length < n₀ := by
              have hle := hτ.length_le
              rw [List.length_take, Nat.min_eq_left hn₀.1] at hle
              rcases hle.lt_or_eq with hlt | heq
              · exact hlt
              · exfalso; apply hne
                obtain ⟨rest, hrest⟩ := hτ
                have hr0 : rest.length = 0 := by
                  have := congrArg List.length hrest
                  rw [List.length_append, List.length_take, Nat.min_eq_left hn₀.1] at this; omega
                rw [List.eq_nil_of_length_eq_zero hr0, List.append_nil] at hrest; exact hrest
            have hτ_eq : τ = γ.take τ.length := by
              have hpre : τ <+: γ := hτ.trans (List.take_prefix n₀ γ)
              obtain ⟨rest, hrest⟩ := hpre
              rw [← hrest, List.take_left]
            exact Nat.find_min hex hτ_len ⟨by omega, hτ_eq ▸ hhit⟩
          exact hcond.2 (γ.take n₀) hσ_mem (List.take_prefix n₀ γ)
        have hact_eq : SCGen.opAct b₁ ord₀ R₀ v γ = SCGen.opAct b ord₀ R₀ v γ := by
          unfold SCGen.opAct; rw [hst]; dsimp only [b₁]; rw [if_neg hq_notD]
        have hr₀ := hAT₀.recur γ hcond.1
        have hr₁ := hAT₁.recur γ hcond.1
        rw [hact_eq] at hr₁
        have hrg₀ : ∀ i : Fin d, 0 ≤ y₀ (γ ++ [i]) ∧ y₀ (γ ++ [i]) ≤ am_A0 d := fun i =>
          hAT₀.range (γ ++ [i]) (by simp; omega)
        have hrg₁ : ∀ i : Fin d, 0 ≤ y₁ (γ ++ [i]) ∧ y₁ (γ ++ [i]) ≤ am_A0 d := fun i =>
          hAT₁.range (γ ++ [i]) (by simp; omega)
        obtain ⟨p, hpbd, hdiff⟩ := pm_angF_diff_le hd (hAT₀.act_nonneg γ hcond.1)
          (hAT₀.act_le γ hcond.1) (fun i => y₀ (γ ++ [i])) (fun i => y₁ (γ ++ [i]))
          (fun i => (hrg₀ i).1) (fun i => (hrg₀ i).2) (fun i => (hrg₁ i).1) (fun i => (hrg₁ i).2)
        refine ⟨p, hpbd, fun _ _ => ?_⟩
        dsimp only [y₀, y₁]; rw [hr₀, hr₁]; exact hdiff
    · exact ⟨fun _ => 0, fun _ => ⟨le_rfl, pm_pmax_nonneg hd⟩, fun h1 h2 => absurd ⟨h1, h2⟩ hcond⟩
  choose p_choice hp_bd hp_diff using hstep_ex
  -- Build single occupancy function `occ` for `IsHCRows`
  let occ : List (Fin d) → ℝ := fun γ =>
    if h : γ = [] then 0 else p_choice γ.dropLast (γ.getLast h)
  have hocc_app : ∀ (γ : List (Fin d)) (i : Fin d), occ (γ ++ [i]) = p_choice γ i := by
    intro γ i
    dsimp only [occ]
    rw [dif_neg (List.append_ne_nil_of_right_ne_nil γ (List.cons_ne_nil i []))]
    simp [List.dropLast_append_of_ne_nil]
  have hrows : SCAng.IsHCRows d (pm_pmax d) (SCGen.opAct b ord₀ R₀ v) (fun _ => 0) occ := by
    refine ⟨?_, ?_, fun _ => le_rfl, ?_, ?_⟩
    · intro γ; unfold SCGen.opAct; cases SCGen.opState ord₀ (R₀, v) γ <;> [exact le_rfl; exact hb0 _]
    · intro γ; unfold SCGen.opAct
      cases SCGen.opState ord₀ (R₀, v) γ <;> [exact (lamc_pos hd).le; exact hb1 _]
    · intro γ i; rw [hocc_app]; exact (hp_bd γ i).1
    · intro γ i; rw [hocc_app]; exact (hp_bd γ i).2
  let ν : List (Fin d) → Fin d → ℝ := fun γ i =>
    (d : ℝ)⁻¹ * SCAng.rowW d (SCGen.opAct b ord₀ R₀ v) (fun _ => 0) occ γ i
  have hν_eq : ∀ γ i, ν γ i = (d : ℝ)⁻¹ * SCAng.angW d (SCGen.opAct b ord₀ R₀ v γ) (p_choice γ) i := by
    intro γ i
    dsimp only [ν]
    unfold SCAng.rowW SCAng.infW
    simp only [mul_zero, neg_zero, Real.exp_zero, one_mul, mul_one, hocc_app]
  set S_stop := pm_s12Stop ord₀ d R₀ D_h v
  have hS_pf := pm_s12Stop_prefixFree ord₀ d R₀ D_h v
  have hS_len : ∀ σ ∈ S_stop, σ.length ≤ R := fun σ hσ =>
    (pm_mem_s12Stop.1 hσ).1
  have hsup := SCAng.superMean_le R ν (fun γ => |y₀ γ - y₁ γ|) S_stop
    (fun γ i => mul_nonneg (by positivity) (SCAng.rowW_nonneg _ _ _ _ _ _))
    hS_pf hS_len
    (fun γ hγ hγS => by
      simp_rw [hν_eq]; exact hp_diff γ hγ hγS)
    (fun γ hγ _ => by
      have hnone := pm_opState_none_of_card_le hord₀ (p := (R₀, v)) (γ := γ) hvR₀ (by dsimp only; omega)
      have hz0 : z₀ γ = 1 := by dsimp only [z₀, SCGen.opZ]; rw [hnone]
      have hz1 : z₁ γ = 1 := by dsimp only [z₁, SCGen.opZ]; rw [hnone]
      dsimp only [y₀, y₁]; rw [hz0, hz1, sub_self, abs_zero])
  have hdiff_le : |y₀ [] - y₁ []| ≤ am_A0 d * ∑ σ ∈ S_stop, SCAng.pathW ν σ := by
    refine hsup.trans ?_
    rw [mul_sum]
    refine sum_le_sum fun σ hσ => ?_
    have h0 := hAT₀.range σ (hS_len σ hσ)
    have h1 := hAT₁.range σ (hS_len σ hσ)
    have habs : |y₀ σ - y₁ σ| ≤ am_A0 d := by rw [abs_le]; constructor <;> linarith
    have hpw : 0 ≤ SCAng.pathW ν σ :=
      SCAng.pathW_nonneg (fun γ i => mul_nonneg (by positivity) (SCAng.rowW_nonneg _ _ _ _ _ _)) σ
    nlinarith
  -- Split S_stop along P and apply hpsh to each piece
  have hsplit : ∑ σ ∈ S_stop, SCAng.pathW ν σ =
      (∑ σ ∈ S_stop.filter P, SCAng.pathW ν σ) +
      (∑ σ ∈ S_stop.filter (fun σ => ¬ P σ), SCAng.pathW ν σ) :=
    (sum_filter_add_sum_filter_not S_stop P _).symm
  have hpf1 : SCAng.PrefixFree (S_stop.filter P) :=
    fun a ha b hb => hS_pf a (mem_filter.1 ha).1 b (mem_filter.1 hb).1
  have hpf2 : SCAng.PrefixFree (S_stop.filter (fun σ => ¬ P σ)) :=
    fun a ha b hb => hS_pf a (mem_filter.1 ha).1 b (mem_filter.1 hb).1
  have hpsh1 := hpsh _ _ _ hrows (S_stop.filter P) hpf1
  have hpsh2 := hpsh _ _ _ hrows (S_stop.filter (fun σ => ¬ P σ)) hpf2
  -- Bridge |log(occ(R₀ \ D_h) / occ(R₀))| ≤ (2 / pmin_val) * |y₀ [] - y₁ []|
  have hz0_root : z₀ [] = SCGen.vacf H b R₀ v := rfl
  have hz1_root : z₁ [] = SCGen.vacf H b₁ R₀ v := rfl
  have hocc_eq1 : SCGen.occf H b (R₀ \ D_h) v = SCGen.occf H b₁ R₀ v :=
    (pm_occf_zero_set H b hb0 R₀ D_h hv).symm
  have hZ0 : SCGen.Zf H b R₀ ≠ 0 := (lt_of_lt_of_le one_pos (SCGen.one_le_Zf hb0 R₀)).ne'
  have hZ1 : SCGen.Zf H b₁ R₀ ≠ 0 := (lt_of_lt_of_le one_pos (SCGen.one_le_Zf hb₁0 R₀)).ne'
  have hvac0_pos : 0 < z₀ [] := by
    have := (hVT₀.range hd [] (Nat.zero_le _)).1
    have := lamc_pos hd; linarith [show (0 : ℝ) < 1 / (1 + lamc d) by positivity]
  have hvac1_pos : 0 < z₁ [] := by
    have := (hVT₁.range hd [] (Nat.zero_le _)).1
    have := lamc_pos hd; linarith [show (0 : ℝ) < 1 / (1 + lamc d) by positivity]
  have hv0_eq := cs_v_eq hvac0_pos (hVT₀.range hd [] (Nat.zero_le _)).2
  have hv1_eq := cs_v_eq hvac1_pos (hVT₁.range hd [] (Nat.zero_le _)).2
  have hoccdiff : |SCGen.occf H b (R₀ \ D_h) v - SCGen.occf H b R₀ v| ≤ 2 * |y₀ [] - y₁ []| := by
    rw [hocc_eq1, pm_occf_eq_one_sub_vacf b₁ hvR₀ hZ1, pm_occf_eq_one_sub_vacf b hvR₀ hZ0,
      ← hz0_root, ← hz1_root, hv0_eq, hv1_eq]
    have hlip := cs_tanh_sq_lip (y₁ []) (y₀ [])
    rw [abs_sub_comm (y₁ [])] at hlip
    calc |(1 - (1 - Real.tanh (y₁ []) ^ 2)) - (1 - (1 - Real.tanh (y₀ []) ^ 2))|
        = |Real.tanh (y₁ []) ^ 2 - Real.tanh (y₀ []) ^ 2| := by congr 1; ring
      _ ≤ 2 * |y₀ [] - y₁ []| := hlip
  have hlog := pm_abs_log_div_le hpmin_pos hlo1 hlo0
  have hA0 := cs_A0_pos hd
  calc |Real.log (SCGen.occf H b (R₀ \ D_h) v / SCGen.occf H b R₀ v)|
      ≤ |SCGen.occf H b (R₀ \ D_h) v - SCGen.occf H b R₀ v| / pmin_val := hlog
    _ ≤ (2 * |y₀ [] - y₁ []|) / pmin_val := div_le_div_of_nonneg_right hoccdiff hpmin_pos.le
    _ ≤ (2 * (am_A0 d * ∑ σ ∈ S_stop, SCAng.pathW ν σ)) / pmin_val := by
        refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdiff_le (by norm_num))
          hpmin_pos.le
    _ = (2 * am_A0 d / pmin_val) * ∑ σ ∈ S_stop, SCAng.pathW ν σ := by ring
    _ ≤ (2 * am_A0 d / pmin_val) *
        ((∑ σ ∈ S_stop.filter P, ((d : ℝ)⁻¹) ^ σ.length) ^ (1 - pstar⁻¹) +
         (∑ σ ∈ S_stop.filter (fun σ => ¬ P σ), ((d : ℝ)⁻¹) ^ σ.length) ^ (1 - pstar⁻¹)) := by
        rw [hsplit]
        exact mul_le_mul_of_nonneg_left (add_le_add hpsh1 hpsh2) (by positivity)

end s12

/-! ## Section 5: Crossing decomposition, (S11) on initial & final arms, and middle spacing -/

section s11

variable {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]
  {X : Finset V} {par : V → Option V}

private lemma pm_sum_biUnion_le {ι α : Type*} [DecidableEq α] {s : Finset ι}
    {t : ι → Finset α} {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [biUnion_insert, sum_insert ha, ← sdiff_union_self_eq_union,
      sum_union disjoint_sdiff_self_left]
    exact add_le_add (sum_le_sum_of_subset_of_nonneg sdiff_subset fun _ _ _ => hf _) ih

private lemma pm_chain_rooted {L : List V} (hch : L.IsChain H.Adj)
    {v₀ : V} (hh : L.head? = some v₀) (hr₀ : Rooted H X v₀) :
    ∀ v ∈ L, Rooted H X v := by
  intro v hv
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hv
  have hgo : ∀ m (hm : m < L.length), Rooted H X L[m] := by
    intro m
    induction m with
    | zero =>
      intro hm
      have h0 : L[0]'hm = v₀ :=
        Option.some.inj ((List.getElem?_eq_getElem hm).symm.trans (List.head?_eq_getElem?.symm.trans hh))
      rwa [h0]
    | succ m ih =>
      intro hm
      exact a7_unus_rooted_of_adj (ih (by omega)) (List.isChain_iff_getElem.1 hch m hm).symm
  exact hgo k hk

private lemma pm_list_countP_eq_card_filter_range {α : Type*} (p : α → Bool) :
    ∀ (l : List α), l.countP p =
      ((range l.length).filter (fun h => ∃ hh : h < l.length, p l[h] = true)).card := by
  intro l
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.countP_cons, List.length_cons, ih]
    set S := (range (l.length + 1)).filter (fun h =>
      ∃ hh : h < l.length + 1, p ((a :: l)[h]'hh) = true)
    set T := (range l.length).filter (fun h => ∃ hh : h < l.length, p l[h] = true)
    have hsplit : S = (if p a = true then {0} else ∅) ∪ T.image (· + 1) := by
      ext h
      simp only [S, T, mem_filter, mem_range, mem_union, mem_image]
      cases h with
      | zero =>
        split_ifs with hpa
        · simp [hpa]
        · simp [hpa]
      | succ h =>
        have hnot0 : h + 1 ∉ (if p a = true then ({0} : Finset ℕ) else ∅) := by
          split_ifs <;> simp
        simp only [hnot0, false_or, Nat.add_right_cancel_iff, exists_eq_right]
        constructor
        · rintro ⟨hlt, _, hp⟩; exact ⟨by omega, by omega, by simpa using hp⟩
        · rintro ⟨hlt, _, hp⟩; exact ⟨by omega, by omega, by simpa using hp⟩
    have hdisj : Disjoint (if p a = true then ({0} : Finset ℕ) else ∅) (T.image (· + 1)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [mem_image] at hx2
      obtain ⟨y, _, rfl⟩ := hx2
      split_ifs at hx1 <;> simp at hx1
    rw [hsplit, card_union_of_disjoint hdisj, card_image_of_injective _ (fun _ _ h => by omega)]
    cases hp : p a <;> simp [Nat.add_comm]

open Classical in
/-- The set of step indices `h < Γ.length` at which `Γ` traverses a chord. -/
private def pm_chordIdxs (H : SimpleGraph V) (X : Finset V) (par : V → Option V)
    (i : V) (Γ : List (Finset V × V)) : Finset ℕ :=
  (range Γ.length).filter (fun h =>
    ∃ hh : h + 1 < (opVerts i Γ).length,
      s((opVerts i Γ)[h]'(by omega), (opVerts i Γ)[h + 1]'hh) ∈ chords H X par)

private lemma pm_chordIdxs_card (H : SimpleGraph V) (X : Finset V) (par : V → Option V)
    (i : V) (Γ : List (Finset V × V)) :
    (pm_chordIdxs H X par i Γ).card = nChords H X par i Γ := by
  classical
  unfold nChords
  rw [pm_list_countP_eq_card_filter_range]
  have hlen : ((opVerts i Γ).zip (Γ.map Prod.snd)).length = Γ.length := by
    rw [List.length_zip, List.length_map]; simp [opVerts]
  congr 1
  ext h
  simp only [pm_chordIdxs, mem_filter, mem_range, hlen]
  constructor
  · rintro ⟨hlt, hh, hch⟩
    refine ⟨hlt, by omega, ?_⟩
    rw [List.getElem_zip]
    simp only [decide_eq_true_eq, List.getElem_map]
    have h1 : (opVerts i Γ)[h + 1]'hh = (Γ[h]'hlt).2 := by simp [opVerts]
    rwa [← h1]
  · rintro ⟨hlt, hh, hdec⟩
    have hh' : h + 1 < (opVerts i Γ).length := by simp [opVerts]; omega
    refine ⟨hlt, hh', ?_⟩
    rw [List.getElem_zip] at hdec
    simp only [decide_eq_true_eq, List.getElem_map] at hdec
    have h1 : (opVerts i Γ)[h + 1]'hh' = (Γ[h]'hlt).2 := by simp [opVerts]
    rwa [h1]

/-- **Crossing decomposition** of a multiple-crossing ordered path `Γ ∈ opaths ord J i j`
(`nChords Γ ≠ 1`, `i ∈ Y'`, `j ∈ Y'.erase i`): extracts the first chord index `h₁`, last chord
index `h₂`, endpoints `x, x', y', y`, middle length `t = h₂ + 1 - h₁`, and proves usability,
crowding at scale `t`, spacing `k_* ≤ 1 + t / L`, and the `Γ_init ++ Γ_mid ++ Γ_fin` split. -/
private lemma pm_cross_decomp {d L : ℕ} (hd : 2 ≤ d) {a : ℝ} (ha : 0 < a)
    (hpar : IsBFSForest H X par) {Y' Y : Finset V} (hY'Y : Y' ⊆ Y) (hYX : Y ⊆ X)
    (hfar : FarFromD H (crowdSet H X par L) Y') {u : V → ℝ} (hu : LabelsAdm a X Y' Y u)
    {ω : Finset V} {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder H ord)
    {i j : V} (hi : i ∈ Y') (hj : j ∈ Y'.erase i)
    {Γ : List (Finset V × V)} (hΓ : Γ ∈ SCGen.opaths ord (jSet H (extAct d X u) (crowdSet H X par L) ω) i j)
    (hnc : nChords H X par i Γ ≠ 1) :
    let J := jSet H (extAct d X u) (crowdSet H X par L) ω
    let I_ch := pm_chordIdxs H X par i Γ
    let L_v := opVerts i Γ
    ∃ (h₁ h₂ : ℕ) (hh₁ : h₁ + 1 < L_v.length) (hh₂ : h₂ + 1 < L_v.length),
      let x := L_v[h₁]'(by omega)
      let x' := L_v[h₁ + 1]'hh₁
      let y' := L_v[h₂]'(by omega)
      let y := L_v[h₂ + 1]'hh₂
      let t := h₂ + 1 - h₁
      2 ≤ I_ch.card ∧
      h₁ < h₂ ∧
      (∀ h ∈ I_ch, h₁ ≤ h ∧ h ≤ h₂) ∧
      h₁ ∈ I_ch ∧ h₂ ∈ I_ch ∧
      1 ≤ t ∧ t ≤ Fintype.card V ∧
      (I_ch.card - 1) * (L + 2) + 1 ≤ t ∧
      s(x, x') ∈ chords H X par ∧ s(y', y) ∈ chords H X par ∧
      s(x, x') ≠ s(y', y) ∧
      Usable H X par J Y' (x, x') ∧ Usable H X par J Y' (y, y') ∧
      Crowded H X par t s(x, x') ∧ Crowded H X par t s(y', y) ∧
      depth H X x = h₁ ∧ treeRoot H X par x = i ∧
      (∀ k (hk : k ≤ h₁), L_v[k]'(by omega) = armAt H X par x (h₁ - k)) ∧
      depth H X y = Γ.length - (h₂ + 1) ∧ treeRoot H X par y = j ∧
      (∀ k (hk : h₂ + 1 + k < L_v.length), L_v[h₂ + 1 + k]'hk = armAt H X par y k) := by
  classical
  set J := jSet H (extAct d X u) (crowdSet H X par L) ω
  set I_ch := pm_chordIdxs H X par i Γ
  set L_v := opVerts i Γ
  have hjY' : j ∈ Y' := (mem_erase.1 hj).2
  have hij : i ≠ j := (mem_erase.1 hj).1.symm
  have hiJ : i ∈ J := pm_mem_jSet_of_Y' hd ha hY'Y hYX hfar hu hi
  have hne0 := pm_nChords_ne_zero_of_ne hpar hord hiJ (hYX (hY'Y hi)) (hYX (hY'Y hjY')) hij hΓ
  have hcard_eq : I_ch.card = nChords H X par i Γ := pm_chordIdxs_card H X par i Γ
  have hcard2 : 2 ≤ I_ch.card := by omega
  have hne : I_ch.Nonempty := card_pos.1 (by omega)
  set h₁ := I_ch.min' hne
  set h₂ := I_ch.max' hne
  have hh₁_mem : h₁ ∈ I_ch := min'_mem I_ch hne
  have hh₂_mem : h₂ ∈ I_ch := max'_mem I_ch hne
  have hbounds : ∀ h ∈ I_ch, h₁ ≤ h ∧ h ≤ h₂ := fun h hh => ⟨min'_le I_ch h hh, le_max' I_ch h hh⟩
  have hh₁_lt_h₂ : h₁ < h₂ := by
    rcases (hbounds h₂ hh₂_mem).1.lt_or_eq with hlt | heq
    · exact hlt
    · exfalso
      have hsub : I_ch ⊆ {h₁} := fun h hh => by
        rw [mem_singleton]; have := hbounds h hh; omega
      have := card_le_card hsub; simp at this; omega
  have hLv_len : L_v.length = Γ.length + 1 := by simp [L_v, opVerts]
  have hh₁_lt : h₁ < Γ.length := mem_range.1 (mem_filter.1 hh₁_mem).1
  have hh₂_lt : h₂ < Γ.length := mem_range.1 (mem_filter.1 hh₂_mem).1
  have hh₁ : h₁ + 1 < L_v.length := by omega
  have hh₂ : h₂ + 1 < L_v.length := by omega
  obtain ⟨hdesc, hend⟩ := pm_opathsN_mem (J.card + 1) J i j Γ hΓ
  obtain ⟨hnd, hch, hmemJ, _, _⟩ := pm_isDesc_inv hord Γ J i hiJ hdesc
  have hL_root : ∀ v ∈ L_v, Rooted H X v :=
    pm_chain_rooted hch (by simp [L_v, opVerts]) ⟨i, hYX (hY'Y hi), Reachable.refl i⟩
  have hL_notD : ∀ v ∈ L_v, v ∉ crowdSet H X par L := fun v hv =>
    (mem_filter.1 (hmemJ v hv)).2.1
  set x := L_v[h₁]'(by omega)
  set x' := L_v[h₁ + 1]'hh₁
  set y' := L_v[h₂]'(by omega)
  set y := L_v[h₂ + 1]'hh₂
  set t := h₂ + 1 - h₁
  have hx_ch : s(x, x') ∈ chords H X par := (mem_filter.1 hh₁_mem).2.2
  have hy_ch : s(y', y) ∈ chords H X par := (mem_filter.1 hh₂_mem).2.2
  have hch_ne : s(x, x') ≠ s(y', y) := by
    intro heq
    rcases Sym2.eq_iff.1 heq with ⟨h1, _⟩ | ⟨h1, _⟩
    · have hfin : (⟨h₁, by omega⟩ : Fin L_v.length) = ⟨h₂, by omega⟩ :=
        List.nodup_iff_injective_getElem.1 hnd h1
      have : h₁ = h₂ := congrArg Fin.val hfin; omega
    · have hfin : (⟨h₁, by omega⟩ : Fin L_v.length) = ⟨h₂ + 1, hh₂⟩ :=
        List.nodup_iff_injective_getElem.1 hnd h1
      have : h₁ = h₂ + 1 := congrArg Fin.val hfin; omega
  -- Pairwise spacing between distinct indices in I_ch: a < b ⇒ a + L + 2 ≤ b
  have hgap : ∀ a ∈ I_ch, ∀ b ∈ I_ch, a < b → a + L + 2 ≤ b := by
    intro a ha b hb hab
    have ha_lt : a < Γ.length := mem_range.1 (mem_filter.1 ha).1
    have hb_lt : b < Γ.length := mem_range.1 (mem_filter.1 hb).1
    have hea : s(L_v[a]'(by omega), L_v[a + 1]'(by omega)) ∈ chords H X par :=
      (mem_filter.1 ha).2.2
    have heb : s(L_v[b]'(by omega), L_v[b + 1]'(by omega)) ∈ chords H X par :=
      (mem_filter.1 hb).2.2
    have hab_ne : s(L_v[a]'(by omega), L_v[a + 1]'(by omega)) ≠
        s(L_v[b]'(by omega), L_v[b + 1]'(by omega)) := by
      intro heq
      rcases Sym2.eq_iff.1 heq with ⟨h1, _⟩ | ⟨h1, _⟩
      · have hfin : (⟨a, by omega⟩ : Fin L_v.length) = ⟨b, by omega⟩ :=
          List.nodup_iff_injective_getElem.1 hnd h1
        have : a = b := congrArg Fin.val hfin; omega
      · have hfin : (⟨a, by omega⟩ : Fin L_v.length) = ⟨b + 1, by omega⟩ :=
          List.nodup_iff_injective_getElem.1 hnd h1
        have : a = b + 1 := congrArg Fin.val hfin; omega
    -- Subchain from L_v[a + 1] to L_v[b] has length b - (a + 1) + 1
    let sub := (L_v.drop (a + 1)).take (b - a)
    have hsub_len : sub.length = b - a := by
      simp [sub, List.length_take, List.length_drop]; omega
    have hsub_ch : sub.IsChain H.Adj := (hch.drop (a + 1)).take (b - a)
    have hsub_h : sub.head? = some (L_v[a + 1]'(by omega)) := by
      dsimp only [sub]
      rw [List.head?_take, if_neg (by omega), List.head?_drop, List.getElem?_eq_getElem (by omega)]
    have hsub_l : sub.getLast? = some (L_v[b]'(by omega)) := by
      rw [List.getLast?_eq_getElem?, hsub_len, List.getElem?_eq_getElem (by omega)]
      dsimp only [sub]
      rw [List.getElem_take, List.getElem_drop]
      congr 2; omega
    obtain ⟨p, hp⟩ := pm_walk_of_chain sub _ _ hsub_ch hsub_h hsub_l
    have hdist := pm_chord_dist_gt_L hea heb hab_ne (Sym2.mem_mk_right _ _) (Sym2.mem_mk_left _ _)
      (hL_notD _ (List.getElem_mem _)) p
    rw [hp, hsub_len] at hdist; omega
  -- Disjoint intervals [a, a + L + 2) inside [h₁, h₂ + L + 2) give (|I_ch| - 1)(L + 2) + 1 ≤ t
  have hspacing : (I_ch.card - 1) * (L + 2) + 1 ≤ t := by
    have hdisj : (I_ch : Set ℕ).PairwiseDisjoint (fun a => Ico a (a + L + 2)) := by
      intro a ha b hb hne
      simp only [Function.onFun, Finset.disjoint_left, mem_Ico]
      intro m hm1 hm2
      rcases lt_or_gt_of_ne hne with h | h
      · have := hgap a ha b hb h; omega
      · have := hgap b hb a ha h; omega
    have hsub : I_ch.biUnion (fun a => Ico a (a + L + 2)) ⊆ Ico h₁ (h₂ + L + 2) := by
      intro m hm
      obtain ⟨a, ha, hm⟩ := mem_biUnion.1 hm
      rw [mem_Ico] at hm ⊢
      have := hbounds a ha; omega
    have hcard_u : (I_ch.biUnion (fun a => Ico a (a + L + 2))).card = I_ch.card * (L + 2) := by
      rw [card_biUnion hdisj]
      calc ∑ a ∈ I_ch, (Ico a (a + L + 2)).card = ∑ _a ∈ I_ch, (L + 2) := by
            refine sum_congr rfl fun a _ => ?_; rw [Nat.card_Ico]; omega
        _ = I_ch.card * (L + 2) := by rw [sum_const, smul_eq_mul]
    have hle := card_le_card hsub
    rw [hcard_u, Nat.card_Ico] at hle
    have : (I_ch.card - 1) * (L + 2) + (L + 2) = I_ch.card * (L + 2) := by
      cases h : I_ch.card with
      | zero => omega
      | succ k => simp [Nat.succ_mul]
    omega
  -- Crowding at scale t via the subchain from x = L_v[h₁] to y = L_v[h₂ + 1]
  have hmid_walk : ∃ p : H.Walk x y, p.length = t := by
    let sub := (L_v.drop h₁).take (t + 1)
    have hsub_len : sub.length = t + 1 := by
      simp [sub, List.length_take, List.length_drop]; omega
    have hsub_ch : sub.IsChain H.Adj := (hch.drop h₁).take (t + 1)
    have hsub_h : sub.head? = some x := by
      dsimp only [sub]
      rw [List.head?_take, if_neg (by omega), List.head?_drop, List.getElem?_eq_getElem (by omega)]
    have hsub_l : sub.getLast? = some y := by
      rw [List.getLast?_eq_getElem?, hsub_len, List.getElem?_eq_getElem (by omega)]
      dsimp only [sub]
      rw [List.getElem_take, List.getElem_drop]
      congr 2; omega
    obtain ⟨p, hp⟩ := pm_walk_of_chain sub x y hsub_ch hsub_h hsub_l
    exact ⟨p, by rw [hp, hsub_len]; omega⟩
  obtain ⟨pmid, hpmid⟩ := hmid_walk
  have hcr_x : Crowded H X par t s(x, x') :=
    ⟨s(y', y), hy_ch, hch_ne.symm, x, Sym2.mem_mk_left _ _, y, Sym2.mem_mk_right _ _, pmid, hpmid.le⟩
  have hcr_y : Crowded H X par t s(y', y) :=
    ⟨s(x, x'), hx_ch, hch_ne, y, Sym2.mem_mk_right _ _, x, Sym2.mem_mk_left _ _, pmid.reverse,
      by rw [Walk.length_reverse]; exact hpmid.le⟩
  -- Initial forest segment L_v.take (h₁ + 1)
  let initL := L_v.take (h₁ + 1)
  have hinit_len : initL.length = h₁ + 1 := by simp [initL, List.length_take]; omega
  have hinit_nd : initL.Nodup := List.Nodup.sublist (List.take_sublist _ _) hnd
  have hinit_ch : initL.IsChain (forestG H par).Adj := by
    rw [List.isChain_iff_getElem]
    intro k hk
    have hk' : k < h₁ := by omega
    have hk1 : k + 1 < L_v.length := by omega
    have hk0 : k < L_v.length := by omega
    have hget1 : initL[k] = L_v[k]'hk0 := List.getElem_take
    have hget2 : initL[k + 1] = L_v[k + 1]'hk1 := List.getElem_take
    rw [hget1, hget2]
    have hnot_ch : s(L_v[k]'hk0, L_v[k + 1]'hk1) ∉ chords H X par := by
      intro hmem
      have hkI : k ∈ I_ch := mem_filter.2 ⟨mem_range.2 (by omega), hk1, hmem⟩
      have := (hbounds k hkI).1; omega
    exact pm_forestAdj_of_not_chord (List.isChain_iff_getElem.1 hch k hk1)
      (hL_root _ (List.getElem_mem hk0)) hnot_ch
  have hinit_h : initL.head? = some i := by
    dsimp only [initL]; rw [List.head?_take, if_neg (by omega)]; simp [L_v, opVerts]
  have hinit_l : initL.getLast? = some x := by
    rw [List.getLast?_eq_getElem?, hinit_len, List.getElem?_eq_getElem (by omega)]
    simp [initL, List.getElem_take, x]
  obtain ⟨_, hdx, htrx, harm_x⟩ := pm_forest_from_root_arm hpar hinit_nd hinit_ch (hYX (hY'Y hi))
    hinit_h hinit_l
  rw [hinit_len] at hdx
  have hdx' : depth H X x = h₁ := by omega
  have harm_x' : ∀ k (hk : k ≤ h₁), L_v[k]'(by omega) = armAt H X par x (h₁ - k) := by
    intro k hk
    have hkl : k < initL.length := by omega
    have h1 := harm_x k hkl
    have hget : initL[k]'hkl = L_v[k]'(by omega) := List.getElem_take
    rw [hget] at h1
    have hsub_eq : initL.length - 1 - k = h₁ - k := by omega
    rwa [hsub_eq] at h1
  have harmSet_x : armSet H X par x ⊆ J := by
    intro v hv
    obtain ⟨m, hm, rfl⟩ := mem_image.1 hv
    have hm' : m ≤ h₁ := by have := mem_range.1 hm; omega
    have heq := harm_x' (h₁ - m) (by omega)
    rw [show h₁ - (h₁ - m) = m by omega] at heq
    rw [← heq]
    exact hmemJ _ (List.getElem_mem _)
  -- Final forest segment L_v.drop (h₂ + 1)
  let finL := L_v.drop (h₂ + 1)
  have hfin_len : finL.length = Γ.length - h₂ := by simp [finL, List.length_drop]; omega
  have hfin_nd : finL.Nodup := List.Nodup.sublist (List.drop_sublist _ _) hnd
  have hfin_ch : finL.IsChain (forestG H par).Adj := by
    rw [List.isChain_iff_getElem]
    intro k hk
    have hk1 : h₂ + 1 + k + 1 < L_v.length := by omega
    have hk0 : h₂ + 1 + k < L_v.length := by omega
    have hget1 : finL[k] = L_v[h₂ + 1 + k]'hk0 := List.getElem_drop
    have hget2 : finL[k + 1] = L_v[h₂ + 1 + k + 1]'hk1 := List.getElem_drop
    rw [hget1, hget2]
    have hnot_ch : s(L_v[h₂ + 1 + k]'hk0, L_v[h₂ + 1 + k + 1]'hk1) ∉ chords H X par := by
      intro hmem
      have hkI : h₂ + 1 + k ∈ I_ch := mem_filter.2 ⟨mem_range.2 (by omega), hk1, hmem⟩
      have := (hbounds (h₂ + 1 + k) hkI).2; omega
    exact pm_forestAdj_of_not_chord (List.isChain_iff_getElem.1 hch (h₂ + 1 + k) hk1)
      (hL_root _ (List.getElem_mem hk0)) hnot_ch
  have hfin_h : finL.head? = some y := by
    dsimp only [finL]; rw [List.head?_drop, List.getElem?_eq_getElem hh₂]
  have hfin_l : finL.getLast? = some j := by
    dsimp only [finL]; rw [List.getLast?_drop, if_neg (by omega)]
    cases hΓeq : Γ with
    | nil => simp [hΓeq] at hh₂_lt
    | cons p rest =>
      rw [hΓeq] at hend
      dsimp only [L_v]; rw [hΓeq]; unfold opVerts
      rw [List.map_cons, List.getLast?_cons_cons, ← List.map_cons, List.getLast?_map]
      unfold SCGen.opEnd at hend
      cases hgl : (p :: rest).getLast? with
      | none => simp at hgl
      | some q => rw [hgl] at hend; simp at hend; simp [hend]
  obtain ⟨_, hdy, htry, harm_y⟩ := pm_forest_to_root_arm hpar hfin_nd hfin_ch (hYX (hY'Y hjY'))
    hfin_h hfin_l
  rw [hfin_len] at hdy
  have hdy' : depth H X y = Γ.length - (h₂ + 1) := by omega
  have harm_y' : ∀ k (hk : h₂ + 1 + k < L_v.length), L_v[h₂ + 1 + k]'hk = armAt H X par y k := by
    intro k hk
    have := harm_y k (by omega)
    rwa [List.getElem_drop] at this
  have harmSet_y : armSet H X par y ⊆ J := by
    intro v hv
    obtain ⟨m, hm, rfl⟩ := mem_image.1 hv
    have hm' : m ≤ depth H X y := Nat.lt_succ_iff.1 (mem_range.1 hm)
    rw [← harm_y' m (by omega)]
    exact hmemJ _ (List.getElem_mem _)
  have ht_le_card : t ≤ Fintype.card V := by
    have hcardV : L_v.length ≤ Fintype.card V := by
      have := List.Nodup.length_le_card hnd; exact this
    omega
  exact ⟨h₁, h₂, hh₁, hh₂, hcard2, hh₁_lt_h₂, hbounds, hh₁_mem, hh₂_mem, by omega, ht_le_card,
    hspacing, hx_ch, hy_ch, hch_ne,
    ⟨hmemJ x (List.getElem_mem _), hmemJ x' (List.getElem_mem _), harmSet_x, htrx.symm ▸ hi⟩,
    ⟨hmemJ y (List.getElem_mem _), hmemJ y' (List.getElem_mem _), harmSet_y, htry.symm ▸ hjY'⟩,
    hcr_x, hcr_y, hdx', htrx, harm_x', hdy', htry, harm_y'⟩

/-- **(S11), Class B on the initial arm** (`proof/sparse.md:183`): no stopped path from `v_{k+1}`
to `D_k` on the initial forest segment (`k < h₁`) can avoid `W_*`. -/
private lemma pm_s11_classB_init {d : ℕ} (hpar : IsBFSForest H X par)
    {ord ord₀ : Finset V → V → List V} (hord : SCGen.IsSlotOrder H ord)
    (hord₀ : SCGen.IsSlotOrder H ord₀) {J : Finset V} {i : V} (hiJ : i ∈ J) (hiX : i ∈ X)
    {Γ : List (Finset V × V)} (hdesc : IsDesc ord J i Γ)
    {h₁ : ℕ} (hh₁ : h₁ ≤ Γ.length)
    (hno_ch : ∀ m < h₁, m ∉ pm_chordIdxs H X par i Γ)
    {k : ℕ} (hk : k < h₁) :
    let L_v := opVerts i Γ
    let v_prev := L_v[k]'(by simp [L_v, opVerts]; omega)
    let v_cur := L_v[k + 1]'(by simp [L_v, opVerts]; omega)
    let R₀ := J.erase v_prev
    let D_k := R₀ \ (Γ[k]'(by omega)).1
    (pm_s12Stop ord₀ d R₀ D_k v_cur).filter
      (fun σ => ∀ u ∈ pm_opWalk ord₀ (R₀, v_cur) σ, u ∉ wStar H X par J) = ∅ := by
  classical
  set L_v := opVerts i Γ
  have hLv_len : L_v.length = Γ.length + 1 := by simp [L_v, opVerts]
  set v_prev := L_v[k]'(by omega)
  set v_cur := L_v[k + 1]'(by omega)
  set R₀ := J.erase v_prev
  set D_k := R₀ \ (Γ[k]'(by omega)).1
  obtain ⟨hnd, hch, hmemJ, hsubΓ, hdelΓ⟩ := pm_isDesc_inv hord Γ J i hiJ hdesc
  have hL_root : ∀ v ∈ L_v, Rooted H X v :=
    pm_chain_rooted hch (by simp [L_v, opVerts]) ⟨i, hiX, Reachable.refl i⟩
  have hinit_fch : (L_v.take (h₁ + 1)).IsChain (forestG H par).Adj := by
    rw [List.isChain_iff_getElem]
    intro m hm
    have hm1 : m < h₁ := by rw [List.length_take, Nat.min_eq_left (by omega)] at hm; omega
    have hm_lt1 : m + 1 < L_v.length := by omega
    have hm_lt0 : m < L_v.length := by omega
    have hget1 : (L_v.take (h₁ + 1))[m] = L_v[m]'hm_lt0 := List.getElem_take
    have hget2 : (L_v.take (h₁ + 1))[m + 1] = L_v[m + 1]'hm_lt1 := List.getElem_take
    rw [hget1, hget2]
    have hnc : s(L_v[m]'hm_lt0, L_v[m + 1]'hm_lt1) ∉ chords H X par := fun hc =>
      hno_ch m hm1 (mem_filter.2 ⟨mem_range.2 (by omega), hm_lt1, hc⟩)
    exact pm_forestAdj_of_not_chord (List.isChain_iff_getElem.1 hch m hm_lt1)
      (hL_root _ (List.getElem_mem hm_lt0)) hnc
  have hvcur_eq : (Γ[k]'(by omega)).2 = v_cur := by simp [v_cur, L_v, opVerts]
  have hvcur_in_Γk : v_cur ∈ (Γ[k]'(by omega)).1 := by
    rw [← hvcur_eq]; exact (hsubΓ _ (List.getElem_mem _)).1
  have hvcur_R₀ : v_cur ∈ R₀ := (hdelΓ k (by omega)).1 hvcur_in_Γk
  rw [eq_empty_iff_forall_notMem]
  intro σ hσ
  rw [mem_filter, pm_mem_s12Stop] at hσ
  obtain ⟨⟨_, ⟨q, hst, hqD⟩, _⟩, hnoW⟩ := hσ
  set P := pm_opWalk ord₀ (R₀, v_cur) σ
  obtain ⟨_, hPh, hPl, hPnd, hPchH, hPmemR₀⟩ := pm_opWalk_spec hord₀ σ (R₀, v_cur) q hvcur_R₀ hst
  have hPne : P ≠ [] := by intro h; have : P.head? = some v_cur := hPh; rw [h] at this; simp at this
  have hPmemJ : ∀ u ∈ P, u ∈ J := fun u hu => (mem_erase.1 (hPmemR₀ u hu)).2
  have hPnot_prev : v_prev ∉ P := fun h => (mem_erase.1 (hPmemR₀ v_prev h)).1 rfl
  have hProot : ∀ u ∈ P, Rooted H X u :=
    pm_chain_rooted hPchH hPh (hL_root v_cur (List.getElem_mem _))
  have hnot_chord_of_noW : ∀ {a b : V}, a ∈ J → b ∈ J → H.Adj a b → Rooted H X a →
      (a ∉ wStar H X par J ∨ b ∉ wStar H X par J) → (forestG H par).Adj a b := by
    intro a b haJ hbJ hab hra hno
    refine pm_forestAdj_of_not_chord hab hra fun hch_ab => ?_
    have hW : ∀ z ∈ s(a, b), z ∈ wStar H X par J := fun z hz => by
      simp only [wStar, mem_filter, mem_univ, true_and]
      exact ⟨s(a, b), hch_ab, fun w hw => by rcases Sym2.mem_iff.1 hw with rfl | rfl <;> assumption, hz⟩
    rcases hno with h | h
    · exact h (hW a (Sym2.mem_mk_left _ _))
    · exact h (hW b (Sym2.mem_mk_right _ _))
  have hPchF : P.IsChain (forestG H par).Adj := by
    rw [List.isChain_iff_getElem]
    intro m hm
    exact hnot_chord_of_noW (hPmemJ _ (List.getElem_mem _)) (hPmemJ _ (List.getElem_mem _))
      (List.isChain_iff_getElem.1 hPchH m hm) (hProot _ (List.getElem_mem _))
      (Or.inl (hnoW _ (List.getElem_mem _)))
  have hq_in_P : q.2 ∈ P := List.mem_of_getLast? hPl
  have hq_not_cur : q.2 ≠ v_cur := fun h => (mem_sdiff.1 hqD).2 (h ▸ hvcur_in_Γk)
  have hq_in_del : q.2 ∈ J \ (Γ[k]'(by omega)).1 :=
    mem_sdiff.2 ⟨(mem_erase.1 (mem_sdiff.1 hqD).1).2, (mem_sdiff.1 hqD).2⟩
  obtain ⟨r, hr, hqr⟩ := (hdelΓ k (by omega)).2 q.2 hq_in_del
  set vr := L_v[r]'(by omega)
  -- Helper: no Nodup forest chain from v_cur to vr can avoid v_prev when r < k
  have hcontra_lt : ∀ (Q : List V), Q ≠ [] → Q.Nodup → Q.IsChain (forestG H par).Adj →
      (∀ u ∈ Q, Rooted H X u) → Q.head? = some v_cur → Q.getLast? = some vr → v_prev ∉ Q → r < k →
      False := by
    intro Q hQne hQnd hQch hQroot hQh hQl hQnot hrlk
    let seg := ((L_v.drop r).take (k + 2 - r)).reverse
    have hseg_len : seg.length = k + 2 - r := by
      simp [seg, List.length_take, List.length_drop]; omega
    have hseg_ne : seg ≠ [] := by intro h; rw [h] at hseg_len; simp at hseg_len; omega
    have hseg_nd : seg.Nodup := List.nodup_reverse.2
      (List.Nodup.sublist (List.take_sublist _ _) (List.Nodup.sublist (List.drop_sublist _ _) hnd))
    have hseg_ch : seg.IsChain (forestG H par).Adj := by
      rw [List.isChain_reverse]
      have h1 : (L_v.drop r).take (k + 2 - r) = ((L_v.take (h₁ + 1)).drop r).take (k + 2 - r) := by
        apply List.ext_getElem
        · simp [List.length_take, List.length_drop]; omega
        · intro m hm1 hm2; simp [List.getElem_take, List.getElem_drop]
      rw [h1]
      exact ((hinit_fch.drop r).take (k + 2 - r)).imp fun _ _ h => h.symm
    have hseg_root : ∀ u ∈ seg, Rooted H X u := fun u hu => by
      have hu' : u ∈ (L_v.drop r).take (k + 2 - r) := List.mem_reverse.1 hu
      exact hL_root u (List.mem_of_mem_drop (List.mem_of_mem_take hu'))
    have hseg_h : seg.head? = some v_cur := by
      have hlen1 : ((L_v.drop r).take (k + 2 - r)).length = k + 2 - r := by
        simp [List.length_take, List.length_drop]; omega
      dsimp only [seg]; rw [List.head?_reverse, List.getLast?_eq_getElem?, hlen1,
        List.getElem?_eq_getElem (by omega), List.getElem_take, List.getElem_drop]
      congr 2; omega
    have hseg_l : seg.getLast? = some vr := by
      dsimp only [seg]; rw [List.getLast?_reverse, List.head?_take, if_neg (by omega),
        List.head?_drop, List.getElem?_eq_getElem (by omega)]
    have heq := pm_forest_chain_unique hpar hQne hseg_ne hQnd hseg_nd hQch hseg_ch hQroot hseg_root
      (hQh.trans hseg_h.symm) (hQl.trans hseg_l.symm)
    have hprev_in_seg : v_prev ∈ seg := by
      dsimp only [seg]; rw [List.mem_reverse]
      have hidx : k - r < ((L_v.drop r).take (k + 2 - r)).length := by
        simp [List.length_take, List.length_drop]; omega
      have hget : ((L_v.drop r).take (k + 2 - r))[k - r]'hidx = v_prev := by
        rw [List.getElem_take, List.getElem_drop]; congr 1; omega
      rw [← hget]; exact List.getElem_mem hidx
    exact hQnot (heq ▸ hprev_in_seg)
  rcases hqr with hq_eq | hq_adj
  · have hrlk : r < k := by
      rcases hr.lt_or_eq with h | hrk
      · exact h
      · have hvr_eq : vr = v_prev := by dsimp only [vr, v_prev]; congr 1
        exact absurd (hq_eq.trans hvr_eq ▸ hq_in_P) hPnot_prev
    exact hcontra_lt P hPne hPnd hPchF hProot hPh (hq_eq ▸ hPl) hPnot_prev hrlk
  · have hf_adj : (forestG H par).Adj vr q.2 :=
      hnot_chord_of_noW (hmemJ vr (List.getElem_mem _)) (hPmemJ q.2 hq_in_P) hq_adj
        (hL_root vr (List.getElem_mem _)) (Or.inr (hnoW q.2 hq_in_P))
    by_cases hvr_in_P : vr ∈ P
    · have hrlk : r < k := by
        rcases hr.lt_or_eq with h | hrk
        · exact h
        · have hvr_eq : vr = v_prev := by dsimp only [vr, v_prev]; congr 1
          exact absurd (hvr_eq ▸ hvr_in_P) hPnot_prev
      obtain ⟨idx, hidx, hPidx⟩ := List.getElem_of_mem hvr_in_P
      let Q := P.take (idx + 1)
      have hQlen : Q.length = idx + 1 := by simp [Q, List.length_take]; omega
      have hQne : Q ≠ [] := by intro h; rw [h] at hQlen; simp at hQlen
      have hQh : Q.head? = some v_cur := by
        dsimp only [Q]; rw [List.head?_take, if_neg (by omega)]; exact hPh
      have hQl : Q.getLast? = some vr := by
        rw [List.getLast?_eq_getElem?, hQlen, List.getElem?_eq_getElem (by omega)]
        simp [Q, List.getElem_take, hPidx]
      exact hcontra_lt Q hQne (List.Nodup.sublist (List.take_sublist _ _) hPnd) (hPchF.take _)
        (fun u hu => hProot u (List.mem_of_mem_take hu)) hQh hQl
        (fun h => hPnot_prev (List.mem_of_mem_take h)) hrlk
    · -- vr ∉ P: append vr to P
      let Q := P ++ [vr]
      have hQne : Q ≠ [] := List.append_ne_nil_of_right_ne_nil P (List.cons_ne_nil vr [])
      have hQnd : Q.Nodup := by
        rw [List.nodup_append]; refine ⟨hPnd, List.nodup_singleton vr, fun a ha b hb => ?_⟩
        simp only [List.mem_singleton] at hb; subst hb; intro heq; exact hvr_in_P (heq ▸ ha)
      have hQch : Q.IsChain (forestG H par).Adj := by
        rw [List.isChain_append]
        refine ⟨hPchF, List.isChain_singleton _, fun a ha b hb => ?_⟩
        have hPl' : P.getLast? = some q.2 := hPl
        rw [hPl'] at ha; simp only [Option.mem_def, Option.some.injEq] at ha; subst ha
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb; subst hb
        exact hf_adj.symm
      have hQroot : ∀ u ∈ Q, Rooted H X u := fun u hu => by
        simp only [Q, List.mem_append, List.mem_singleton] at hu
        rcases hu with hu | rfl
        · exact hProot u hu
        · exact hL_root vr (List.getElem_mem _)
      have hQh : Q.head? = some v_cur := by
        dsimp only [Q]; rw [List.head?_append_of_ne_nil _ hPne]; exact hPh
      have hQl : Q.getLast? = some vr := by simp [Q]
      rcases hr.lt_or_eq with hrlk | hrk
      · have hprev_not_Q : v_prev ∉ Q := by
          intro h; simp only [Q, List.mem_append, List.mem_singleton] at h
          rcases h with h | heq
          · exact hPnot_prev h
          · have hfin : (⟨k, by omega⟩ : Fin L_v.length) = ⟨r, by omega⟩ :=
              List.nodup_iff_injective_getElem.1 hnd heq
            have : k = r := congrArg Fin.val hfin; omega
        exact hcontra_lt Q hQne hQnd hQch hQroot hQh hQl hprev_not_Q hrlk
      · -- r = k: Q is a Nodup forest chain of length ≥ 3 from v_cur to v_prev, closed by edge v_prev — v_cur!
        have hvr_eq : vr = v_prev := by dsimp only [vr, v_prev]; congr 1
        have hPlen2 : 2 ≤ P.length := by
          cases hP : P with
          | nil => exact absurd hP hPne
          | cons a rest =>
            cases rest with
            | nil =>
              have hPh' : P.head? = some v_cur := hPh
              have hPl' : P.getLast? = some q.2 := hPl
              rw [hP] at hPh' hPl'
              have h1 : a = v_cur := Option.some.inj hPh'
              have h2 : a = q.2 := Option.some.inj hPl'
              exact absurd (h2.symm.trans h1) hq_not_cur
            | cons _ _ => simp
        have hQlen3 : 3 ≤ Q.length := by simp [Q]; omega
        have hQ0 : Q[0]'(by omega) = v_cur := by
          have h1 : Q.head? = some (Q[0]'(by omega)) := List.head?_eq_getElem? |>.trans
            (List.getElem?_eq_getElem (by omega))
          exact Option.some.inj (h1.symm.trans hQh)
        have hQlast : Q[Q.length - 1]'(by omega) = v_prev := by
          have h1 : Q.getLast? = some (Q[Q.length - 1]'(by omega)) :=
            (List.getLast?_eq_getElem?).trans (List.getElem?_eq_getElem (by omega))
          exact (Option.some.inj (h1.symm.trans hQl)).trans hvr_eq
        have hclose : (forestG H par).Adj (Q[Q.length - 1]'(by omega)) (Q[0]'(by omega)) := by
          rw [hQ0, hQlast]
          have hstep := List.isChain_iff_getElem.1 hinit_fch k
            (by rw [List.length_take, Nat.min_eq_left (by omega)]; omega)
          rwa [List.getElem_take, List.getElem_take] at hstep
        exact pm_forest_no_cycle hpar hQnd hQch hQlen3 hQroot hclose

/-- Helper: weighted sum over a `Nodup` rooted forest chain with bounded multiplicity per depth. -/
private lemma pm_forest_chain_geom_sum (hpar : IsBFSForest H X par)
    {L : List V} (hne : L ≠ []) (hnd : L.Nodup) (hch : L.IsChain (forestG H par).Adj)
    (hroot : ∀ v ∈ L, Rooted H X v) {d₀ : ℕ} (hd₀ : ∀ v ∈ L, d₀ ≤ depth H X v)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∑ v ∈ L.toFinset, r ^ (depth H X v - d₀) ≤ 2 / (1 - r) := by
  set M := (L.toFinset.sup (fun v => depth H X v - d₀)) + 1
  rw [← sum_fiberwise_of_maps_to (t := range M) (g := fun v => depth H X v - d₀)
    (fun v hv => mem_range.2 (Nat.lt_succ_of_le (le_sup (f := fun v => depth H X v - d₀) hv)))]
  calc ∑ s ∈ range M, ∑ v ∈ L.toFinset.filter (fun v => depth H X v - d₀ = s),
          r ^ (depth H X v - d₀)
      ≤ ∑ s ∈ range M, 2 * r ^ s := by
        refine sum_le_sum fun s _ => ?_
        have hcong : ∑ v ∈ L.toFinset.filter (fun v => depth H X v - d₀ = s),
            r ^ (depth H X v - d₀) =
            ((L.toFinset.filter (fun v => depth H X v - d₀ = s)).card : ℝ) * r ^ s := by
          rw [sum_congr rfl fun v hv => by rw [(mem_filter.1 hv).2], sum_const, nsmul_eq_mul]
        rw [hcong]
        have hsub : L.toFinset.filter (fun v => depth H X v - d₀ = s) ⊆
            L.toFinset.filter (fun v => depth H X v = d₀ + s) := by
          intro v hv
          rw [mem_filter] at hv ⊢
          have := hd₀ v (List.mem_toFinset.1 hv.1)
          exact ⟨hv.1, by omega⟩
        have hcard : (L.toFinset.filter (fun v => depth H X v - d₀ = s)).card ≤ 2 :=
          (card_le_card hsub).trans (pm_forest_chain_depth_card_le_two hpar hne hnd hch hroot (d₀ + s))
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (pow_nonneg hr0 s)
    _ = 2 * ∑ s ∈ range M, r ^ s := by rw [← mul_sum]
    _ ≤ 2 * (1 / (1 - r)) := mul_le_mul_of_nonneg_left (pm_geom_range_le hr0 hr1 M) (by norm_num)
    _ = 2 / (1 - r) := by ring

/-- **(S11), Class B on the final arm** (`proof/sparse.md:183–188`): summing the `(1 - p_*⁻¹)`-power
of the Class B stopped weight along `Γ_fin` gives at most `C_B * k_*`. -/
private lemma pm_s11_classB_fin {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, H.degree v ≤ d + 1)
    (hpar : IsBFSForest H X par) {ord ord₀ : Finset V → V → List V}
    (hord : SCGen.IsSlotOrder H ord) (hord₀ : SCGen.IsSlotOrder H ord₀)
    {J : Finset V} {i j : V} (hiJ : i ∈ J) (hiX : i ∈ X) (_hjX : j ∈ X)
    {Γ : List (Finset V × V)} (hdesc : IsDesc ord J i Γ)
    {h₂ : ℕ} (hh₂ : h₂ + 1 < (opVerts i Γ).length)
    (hmax : ∀ h ∈ pm_chordIdxs H X par i Γ, h ≤ h₂)
    (hh₂_mem : h₂ ∈ pm_chordIdxs H X par i Γ)
    {y : V} (hy_eq : y = (opVerts i Γ)[h₂ + 1]'hh₂)
    (hdy : depth H X y = Γ.length - (h₂ + 1)) (_htry : treeRoot H X par y = j)
    (harm_y : ∀ k (hk : h₂ + 1 + k < (opVerts i Γ).length),
      (opVerts i Γ)[h₂ + 1 + k]'hk = armAt H X par y k)
    {inv_b : ℝ} (hinv0 : 0 < inv_b) (hinv1 : inv_b ≤ 1) :
    let L_v := opVerts i Γ
    ∑ k ∈ Ico (h₂ + 1) Γ.length,
      (∑ σ ∈ (pm_s12Stop ord₀ d (J.erase (L_v.getD k i))
          ((J.erase (L_v.getD k i)) \
            (Γ.getD k (∅, i)).1) (L_v.getD (k + 1) i)).filter
          (fun σ => ∀ u ∈ pm_opWalk ord₀ (J.erase (L_v.getD k i),
            L_v.getD (k + 1) i) σ, u ∉ wStar H X par J),
        ((d : ℝ)⁻¹) ^ σ.length) ^ inv_b ≤
      (4 * ((d : ℝ) + 2)) ^ inv_b * (2 / (1 - ((d : ℝ)⁻¹) ^ inv_b)) *
        ((pm_chordIdxs H X par i Γ).card : ℝ) := by
  classical
  set L_v := opVerts i Γ
  have hLv_len : L_v.length = Γ.length + 1 := by simp [L_v, opVerts]
  set I_ch := pm_chordIdxs H X par i Γ
  obtain ⟨hnd, hch, hmemJ, hsubΓ, hdelΓ⟩ := pm_isDesc_inv hord Γ J i hiJ hdesc
  have hL_root : ∀ v ∈ L_v, Rooted H X v :=
    pm_chain_rooted hch (by simp [L_v, opVerts]) ⟨i, hiX, Reachable.refl i⟩
  have hry : Rooted H X y := hy_eq ▸ hL_root _ (List.getElem_mem _)
  have hnot_chord_of_noW : ∀ {a b : V}, a ∈ J → b ∈ J → H.Adj a b → Rooted H X a →
      (a ∉ wStar H X par J ∨ b ∉ wStar H X par J) → (forestG H par).Adj a b := by
    intro a b haJ hbJ hab hra hno
    refine pm_forestAdj_of_not_chord hab hra fun hch_ab => ?_
    have hW : ∀ z ∈ s(a, b), z ∈ wStar H X par J := fun z hz => by
      simp only [wStar, mem_filter, mem_univ, true_and]
      exact ⟨s(a, b), hch_ab, fun w hw => by rcases Sym2.mem_iff.1 hw with rfl | rfl <;> assumption, hz⟩
    rcases hno with h | h
    · exact h (hW a (Sym2.mem_mk_left _ _))
    · exact h (hW b (Sym2.mem_mk_right _ _))
  -- Final segment forest chain
  have hfin_fch : (L_v.drop (h₂ + 1)).IsChain (forestG H par).Adj := by
    rw [List.isChain_iff_getElem]
    intro m hm
    have hm' : h₂ + 1 + m < Γ.length := by rw [List.length_drop] at hm; omega
    have hm1 : h₂ + 1 + m + 1 < L_v.length := by omega
    have hm0 : h₂ + 1 + m < L_v.length := by omega
    have hget1 : (L_v.drop (h₂ + 1))[m] = L_v[h₂ + 1 + m]'hm0 := List.getElem_drop
    have hget2 : (L_v.drop (h₂ + 1))[m + 1] = L_v[h₂ + 1 + m + 1]'hm1 := List.getElem_drop
    rw [hget1, hget2]
    have hnc : s(L_v[h₂ + 1 + m]'hm0, L_v[h₂ + 1 + m + 1]'hm1) ∉ chords H X par := by
      intro hc
      have hmemI : h₂ + 1 + m ∈ I_ch := mem_filter.2 ⟨mem_range.2 hm', hm1, hc⟩
      have := hmax _ hmemI; omega
    exact pm_forestAdj_of_not_chord (List.isChain_iff_getElem.1 hch (h₂ + 1 + m) hm1)
      (hL_root _ (List.getElem_mem hm0)) hnc
  -- Sorted chord indices cList : List ℕ
  set cList := I_ch.sort (· ≤ ·)
  have hcList_len : cList.length = I_ch.card := Finset.length_sort (· ≤ ·)
  have hcList_mem : ∀ q (hq : q < cList.length), cList[q] ∈ I_ch := fun q hq =>
    (Finset.mem_sort (r := (· ≤ ·))).1 (List.getElem_mem hq)
  have hcList_sorted : cList.Pairwise (· < ·) := by
    have hle := Finset.pairwise_sort I_ch (· ≤ ·)
    have hndc := Finset.sort_nodup I_ch (· ≤ ·)
    rw [List.pairwise_iff_getElem] at hle ⊢
    intro q₁ q₂ hq₁ hq₂ hlt
    have hne : cList[q₁] ≠ cList[q₂] := fun heq => by
      have hfin : (⟨q₁, hq₁⟩ : Fin cList.length) = ⟨q₂, hq₂⟩ :=
        List.nodup_iff_injective_getElem.1 hndc heq
      have : q₁ = q₂ := congrArg Fin.val hfin; omega
    exact lt_of_le_of_ne (hle q₁ q₂ hq₁ hq₂ hlt) hne
  have hcList_mono : ∀ q₁ q₂ (hq₁ : q₁ < cList.length) (hq₂ : q₂ < cList.length),
      q₁ < q₂ → cList[q₁] < cList[q₂] := fun q₁ q₂ hq₁ hq₂ hlt =>
    List.pairwise_iff_getElem.1 hcList_sorted q₁ q₂ hq₁ hq₂ hlt
  have hcList_last : ∀ hq : cList.length - 1 < cList.length, cList[cList.length - 1]'hq = h₂ := by
    intro hq
    apply le_antisymm (hmax _ (hcList_mem _ hq))
    have hmem_s : h₂ ∈ cList := (Finset.mem_sort (r := (· ≤ ·))).2 hh₂_mem
    obtain ⟨q, hq', hcq⟩ := List.getElem_of_mem hmem_s
    rcases (Nat.le_sub_one_of_lt hq').lt_or_eq with hlt | heq
    · have := hcList_mono q (cList.length - 1) hq' hq hlt; omega
    · rw [← hcq]; exact le_of_eq (by congr 1)
  -- Define the k_* earlier forest segments Seg q for q < cList.length
  let segStart : ℕ → ℕ := fun q => if hq : 0 < q ∧ q - 1 < cList.length then cList[q - 1]'hq.2 + 1 else 0
  let segEnd : ℕ → ℕ := fun q => if hq : q < cList.length then cList[q]'hq else 0
  let Seg : ℕ → List V := fun q => (L_v.drop (segStart q)).take (segEnd q - segStart q + 1)
  have hseg_bounds : ∀ q (hq : q < cList.length), segStart q ≤ segEnd q ∧ segEnd q ≤ h₂ := by
    intro q hq
    have hle2 : cList[q] ≤ h₂ := hmax _ (hcList_mem q hq)
    dsimp only [segStart, segEnd]
    rw [dif_pos hq]
    by_cases hq0 : q = 0
    · subst hq0; simp [hle2]
    · have hcond : 0 < q ∧ q - 1 < cList.length := ⟨by omega, by omega⟩
      rw [dif_pos hcond]
      have hlt := hcList_mono (q - 1) q hcond.2 hq (by omega)
      omega
  have hseg_spec : ∀ q (hq : q < cList.length),
      Seg q ≠ [] ∧ (Seg q).Nodup ∧ (Seg q).IsChain (forestG H par).Adj ∧
      (∀ v ∈ Seg q, Rooted H X v) ∧ (∀ v ∈ Seg q, v ∉ armSet H X par y) := by
    intro q hq
    obtain ⟨hle1, hle2⟩ := hseg_bounds q hq
    have hlen_s : (Seg q).length = segEnd q - segStart q + 1 := by
      dsimp only [Seg]; rw [List.length_take, List.length_drop]; omega
    refine ⟨by intro h; rw [h] at hlen_s; simp at hlen_s,
      List.Nodup.sublist (List.take_sublist _ _) (List.Nodup.sublist (List.drop_sublist _ _) hnd),
      ?_, ?_, ?_⟩
    · rw [List.isChain_iff_getElem]
      intro m hm
      have hm_lt : segStart q + m < segEnd q := by omega
      have hsm1 : segStart q + m + 1 < L_v.length := by omega
      have hsm0 : segStart q + m < L_v.length := by omega
      have hget1 : (Seg q)[m] = L_v[segStart q + m]'hsm0 := by
        dsimp only [Seg]; rw [List.getElem_take, List.getElem_drop]
      have hget2 : (Seg q)[m + 1] = L_v[segStart q + m + 1]'hsm1 := by
        dsimp only [Seg]; rw [List.getElem_take, List.getElem_drop]; simp only [Nat.add_assoc]
      rw [hget1, hget2]
      have hnc : s(L_v[segStart q + m]'hsm0, L_v[segStart q + m + 1]'hsm1) ∉ chords H X par := by
        intro hc
        have hmemI : segStart q + m ∈ I_ch := mem_filter.2 ⟨mem_range.2 (by omega), hsm1, hc⟩
        have hmemc : segStart q + m ∈ cList := (Finset.mem_sort (r := (· ≤ ·))).2 hmemI
        obtain ⟨q', hq', hcq'⟩ := List.getElem_of_mem hmemc
        have hq'lt : q' < q := by
          by_contra hge; push Not at hge
          rcases hge.lt_or_eq with hgt | heq
          · have := hcList_mono q q' hq hq' hgt; dsimp only [segEnd] at hm_lt; rw [dif_pos hq] at hm_lt; omega
          · subst heq; dsimp only [segEnd] at hm_lt; rw [dif_pos hq] at hm_lt; omega
        have hq0 : 0 < q := by omega
        have hcond : 0 < q ∧ q - 1 < cList.length := ⟨hq0, by omega⟩
        dsimp only [segStart] at hm_lt hcq'; rw [dif_pos hcond] at hm_lt hcq'
        rcases (Nat.le_sub_one_of_lt hq'lt).lt_or_eq with hlt' | heq'
        · have := hcList_mono q' (q - 1) hq' hcond.2 hlt'; omega
        · have hval : cList[q']'hq' = cList[q - 1]'hcond.2 := by congr 1
          omega
      exact pm_forestAdj_of_not_chord (List.isChain_iff_getElem.1 hch (segStart q + m) hsm1)
        (hL_root _ (List.getElem_mem hsm0)) hnc
    · intro v hv; exact hL_root v (List.mem_of_mem_drop (List.mem_of_mem_take hv))
    · intro v hv hvy
      obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hv
      have hm' : m < segEnd q - segStart q + 1 := by rwa [hlen_s] at hm
      have hsm_lt : segStart q + m < L_v.length := by omega
      have hget : (Seg q)[m]'hm = L_v[segStart q + m]'hsm_lt := by
        dsimp only [Seg]; rw [List.getElem_take, List.getElem_drop]
      rw [hget] at hvy
      obtain ⟨s, hs, hsy⟩ := mem_image.1 hvy
      have hs' : s ≤ depth H X y := Nat.lt_succ_iff.1 (mem_range.1 hs)
      rw [← harm_y s (by omega)] at hsy
      have hfin : (⟨h₂ + 1 + s, by omega⟩ : Fin L_v.length) = ⟨segStart q + m, hsm_lt⟩ :=
        List.nodup_iff_injective_getElem.1 hnd hsy
      have : h₂ + 1 + s = segStart q + m := congrArg Fin.val hfin
      omega
  -- Every index r ≤ h₂ has L_v[r] ∈ Seg q for some q < cList.length
  have hr_in_seg : ∀ r (hr : r ≤ h₂), ∃ q, ∃ hq : q < cList.length,
      L_v[r]'(by have := hh₂; omega) ∈ Seg q := by
    intro r hr
    have hc_pos : 0 < cList.length := by
      rw [hcList_len]; exact card_pos.2 ⟨h₂, hh₂_mem⟩
    have hex : ∃ q, ∃ hq : q < cList.length, r ≤ cList[q]'hq :=
      ⟨cList.length - 1, by omega, by rw [hcList_last (by omega)]; exact hr⟩
    let q := Nat.find hex
    have hq_spec := Nat.find_spec hex
    obtain ⟨hq, hrq⟩ := hq_spec
    refine ⟨q, hq, ?_⟩
    have hge : segStart q ≤ r := by
      dsimp only [segStart]
      split_ifs with hcond
      · by_contra hlt; push Not at hlt
        exact Nat.find_min hex (show q - 1 < q by omega) ⟨hcond.2, by omega⟩
      · exact Nat.zero_le r
    have hle : r ≤ segEnd q := by dsimp only [segEnd]; rw [dif_pos hq]; exact hrq
    have hidx : r - segStart q < (Seg q).length := by
      dsimp only [Seg]; rw [List.length_take, List.length_drop]; omega
    have hget : (Seg q)[r - segStart q]'hidx = L_v[r]'(by omega) := by
      dsimp only [Seg]; rw [List.getElem_take, List.getElem_drop]; congr 1; omega
    rw [← hget]; exact List.getElem_mem hidx
  -- For each q < cList.length whose Seg q is in treeRoot y, extract connector (b_q, a_q)
  have hconn_ex : ∀ q : ℕ, ∃ b_q a_q : V,
      ∀ (hq : q < cList.length), (∀ v ∈ Seg q, treeRoot H X par v = treeRoot H X par y) →
        b_q ∈ Seg q ∧ a_q ∈ armSet H X par y ∧ depth H X a_q < depth H X b_q ∧
        (∀ v ∈ Seg q, depth H X b_q ≤ depth H X v) ∧
        ∀ v_h ∈ armSet H X par y, ∀ v_r ∈ Seg q,
          ∀ P : List V, P.IsChain (forestG H par).Adj → P.head? = some v_h → P.getLast? = some v_r →
            Int.natAbs ((depth H X v_h : ℤ) - (depth H X a_q : ℤ)) + 1 +
              (depth H X v_r - depth H X b_q) ≤ P.length - 1 := by
    intro q
    by_cases hcond : ∃ hq : q < cList.length, ∀ v ∈ Seg q, treeRoot H X par v = treeRoot H X par y
    · obtain ⟨hq, htree⟩ := hcond
      obtain ⟨hne, hndS, hchS, hrootS, hdisjS⟩ := hseg_spec q hq
      obtain ⟨b_q, a_q, h1, h2, h3, h4, h5⟩ :=
        pm_forest_arm_cut_dist hpar hry hne hndS hchS hrootS htree hdisjS
      exact ⟨b_q, a_q, fun _ _ => ⟨h1, h2, h3, h4, h5⟩⟩
    · exact ⟨i, i, fun hq htree => absurd ⟨hq, htree⟩ hcond⟩
  choose b_q a_q hconn using hconn_ex
  -- For each k ∈ Ico (h₂ + 1) Γ.length and each σ ∈ S_F(k), assign σ to some q < cList.length
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hdinv0 : (0 : ℝ) ≤ (d : ℝ)⁻¹ := inv_nonneg.2 hd_pos.le
  have hdinv_lt1 : (d : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (show 1 < d by omega))
  have hstep_k : ∀ k ∈ Ico (h₂ + 1) Γ.length,
      (∑ σ ∈ (pm_s12Stop ord₀ d (J.erase (L_v.getD k i))
          ((J.erase (L_v.getD k i)) \ (Γ.getD k (∅, i)).1) (L_v.getD (k + 1) i)).filter
          (fun σ => ∀ u ∈ pm_opWalk ord₀ (J.erase (L_v.getD k i), L_v.getD (k + 1) i) σ,
            u ∉ wStar H X par J),
        ((d : ℝ)⁻¹) ^ σ.length) ^ inv_b ≤
        ∑ q ∈ range cList.length,
          (4 * ((d : ℝ) + 2)) ^ inv_b *
            (((d : ℝ)⁻¹) ^ inv_b) ^ Int.natAbs ((depth H X (L_v.getD (k + 1) i) : ℤ) - (depth H X (a_q q) : ℤ)) := by
    intro k hk
    have hk_ge : h₂ + 1 ≤ k := (mem_Ico.1 hk).1
    have hk_lt : k < Γ.length := (mem_Ico.1 hk).2
    have hgk : L_v.getD k i = L_v[k]'(by omega) := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show k < L_v.length by omega)]
    have hgk1 : L_v.getD (k + 1) i = L_v[k + 1]'(by omega) := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show k + 1 < L_v.length by omega)]
    have hgetD_eq : Γ.getD k (∅, i) = Γ[k]'hk_lt := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk_lt]
    rw [hgk, hgk1]
    set v_prev := L_v[k]'(by omega)
    set v_cur := L_v[k + 1]'(by omega)
    set R₀ := J.erase v_prev
    set D_k := R₀ \ (Γ.getD k (∅, i)).1
    set S_F := (pm_s12Stop ord₀ d R₀ D_k v_cur).filter
      (fun σ => ∀ u ∈ pm_opWalk ord₀ (R₀, v_cur) σ, u ∉ wStar H X par J)
    have hvcur_in_Γk : v_cur ∈ (Γ[k]'hk_lt).1 := by
      have : (Γ[k]'hk_lt).2 = v_cur := by simp [v_cur, L_v, opVerts]
      rw [← this]; exact (hsubΓ _ (List.getElem_mem _)).1
    have hvcur_R₀ : v_cur ∈ R₀ := (hdelΓ k hk_lt).1 hvcur_in_Γk
    have hvcur_arm : v_cur ∈ armSet H X par y := by
      have h1 := harm_y (k - h₂) (by omega)
      have hidx : h₂ + 1 + (k - h₂) = k + 1 := by omega
      simp only [hidx] at h1
      rw [show v_cur = armAt H X par y (k - h₂) from h1]
      exact mem_image.2 ⟨k - h₂, mem_range.2 (by omega), rfl⟩
    -- Partition S_F by which q < cList.length the hitting endpoint belongs to
    have hσ_class : ∀ σ ∈ S_F, ∃ q, ∃ hq : q < cList.length,
        (∀ v ∈ Seg q, treeRoot H X par v = treeRoot H X par y) ∧
        ∃ w, SCGen.opState ord₀ (R₀, v_cur) σ = some w ∧
          ∃ v_r ∈ Seg q, (w.2 = v_r ∨ H.Adj v_r w.2) ∧
          Int.natAbs ((depth H X v_cur : ℤ) - (depth H X (a_q q) : ℤ)) +
            (depth H X v_r - depth H X (b_q q)) ≤ σ.length := by
      intro σ hσ
      rw [mem_filter, pm_mem_s12Stop] at hσ
      obtain ⟨⟨_, ⟨q_st, hst, hqD⟩, _⟩, hnoW⟩ := hσ
      set P := pm_opWalk ord₀ (R₀, v_cur) σ
      obtain ⟨hPlen, hPh, hPl, hPnd, hPchH, hPmemR₀⟩ := pm_opWalk_spec hord₀ σ (R₀, v_cur) q_st hvcur_R₀ hst
      have hPlen' : P.length = σ.length + 1 := hPlen
      have hPne : P ≠ [] := by intro h; have : P.head? = some v_cur := hPh; rw [h] at this; simp at this
      have hPmemJ : ∀ u ∈ P, u ∈ J := fun u hu => (mem_erase.1 (hPmemR₀ u hu)).2
      have hPnot_prev : v_prev ∉ P := fun h => (mem_erase.1 (hPmemR₀ v_prev h)).1 rfl
      have hProot : ∀ u ∈ P, Rooted H X u :=
        pm_chain_rooted hPchH hPh (hL_root v_cur (List.getElem_mem _))
      have hPchF : P.IsChain (forestG H par).Adj := by
        rw [List.isChain_iff_getElem]
        intro m hm
        exact hnot_chord_of_noW (hPmemJ _ (List.getElem_mem _)) (hPmemJ _ (List.getElem_mem _))
          (List.isChain_iff_getElem.1 hPchH m hm) (hProot _ (List.getElem_mem _))
          (Or.inl (hnoW _ (List.getElem_mem _)))
      have hq_in_P : q_st.2 ∈ P := List.mem_of_getLast? hPl
      have hq_not_cur : q_st.2 ≠ v_cur := fun h => by
        have := (mem_sdiff.1 hqD).2; rw [hgetD_eq] at this; exact this (h ▸ hvcur_in_Γk)
      have hq_in_del : q_st.2 ∈ J \ (Γ[k]'hk_lt).1 := by
        rw [← hgetD_eq]; exact mem_sdiff.2 ⟨(mem_erase.1 (mem_sdiff.1 hqD).1).2, (mem_sdiff.1 hqD).2⟩
      obtain ⟨r, hr, hqr⟩ := (hdelΓ k hk_lt).2 q_st.2 hq_in_del
      set vr := L_v[r]'(by omega)
      -- Rule out h₂ + 1 ≤ r ≤ k by the exact same forest-uniqueness / acyclicity argument
      have hr_le_h₂ : r ≤ h₂ := by
        by_contra hgt; push Not at hgt
        have hcontra_fin : ∀ (Q : List V), Q ≠ [] → Q.Nodup → Q.IsChain (forestG H par).Adj →
            (∀ u ∈ Q, Rooted H X u) → Q.head? = some v_cur → Q.getLast? = some vr → v_prev ∉ Q →
            r < k → False := by
          intro Q hQne hQnd hQch hQroot hQh hQl hQnot hrlk
          let seg := ((L_v.drop r).take (k + 2 - r)).reverse
          have hseg_len : seg.length = k + 2 - r := by
            simp [seg, List.length_take, List.length_drop]; omega
          have hseg_ne : seg ≠ [] := by intro h; rw [h] at hseg_len; simp at hseg_len; omega
          have hseg_nd : seg.Nodup := List.nodup_reverse.2
            (List.Nodup.sublist (List.take_sublist _ _) (List.Nodup.sublist (List.drop_sublist _ _) hnd))
          have hseg_ch : seg.IsChain (forestG H par).Adj := by
            rw [List.isChain_reverse]
            have h1 : (L_v.drop r).take (k + 2 - r) = ((L_v.drop (h₂ + 1)).drop (r - (h₂ + 1))).take (k + 2 - r) := by
              rw [List.drop_drop, show h₂ + 1 + (r - (h₂ + 1)) = r by omega]
            rw [h1]
            exact ((hfin_fch.drop _).take _).imp fun _ _ h => h.symm
          have hseg_root : ∀ u ∈ seg, Rooted H X u := fun u hu =>
            hL_root u (List.mem_of_mem_drop (List.mem_of_mem_take (List.mem_reverse.1 hu)))
          have hseg_h : seg.head? = some v_cur := by
            have hlen1 : ((L_v.drop r).take (k + 2 - r)).length = k + 2 - r := by
              simp [List.length_take, List.length_drop]; omega
            dsimp only [seg]; rw [List.head?_reverse, List.getLast?_eq_getElem?, hlen1,
              List.getElem?_eq_getElem (by omega), List.getElem_take, List.getElem_drop]
            congr 2; omega
          have hseg_l : seg.getLast? = some vr := by
            dsimp only [seg]; rw [List.getLast?_reverse, List.head?_take, if_neg (by omega),
              List.head?_drop, List.getElem?_eq_getElem (by omega)]
          have heq := pm_forest_chain_unique hpar hQne hseg_ne hQnd hseg_nd hQch hseg_ch hQroot hseg_root
            (hQh.trans hseg_h.symm) (hQl.trans hseg_l.symm)
          have hprev_in_seg : v_prev ∈ seg := by
            dsimp only [seg]; rw [List.mem_reverse]
            have hidx : k - r < ((L_v.drop r).take (k + 2 - r)).length := by
              simp [List.length_take, List.length_drop]; omega
            have hget : ((L_v.drop r).take (k + 2 - r))[k - r]'hidx = v_prev := by
              rw [List.getElem_take, List.getElem_drop]; congr 1; omega
            rw [← hget]; exact List.getElem_mem hidx
          exact hQnot (heq ▸ hprev_in_seg)
        rcases hqr with hq_eq | hq_adj
        · have hrlk : r < k := by
            rcases hr.lt_or_eq with h | hrk
            · exact h
            · have hvr_eq : vr = v_prev := by dsimp only [vr, v_prev]; congr 1
              exact absurd (hq_eq.trans hvr_eq ▸ hq_in_P) hPnot_prev
          exact hcontra_fin P hPne hPnd hPchF hProot hPh (hq_eq ▸ hPl) hPnot_prev hrlk
        · have hf_adj : (forestG H par).Adj vr q_st.2 :=
            hnot_chord_of_noW (hmemJ vr (List.getElem_mem _)) (hPmemJ q_st.2 hq_in_P) hq_adj
              (hL_root vr (List.getElem_mem _)) (Or.inr (hnoW q_st.2 hq_in_P))
          by_cases hvr_in_P : vr ∈ P
          · have hrlk : r < k := by
              rcases hr.lt_or_eq with h | hrk
              · exact h
              · have hvr_eq : vr = v_prev := by dsimp only [vr, v_prev]; congr 1
                exact absurd (hvr_eq ▸ hvr_in_P) hPnot_prev
            obtain ⟨idx, hidx, hPidx⟩ := List.getElem_of_mem hvr_in_P
            let Q := P.take (idx + 1)
            have hQlen : Q.length = idx + 1 := by simp [Q, List.length_take]; omega
            have hQne : Q ≠ [] := by intro h; rw [h] at hQlen; simp at hQlen
            have hQh : Q.head? = some v_cur := by
              dsimp only [Q]; rw [List.head?_take, if_neg (by omega)]; exact hPh
            have hQl : Q.getLast? = some vr := by
              rw [List.getLast?_eq_getElem?, hQlen, List.getElem?_eq_getElem (by omega)]
              simp [Q, List.getElem_take, hPidx]
            exact hcontra_fin Q hQne (List.Nodup.sublist (List.take_sublist _ _) hPnd) (hPchF.take _)
              (fun u hu => hProot u (List.mem_of_mem_take hu)) hQh hQl
              (fun h => hPnot_prev (List.mem_of_mem_take h)) hrlk
          · let Q := P ++ [vr]
            have hQne : Q ≠ [] := List.append_ne_nil_of_right_ne_nil P (List.cons_ne_nil vr [])
            have hQnd : Q.Nodup := by
              rw [List.nodup_append]; refine ⟨hPnd, List.nodup_singleton vr, fun a ha b hb => ?_⟩
              simp only [List.mem_singleton] at hb; subst hb; intro heq; exact hvr_in_P (heq ▸ ha)
            have hQch : Q.IsChain (forestG H par).Adj := by
              rw [List.isChain_append]
              refine ⟨hPchF, List.isChain_singleton _, fun a ha b hb => ?_⟩
              have hPl' : P.getLast? = some q_st.2 := hPl
              rw [hPl'] at ha; simp only [Option.mem_def, Option.some.injEq] at ha; subst ha
              simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb; subst hb
              exact hf_adj.symm
            have hQroot : ∀ u ∈ Q, Rooted H X u := fun u hu => by
              simp only [Q, List.mem_append, List.mem_singleton] at hu
              rcases hu with hu | rfl
              · exact hProot u hu
              · exact hL_root vr (List.getElem_mem _)
            have hQh : Q.head? = some v_cur := by
              dsimp only [Q]; rw [List.head?_append_of_ne_nil _ hPne]; exact hPh
            have hQl : Q.getLast? = some vr := by simp [Q]
            rcases hr.lt_or_eq with hrlk | hrk
            · have hprev_not_Q : v_prev ∉ Q := by
                intro h; simp only [Q, List.mem_append, List.mem_singleton] at h
                rcases h with h | heq
                · exact hPnot_prev h
                · have hfin : (⟨k, by omega⟩ : Fin L_v.length) = ⟨r, by omega⟩ :=
                    List.nodup_iff_injective_getElem.1 hnd heq
                  have : k = r := congrArg Fin.val hfin; omega
              exact hcontra_fin Q hQne hQnd hQch hQroot hQh hQl hprev_not_Q hrlk
            · have hvr_eq : vr = v_prev := by dsimp only [vr, v_prev]; congr 1
              have hPlen2 : 2 ≤ P.length := by
                cases hP : P with
                | nil => exact absurd hP hPne
                | cons a rest =>
                  cases rest with
                  | nil =>
                    have hPh' : P.head? = some v_cur := hPh
                    have hPl' : P.getLast? = some q_st.2 := hPl
                    rw [hP] at hPh' hPl'
                    exact absurd ((Option.some.inj hPl').symm.trans (Option.some.inj hPh')) hq_not_cur
                  | cons _ _ => simp
              have hQlen3 : 3 ≤ Q.length := by simp [Q]; omega
              have hQ0 : Q[0]'(by omega) = v_cur := by
                have h1 : Q.head? = some (Q[0]'(by omega)) := List.head?_eq_getElem? |>.trans
                  (List.getElem?_eq_getElem (by omega))
                exact Option.some.inj (h1.symm.trans hQh)
              have hQlast : Q[Q.length - 1]'(by omega) = v_prev := by
                have h1 : Q.getLast? = some (Q[Q.length - 1]'(by omega)) :=
                  (List.getLast?_eq_getElem?).trans (List.getElem?_eq_getElem (by omega))
                exact (Option.some.inj (h1.symm.trans hQl)).trans hvr_eq
              have hclose : (forestG H par).Adj (Q[Q.length - 1]'(by omega)) (Q[0]'(by omega)) := by
                rw [hQ0, hQlast]
                have hstep := List.isChain_iff_getElem.1 hfin_fch (k - (h₂ + 1))
                  (by rw [List.length_drop]; omega)
                rw [List.getElem_drop, List.getElem_drop] at hstep
                have hi1 : h₂ + 1 + (k - (h₂ + 1)) = k := by omega
                have hi2 : h₂ + 1 + (k - (h₂ + 1) + 1) = k + 1 := by omega
                simpa [hi1, hi2, v_prev, v_cur] using hstep
              exact pm_forest_no_cycle hpar hQnd hQch hQlen3 hQroot hclose
      obtain ⟨q, hq, hvr_seg⟩ := hr_in_seg r hr_le_h₂
      -- Build a forest chain P_to_vr from v_cur to vr of length ≤ P.length + 1
      have hP_to_vr : ∃ Q : List V, Q.IsChain (forestG H par).Adj ∧
          Q.head? = some v_cur ∧ Q.getLast? = some vr ∧ Q.length ≤ P.length + 1 := by
        rcases hqr with hq_eq | hq_adj
        · exact ⟨P, hPchF, hPh, hq_eq ▸ hPl, Nat.le_succ _⟩
        · have hf_adj : (forestG H par).Adj vr q_st.2 :=
            hnot_chord_of_noW (hmemJ vr (List.getElem_mem _)) (hPmemJ q_st.2 hq_in_P) hq_adj
              (hL_root vr (List.getElem_mem _)) (Or.inr (hnoW q_st.2 hq_in_P))
          refine ⟨P ++ [vr], ?_, ?_, by simp, by simp⟩
          · rw [List.isChain_append]
            refine ⟨hPchF, List.isChain_singleton _, fun a ha b hb => ?_⟩
            have hPl' : P.getLast? = some q_st.2 := hPl
            rw [hPl'] at ha; simp only [Option.mem_def, Option.some.injEq] at ha; subst ha
            simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb; subst hb
            exact hf_adj.symm
          · rw [List.head?_append_of_ne_nil _ hPne]; exact hPh
      obtain ⟨Q, hQch, hQh, hQl, hQlen⟩ := hP_to_vr
      -- All vertices of Seg q have treeRoot = treeRoot y
      have htree_eq : ∀ v ∈ Seg q, treeRoot H X par v = treeRoot H X par y := by
        have htr_const : ∀ (M : List V), M.IsChain (forestG H par).Adj →
            ∀ u ∈ M, ∀ w ∈ M, treeRoot H X par u = treeRoot H X par w := by
          intro M hMch u hu w hw
          obtain ⟨iu, hiu, rfl⟩ := List.getElem_of_mem hu
          obtain ⟨iw, hiw, rfl⟩ := List.getElem_of_mem hw
          have hall : ∀ m (hm : m < M.length), treeRoot H X par M[m] = treeRoot H X par (M[0]'(by omega)) := by
            intro m
            induction m with
            | zero => intro _; rfl
            | succ m ih =>
              intro hm
              have hstep := pm_treeRoot_of_forestAdj hpar (List.isChain_iff_getElem.1 hMch m hm)
              exact hstep.symm.trans (ih (by omega))
          exact (hall iu hiu).trans (hall iw hiw).symm
        have htr_vcur : treeRoot H X par v_cur = treeRoot H X par y := by
          obtain ⟨m, hm, heq⟩ := mem_image.1 hvcur_arm
          rw [← heq]
          have h1 := pm_armAt_add hpar hry (a := m) (b := depth H X y - m) (by
            have := mem_range.1 hm; omega)
          have hdm := (geo_space_arm_spec hpar hry m (Nat.lt_succ_iff.1 (mem_range.1 hm))).2.2
          rw [show depth H X y - m = depth H X (armAt H X par y m) by omega,
            a7_unus_armAt_depth] at h1
          rw [h1, show m + depth H X (armAt H X par y m) = depth H X y by omega, a7_unus_armAt_depth]
        have htr_vr : treeRoot H X par vr = treeRoot H X par v_cur :=
          htr_const Q hQch vr (List.mem_of_getLast? hQl) v_cur (List.mem_of_head? hQh)
        intro v hv
        exact (htr_const (Seg q) (hseg_spec q hq).2.2.1 v hv vr hvr_seg).trans (htr_vr.trans htr_vcur)
      have hdist := (hconn q hq htree_eq).2.2.2.2 v_cur hvcur_arm vr hvr_seg Q hQch hQh hQl
      exact ⟨q, hq, htree_eq, q_st, hst, vr, hvr_seg, hqr, by omega⟩
    -- Define S_F_q for each q ∈ range cList.length
    let S_Fq : ℕ → Finset (List (Fin d)) := fun q =>
      S_F.filter (fun σ => ∃ hq : q < cList.length,
        (∀ v ∈ Seg q, treeRoot H X par v = treeRoot H X par y) ∧
        ∃ w, SCGen.opState ord₀ (R₀, v_cur) σ = some w ∧
          ∃ v_r ∈ Seg q, (w.2 = v_r ∨ H.Adj v_r w.2) ∧
          Int.natAbs ((depth H X v_cur : ℤ) - (depth H X (a_q q) : ℤ)) +
            (depth H X v_r - depth H X (b_q q)) ≤ σ.length)
    have hcover : S_F ⊆ (range cList.length).biUnion S_Fq := fun σ hσ => by
      obtain ⟨q, hq, rest⟩ := hσ_class σ hσ
      exact mem_biUnion.2 ⟨q, mem_range.2 hq, mem_filter.2 ⟨hσ, hq, rest⟩⟩
    have hsum_split : ∑ σ ∈ S_F, ((d : ℝ)⁻¹) ^ σ.length ≤
        ∑ q ∈ range cList.length, ∑ σ ∈ S_Fq q, ((d : ℝ)⁻¹) ^ σ.length := by
      calc ∑ σ ∈ S_F, ((d : ℝ)⁻¹) ^ σ.length
          ≤ ∑ σ ∈ (range cList.length).biUnion S_Fq, ((d : ℝ)⁻¹) ^ σ.length :=
            sum_le_sum_of_subset_of_nonneg hcover fun _ _ _ => pow_nonneg hdinv0 _
        _ ≤ ∑ q ∈ range cList.length, ∑ σ ∈ S_Fq q, ((d : ℝ)⁻¹) ^ σ.length :=
            pm_sum_biUnion_le (f := fun σ : List (Fin d) => ((d : ℝ)⁻¹) ^ σ.length)
              (fun _ => pow_nonneg hdinv0 _)
    -- Bound each ∑ σ ∈ S_Fq q, d^{-|σ|} using uniqueness of forest path from v_cur to w.2
    have hq_bound : ∀ q ∈ range cList.length,
        ∑ σ ∈ S_Fq q, ((d : ℝ)⁻¹) ^ σ.length ≤
          4 * ((d : ℝ) + 2) *
            ((d : ℝ)⁻¹) ^ Int.natAbs ((depth H X v_cur : ℤ) - (depth H X (a_q q) : ℤ)) := by
      intro q hqm
      have hq : q < cList.length := mem_range.1 hqm
      by_cases hSFq_ne : (S_Fq q).Nonempty
      · obtain ⟨σ₀, hσ₀⟩ := hSFq_ne
        have htree_q : ∀ v ∈ Seg q, treeRoot H X par v = treeRoot H X par y :=
          (mem_filter.1 hσ₀).2.2.1
        obtain ⟨hbq_mem, _, _, hbq_min, _⟩ := hconn q hq htree_q
        -- Map σ ∈ S_Fq q injectively to its endpoint w.2 ∈ V
        let endPt : List (Fin d) → V := fun σ => (pm_opWalk ord₀ (R₀, v_cur) σ).getLast?.getD v_cur
        have hend_inj : Set.InjOn endPt (S_Fq q : Set (List (Fin d))) := by
          intro σ₁ h₁ σ₂ h₂ heq
          have h1' := mem_filter.1 h₁
          have h2' := mem_filter.1 h₂
          obtain ⟨w₁, hst₁, _⟩ := h1'.2.2.2
          obtain ⟨w₂, hst₂, _⟩ := h2'.2.2.2
          have hnoW₁ := (mem_filter.1 h1'.1).2
          have hnoW₂ := (mem_filter.1 h2'.1).2
          obtain ⟨_, hPh₁, hPl₁, hPnd₁, hPch₁, hPmem₁⟩ := pm_opWalk_spec hord₀ σ₁ (R₀, v_cur) w₁ hvcur_R₀ hst₁
          obtain ⟨_, hPh₂, hPl₂, hPnd₂, hPch₂, hPmem₂⟩ := pm_opWalk_spec hord₀ σ₂ (R₀, v_cur) w₂ hvcur_R₀ hst₂
          have hPne₁ : pm_opWalk ord₀ (R₀, v_cur) σ₁ ≠ [] := by intro h; rw [h] at hPh₁; simp at hPh₁
          have hPne₂ : pm_opWalk ord₀ (R₀, v_cur) σ₂ ≠ [] := by intro h; rw [h] at hPh₂; simp at hPh₂
          have hProot₁ : ∀ u ∈ pm_opWalk ord₀ (R₀, v_cur) σ₁, Rooted H X u :=
            pm_chain_rooted hPch₁ hPh₁ (hL_root v_cur (List.getElem_mem _))
          have hProot₂ : ∀ u ∈ pm_opWalk ord₀ (R₀, v_cur) σ₂, Rooted H X u :=
            pm_chain_rooted hPch₂ hPh₂ (hL_root v_cur (List.getElem_mem _))
          have hPf₁ : (pm_opWalk ord₀ (R₀, v_cur) σ₁).IsChain (forestG H par).Adj := by
            rw [List.isChain_iff_getElem]; intro m hm
            exact hnot_chord_of_noW (mem_erase.1 (hPmem₁ _ (List.getElem_mem _))).2
              (mem_erase.1 (hPmem₁ _ (List.getElem_mem _))).2 (List.isChain_iff_getElem.1 hPch₁ m hm)
              (hProot₁ _ (List.getElem_mem _)) (Or.inl (hnoW₁ _ (List.getElem_mem _)))
          have hPf₂ : (pm_opWalk ord₀ (R₀, v_cur) σ₂).IsChain (forestG H par).Adj := by
            rw [List.isChain_iff_getElem]; intro m hm
            exact hnot_chord_of_noW (mem_erase.1 (hPmem₂ _ (List.getElem_mem _))).2
              (mem_erase.1 (hPmem₂ _ (List.getElem_mem _))).2 (List.isChain_iff_getElem.1 hPch₂ m hm)
              (hProot₂ _ (List.getElem_mem _)) (Or.inl (hnoW₂ _ (List.getElem_mem _)))
          have hlast_eq : (pm_opWalk ord₀ (R₀, v_cur) σ₁).getLast? = (pm_opWalk ord₀ (R₀, v_cur) σ₂).getLast? := by
            dsimp only [endPt] at heq; rw [hPl₁, hPl₂] at heq ⊢; simpa using heq
          have hw_eq := pm_forest_chain_unique hpar hPne₁ hPne₂ hPnd₁ hPnd₂ hPf₁ hPf₂ hProot₁ hProot₂
            (hPh₁.trans hPh₂.symm) hlast_eq
          exact pm_opWalk_inj hord₀ σ₁ σ₂ (R₀, v_cur) w₁ w₂ hvcur_R₀ hst₁ hst₂ hw_eq
        -- For each σ ∈ S_Fq q, pick v_r ∈ Seg q; fiberwise sum over v_r ∈ (Seg q).toFinset
        have hpick : ∀ σ ∈ S_Fq q, ∃ v_r ∈ (Seg q).toFinset,
            endPt σ ∈ insert v_r (H.neighborFinset v_r) ∧
            Int.natAbs ((depth H X v_cur : ℤ) - (depth H X (a_q q) : ℤ)) +
              (depth H X v_r - depth H X (b_q q)) ≤ σ.length := by
          intro σ hσ
          obtain ⟨_, _, _, w, hst, v_r, hvr_mem, hwr, hlen⟩ := mem_filter.1 hσ
          have hPl := (pm_opWalk_spec hord₀ σ (R₀, v_cur) w hvcur_R₀ hst).2.2.1
          have hend : endPt σ = w.2 := by dsimp only [endPt]; rw [hPl]; rfl
          refine ⟨v_r, List.mem_toFinset.2 hvr_mem, ?_, hlen⟩
          rw [hend, mem_insert, H.mem_neighborFinset]; exact hwr
        let toVr : List (Fin d) → V := fun σ =>
          if hσ : σ ∈ S_Fq q then (hpick σ hσ).choose else i
        have htoVr_maps : ∀ σ ∈ S_Fq q, toVr σ ∈ (Seg q).toFinset := fun σ hσ => by
          dsimp only [toVr]; rw [dif_pos hσ]; exact (hpick σ hσ).choose_spec.1
        rw [← sum_fiberwise_of_maps_to htoVr_maps]
        have hfib : ∀ v_r ∈ (Seg q).toFinset,
            ∑ σ ∈ (S_Fq q).filter (fun σ => toVr σ = v_r), ((d : ℝ)⁻¹) ^ σ.length ≤
              ((d : ℝ) + 2) *
                ((d : ℝ)⁻¹) ^ (Int.natAbs ((depth H X v_cur : ℤ) - (depth H X (a_q q) : ℤ)) +
                  (depth H X v_r - depth H X (b_q q))) := by
          intro v_r hvr
          set F := (S_Fq q).filter (fun σ => toVr σ = v_r)
          have hterm : ∀ σ ∈ F, ((d : ℝ)⁻¹) ^ σ.length ≤
              ((d : ℝ)⁻¹) ^ (Int.natAbs ((depth H X v_cur : ℤ) - (depth H X (a_q q) : ℤ)) +
                (depth H X v_r - depth H X (b_q q))) := by
            intro σ hσ
            have hσS := (mem_filter.1 hσ).1
            have hσeq : toVr σ = v_r := (mem_filter.1 hσ).2
            have hsp := (hpick σ hσS).choose_spec.2.2
            have heq : (hpick σ hσS).choose = v_r := by
              dsimp only [toVr] at hσeq; rw [dif_pos hσS] at hσeq; exact hσeq
            rw [heq] at hsp
            exact pow_le_pow_of_le_one hdinv0 hdinv_lt1.le hsp
          have hcardF : F.card ≤ d + 2 := by
            have hinjF : Set.InjOn endPt (F : Set (List (Fin d))) :=
              hend_inj.mono (fun σ hσ => (mem_filter.1 hσ).1)
            have hsubF : F.image endPt ⊆ insert v_r (H.neighborFinset v_r) := by
              intro z hz
              obtain ⟨σ, hσ, rfl⟩ := mem_image.1 hz
              have hσS := (mem_filter.1 hσ).1
              have hσeq : toVr σ = v_r := (mem_filter.1 hσ).2
              have heq : (hpick σ hσS).choose = v_r := by
                dsimp only [toVr] at hσeq; rw [dif_pos hσS] at hσeq; exact hσeq
              exact heq ▸ (hpick σ hσS).choose_spec.2.1
            calc F.card = (F.image endPt).card := (card_image_of_injOn hinjF).symm
              _ ≤ (insert v_r (H.neighborFinset v_r)).card := card_le_card hsubF
              _ ≤ (H.neighborFinset v_r).card + 1 := card_insert_le _ _
              _ = H.degree v_r + 1 := by rw [H.card_neighborFinset_eq_degree]
              _ ≤ d + 2 := by have := hdeg v_r; omega
          calc ∑ σ ∈ F, ((d : ℝ)⁻¹) ^ σ.length
              ≤ ∑ _σ ∈ F, ((d : ℝ)⁻¹) ^ (Int.natAbs ((depth H X v_cur : ℤ) - (depth H X (a_q q) : ℤ)) +
                  (depth H X v_r - depth H X (b_q q))) := sum_le_sum hterm
            _ = (F.card : ℝ) * ((d : ℝ)⁻¹) ^ (Int.natAbs ((depth H X v_cur : ℤ) - (depth H X (a_q q) : ℤ)) +
                  (depth H X v_r - depth H X (b_q q))) := by rw [sum_const, nsmul_eq_mul]
            _ ≤ ((d : ℝ) + 2) * _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcardF) (pow_nonneg hdinv0 _)
        obtain ⟨hneS, hndS, hchS, hrootS, _⟩ := hseg_spec q hq
        have hgeom := pm_forest_chain_geom_sum hpar hneS hndS hchS hrootS hbq_min hdinv0 hdinv_lt1
        have h2d : 2 / (1 - (d : ℝ)⁻¹) ≤ 4 := by
          have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
          have h1 : (d : ℝ)⁻¹ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ (by norm_num) hd2
          rw [div_le_iff₀ (by linarith)]; linarith
        calc ∑ v_r ∈ (Seg q).toFinset, ∑ σ ∈ (S_Fq q).filter (fun σ => toVr σ = v_r),
                ((d : ℝ)⁻¹) ^ σ.length
            ≤ ∑ v_r ∈ (Seg q).toFinset, ((d : ℝ) + 2) *
                (((d : ℝ)⁻¹) ^ Int.natAbs ((depth H X v_cur : ℤ) - (depth H X (a_q q) : ℤ)) *
                  ((d : ℝ)⁻¹) ^ (depth H X v_r - depth H X (b_q q))) := by
              refine sum_le_sum fun v_r hvr => ?_
              rw [← pow_add]; exact hfib v_r hvr
          _ = ((d : ℝ) + 2) * ((d : ℝ)⁻¹) ^ Int.natAbs ((depth H X v_cur : ℤ) - (depth H X (a_q q) : ℤ)) *
                ∑ v_r ∈ (Seg q).toFinset, ((d : ℝ)⁻¹) ^ (depth H X v_r - depth H X (b_q q)) := by
              rw [mul_sum]; refine sum_congr rfl fun _ _ => by ring
          _ ≤ ((d : ℝ) + 2) * ((d : ℝ)⁻¹) ^ Int.natAbs ((depth H X v_cur : ℤ) - (depth H X (a_q q) : ℤ)) * 4 := by
              exact mul_le_mul_of_nonneg_left (hgeom.trans h2d) (by positivity)
          _ = 4 * ((d : ℝ) + 2) * ((d : ℝ)⁻¹) ^ Int.natAbs ((depth H X v_cur : ℤ) - (depth H X (a_q q) : ℤ)) := by
              ring
      · rw [Finset.not_nonempty_iff_eq_empty.1 hSFq_ne, sum_empty]; positivity
    calc (∑ σ ∈ S_F, ((d : ℝ)⁻¹) ^ σ.length) ^ inv_b
        ≤ (∑ q ∈ range cList.length, ∑ σ ∈ S_Fq q, ((d : ℝ)⁻¹) ^ σ.length) ^ inv_b :=
          Real.rpow_le_rpow (sum_nonneg fun _ _ => pow_nonneg hdinv0 _) hsum_split hinv0.le
      _ ≤ ∑ q ∈ range cList.length, (∑ σ ∈ S_Fq q, ((d : ℝ)⁻¹) ^ σ.length) ^ inv_b :=
          pm_rpow_sum_le _ _ hinv0 hinv1 fun _ _ => sum_nonneg fun _ _ => pow_nonneg hdinv0 _
      _ ≤ ∑ q ∈ range cList.length, (4 * ((d : ℝ) + 2) *
            ((d : ℝ)⁻¹) ^ Int.natAbs ((depth H X v_cur : ℤ) - (depth H X (a_q q) : ℤ))) ^ inv_b :=
          sum_le_sum fun q hq => Real.rpow_le_rpow (sum_nonneg fun _ _ => pow_nonneg hdinv0 _)
            (hq_bound q hq) hinv0.le
      _ = ∑ q ∈ range cList.length, (4 * ((d : ℝ) + 2)) ^ inv_b *
            (((d : ℝ)⁻¹) ^ inv_b) ^ Int.natAbs ((depth H X v_cur : ℤ) - (depth H X (a_q q) : ℤ)) := by
          refine sum_congr rfl fun q _ => ?_
          rw [Real.mul_rpow (by positivity) (pow_nonneg hdinv0 _)]
          congr 1
          rw [← Real.rpow_natCast ((d : ℝ)⁻¹), ← Real.rpow_mul hdinv0, mul_comm,
            Real.rpow_mul hdinv0, Real.rpow_natCast]
  -- Swap sums over k and q, then bound ∑_k r^{|depth(v_{k+1}) - depth(a_q q)|} ≤ 2 / (1 - r)
  set r_b := ((d : ℝ)⁻¹) ^ inv_b
  have hr_b0 : 0 ≤ r_b := Real.rpow_nonneg hdinv0 _
  have hr_b1 : r_b < 1 := Real.rpow_lt_one hdinv0 hdinv_lt1 hinv0
  calc ∑ k ∈ Ico (h₂ + 1) Γ.length,
        (∑ σ ∈ (pm_s12Stop ord₀ d (J.erase (L_v.getD k i))
            ((J.erase (L_v.getD k i)) \ (Γ.getD k (∅, i)).1)
            (L_v.getD (k + 1) i)).filter
            (fun σ => ∀ u ∈ pm_opWalk ord₀ (J.erase (L_v.getD k i),
              L_v.getD (k + 1) i) σ, u ∉ wStar H X par J),
          ((d : ℝ)⁻¹) ^ σ.length) ^ inv_b
      ≤ ∑ k ∈ Ico (h₂ + 1) Γ.length, ∑ q ∈ range cList.length,
          (4 * ((d : ℝ) + 2)) ^ inv_b *
            r_b ^ Int.natAbs ((depth H X (L_v.getD (k + 1) i) : ℤ) - (depth H X (a_q q) : ℤ)) := by
        dsimp only [r_b]; exact sum_le_sum hstep_k
    _ = ∑ q ∈ range cList.length, (4 * ((d : ℝ) + 2)) ^ inv_b *
          ∑ k ∈ Ico (h₂ + 1) Γ.length,
            r_b ^ Int.natAbs ((depth H X (L_v.getD (k + 1) i) : ℤ) - (depth H X (a_q q) : ℤ)) := by
        rw [sum_comm]; exact sum_congr rfl fun _ _ => (mul_sum _ _ _).symm
    _ ≤ ∑ _q ∈ range cList.length, (4 * ((d : ℝ) + 2)) ^ inv_b * (2 / (1 - r_b)) := by
        refine sum_le_sum fun q _ => mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by positivity) _)
        -- For k ∈ Ico (h₂ + 1) Γ.length, depth(L_v[k + 1]) = depth y - (k - h₂) are strictly decreasing!
        set M := (Ico (h₂ + 1) Γ.length).sup (fun k =>
          Int.natAbs ((depth H X (L_v.getD (k + 1) i) : ℤ) - (depth H X (a_q q) : ℤ))) + 1
        have hdepth_k : ∀ k ∈ Ico (h₂ + 1) Γ.length,
            depth H X (L_v.getD (k + 1) i) + (k - h₂) = depth H X y := by
          intro k hk
          have hk1 := (mem_Ico.1 hk).1; have hk2 := (mem_Ico.1 hk).2
          have hgd : L_v.getD (k + 1) i = L_v[k + 1]'(by omega) := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show k + 1 < L_v.length by omega)]
          rw [hgd]
          have h1 := harm_y (k - h₂) (by omega)
          have hidx : h₂ + 1 + (k - h₂) = k + 1 := by omega
          simp only [hidx] at h1
          rw [h1]
          exact (geo_space_arm_spec hpar hry (k - h₂) (by omega)).2.2
        rw [← sum_fiberwise_of_maps_to (t := range M)
          (g := fun k => Int.natAbs ((depth H X (L_v.getD (k + 1) i) : ℤ) - (depth H X (a_q q) : ℤ)))
          (fun k hk => mem_range.2 (Nat.lt_succ_of_le (le_sup
            (f := fun k => Int.natAbs ((depth H X (L_v.getD (k + 1) i) : ℤ) - (depth H X (a_q q) : ℤ))) hk)))]
        calc ∑ s ∈ range M, ∑ k ∈ (Ico (h₂ + 1) Γ.length).filter
                (fun k => Int.natAbs ((depth H X (L_v.getD (k + 1) i) : ℤ) - (depth H X (a_q q) : ℤ)) = s),
                r_b ^ Int.natAbs ((depth H X (L_v.getD (k + 1) i) : ℤ) - (depth H X (a_q q) : ℤ))
            ≤ ∑ s ∈ range M, 2 * r_b ^ s := by
              refine sum_le_sum fun s _ => ?_
              set Fs := (Ico (h₂ + 1) Γ.length).filter
                (fun k => Int.natAbs ((depth H X (L_v.getD (k + 1) i) : ℤ) - (depth H X (a_q q) : ℤ)) = s)
              have hval : ∑ k ∈ Fs, r_b ^ Int.natAbs ((depth H X (L_v.getD (k + 1) i) : ℤ) - (depth H X (a_q q) : ℤ)) =
                  (Fs.card : ℝ) * r_b ^ s := by
                rw [sum_congr rfl fun k hk => by rw [(mem_filter.1 hk).2], sum_const, nsmul_eq_mul]
              rw [hval]
              -- At most 2 values of k can give |depth(v_{k+1}) - depth(a_q q)| = s
              have hcard_le2 : Fs.card ≤ 2 := by
                let k_hi := h₂ + (depth H X y - (depth H X (a_q q) + s))
                let k_lo := h₂ + (depth H X y - (depth H X (a_q q) - s))
                have hsub : Fs ⊆ {k_hi, k_lo} := by
                  intro k hk
                  have hkI := (mem_filter.1 hk).1
                  have hks := (mem_filter.1 hk).2
                  have hk1 := (mem_Ico.1 hkI).1; have hk2 := (mem_Ico.1 hkI).2
                  have hdk := hdepth_k k hkI
                  rw [mem_insert, mem_singleton]
                  by_cases hcmp : depth H X (a_q q) ≤ depth H X (L_v.getD (k + 1) i)
                  · left; dsimp only [k_hi]; omega
                  · right; dsimp only [k_lo]; omega
                exact (card_le_card hsub).trans card_le_two
              exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le2) (pow_nonneg hr_b0 s)
          _ = 2 * ∑ s ∈ range M, r_b ^ s := by rw [← mul_sum]
          _ ≤ 2 * (1 / (1 - r_b)) := mul_le_mul_of_nonneg_left (pm_geom_range_le hr_b0 hr_b1 M) (by norm_num)
          _ = 2 / (1 - r_b) := by ring
    _ = (4 * ((d : ℝ) + 2)) ^ inv_b * (2 / (1 - r_b)) * (I_ch.card : ℝ) := by
        rw [sum_const, card_range, hcList_len, nsmul_eq_mul]; ring

/-- Minkowski `L²` triangle inequality for a finite range sum of nonnegative functions. -/
private lemma pm_L2_range_sum_le (N : ℕ) (g : ℕ → V → ℝ) (hg : ∀ l x, 0 ≤ g l x) :
    (∑ x : V, (∑ l ∈ range N, g l x) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤
      ∑ l ∈ range N, (∑ x : V, g l x ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    simp_rw [sum_range_succ]
    have htri := Real.Lp_add_le_of_nonneg (s := (univ : Finset V))
      (f := fun x => ∑ l ∈ range N, g l x) (g := fun x => g N x) (p := 2) (by norm_num)
      (fun x _ => sum_nonneg fun l _ => hg l x) (fun x _ => hg N x)
    exact htri.trans (add_le_add ih le_rfl)

/-- **(S11), Class A** (`proof/sparse.md:166–177`): summing the `(1 - p_*⁻¹)`-power of the Class A
stopped weight (paths touching `W_*`) over any subset of steps `K_idx` of `Γ` is at most
`C_A * ∑ u ∈ (opVerts i Γ).toFinset, expDistWt H δ u W_*` for all `0 < δ ≤ δ₀`. -/
private lemma pm_s11_classA {d L : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, H.degree v ≤ d + 1)
    (_hpar : IsBFSForest H X par) {c₂ C₂ : ℝ} (hc₂ : 0 < c₂) (hC₂ : 0 ≤ C₂)
    (hs7_2 : ∀ T : Finset V, (∀ v ∈ T, Rooted H X v ∧ v ∉ crowdSet H X par L) →
      ∀ (l : ℕ) (f : V → ℝ), (∀ v, 0 ≤ f v) →
        ∑ x, (∑ y, nbP (SCClkRows.restr H T) d l x y * f y) ^ (2 : ℝ) ≤
          (C₂ * Real.exp (-(c₂ * l))) ^ (2 : ℝ) * ∑ y, f y ^ (2 : ℝ))
    {ord ord₀ : Finset V → V → List V} (hord : SCGen.IsSlotOrder H ord)
    (hord₀ : SCGen.IsSlotOrder H ord₀) {J : Finset V}
    (hJ_notD : ∀ v ∈ J, v ∉ crowdSet H X par L)
    {i : V} (hiJ : i ∈ J) (hiX : i ∈ X)
    {Γ : List (Finset V × V)} (hdesc : IsDesc ord J i Γ)
    {inv_b : ℝ} (hinv_half : (1 / 2 : ℝ) < inv_b) (hinv1 : inv_b < 1)
    {δ : ℝ} (_hδ0 : 0 < δ) (hδ_le : δ ≤ c₂ / (2 * inv_b⁻¹ - 1))
    (K_idx : Finset ℕ) (hK : ∀ k ∈ K_idx, k < Γ.length) :
    let L_v := opVerts i Γ
    let Wstar := wStar H X par J
    let C_P := C₂ / (1 - Real.exp (-(c₂ / 2)))
    let C_A := C_P ^ inv_b * (((d : ℝ) + 2) * Real.exp c₂) ^ (inv_b / 2)
    ∑ k ∈ K_idx,
      (∑ σ ∈ (pm_s12Stop ord₀ d (J.erase (L_v.getD k i))
          ((J.erase (L_v.getD k i)) \ (Γ.getD k (∅, i)).1) (L_v.getD (k + 1) i)).filter
          (fun σ => ∃ u ∈ pm_opWalk ord₀ (J.erase (L_v.getD k i), L_v.getD (k + 1) i) σ, u ∈ Wstar),
        ((d : ℝ)⁻¹) ^ σ.length) ^ inv_b ≤
      C_A * ∑ u ∈ L_v.toFinset, expDistWt H δ u Wstar := by
  classical
  set L_v := opVerts i Γ
  have hLv_len : L_v.length = Γ.length + 1 := by simp [L_v, opVerts]
  set Wstar := wStar H X par J
  set T_J := J.filter (Rooted H X)
  have hTJ_ok : ∀ v ∈ T_J, Rooted H X v ∧ v ∉ crowdSet H X par L := fun v hv =>
    ⟨(mem_filter.1 hv).2, hJ_notD v (mem_filter.1 hv).1⟩
  obtain ⟨hnd, hch, hmemJ, hsubΓ, hdelΓ⟩ := pm_isDesc_inv hord Γ J i hiJ hdesc
  have hL_root : ∀ v ∈ L_v, Rooted H X v :=
    pm_chain_rooted hch (by simp [L_v, opVerts]) ⟨i, hiX, Reachable.refl i⟩
  set κ₀ := c₂ / 2
  have hκ₀ : 0 < κ₀ := by positivity
  set b_exp := inv_b⁻¹
  have hb_gt1 : 1 < b_exp := one_lt_inv_iff₀.2 ⟨by linarith, hinv1⟩
  have hb_lt2 : b_exp < 2 := by
    rw [show b_exp = inv_b⁻¹ from rfl, inv_lt_comm₀ (by linarith) (by norm_num)]
    linarith
  have h2b1_pos : 0 < 2 * b_exp - 1 := by linarith
  have hexp_le2 : 2 / (2 * b_exp - 1) ≤ 2 := by
    rw [div_le_iff₀ h2b1_pos]; linarith
  have hC_P0 : 0 ≤ C₂ / (1 - Real.exp (-κ₀)) := by
    have : Real.exp (-κ₀) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    exact div_nonneg hC₂ (by linarith)
  set C_P := C₂ / (1 - Real.exp (-κ₀))
  set a₀ : V → ℝ := fun z => expDistWt H κ₀ z Wstar
  have ha₀_nn : ∀ z, 0 ≤ a₀ z := fun z => expDistWt_nonneg H κ₀ z Wstar
  have ha₀_le1 : ∀ z, a₀ z ≤ 1 := fun z => by
    unfold a₀ expDistWt; split_ifs
    · exact zero_le_one
    · rw [Real.exp_le_one_iff]; nlinarith [Nat.cast_nonneg (α := ℝ) (setEDist H z Wstar).toNat]
  set Y_nb : Finset V := L_v.toFinset.biUnion (fun u => insert u (H.neighborFinset u))
  set f : V → ℝ := fun z => if z ∈ Y_nb then a₀ z else 0
  have hf_nn : ∀ z, 0 ≤ f z := fun z => by dsimp only [f]; split_ifs <;> [exact ha₀_nn z; exact le_rfl]
  set G := SCClkRows.restr H T_J
  set N := Fintype.card V + 1
  set P' : V → V → ℝ := fun x y => ∑ l ∈ range N, Real.exp (κ₀ * l) * nbP G d l x y
  have hnbP_nn : ∀ l x y, 0 ≤ nbP G d l x y := fun l x y => by
    unfold nbP; exact mul_nonneg (pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) _) (Nat.cast_nonneg _)
  have hP'_nn : ∀ x y, 0 ≤ P' x y := fun x y =>
    sum_nonneg fun l _ => mul_nonneg (Real.exp_pos _).le (hnbP_nn l x y)
  -- Step 1: Pointwise domination of ∑ σ ∈ S_W(k), d^{-|σ|} by a₀(v_{k+1}) * (P' f)(v_{k+1})
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hdinv0 : (0 : ℝ) ≤ (d : ℝ)⁻¹ := inv_nonneg.2 hd_pos.le
  have hpt : ∀ k ∈ K_idx,
      ∑ σ ∈ (pm_s12Stop ord₀ d (J.erase (L_v.getD k i))
          ((J.erase (L_v.getD k i)) \ (Γ.getD k (∅, i)).1) (L_v.getD (k + 1) i)).filter
          (fun σ => ∃ u ∈ pm_opWalk ord₀ (J.erase (L_v.getD k i), L_v.getD (k + 1) i) σ, u ∈ Wstar),
        ((d : ℝ)⁻¹) ^ σ.length ≤ a₀ (L_v.getD (k + 1) i) * ∑ y, P' (L_v.getD (k + 1) i) y * f y := by
    intro k hk
    have hk_lt : k < Γ.length := hK k hk
    have hgk : L_v.getD k i = L_v[k]'(by omega) := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show k < L_v.length by omega)]
    have hgk1 : L_v.getD (k + 1) i = L_v[k + 1]'(by omega) := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show k + 1 < L_v.length by omega)]
    have hgΓ : Γ.getD k (∅, i) = Γ[k]'hk_lt := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk_lt]
    set v_prev := L_v.getD k i
    set v_cur := L_v.getD (k + 1) i
    set R₀ := J.erase v_prev
    set D_k := R₀ \ (Γ.getD k (∅, i)).1
    set S_W := (pm_s12Stop ord₀ d R₀ D_k v_cur).filter
      (fun σ => ∃ u ∈ pm_opWalk ord₀ (R₀, v_cur) σ, u ∈ Wstar)
    have hvcur_in_Γk : v_cur ∈ (Γ[k]'hk_lt).1 := by
      have : (Γ[k]'hk_lt).2 = v_cur := by rw [hgk1]; simp [L_v, opVerts]
      rw [← this]; exact (hsubΓ _ (List.getElem_mem _)).1
    have hvcur_R₀ : v_cur ∈ R₀ := by
      dsimp only [R₀]; rw [hgk]; exact (hdelΓ k hk_lt).1 hvcur_in_Γk
    -- Map each σ ∈ S_W to its walk c = pm_opWalk ord₀ (R₀, v_cur) σ
    have hσ_walk : ∀ σ ∈ S_W,
        σ.length < N ∧
        ∃ y ∈ Y_nb,
          pm_opWalk ord₀ (R₀, v_cur) σ ∈
            (SCGen.nbw G σ.length).filter (fun c => c.head? = some v_cur ∧ c.getLast? = some y) ∧
          1 ≤ Real.exp (κ₀ * (σ.length : ℝ)) * a₀ v_cur * a₀ y := by
      intro σ hσ
      rw [mem_filter, pm_mem_s12Stop] at hσ
      obtain ⟨⟨hσlen, ⟨q, hst, hqD⟩, _⟩, ⟨u, huP, huW⟩⟩ := hσ
      set c := pm_opWalk ord₀ (R₀, v_cur) σ
      obtain ⟨hclen, hch', hcl', hcnd, hcchH, hcmemR₀⟩ := pm_opWalk_spec hord₀ σ (R₀, v_cur) q hvcur_R₀ hst
      have hclen' : c.length = σ.length + 1 := hclen
      have hcard_c : σ.length < N := by
        have := List.Nodup.length_le_card hcnd; omega
      have hvcur_root : Rooted H X v_cur := by
        rw [hgk1]; exact hL_root _ (List.getElem_mem _)
      have hc_root : ∀ z ∈ c, Rooted H X z := pm_chain_rooted hcchH hch' hvcur_root
      have hc_TJ : ∀ z ∈ c, z ∈ T_J := fun z hz =>
        mem_filter.2 ⟨(mem_erase.1 (hcmemR₀ z hz)).2, hc_root z hz⟩
      have hc_nbw : c ∈ (SCGen.nbw G σ.length).filter (fun w => w.head? = some v_cur ∧ w.getLast? = some q.2) :=
        mem_filter.2 ⟨pm_mem_nbw_of_nodup_chain hclen hcnd hcchH hc_TJ, hch', hcl'⟩
      -- q.2 ∈ Y_nb because q.2 ∈ D_k ⊆ J \ Γ[k].1
      have hq_Ynb : q.2 ∈ Y_nb := by
        have hq_del : q.2 ∈ J \ (Γ[k]'hk_lt).1 := by
          rw [← hgΓ]; exact mem_sdiff.2 ⟨(mem_erase.1 (mem_sdiff.1 hqD).1).2, (mem_sdiff.1 hqD).2⟩
        obtain ⟨r, hr, hqr⟩ := (hdelΓ k hk_lt).2 q.2 hq_del
        refine mem_biUnion.2 ⟨L_v[r]'(by omega), List.mem_toFinset.2 (List.getElem_mem _), ?_⟩
        rw [mem_insert, H.mem_neighborFinset]; exact hqr
      -- Triangle inequality through u ∈ c ∩ Wstar
      obtain ⟨idx, hidx, hcidx⟩ := List.getElem_of_mem huP
      have hpre_len : (c.take (idx + 1)).length = idx + 1 := by
        rw [List.length_take, Nat.min_eq_left (by omega)]
      have hpre_h : (c.take (idx + 1)).head? = some v_cur := by
        rw [List.head?_take, if_neg (by omega)]; exact hch'
      have hpre_l : (c.take (idx + 1)).getLast? = some u := by
        rw [List.getLast?_eq_getElem?, hpre_len, List.getElem?_eq_getElem (by omega)]
        simp [List.getElem_take, hcidx]
      have hsuf_h : (c.drop idx).head? = some u := by
        rw [List.head?_drop, List.getElem?_eq_getElem hidx, hcidx]
      have hsuf_l : (c.drop idx).getLast? = some q.2 := by
        rw [List.getLast?_drop, if_neg (by omega)]; exact hcl'
      obtain ⟨p₁, hp₁⟩ := pm_walk_of_chain (c.take (idx + 1)) v_cur u (hcchH.take _) hpre_h hpre_l
      obtain ⟨p₂, hp₂⟩ := pm_walk_of_chain (c.drop idx) u q.2 (hcchH.drop _) hsuf_h hsuf_l
      have hd1 : setEDist H v_cur Wstar ≤ (p₁.length : ℕ∞) :=
        (a7_unus_setEDist_le huW).trans (SimpleGraph.edist_le p₁)
      have hd2 : setEDist H q.2 Wstar ≤ (p₂.length : ℕ∞) :=
        (a7_unus_setEDist_le huW).trans (SimpleGraph.edist_le p₂.reverse |>.trans (by rw [Walk.length_reverse]))
      have hd1_nt : setEDist H v_cur Wstar ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top _) hd1
      have hd2_nt : setEDist H q.2 Wstar ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top _) hd2
      have hsum_d : (setEDist H v_cur Wstar).toNat + (setEDist H q.2 Wstar).toNat ≤ σ.length := by
        have h1 : (setEDist H v_cur Wstar).toNat ≤ p₁.length := ENat.toNat_le_of_le_natCast hd1
        have h2 : (setEDist H q.2 Wstar).toNat ≤ p₂.length := ENat.toNat_le_of_le_natCast hd2
        rw [hp₁, hpre_len] at h1
        rw [hp₂, List.length_drop] at h2
        omega
      have hexp1 : 1 ≤ Real.exp (κ₀ * (σ.length : ℝ)) * a₀ v_cur * a₀ q.2 := by
        dsimp only [a₀]; unfold expDistWt
        rw [if_neg hd1_nt, if_neg hd2_nt, ← Real.exp_add, ← Real.exp_add, Real.one_le_exp_iff]
        have hsum_r : ((setEDist H v_cur Wstar).toNat : ℝ) + ((setEDist H q.2 Wstar).toNat : ℝ) ≤
            (σ.length : ℝ) := by exact_mod_cast hsum_d
        nlinarith
      exact ⟨hcard_c, q.2, hq_Ynb, hc_nbw, hexp1⟩
    -- Fiberwise by (σ.length, endPt σ) into range N ×ˢ Y_nb
    let toPair : List (Fin d) → ℕ × V := fun σ =>
      (σ.length, (pm_opWalk ord₀ (R₀, v_cur) σ).getLast?.getD v_cur)
    have hmaps : ∀ σ ∈ S_W, toPair σ ∈ range N ×ˢ Y_nb := fun σ hσ => by
      obtain ⟨hcard_c, y, hy, hnbw, _⟩ := hσ_walk σ hσ
      have hlast : (pm_opWalk ord₀ (R₀, v_cur) σ).getLast? = some y := (mem_filter.1 hnbw).2.2
      exact mem_product.2 ⟨mem_range.2 hcard_c, by dsimp only [toPair]; rw [hlast]; exact hy⟩
    refine (sum_congr (s₂ := S_W) (by ext σ; simp [S_W]) fun _ _ => rfl).trans_le ?_
    rw [← sum_fiberwise_of_maps_to hmaps]
    calc ∑ ly ∈ range N ×ˢ Y_nb, ∑ σ ∈ S_W.filter (fun σ => toPair σ = ly), ((d : ℝ)⁻¹) ^ σ.length
        ≤ ∑ ly ∈ range N ×ˢ Y_nb,
            a₀ v_cur * (Real.exp (κ₀ * (ly.1 : ℝ)) * nbP G d ly.1 v_cur ly.2 * f ly.2) := by
          refine sum_le_sum fun ly _ => ?_
          set F := S_W.filter (fun σ => toPair σ = ly)
          by_cases hFne : F.Nonempty
          · obtain ⟨σ₀, hσ₀⟩ := hFne
            have hσ₀S := (mem_filter.1 hσ₀).1
            have hσ₀p : toPair σ₀ = ly := (mem_filter.1 hσ₀).2
            obtain ⟨_, y₀, hy₀, hnbw₀, hexp₀⟩ := hσ_walk σ₀ hσ₀S
            have hlast₀ : (pm_opWalk ord₀ (R₀, v_cur) σ₀).getLast? = some y₀ := (mem_filter.1 hnbw₀).2.2
            have hy_eq : y₀ = ly.2 := by
              have := congrArg Prod.snd hσ₀p; dsimp only [toPair] at this; rw [hlast₀] at this; exact this
            have hl_eq : σ₀.length = ly.1 := congrArg Prod.fst hσ₀p
            have hcardF : F.card ≤ ((SCGen.nbw G ly.1).filter
                (fun c => c.head? = some v_cur ∧ c.getLast? = some ly.2)).card := by
              have hinj : Set.InjOn (pm_opWalk ord₀ (R₀, v_cur)) (F : Set (List (Fin d))) := by
                intro σ₁ h₁ σ₂ h₂ heq
                obtain ⟨_, ⟨q₁, hst₁, _⟩, _⟩ := pm_mem_s12Stop.1 (mem_filter.1 (mem_filter.1 h₁).1).1
                obtain ⟨_, ⟨q₂, hst₂, _⟩, _⟩ := pm_mem_s12Stop.1 (mem_filter.1 (mem_filter.1 h₂).1).1
                exact pm_opWalk_inj hord₀ σ₁ σ₂ (R₀, v_cur) q₁ q₂ hvcur_R₀ hst₁ hst₂ heq
              have hsubF : F.image (pm_opWalk ord₀ (R₀, v_cur)) ⊆
                  (SCGen.nbw G ly.1).filter (fun c => c.head? = some v_cur ∧ c.getLast? = some ly.2) := by
                intro c hc
                obtain ⟨σ, hσ, rfl⟩ := mem_image.1 hc
                have hσS := (mem_filter.1 hσ).1
                have hσp : toPair σ = ly := (mem_filter.1 hσ).2
                obtain ⟨_, y', _, hnbw', _⟩ := hσ_walk σ hσS
                have hlast' : (pm_opWalk ord₀ (R₀, v_cur) σ).getLast? = some y' := (mem_filter.1 hnbw').2.2
                have hy' : y' = ly.2 := by
                  have := congrArg Prod.snd hσp; dsimp only [toPair] at this; rw [hlast'] at this; exact this
                have hl' : σ.length = ly.1 := congrArg Prod.fst hσp
                rwa [hl', hy'] at hnbw'
              rw [← card_image_of_injOn hinj]; exact card_le_card hsubF
            have hsumF : ∑ σ ∈ F, ((d : ℝ)⁻¹) ^ σ.length = (F.card : ℝ) * ((d : ℝ)⁻¹) ^ ly.1 := by
              have hcongr : ∑ σ ∈ F, ((d : ℝ)⁻¹) ^ σ.length = ∑ _σ ∈ F, ((d : ℝ)⁻¹) ^ ly.1 :=
                sum_congr rfl fun σ hσ => by rw [show σ.length = ly.1 from congrArg Prod.fst (mem_filter.1 hσ).2]
              rw [hcongr, sum_const, nsmul_eq_mul]
            rw [hsumF]
            have hnb_ge : (F.card : ℝ) * ((d : ℝ)⁻¹) ^ ly.1 ≤ nbP G d ly.1 v_cur ly.2 := by
              have hcast : (F.card : ℝ) ≤ (((SCGen.nbw G ly.1).filter
                  (fun c => c.head? = some v_cur ∧ c.getLast? = some ly.2)).card : ℝ) := by
                exact_mod_cast hcardF
              unfold nbP; rw [mul_comm]
              exact mul_le_mul_of_nonneg_left hcast (pow_nonneg hdinv0 _)
            have hf_y : f ly.2 = a₀ ly.2 := if_pos (hy_eq ▸ hy₀)
            rw [hf_y]
            have h1 : 1 ≤ Real.exp (κ₀ * (ly.1 : ℝ)) * a₀ v_cur * a₀ ly.2 := by
              rwa [← hl_eq, ← hy_eq]
            calc (F.card : ℝ) * ((d : ℝ)⁻¹) ^ ly.1
                ≤ nbP G d ly.1 v_cur ly.2 := hnb_ge
              _ = nbP G d ly.1 v_cur ly.2 * 1 := (mul_one _).symm
              _ ≤ nbP G d ly.1 v_cur ly.2 * (Real.exp (κ₀ * (ly.1 : ℝ)) * a₀ v_cur * a₀ ly.2) :=
                  mul_le_mul_of_nonneg_left h1 (hnbP_nn _ _ _)
              _ = a₀ v_cur * (Real.exp (κ₀ * (ly.1 : ℝ)) * nbP G d ly.1 v_cur ly.2 * a₀ ly.2) := by ring
          · rw [Finset.not_nonempty_iff_eq_empty.1 hFne, sum_empty]
            exact mul_nonneg (ha₀_nn _) (mul_nonneg (mul_nonneg (Real.exp_pos _).le (hnbP_nn _ _ _)) (hf_nn _))
      _ = a₀ v_cur * ∑ y ∈ Y_nb, P' v_cur y * f y := by
          rw [sum_product_right, mul_sum]
          refine sum_congr rfl fun y _ => ?_
          dsimp only [P']; rw [sum_mul, mul_sum]
      _ ≤ a₀ v_cur * ∑ y : V, P' v_cur y * f y := by
          refine mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (subset_univ _)
            fun y _ _ => mul_nonneg (hP'_nn _ _) (hf_nn _)) (ha₀_nn _)
  -- Step 2: L² norm of P' f
  have hP'_L2 : (∑ x : V, (∑ y : V, P' x y * f y) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤
      C_P * (∑ y : V, f y ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
    have hrewrite : ∀ x : V, ∑ y : V, P' x y * f y =
        ∑ l ∈ range N, Real.exp (κ₀ * (l : ℝ)) * ∑ y : V, nbP G d l x y * f y := by
      intro x; dsimp only [P']
      simp_rw [sum_mul]; rw [sum_comm]
      refine sum_congr rfl fun l _ => ?_; rw [mul_sum]; exact sum_congr rfl fun y _ => by ring
    simp_rw [hrewrite]
    have hmink := pm_L2_range_sum_le N
      (fun l x => Real.exp (κ₀ * (l : ℝ)) * ∑ y : V, nbP G d l x y * f y)
      (fun l x => mul_nonneg (Real.exp_pos _).le (sum_nonneg fun y _ => mul_nonneg (hnbP_nn l x y) (hf_nn y)))
    refine hmink.trans ?_
    have hterm : ∀ l ∈ range N,
        (∑ x : V, (Real.exp (κ₀ * (l : ℝ)) * ∑ y : V, nbP G d l x y * f y) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤
          C₂ * Real.exp (-κ₀) ^ l * (∑ y : V, f y ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
      intro l _
      have hs7 := hs7_2 T_J hTJ_ok l f hf_nn
      have hfactor : ∑ x : V, (Real.exp (κ₀ * (l : ℝ)) * ∑ y : V, nbP G d l x y * f y) ^ (2 : ℝ) =
          Real.exp (κ₀ * (l : ℝ)) ^ (2 : ℝ) * ∑ x : V, (∑ y : V, nbP G d l x y * f y) ^ (2 : ℝ) := by
        rw [mul_sum]
        refine sum_congr rfl fun x _ => Real.mul_rpow (Real.exp_pos _).le
          (sum_nonneg fun y _ => mul_nonneg (hnbP_nn l x y) (hf_nn y))
      rw [hfactor, Real.mul_rpow (Real.rpow_nonneg (Real.exp_pos _).le _)
        (sum_nonneg fun x _ => Real.rpow_nonneg (sum_nonneg fun y _ => mul_nonneg (hnbP_nn l x y) (hf_nn y)) _),
        ← Real.rpow_mul (Real.exp_pos _).le, show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one]
      have hrhs_le : (∑ x : V, (∑ y : V, nbP G d l x y * f y) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤
          C₂ * Real.exp (-(c₂ * (l : ℝ))) * (∑ y : V, f y ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
        calc _ ≤ ((C₂ * Real.exp (-(c₂ * (l : ℝ)))) ^ (2 : ℝ) * ∑ y : V, f y ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
              Real.rpow_le_rpow (sum_nonneg fun x _ => Real.rpow_nonneg
                (sum_nonneg fun y _ => mul_nonneg (hnbP_nn l x y) (hf_nn y)) _) hs7 (by norm_num)
          _ = C₂ * Real.exp (-(c₂ * (l : ℝ))) * (∑ y : V, f y ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
              rw [Real.mul_rpow (Real.rpow_nonneg (mul_nonneg hC₂ (Real.exp_pos _).le) _)
                (sum_nonneg fun y _ => Real.rpow_nonneg (hf_nn y) _),
                ← Real.rpow_mul (mul_nonneg hC₂ (Real.exp_pos _).le),
                show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one]
      have hexp_eq : Real.exp (κ₀ * (l : ℝ)) * (C₂ * Real.exp (-(c₂ * (l : ℝ)))) =
          C₂ * Real.exp (-κ₀) ^ l := by
        rw [← Real.exp_nat_mul]
        calc Real.exp (κ₀ * (l : ℝ)) * (C₂ * Real.exp (-(c₂ * (l : ℝ))))
            = C₂ * (Real.exp (κ₀ * (l : ℝ)) * Real.exp (-(c₂ * (l : ℝ)))) := by ring
          _ = C₂ * Real.exp (κ₀ * (l : ℝ) + -(c₂ * (l : ℝ))) := by rw [← Real.exp_add]
          _ = C₂ * Real.exp ((l : ℝ) * -κ₀) := by congr 2; dsimp only [κ₀]; ring
      calc Real.exp (κ₀ * (l : ℝ)) * (∑ x : V, (∑ y : V, nbP G d l x y * f y) ^ (2 : ℝ)) ^ (1 / 2 : ℝ)
          ≤ Real.exp (κ₀ * (l : ℝ)) * (C₂ * Real.exp (-(c₂ * (l : ℝ))) *
              (∑ y : V, f y ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left hrhs_le (Real.exp_pos _).le
        _ = C₂ * Real.exp (-κ₀) ^ l * (∑ y : V, f y ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
            rw [← mul_assoc, hexp_eq]
    calc ∑ l ∈ range N, _
        ≤ ∑ l ∈ range N, C₂ * Real.exp (-κ₀) ^ l * (∑ y : V, f y ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
          sum_le_sum hterm
      _ = C₂ * (∑ l ∈ range N, Real.exp (-κ₀) ^ l) * (∑ y : V, f y ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
          rw [← sum_mul, ← mul_sum]
      _ ≤ C₂ * (1 / (1 - Real.exp (-κ₀))) * (∑ y : V, f y ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (pm_geom_range_le (Real.exp_pos _).le (Real.exp_lt_one_iff.2 (by linarith)) N) hC₂)
            (Real.rpow_nonneg (sum_nonneg fun y _ => Real.rpow_nonneg (hf_nn y) _) _)
      _ = C_P * (∑ y : V, f y ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by dsimp only [C_P]; ring
  -- Step 3: Neighborhood bound ∑ y, f y ^ 2 ≤ (d + 2) exp(c₂) ∑ u ∈ L_v.toFinset, a₀ u ^ (2/(2b-1))
  have ha₀_adj : ∀ {u z : V}, z ∈ insert u (H.neighborFinset u) → a₀ z ≤ Real.exp κ₀ * a₀ u := by
    intro u z hz
    rw [mem_insert, H.mem_neighborFinset] at hz
    rcases hz with hzu | hadj
    · subst hzu; exact le_mul_of_one_le_left (ha₀_nn z) (Real.one_le_exp hκ₀.le)
    · dsimp only [a₀]; unfold expDistWt
      by_cases hz_top : setEDist H z Wstar = ⊤
      · rw [if_pos hz_top]
        exact mul_nonneg (Real.exp_pos _).le (by split_ifs <;> [exact le_rfl; exact (Real.exp_pos _).le])
      · rw [if_neg hz_top]
        obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 hz_top
        have hle : setEDist H u Wstar ≤ ((n + 1 : ℕ) : ℕ∞) := by
          obtain ⟨w, hwW, hzw⟩ := (Finset.inf_le_iff (ENat.natCast_lt_top n)).1 hn.symm.le
          calc setEDist H u Wstar ≤ H.edist u w := a7_unus_setEDist_le hwW
            _ ≤ H.edist u z + H.edist z w := SimpleGraph.edist_triangle
            _ ≤ 1 + (n : ℕ∞) := add_le_add (SimpleGraph.edist_eq_one_iff_adj.2 hadj).le hzw
            _ = ((n + 1 : ℕ) : ℕ∞) := by push_cast; ring
        have hu_top : setEDist H u Wstar ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle
        rw [if_neg hu_top, ← Real.exp_add]
        apply Real.exp_le_exp.2
        have htri : (setEDist H u Wstar).toNat ≤ (setEDist H z Wstar).toNat + 1 := by
          rw [← hn, ENat.toNat_natCast]; exact ENat.toNat_le_of_le_natCast hle
        have htri_r : ((setEDist H u Wstar).toNat : ℝ) ≤ ((setEDist H z Wstar).toNat : ℝ) + 1 := by
          exact_mod_cast htri
        nlinarith
  have hf_L2 : ∑ y : V, f y ^ (2 : ℝ) ≤
      ((d : ℝ) + 2) * Real.exp c₂ * ∑ u ∈ L_v.toFinset, a₀ u ^ (2 / (2 * b_exp - 1)) := by
    have hf_sub : ∑ y : V, f y ^ (2 : ℝ) = ∑ y ∈ Y_nb, a₀ y ^ (2 : ℝ) := by
      rw [← sum_subset (subset_univ Y_nb) fun y _ hy => by
        dsimp only [f]; rw [if_neg hy, Real.zero_rpow (by norm_num)]]
      exact sum_congr rfl fun y hy => by dsimp only [f]; rw [if_pos hy]
    rw [hf_sub]
    calc ∑ y ∈ Y_nb, a₀ y ^ (2 : ℝ)
        ≤ ∑ u ∈ L_v.toFinset, ∑ y ∈ insert u (H.neighborFinset u), a₀ y ^ (2 : ℝ) :=
          pm_sum_biUnion_le (fun y => Real.rpow_nonneg (ha₀_nn y) _)
      _ ≤ ∑ u ∈ L_v.toFinset, ((d : ℝ) + 2) * (Real.exp c₂ * a₀ u ^ (2 : ℝ)) := by
          refine sum_le_sum fun u _ => ?_
          have hterm : ∀ y ∈ insert u (H.neighborFinset u),
              a₀ y ^ (2 : ℝ) ≤ Real.exp c₂ * a₀ u ^ (2 : ℝ) := fun y hy => by
            calc a₀ y ^ (2 : ℝ) ≤ (Real.exp κ₀ * a₀ u) ^ (2 : ℝ) :=
                  Real.rpow_le_rpow (ha₀_nn y) (ha₀_adj hy) (by norm_num)
              _ = Real.exp κ₀ ^ (2 : ℝ) * a₀ u ^ (2 : ℝ) := Real.mul_rpow (Real.exp_pos _).le (ha₀_nn u)
              _ = Real.exp c₂ * a₀ u ^ (2 : ℝ) := by
                  rw [← Real.exp_mul]; congr 2; dsimp only [κ₀]; ring
          have hcard : (insert u (H.neighborFinset u)).card ≤ d + 2 := by
            calc (insert u (H.neighborFinset u)).card ≤ (H.neighborFinset u).card + 1 := card_insert_le _ _
              _ = H.degree u + 1 := by rw [H.card_neighborFinset_eq_degree]
              _ ≤ d + 2 := by have := hdeg u; omega
          calc ∑ y ∈ insert u (H.neighborFinset u), a₀ y ^ (2 : ℝ)
              ≤ ∑ _y ∈ insert u (H.neighborFinset u), Real.exp c₂ * a₀ u ^ (2 : ℝ) := sum_le_sum hterm
            _ = ((insert u (H.neighborFinset u)).card : ℝ) * (Real.exp c₂ * a₀ u ^ (2 : ℝ)) := by
                rw [sum_const, nsmul_eq_mul]
            _ ≤ ((d : ℝ) + 2) * (Real.exp c₂ * a₀ u ^ (2 : ℝ)) :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast hcard)
                  (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (ha₀_nn u) _))
      _ = ((d : ℝ) + 2) * Real.exp c₂ * ∑ u ∈ L_v.toFinset, a₀ u ^ (2 : ℝ) := by
          rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
      _ ≤ ((d : ℝ) + 2) * Real.exp c₂ * ∑ u ∈ L_v.toFinset, a₀ u ^ (2 / (2 * b_exp - 1)) := by
          refine mul_le_mul_of_nonneg_left (sum_le_sum fun u _ =>
            Real.rpow_le_rpow_of_exponent_ge' (ha₀_nn u) (ha₀_le1 u) (by positivity) hexp_le2) (by positivity)
  -- Step 4: Hölder with p' = 2b/(2b-1) and q' = 2b over K_idx (injectively mapped into L_v.toFinset)
  set p' := 2 * b_exp / (2 * b_exp - 1)
  set q' := 2 * b_exp
  have hpq : Real.HolderConjugate p' q' := by
    rw [Real.holderConjugate_iff]
    refine ⟨by dsimp only [p']; rw [one_lt_div h2b1_pos]; linarith, ?_⟩
    dsimp only [p', q']
    have hb0 : b_exp ≠ 0 := by linarith
    have h2b1 : 2 * b_exp - 1 ≠ 0 := h2b1_pos.ne'
    field_simp; ring
  have hK_inj : Set.InjOn (fun k => L_v.getD (k + 1) i) (K_idx : Set ℕ) := by
    intro k₁ hk₁ k₂ hk₂ heq
    have h1 := hK k₁ hk₁; have h2 := hK k₂ hk₂
    simp only [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (show k₁ + 1 < L_v.length by omega),
      List.getElem?_eq_getElem (show k₂ + 1 < L_v.length by omega), Option.getD_some] at heq
    have hfin : (⟨k₁ + 1, by omega⟩ : Fin L_v.length) = ⟨k₂ + 1, by omega⟩ :=
      List.nodup_iff_injective_getElem.1 hnd heq
    have : k₁ + 1 = k₂ + 1 := congrArg Fin.val hfin; omega
  have hK_sub : K_idx.image (fun k => L_v.getD (k + 1) i) ⊆ L_v.toFinset := by
    intro v hv
    obtain ⟨k, hk, rfl⟩ := mem_image.1 hv
    have h1 := hK k hk
    rw [List.mem_toFinset]
    simp only [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (show k + 1 < L_v.length by omega), Option.getD_some]
    exact List.getElem_mem _
  set Pf : V → ℝ := fun x => ∑ y : V, P' x y * f y
  have hPf_nn : ∀ x, 0 ≤ Pf x := fun x => sum_nonneg fun y _ => mul_nonneg (hP'_nn x y) (hf_nn y)
  have hS_nn : 0 ≤ ∑ u ∈ L_v.toFinset, a₀ u ^ (2 / (2 * b_exp - 1)) :=
    sum_nonneg fun u _ => Real.rpow_nonneg (ha₀_nn u) _
  have hholder := Real.inner_le_Lp_mul_Lq_of_nonneg (s := K_idx)
    (f := fun k => a₀ (L_v.getD (k + 1) i) ^ inv_b)
    (g := fun k => Pf (L_v.getD (k + 1) i) ^ inv_b) hpq
    (fun k _ => Real.rpow_nonneg (ha₀_nn _) _) (fun k _ => Real.rpow_nonneg (hPf_nn _) _)
  have hF_le : (∑ k ∈ K_idx, (a₀ (L_v.getD (k + 1) i) ^ inv_b) ^ p') ^ (1 / p') ≤
      (∑ u ∈ L_v.toFinset, a₀ u ^ (2 / (2 * b_exp - 1))) ^ (1 / p') := by
    refine Real.rpow_le_rpow (sum_nonneg fun k _ => Real.rpow_nonneg (Real.rpow_nonneg (ha₀_nn _) _) _) ?_
      (by dsimp only [p']; positivity)
    have hpow : ∀ k, (a₀ (L_v.getD (k + 1) i) ^ inv_b) ^ p' =
        a₀ (L_v.getD (k + 1) i) ^ (2 / (2 * b_exp - 1)) := fun k => by
      rw [← Real.rpow_mul (ha₀_nn _)]
      congr 1; dsimp only [p', b_exp]; field_simp
    simp_rw [hpow]
    rw [← sum_image (f := fun u => a₀ u ^ (2 / (2 * b_exp - 1))) hK_inj]
    exact sum_le_sum_of_subset_of_nonneg hK_sub fun u _ _ => Real.rpow_nonneg (ha₀_nn u) _
  have hG_le : (∑ k ∈ K_idx, (Pf (L_v.getD (k + 1) i) ^ inv_b) ^ q') ^ (1 / q') ≤
      C_P ^ inv_b * (((d : ℝ) + 2) * Real.exp c₂) ^ (inv_b / 2) *
        (∑ u ∈ L_v.toFinset, a₀ u ^ (2 / (2 * b_exp - 1))) ^ (inv_b / 2) := by
    have hpow : ∀ k, (Pf (L_v.getD (k + 1) i) ^ inv_b) ^ q' = Pf (L_v.getD (k + 1) i) ^ (2 : ℝ) := fun k => by
      rw [← Real.rpow_mul (hPf_nn _)]
      congr 1; dsimp only [q', b_exp]; field_simp
    simp_rw [hpow]
    have hsum_le : ∑ k ∈ K_idx, Pf (L_v.getD (k + 1) i) ^ (2 : ℝ) ≤ ∑ x : V, Pf x ^ (2 : ℝ) := by
      rw [← sum_image (f := fun x => Pf x ^ (2 : ℝ)) hK_inj]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => Real.rpow_nonneg (hPf_nn x) _
    have h1q : 1 / q' = (1 / 2 : ℝ) * inv_b := by dsimp only [q', b_exp]; field_simp
    have hPf_bound : (∑ x : V, Pf x ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤
        C_P * (((d : ℝ) + 2) * Real.exp c₂ * ∑ u ∈ L_v.toFinset, a₀ u ^ (2 / (2 * b_exp - 1))) ^ (1 / 2 : ℝ) :=
      hP'_L2.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
        (sum_nonneg fun y _ => Real.rpow_nonneg (hf_nn y) _) hf_L2 (by norm_num)) hC_P0)
    calc (∑ k ∈ K_idx, Pf (L_v.getD (k + 1) i) ^ (2 : ℝ)) ^ (1 / q')
        ≤ (∑ x : V, Pf x ^ (2 : ℝ)) ^ (1 / q') :=
          Real.rpow_le_rpow (sum_nonneg fun k _ => Real.rpow_nonneg (hPf_nn _) _) hsum_le
            (by dsimp only [q']; positivity)
      _ = ((∑ x : V, Pf x ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ^ inv_b := by
          rw [h1q, Real.rpow_mul (sum_nonneg fun x _ => Real.rpow_nonneg (hPf_nn x) _)]
      _ ≤ (C_P * (((d : ℝ) + 2) * Real.exp c₂ *
            ∑ u ∈ L_v.toFinset, a₀ u ^ (2 / (2 * b_exp - 1))) ^ (1 / 2 : ℝ)) ^ inv_b :=
          Real.rpow_le_rpow (Real.rpow_nonneg (sum_nonneg fun x _ => Real.rpow_nonneg (hPf_nn x) _) _)
            hPf_bound (by linarith)
      _ = C_P ^ inv_b * (((d : ℝ) + 2) * Real.exp c₂) ^ (inv_b / 2) *
            (∑ u ∈ L_v.toFinset, a₀ u ^ (2 / (2 * b_exp - 1))) ^ (inv_b / 2) := by
          rw [Real.mul_rpow hC_P0 (Real.rpow_nonneg (by positivity) _),
            ← Real.rpow_mul (by positivity),
            Real.mul_rpow (by positivity) hS_nn]
          ring_nf
  -- Step 5: Combine and compare a₀ u ^ (2/(2b-1)) ≤ expDistWt H δ u Wstar
  have hexp_comb : 1 / p' + inv_b / 2 = 1 := by
    dsimp only [p', b_exp]; field_simp; ring
  have hdom_δ : ∀ u : V, a₀ u ^ (2 / (2 * b_exp - 1)) ≤ expDistWt H δ u Wstar := by
    intro u
    dsimp only [a₀]; unfold expDistWt
    split_ifs with htop
    · rw [Real.zero_rpow (by positivity)]
    · rw [← Real.exp_mul]
      apply Real.exp_le_exp.2
      have hrate : δ ≤ κ₀ * (2 / (2 * b_exp - 1)) := by
        have : κ₀ * (2 / (2 * b_exp - 1)) = c₂ / (2 * b_exp - 1) := by dsimp only [κ₀]; ring
        rw [this]; exact hδ_le
      have hdist0 : (0 : ℝ) ≤ ((setEDist H u Wstar).toNat : ℝ) := Nat.cast_nonneg _
      nlinarith
  calc ∑ k ∈ K_idx,
        (∑ σ ∈ (pm_s12Stop ord₀ d (J.erase (L_v.getD k i))
            ((J.erase (L_v.getD k i)) \ (Γ.getD k (∅, i)).1) (L_v.getD (k + 1) i)).filter
            (fun σ => ∃ u ∈ pm_opWalk ord₀ (J.erase (L_v.getD k i), L_v.getD (k + 1) i) σ, u ∈ Wstar),
          ((d : ℝ)⁻¹) ^ σ.length) ^ inv_b
      ≤ ∑ k ∈ K_idx, (a₀ (L_v.getD (k + 1) i) * Pf (L_v.getD (k + 1) i)) ^ inv_b :=
        sum_le_sum fun k hk => Real.rpow_le_rpow (sum_nonneg fun _ _ => pow_nonneg hdinv0 _)
          (hpt k hk) (by linarith)
    _ = ∑ k ∈ K_idx, a₀ (L_v.getD (k + 1) i) ^ inv_b * Pf (L_v.getD (k + 1) i) ^ inv_b :=
        sum_congr rfl fun k _ => Real.mul_rpow (ha₀_nn _) (hPf_nn _)
    _ ≤ (∑ k ∈ K_idx, (a₀ (L_v.getD (k + 1) i) ^ inv_b) ^ p') ^ (1 / p') *
          (∑ k ∈ K_idx, (Pf (L_v.getD (k + 1) i) ^ inv_b) ^ q') ^ (1 / q') := hholder
    _ ≤ (∑ u ∈ L_v.toFinset, a₀ u ^ (2 / (2 * b_exp - 1))) ^ (1 / p') *
          (C_P ^ inv_b * (((d : ℝ) + 2) * Real.exp c₂) ^ (inv_b / 2) *
            (∑ u ∈ L_v.toFinset, a₀ u ^ (2 / (2 * b_exp - 1))) ^ (inv_b / 2)) :=
        mul_le_mul hF_le hG_le (Real.rpow_nonneg (sum_nonneg fun k _ =>
          Real.rpow_nonneg (Real.rpow_nonneg (hPf_nn _) _) _) _) (Real.rpow_nonneg hS_nn _)
    _ = C_P ^ inv_b * (((d : ℝ) + 2) * Real.exp c₂) ^ (inv_b / 2) *
          ((∑ u ∈ L_v.toFinset, a₀ u ^ (2 / (2 * b_exp - 1))) ^ (1 / p') *
            (∑ u ∈ L_v.toFinset, a₀ u ^ (2 / (2 * b_exp - 1))) ^ (inv_b / 2)) := by ring
    _ = C_P ^ inv_b * (((d : ℝ) + 2) * Real.exp c₂) ^ (inv_b / 2) *
          ∑ u ∈ L_v.toFinset, a₀ u ^ (2 / (2 * b_exp - 1)) := by
        congr 1
        rcases hS_nn.eq_or_lt with h0 | hpos
        · rw [← h0, Real.zero_rpow (by dsimp only [p']; positivity), zero_mul]
        · rw [← Real.rpow_add hpos, hexp_comb, Real.rpow_one]
    _ ≤ C_P ^ inv_b * (((d : ℝ) + 2) * Real.exp c₂) ^ (inv_b / 2) *
          ∑ u ∈ L_v.toFinset, expDistWt H δ u Wstar :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun u _ => hdom_δ u)
          (mul_nonneg (Real.rpow_nonneg hC_P0 _) (Real.rpow_nonneg (by positivity) _))

/-- On an arm `armSet x` of a chord `s(x, x')`, replacing `W_*` by `W_* \ {x, x'}` adds at most
`exp(δ) / (1 - exp(-δ))` (`proof/sparse.md:239`). -/
private lemma pm_arm_own_chord_le (hpar : IsBFSForest H X par) {Wstar : Finset V} {x x' : V}
    (hx_ch : s(x, x') ∈ chords H X par) {δ : ℝ} (hδ : 0 < δ) :
    ∑ u ∈ armSet H X par x, expDistWt H δ u Wstar ≤
      alphaArm H X par δ Wstar x x' + Real.exp δ / (1 - Real.exp (-δ)) := by
  classical
  have hcp : (x, x') ∈ chordPairs H X par := mem_filter.2 ⟨mem_univ _, hx_ch⟩
  obtain ⟨hxx', hrx, hrx'⟩ := a7_unus_chordPair hcp
  dsimp only at hxx' hrx hrx'
  have hdep_adj := (pm_depth_adj_le hxx' hrx).2
  have hpt : ∀ u ∈ armSet H X par x,
      expDistWt H δ u Wstar ≤ expDistWt H δ u (Wstar \ {x, x'}) + expDistWt H δ u {x, x'} := by
    intro u _
    unfold expDistWt
    by_cases h1 : setEDist H u Wstar = ⊤
    · rw [if_pos h1]
      exact add_nonneg (by split_ifs <;> [exact le_rfl; exact (Real.exp_pos _).le])
        (by split_ifs <;> [exact le_rfl; exact (Real.exp_pos _).le])
    · rw [if_neg h1]
      obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 h1
      obtain ⟨w, hwW, hdw⟩ := (Finset.inf_le_iff (ENat.natCast_lt_top n)).1 hn.symm.le
      by_cases hw : w ∈ ({x, x'} : Finset V)
      · have hle : setEDist H u {x, x'} ≤ (n : ℕ∞) := (a7_unus_setEDist_le hw).trans hdw
        have hnt : setEDist H u {x, x'} ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top n) hle
        rw [if_neg hnt]
        refine le_add_of_nonneg_of_le (by split_ifs <;> [exact le_rfl; exact (Real.exp_pos _).le]) ?_
        apply Real.exp_le_exp.2
        have h1' : (setEDist H u {x, x'}).toNat ≤ (setEDist H u Wstar).toNat := by
          rw [← hn, ENat.toNat_natCast]; exact ENat.toNat_le_of_le_natCast hle
        have : ((setEDist H u {x, x'}).toNat : ℝ) ≤ ((setEDist H u Wstar).toNat : ℝ) := by exact_mod_cast h1'
        nlinarith
      · have hle : setEDist H u (Wstar \ {x, x'}) ≤ (n : ℕ∞) :=
          (a7_unus_setEDist_le (mem_sdiff.2 ⟨hwW, hw⟩)).trans hdw
        have hnt : setEDist H u (Wstar \ {x, x'}) ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top n) hle
        rw [if_neg hnt]
        refine le_add_of_le_of_nonneg ?_ (by split_ifs <;> [exact le_rfl; exact (Real.exp_pos _).le])
        apply Real.exp_le_exp.2
        have h1' : (setEDist H u (Wstar \ {x, x'})).toNat ≤ (setEDist H u Wstar).toNat := by
          rw [← hn, ENat.toNat_natCast]; exact ENat.toNat_le_of_le_natCast hle
        have : ((setEDist H u (Wstar \ {x, x'})).toNat : ℝ) ≤ ((setEDist H u Wstar).toNat : ℝ) := by
          exact_mod_cast h1'
        nlinarith
  have hown : ∑ u ∈ armSet H X par x, expDistWt H δ u {x, x'} ≤ Real.exp δ / (1 - Real.exp (-δ)) := by
    calc ∑ u ∈ armSet H X par x, expDistWt H δ u {x, x'}
        ≤ ∑ k ∈ range (depth H X x + 1), expDistWt H δ (armAt H X par x k) {x, x'} :=
          sum_image_le_of_nonneg fun _ _ => expDistWt_nonneg H δ _ _
      _ ≤ ∑ k ∈ range (depth H X x + 1), Real.exp δ * Real.exp (-δ) ^ k := by
          refine sum_le_sum fun k hk => ?_
          have hk' : k ≤ depth H X x := Nat.lt_succ_iff.1 (mem_range.1 hk)
          have hdk := (geo_space_arm_spec hpar hrx k hk').2.2
          have hrk := (geo_space_arm_spec hpar hrx k hk').2.1
          unfold expDistWt
          split_ifs with htop
          · positivity
          · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 htop
            obtain ⟨z, hz, hdz⟩ := (Finset.inf_le_iff (ENat.natCast_lt_top n)).1 hn.symm.le
            have hnt : H.edist (armAt H X par x k) z ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top n) hdz
            obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top hnt
            have hpl : p.length ≤ n := by rw [← hp] at hdz; exact_mod_cast hdz
            have hk_le : k ≤ n + 1 := by
              rw [mem_insert, mem_singleton] at hz
              rcases hz with rfl | rfl
              · have := geo_space_depth_le_walk_add hrk p.reverse; rw [Walk.length_reverse] at this; omega
              · have := geo_space_depth_le_walk_add hrk p.reverse; rw [Walk.length_reverse] at this; omega
            rw [← hn, ENat.toNat_natCast, ← Real.exp_nat_mul, ← Real.exp_add]
            apply Real.exp_le_exp.2
            have hk_r : (k : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hk_le
            nlinarith
      _ = Real.exp δ * ∑ k ∈ range (depth H X x + 1), Real.exp (-δ) ^ k := by rw [← mul_sum]
      _ ≤ Real.exp δ * (1 / (1 - Real.exp (-δ))) :=
          mul_le_mul_of_nonneg_left
            (pm_geom_range_le (Real.exp_pos _).le (Real.exp_lt_one_iff.2 (by linarith)) _) (Real.exp_pos _).le
      _ = Real.exp δ / (1 - Real.exp (-δ)) := by ring
  calc ∑ u ∈ armSet H X par x, expDistWt H δ u Wstar
      ≤ ∑ u ∈ armSet H X par x, (expDistWt H δ u (Wstar \ {x, x'}) + expDistWt H δ u {x, x'}) :=
        sum_le_sum hpt
    _ = alphaArm H X par δ Wstar x x' + ∑ u ∈ armSet H X par x, expDistWt H δ u {x, x'} := by
        rw [sum_add_distrib]; rfl
    _ ≤ alphaArm H X par δ Wstar x x' + Real.exp δ / (1 - Real.exp (-δ)) := by linarith

/-- **Middle spacing bound** (`proof/sparse.md:239–243`): on a `Nodup` `H`-chain `midL` of length
`t + 1` avoiding `D = crowdSet L`, with `4 * R + 4 < L`,
`∑ u ∈ midL.toFinset, expDistWt H δ u W_* ≤ 6 * d^R * (2 + 4t/L) + (t+1) * exp(-δ(R+1))`. -/
private lemma pm_mid_spacing_le {d L R t : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, H.degree v ≤ d + 1)
    {J : Finset V} (hJ_notD : ∀ v ∈ J, v ∉ crowdSet H X par L)
    (hLR : 4 * R + 4 < L) {δ : ℝ} (hδ : 0 < δ)
    {midL : List V} (hlen : midL.length = t + 1) (hnd : midL.Nodup) (hch : midL.IsChain H.Adj) :
    ∑ u ∈ midL.toFinset, expDistWt H δ u (wStar H X par J) ≤
      6 * (d : ℝ) ^ R * (2 + 4 * (t : ℝ) / (L : ℝ)) +
        ((t : ℝ) + 1) * Real.exp (-δ * ((R : ℝ) + 1)) := by
  classical
  set Wstar := wStar H X par J
  set Near := midL.toFinset.filter (fun u => setEDist H u Wstar ≤ (R : ℕ∞))
  set Far := midL.toFinset.filter (fun u => ¬ setEDist H u Wstar ≤ (R : ℕ∞))
  -- Split sum into Near and Far
  rw [← sum_filter_add_sum_filter_not midL.toFinset (fun u => setEDist H u Wstar ≤ (R : ℕ∞))]
  have hfar_le : ∑ u ∈ Far, expDistWt H δ u Wstar ≤ ((t : ℝ) + 1) * Real.exp (-δ * ((R : ℝ) + 1)) := by
    have hpt : ∀ u ∈ Far, expDistWt H δ u Wstar ≤ Real.exp (-δ * ((R : ℝ) + 1)) := by
      intro u hu
      have hgt : ¬ setEDist H u Wstar ≤ (R : ℕ∞) := (mem_filter.1 hu).2
      unfold expDistWt
      split_ifs with htop
      · exact (Real.exp_pos _).le
      · apply Real.exp_le_exp.2
        obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 htop
        rw [← hn, ENat.toNat_natCast]
        have hlt : R < n := by rw [← hn] at hgt; exact_mod_cast not_le.1 hgt
        have : (R : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hlt
        nlinarith
    have hcardF : Far.card ≤ t + 1 := by
      calc Far.card ≤ midL.toFinset.card := card_le_card (filter_subset _ _)
        _ ≤ midL.length := List.toFinset_card_le midL
        _ = t + 1 := hlen
    calc ∑ u ∈ Far, expDistWt H δ u Wstar
        ≤ ∑ _u ∈ Far, Real.exp (-δ * ((R : ℝ) + 1)) := sum_le_sum hpt
      _ = (Far.card : ℝ) * Real.exp (-δ * ((R : ℝ) + 1)) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ((t : ℝ) + 1) * Real.exp (-δ * ((R : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcardF) (Real.exp_pos _).le
  -- Bound Near.card by splitting range (t + 1) into blocks of size M = L / 2
  set M := L / 2
  have hM_pos : 1 ≤ M := by omega
  have h2R_M : 2 * R + M ≤ L := by omega
  set nBlk := t / M + 1
  have hnear_card : (Near.card : ℝ) ≤ 6 * (d : ℝ) ^ R * (2 + 4 * (t : ℝ) / (L : ℝ)) := by
    -- Map Near injectively to indices in range (t + 1)
    let nearIdxs := (range (t + 1)).filter (fun idx =>
      ∃ h : idx < midL.length, setEDist H (midL[idx]'h) Wstar ≤ (R : ℕ∞))
    have hNear_le_idxs : Near.card ≤ nearIdxs.card := by
      have hsub : Near ⊆ nearIdxs.image (fun idx => midL.getD idx (midL[0]'(by omega))) := by
        intro u hu
        rw [mem_filter, List.mem_toFinset] at hu
        obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hu.1
        refine mem_image.2 ⟨idx, mem_filter.2 ⟨mem_range.2 (by omega), hidx, hu.2⟩, ?_⟩
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]
      exact (card_le_card hsub).trans card_image_le
    -- Cover nearIdxs by blocks B_q = nearIdxs.filter (fun idx => idx / M = q) for q ∈ range nBlk
    have hcov : nearIdxs ⊆ (range nBlk).biUnion (fun q => nearIdxs.filter (fun idx => idx / M = q)) := by
      intro idx hidx
      have hlt : idx < t + 1 := mem_range.1 (mem_filter.1 hidx).1
      have hq : idx / M < nBlk := by
        have : idx / M ≤ t / M := Nat.div_le_div_right (by omega)
        omega
      exact mem_biUnion.2 ⟨idx / M, mem_range.2 hq, mem_filter.2 ⟨hidx, rfl⟩⟩
    -- Each block has at most 6 * d ^ R elements
    have hblk_card : ∀ q ∈ range nBlk,
        (nearIdxs.filter (fun idx => idx / M = q)).card ≤ 6 * d ^ R := by
      intro q _
      set Bq := nearIdxs.filter (fun idx => idx / M = q)
      by_cases hBq : Bq.Nonempty
      · obtain ⟨i₀, hi₀⟩ := hBq
        have hi₀_spec := (mem_filter.1 (mem_filter.1 hi₀).1).2
        obtain ⟨hi₀_lt, hi₀_ed⟩ := hi₀_spec
        obtain ⟨z₀, hz₀W, hdz₀⟩ := (Finset.inf_le_iff (ENat.natCast_lt_top R)).1 hi₀_ed
        obtain ⟨e₀, he₀_ch, he₀J, hz₀_e₀⟩ := (mem_filter.1 hz₀W).2
        -- Every idx ∈ Bq is within R of some endpoint of the SAME chord e₀
        have hsame_e : ∀ idx ∈ Bq, ∃ h : idx < midL.length, ∃ z ∈ e₀,
            H.edist (midL[idx]'h) z ≤ (R : ℕ∞) := by
          intro idx hidx
          obtain ⟨hidx_lt, hidx_ed⟩ := (mem_filter.1 (mem_filter.1 hidx).1).2
          obtain ⟨z, hzW, hdz⟩ := (Finset.inf_le_iff (ENat.natCast_lt_top R)).1 hidx_ed
          obtain ⟨e, he_ch, _, hz_e⟩ := (mem_filter.1 hzW).2
          have hdiv_eq : idx / M = i₀ / M := (mem_filter.1 hidx).2.trans (mem_filter.1 hi₀).2.symm
          have hdiff : Int.natAbs ((idx : ℤ) - (i₀ : ℤ)) < M := by
            have h1 := Nat.div_add_mod idx M
            have h2 := Nat.div_add_mod i₀ M
            have h3 := Nat.mod_lt idx (by omega : 0 < M)
            have h4 := Nat.mod_lt i₀ (by omega : 0 < M)
            have hmul : M * (idx / M) = M * (i₀ / M) := congrArg (M * ·) hdiv_eq
            omega
          -- Walk along midL between midL[i₀] and midL[idx] has length |idx - i₀| < M
          have hwalk_mid : H.edist (midL[i₀]'hi₀_lt) (midL[idx]'hidx_lt) ≤ (M : ℕ∞) := by
            have hstep : ∀ a b (ha : a < midL.length) (hb : b < midL.length), a ≤ b →
                H.edist (midL[a]'ha) (midL[b]'hb) ≤ ((b - a : ℕ) : ℕ∞) := by
              intro a b ha hb hab
              let sub := (midL.drop a).take (b - a + 1)
              have hslen : sub.length = b - a + 1 := by simp [sub, List.length_take, List.length_drop]; omega
              have hsh : sub.head? = some (midL[a]'ha) := by
                dsimp only [sub]; rw [List.head?_take, if_neg (by omega), List.head?_drop,
                  List.getElem?_eq_getElem ha]
              have hsl : sub.getLast? = some (midL[b]'hb) := by
                rw [List.getLast?_eq_getElem?, hslen, List.getElem?_eq_getElem (by omega)]
                dsimp only [sub]; rw [List.getElem_take, List.getElem_drop]; congr 2; omega
              obtain ⟨p, hp⟩ := pm_walk_of_chain sub _ _ ((hch.drop a).take _) hsh hsl
              exact (SimpleGraph.edist_le p).trans (by rw [hp, hslen]; exact_mod_cast (by omega : b - a + 1 - 1 ≤ b - a))
            rcases le_total i₀ idx with hle | hle
            · exact (hstep i₀ idx hi₀_lt hidx_lt hle).trans (by exact_mod_cast (by omega : idx - i₀ ≤ M))
            · rw [SimpleGraph.edist_comm]
              exact (hstep idx i₀ hidx_lt hi₀_lt hle).trans (by exact_mod_cast (by omega : i₀ - idx ≤ M))
          have hed_zz : H.edist z₀ z ≤ (L : ℕ∞) := by
            calc H.edist z₀ z
                ≤ H.edist z₀ (midL[i₀]'hi₀_lt) + H.edist (midL[i₀]'hi₀_lt) z := SimpleGraph.edist_triangle
              _ ≤ H.edist z₀ (midL[i₀]'hi₀_lt) +
                    (H.edist (midL[i₀]'hi₀_lt) (midL[idx]'hidx_lt) + H.edist (midL[idx]'hidx_lt) z) :=
                  add_le_add le_rfl SimpleGraph.edist_triangle
              _ ≤ (R : ℕ∞) + ((M : ℕ∞) + (R : ℕ∞)) :=
                  add_le_add (by rw [SimpleGraph.edist_comm]; exact hdz₀) (add_le_add hwalk_mid hdz)
              _ ≤ (L : ℕ∞) := by exact_mod_cast (by omega : R + (M + R) ≤ L)
          have he_eq : e = e₀ := by
            by_contra hne
            have hnt : H.edist z₀ z ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top L) hed_zz
            obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top hnt
            have hpl : p.length ≤ L := by rw [← hp] at hed_zz; exact_mod_cast hed_zz
            have hlt := pm_chord_dist_gt_L he₀_ch he_ch (Ne.symm hne) hz₀_e₀ hz_e
              (hJ_notD z₀ (he₀J z₀ hz₀_e₀)) p
            omega
          exact ⟨hidx_lt, z, he_eq ▸ hz_e, hdz⟩
        -- Obtain the two endpoints a, b of e₀
        induction e₀ using Sym2.ind with
        | _ a b =>
          let toV : ℕ → V := fun idx => midL.getD idx a
          have hinj : Set.InjOn toV (Bq : Set ℕ) := by
            intro i₁ h₁ i₂ h₂ heq
            have hlt1 : i₁ < midL.length := (hsame_e i₁ h₁).1
            have hlt2 : i₂ < midL.length := (hsame_e i₂ h₂).1
            simp only [toV, List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem hlt1, List.getElem?_eq_getElem hlt2, Option.getD_some] at heq
            have hfin : (⟨i₁, hlt1⟩ : Fin midL.length) = ⟨i₂, hlt2⟩ :=
              List.nodup_iff_injective_getElem.1 hnd heq
            exact congrArg Fin.val hfin
          have hsubB : Bq.image toV ⊆ geo_cnt_ball H a R ∪ geo_cnt_ball H b R := by
            intro v hv
            obtain ⟨idx, hidx, rfl⟩ := mem_image.1 hv
            obtain ⟨hidx_lt, z, hz, hdz⟩ := hsame_e idx hidx
            have hget : toV idx = midL[idx]'hidx_lt := by
              simp [toV, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_lt]
            rw [hget, mem_union, geo_cnt_mem_ball, geo_cnt_mem_ball]
            rw [SimpleGraph.edist_comm] at hdz
            rcases Sym2.mem_iff.1 hz with rfl | rfl
            · exact Or.inl hdz
            · exact Or.inr hdz
          calc Bq.card = (Bq.image toV).card := (card_image_of_injOn hinj).symm
            _ ≤ (geo_cnt_ball H a R ∪ geo_cnt_ball H b R).card := card_le_card hsubB
            _ ≤ (geo_cnt_ball H a R).card + (geo_cnt_ball H b R).card := card_union_le _ _
            _ ≤ 3 * d ^ R + 3 * d ^ R := add_le_add (geo_cnt_ball_card hd hdeg a R) (geo_cnt_ball_card hd hdeg b R)
            _ = 6 * d ^ R := by ring
      · rw [Finset.not_nonempty_iff_eq_empty.1 hBq, card_empty]; exact Nat.zero_le _
    have hcard_tot : nearIdxs.card ≤ nBlk * (6 * d ^ R) := by
      calc nearIdxs.card
          ≤ ((range nBlk).biUnion (fun q => nearIdxs.filter (fun idx => idx / M = q))).card :=
            card_le_card hcov
        _ ≤ ∑ q ∈ range nBlk, (nearIdxs.filter (fun idx => idx / M = q)).card := card_biUnion_le
        _ ≤ ∑ _q ∈ range nBlk, 6 * d ^ R := sum_le_sum hblk_card
        _ = nBlk * (6 * d ^ R) := by rw [sum_const, card_range, smul_eq_mul]
    have hnBlk_le : (nBlk : ℝ) ≤ 2 + 4 * (t : ℝ) / (L : ℝ) := by
      have hLpos : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
      have hM_ge : (L : ℝ) / 4 ≤ (M : ℝ) := by
        have : L ≤ 4 * M := by omega
        have h' : (L : ℝ) ≤ 4 * (M : ℝ) := by exact_mod_cast this
        linarith
      have hdiv_le : ((t / M : ℕ) : ℝ) ≤ (t : ℝ) / (M : ℝ) := Nat.cast_div_le
      have hMpos' : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
      have hstep : (t : ℝ) / (M : ℝ) ≤ 4 * (t : ℝ) / (L : ℝ) := by
        rw [div_le_div_iff₀ hMpos' hLpos]
        have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
        nlinarith
      dsimp only [nBlk]; push_cast; linarith
    have h1 : (Near.card : ℝ) ≤ (nBlk : ℝ) * (6 * (d : ℝ) ^ R) := by
      exact_mod_cast hNear_le_idxs.trans hcard_tot
    calc (Near.card : ℝ) ≤ (nBlk : ℝ) * (6 * (d : ℝ) ^ R) := h1
      _ ≤ (2 + 4 * (t : ℝ) / (L : ℝ)) * (6 * (d : ℝ) ^ R) :=
          mul_le_mul_of_nonneg_right hnBlk_le (by positivity)
      _ = 6 * (d : ℝ) ^ R * (2 + 4 * (t : ℝ) / (L : ℝ)) := by ring
  have hnear_le : ∑ u ∈ Near, expDistWt H δ u Wstar ≤
      6 * (d : ℝ) ^ R * (2 + 4 * (t : ℝ) / (L : ℝ)) := by
    have hpt1 : ∀ u ∈ Near, expDistWt H δ u Wstar ≤ 1 := fun u _ => by
      unfold expDistWt; split_ifs
      · exact zero_le_one
      · rw [Real.exp_le_one_iff]; nlinarith [Nat.cast_nonneg (α := ℝ) (setEDist H u Wstar).toNat]
    calc ∑ u ∈ Near, expDistWt H δ u Wstar
        ≤ ∑ _u ∈ Near, (1 : ℝ) := sum_le_sum hpt1
      _ = (Near.card : ℝ) := by simp
      _ ≤ 6 * (d : ℝ) ^ R * (2 + 4 * (t : ℝ) / (L : ℝ)) := hnear_card
  exact add_le_add hnear_le hfar_le

end s11

/-! ## Section 6: (S14) Middle operator `M_t` and its `L² → L²` norm bound -/

section s14

variable {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]
  {X : Finset V} {par : V → Option V}

private lemma pm_find?_unique {α : Type*} {l : List α} {p : α → Bool} {a : α}
    (ha : a ∈ l) (hpa : p a = true) (huniq : ∀ b ∈ l, p b = true → b = a) :
    l.find? p = some a := by
  induction l with
  | nil => simp at ha
  | cons x xs ih =>
    simp only [List.find?_cons]
    cases hpx : p x with
    | true =>
      have hxa := huniq x List.mem_cons_self hpx
      subst hxa; rfl
    | false =>
      rcases List.mem_cons.1 ha with rfl | hmem
      · rw [hpa] at hpx; cases hpx
      · exact ih hmem (fun b hb hpb => huniq b (List.mem_cons_of_mem _ hb) hpb)

/-- Follow a target vertex list through the ordered-deletion tree `ord`. -/
private def pm_follow (ord : Finset V → V → List V) :
    Finset V × V → List V → Option (Finset V × V)
  | st, [] => some st
  | st, w :: ws =>
      match (SCGen.kids (st.1.erase st.2) (ord st.1 st.2)).find? (fun p => decide (p.2 = w)) with
      | some st' => pm_follow ord st' ws
      | none => none

private lemma pm_follow_of_isDesc {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder H ord) :
    ∀ (Γ : List (Finset V × V)) (S : Finset V) (v : V), IsDesc ord S v Γ →
      pm_follow ord (S, v) (Γ.map Prod.snd) = some (SCGen.opEnd (S, v) Γ) := by
  intro Γ
  induction Γ with
  | nil => intro S v _; rfl
  | cons p Γ ih =>
    intro S v ⟨hp, hrest⟩
    simp only [List.map_cons, pm_follow]
    have hfind : (SCGen.kids (S.erase v) (ord S v)).find? (fun q => decide (q.2 = p.2)) = some p :=
      pm_find?_unique hp (by simp) fun q hq hqp => by
        simp only [decide_eq_true_eq] at hqp
        exact pm_kids_unique_snd (hord S v).1 hq hp hqp
    rw [hfind]; dsimp only; rw [ih p.1 p.2 hrest, pm_opEnd_cons]

open Classical in
/-- The unique state `(T_x, x)` reached after following the arm of `x` from `(J, treeRoot x)`. -/
private def pm_initState (H : SimpleGraph V) (X : Finset V) (par : V → Option V)
    (ord : Finset V → V → List V) (J : Finset V) (x : V) : Option (Finset V × V) :=
  let r := depth H X x
  pm_follow ord (J, treeRoot H X par x)
    ((List.range r).map (fun k => armAt H X par x (r - 1 - k)))

open Classical in
/-- The middle operator `M_t(x, y)` (`proof/sparse.md:218–232`): total absolute weight of
`t`-step ordered descents from `(T_x, x)` ending at `y`. -/
private def pm_Mmat (H : SimpleGraph V) [DecidableRel H.Adj] (X : Finset V) (par : V → Option V)
    (b : V → ℝ) (ord : Finset V → V → List V) (J : Finset V) (t : ℕ) (x y : V) : ℝ :=
  match pm_initState H X par ord J x with
  | none => 0
  | some st =>
      if st.2 = x ∧ st.2 ∈ st.1 ∧ st.1 ⊆ J ∧ Rooted H X x then
        (((descList ord t st.1 st.2).filter (fun Γ => decide ((SCGen.opEnd st Γ).2 = y))).map
          (pm_absW H b)).sum
      else 0

private lemma pm_Mmat_nonneg {b : V → ℝ} (hb0 : ∀ v, 0 ≤ b v)
    (ord : Finset V → V → List V) (J : Finset V) (t : ℕ) (x y : V) :
    0 ≤ pm_Mmat H X par b ord J t x y := by
  classical
  unfold pm_Mmat
  cases hinit : pm_initState H X par ord J x with
  | none => exact le_rfl
  | some st =>
    dsimp only
    split_ifs
    · exact List.sum_nonneg fun r hr => by
        obtain ⟨Γ, _, rfl⟩ := List.mem_map.1 hr
        exact pm_absW_nonneg hb0 Γ
    · exact le_rfl

private lemma pm_sum_filter_end {α : Type*} (L : List α) (w : α → ℝ) (e : α → V) (f : V → ℝ) :
    ∑ y : V, ((L.filter (fun a => decide (e a = y))).map w).sum * f y =
      (L.map (fun a => w a * f (e a))).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.filter_cons, List.map_cons, List.sum_cons, ← ih]
    have hsplit : ∀ y : V,
        (((if decide (e a = y) = true then a :: L.filter (fun x => decide (e x = y))
           else L.filter (fun x => decide (e x = y))).map w).sum) * f y =
        (if e a = y then w a * f y else 0) +
        ((L.filter (fun x => decide (e x = y))).map w).sum * f y := by
      intro y
      by_cases h : e a = y
      · simp [h, add_mul]
      · simp [h]
    simp_rw [hsplit, sum_add_distrib]
    congr 1
    rw [sum_ite_eq, if_pos (mem_univ _)]

private lemma pm_sum_flatMap {α β : Type*} (l : List α) (g : α → List β) (f : β → ℝ) :
    ((l.flatMap g).map f).sum = (l.map (fun a => ((g a).map f).sum)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

/-- Ordered path corresponding to a slot word `γ : List (Fin d)` from `p`. -/
private def pm_opPath (ord : Finset V → V → List V) {d : ℕ} :
    Finset V × V → List (Fin d) → Option (List (Finset V × V))
  | _, [] => some []
  | p, k :: γ =>
      match (SCGen.kids (p.1.erase p.2) (ord p.1 p.2))[(k : ℕ)]? with
      | none => none
      | some p' => (pm_opPath ord p' γ).map (p' :: ·)

private lemma pm_opPath_append (ord : Finset V → V → List V) {d : ℕ} :
    ∀ (γ : List (Fin d)) (p q q' : Finset V × V) (Γ : List (Finset V × V)) (k : Fin d),
      SCGen.opState ord p γ = some q → pm_opPath ord p γ = some Γ →
      (SCGen.kids (q.1.erase q.2) (ord q.1 q.2))[(k : ℕ)]? = some q' →
      pm_opPath ord p (γ ++ [k]) = some (Γ ++ [q']) := by
  intro γ
  induction γ with
  | nil =>
    intro p q q' Γ k hst hpa hk
    simp only [SCGen.opState, Option.some.injEq] at hst
    simp only [pm_opPath, Option.some.injEq] at hpa
    subst hst; subst hpa
    simp [pm_opPath, hk]
  | cons k₀ γ ih =>
    intro p q q' Γ k hst hpa hk
    simp only [SCGen.opState] at hst
    simp only [pm_opPath] at hpa
    cases hk₀ : (SCGen.kids (p.1.erase p.2) (ord p.1 p.2))[(k₀ : ℕ)]? with
    | none => rw [hk₀] at hst; simp at hst
    | some p' =>
      rw [hk₀] at hst hpa
      obtain ⟨Γ', hΓ', rfl⟩ := Option.map_eq_some_iff.1 hpa
      simp only [List.cons_append, pm_opPath, hk₀]
      rw [ih p' q q' Γ' k hst hΓ' hk]
      rfl

private lemma pm_opPath_of_opState (ord : Finset V → V → List V) {d : ℕ} :
    ∀ (γ : List (Fin d)) (p q : Finset V × V), SCGen.opState ord p γ = some q →
      ∃ Γ, pm_opPath ord p γ = some Γ ∧ IsDesc ord p.1 p.2 Γ ∧
        Γ.length = γ.length ∧ SCGen.opEnd p Γ = q := by
  intro γ
  induction γ with
  | nil =>
    intro p q hst
    simp only [SCGen.opState, Option.some.injEq] at hst; subst hst
    exact ⟨[], rfl, trivial, rfl, rfl⟩
  | cons k γ ih =>
    intro p q hst
    simp only [SCGen.opState] at hst
    cases hk : (SCGen.kids (p.1.erase p.2) (ord p.1 p.2))[(k : ℕ)]? with
    | none => rw [hk] at hst; simp at hst
    | some p' =>
      rw [hk] at hst
      obtain ⟨Γ', hpa', hdesc', hlen', hend'⟩ := ih p' q hst
      refine ⟨p' :: Γ', ?_, ⟨List.mem_of_getElem? hk, hdesc'⟩, by simp [hlen'], ?_⟩
      · simp [pm_opPath, hk, hpa']
      · rw [pm_opEnd_cons, hend']

private lemma pm_opPath_of_isDesc {d : ℕ} (hdeg : ∀ v, H.degree v ≤ d + 1)
    {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder H ord) :
    ∀ (Γ : List (Finset V × V)) (p : Finset V × V), (ord p.1 p.2).length ≤ d →
      IsDesc ord p.1 p.2 Γ →
      ∃ γ : List (Fin d), γ.length = Γ.length ∧ pm_opPath ord p γ = some Γ ∧
        SCGen.opState ord p γ = some (SCGen.opEnd p Γ) := by
  intro Γ
  induction Γ with
  | nil => intro p _ _; exact ⟨[], rfl, rfl, rfl⟩
  | cons p' Γ' ih =>
    intro p hroot ⟨hp', hdesc'⟩
    obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hp'
    have hidx_d : idx < d := by rw [SCGen.length_kids] at hidx; omega
    let k : Fin d := ⟨idx, hidx_d⟩
    have hk : (SCGen.kids (p.1.erase p.2) (ord p.1 p.2))[(k : ℕ)]? = some p' := by
      dsimp only [k]; rw [List.getElem?_eq_getElem hidx, hget]
    have hst1 : SCGen.opState ord p [k] = some p' := by simp [SCGen.opState, hk]
    have hroot' : (ord p'.1 p'.2).length ≤ d :=
      SCGen.opState_len_le hord hdeg p.1 p.2 hroot [k] p' hst1
    obtain ⟨γ', hlen', hpa', hst'⟩ := ih p' hroot' hdesc'
    refine ⟨k :: γ', by simp [hlen'], ?_, ?_⟩
    · simp [pm_opPath, hk, hpa']
    · simp [SCGen.opState, hk, hst', pm_opEnd_cons]

private lemma pm_opPath_inj {d : ℕ} {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder H ord) :
    ∀ (γ₁ γ₂ : List (Fin d)) (p : Finset V × V) (Γ : List (Finset V × V)),
      pm_opPath ord p γ₁ = some Γ → pm_opPath ord p γ₂ = some Γ → γ₁ = γ₂ := by
  intro γ₁
  induction γ₁ with
  | nil =>
    intro γ₂ p Γ h1 h2
    simp only [pm_opPath, Option.some.injEq] at h1; subst h1
    cases γ₂ with
    | nil => rfl
    | cons k₂ γ₂ =>
      simp only [pm_opPath] at h2
      cases hk₂ : (SCGen.kids (p.1.erase p.2) (ord p.1 p.2))[(k₂ : ℕ)]? with
      | none => rw [hk₂] at h2; simp at h2
      | some p' => rw [hk₂] at h2; obtain ⟨_, _, hcons⟩ := Option.map_eq_some_iff.1 h2; simp at hcons
  | cons k₁ γ₁ ih =>
    intro γ₂ p Γ h1 h2
    simp only [pm_opPath] at h1
    cases hk₁ : (SCGen.kids (p.1.erase p.2) (ord p.1 p.2))[(k₁ : ℕ)]? with
    | none => rw [hk₁] at h1; simp at h1
    | some p₁ =>
      rw [hk₁] at h1
      obtain ⟨Γ₁, hpa₁, hΓ₁⟩ := Option.map_eq_some_iff.1 h1
      cases γ₂ with
      | nil =>
        simp only [pm_opPath, Option.some.injEq] at h2
        rw [← h2] at hΓ₁; simp at hΓ₁
      | cons k₂ γ₂ =>
        simp only [pm_opPath] at h2
        cases hk₂ : (SCGen.kids (p.1.erase p.2) (ord p.1 p.2))[(k₂ : ℕ)]? with
        | none => rw [hk₂] at h2; simp at h2
        | some p₂ =>
          rw [hk₂] at h2
          obtain ⟨Γ₂, hpa₂, hΓ₂⟩ := Option.map_eq_some_iff.1 h2
          have hcons : p₁ :: Γ₁ = p₂ :: Γ₂ := hΓ₁.trans hΓ₂.symm
          obtain ⟨hp_eq, hΓ_eq⟩ := List.cons.inj hcons
          subst hp_eq; subst hΓ_eq
          have hnd_kids : (SCGen.kids (p.1.erase p.2) (ord p.1 p.2)).Nodup :=
            pm_kids_nodup _ (hord p.1 p.2).1
          have hlt₁ := (List.getElem?_eq_some_iff.1 hk₁).1
          have hlt₂ := (List.getElem?_eq_some_iff.1 hk₂).1
          have hg₁ := (List.getElem?_eq_some_iff.1 hk₁).2
          have hg₂ := (List.getElem?_eq_some_iff.1 hk₂).2
          have hfin : (⟨(k₁ : ℕ), hlt₁⟩ : Fin (SCGen.kids (p.1.erase p.2) (ord p.1 p.2)).length) =
              ⟨(k₂ : ℕ), hlt₂⟩ :=
            List.nodup_iff_injective_getElem.1 hnd_kids (hg₁.trans hg₂.symm)
          have hval : (k₁ : ℕ) = (k₂ : ℕ) :=
            congrArg (fun x : Fin (SCGen.kids (p.1.erase p.2) (ord p.1 p.2)).length => x.val) hfin
          have hk_eq : k₁ = k₂ := Fin.ext hval
          subst hk_eq
          rw [ih γ₂ p₁ Γ₁ hpa₁ hpa₂]

/-- The ordered-deletion occupancies `1 - opZ` form an `SCAng.IsHCDescent` below any node with
`≤ d` alive slots. -/
private lemma pm_isHCDescent_opZ {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, H.degree v ≤ d + 1)
    {b : V → ℝ} (hb0 : ∀ v, 0 ≤ b v) (hb1 : ∀ v, b v ≤ lamc d)
    {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder H ord)
    (p : Finset V × V) (hp_mem : p.2 ∈ p.1) (hroot : (ord p.1 p.2).length ≤ d) :
    SCAng.IsHCDescent d (pm_pmax d) (SCGen.opAct b ord p.1 p.2) (fun _ => 0)
      (fun γ => 1 - SCGen.opZ H b ord p.1 p.2 γ) where
  lam_nonneg γ := by unfold SCGen.opAct; split <;> [exact hb0 _; exact le_rfl]
  lam_le γ := by unfold SCGen.opAct; split <;> [exact hb1 _; exact (lamc_pos hd).le]
  t_nonneg _ := le_rfl
  child_nonneg γ i := by
    have h1 : SCGen.opZ H b ord p.1 p.2 (γ ++ [i]) ≤ 1 := by
      unfold SCGen.opZ; split
      · exact (SCGen.vacf_bounds hb0 hb1 _ _).2
      · exact le_rfl
    linarith
  child_le γ i := by
    have h1 : 1 / (1 + lamc d) ≤ SCGen.opZ H b ord p.1 p.2 (γ ++ [i]) := by
      unfold SCGen.opZ; split
      · exact (SCGen.vacf_bounds hb0 hb1 _ _).1
      · rw [div_le_one (by have := lamc_pos hd; linarith)]; linarith [lamc_pos hd]
    unfold pm_pmax
    have hl := lamc_pos hd
    have : 1 - 1 / (1 + lamc d) = lamc d / (1 + lamc d) := by field_simp; ring
    linarith
  recur γ := by
    set z := SCGen.opZ H b ord p.1 p.2
    set lam := SCGen.opAct b ord p.1 p.2 γ
    have hrec := SCGen.opZ_recur (G := H) b hb0 hord p.1 hp_mem γ
      (SCGen.opState_len_le hord hdeg p.1 p.2 hroot γ)
    have hz_pos : ∀ δ : List (Fin d), 0 < z δ := fun δ => by
      dsimp only [z]; unfold SCGen.opZ
      cases hst : SCGen.opState ord (p.1, p.2) δ with
      | none => exact one_pos
      | some q =>
        have := (SCGen.vacf_bounds (G := H) hb0 hb1 q.1 q.2).1
        have hl := lamc_pos hd
        have : (0 : ℝ) < 1 / (1 + lamc d) := by positivity
        linarith
    set P := ∏ i : Fin d, z (γ ++ [i])
    have hP_pos : 0 < P := prod_pos fun i _ => hz_pos _
    have hlam0 : 0 ≤ lam := by dsimp only [lam]; unfold SCGen.opAct; split <;> [exact hb0 _; exact le_rfl]
    have hden_pos : 0 < 1 + lam * P := by positivity
    have hinv_pos : 0 < P⁻¹ + lam := by positivity
    unfold parentOcc
    simp only [neg_zero, Real.exp_zero, mul_one, sub_sub_cancel]
    have hzγ : z γ = (1 + lam * P)⁻¹ := by
      have h1 : (z γ)⁻¹ = 1 + lam * P := by simpa only [one_div] using hrec
      rw [← h1, inv_inv]
    rw [Finset.prod_inv_distrib]
    change 1 - z γ = lam / (P⁻¹ + lam)
    rw [hzγ]
    field_simp
    ring

/-- Telescoping product identity relating `pm_absW` to `SCAng.pathW (hcW d 0 occ)`. -/
private lemma pm_absW_eq_hcW {d : ℕ} (hd : 2 ≤ d) {b : V → ℝ} (hb0 : ∀ v, 0 ≤ b v)
    {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder H ord)
    (p : Finset V × V) (hp_mem : p.2 ∈ p.1) :
    let occ : List (Fin d) → ℝ := fun δ => 1 - SCGen.opZ H b ord p.1 p.2 δ
    ∀ (γ : List (Fin d)) (q : Finset V × V) (Γ : List (Finset V × V)),
      SCGen.opState ord p γ = some q → pm_opPath ord p γ = some Γ →
      Real.sqrt (occ []) * pm_absW H b Γ =
        Real.sqrt (occ γ) * (((d : ℝ)⁻¹) ^ γ.length * SCAng.pathW (SCAng.hcW d (fun _ => 0) occ) γ) := by
  intro occ γ
  induction γ using List.reverseRecOn with
  | nil =>
    intro q Γ hst hpa
    simp only [pm_opPath, Option.some.injEq] at hpa; subst hpa
    simp [pm_absW]
  | append_singleton γ k ih =>
    intro q Γ hst hpa
    rw [SCGen.opState_append] at hst
    cases hst₀ : SCGen.opState ord p γ with
    | none => rw [hst₀] at hst; simp at hst
    | some q₀ =>
      rw [hst₀, Option.bind_some] at hst
      obtain ⟨Γ₀, hpa₀, _, _, _⟩ := pm_opPath_of_opState ord γ p q₀ hst₀
      have hpa' := pm_opPath_append ord γ p q₀ q Γ₀ k hst₀ hpa₀ hst
      have hΓ_eq : Γ = Γ₀ ++ [q] := Option.some.inj (hpa.symm.trans hpa')
      subst hΓ_eq
      have hst_full : SCGen.opState ord p (γ ++ [k]) = some q := by
        rw [SCGen.opState_append, hst₀, Option.bind_some]; exact hst
      have hq_mem : q.2 ∈ q.1 := (SCGen.opState_inv hord (γ ++ [k]) p q hp_mem hst_full).1
      have hq₀_mem : q₀.2 ∈ q₀.1 := (SCGen.opState_inv hord γ p q₀ hp_mem hst₀).1
      have hZq : SCGen.Zf H b q.1 ≠ 0 := (lt_of_lt_of_le one_pos (SCGen.one_le_Zf hb0 q.1)).ne'
      have hZq₀ : SCGen.Zf H b q₀.1 ≠ 0 := (lt_of_lt_of_le one_pos (SCGen.one_le_Zf hb0 q₀.1)).ne'
      have hocc_q : occ (γ ++ [k]) = SCGen.occf H b q.1 q.2 := by
        dsimp only [occ, SCGen.opZ]; rw [hst_full]
        exact (pm_occf_eq_one_sub_vacf b hq_mem hZq).symm
      have hocc_q₀ : occ γ = SCGen.occf H b q₀.1 q₀.2 := by
        dsimp only [occ, SCGen.opZ]; rw [hst₀]
        exact (pm_occf_eq_one_sub_vacf b hq₀_mem hZq₀).symm
      have hocc_q_nn : 0 ≤ occ (γ ++ [k]) := hocc_q ▸ pm_occf_nonneg hb0 _ _
      have hocc_q₀_nn : 0 ≤ occ γ := hocc_q₀ ▸ pm_occf_nonneg hb0 _ _
      have hih := ih q₀ Γ₀ hst₀ hpa₀
      have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
      have hhcW : SCAng.hcW d (fun _ => 0) occ γ k = (d : ℝ) * Real.sqrt (occ γ * occ (γ ++ [k])) := by
        unfold SCAng.hcW; simp
      rw [pm_absW_append, show pm_absW H b [q] = SCGen.occf H b q.1 q.2 by simp [pm_absW],
        ← hocc_q, ← mul_assoc, hih, List.length_append, List.length_singleton, pow_succ,
        SCAng.pathW_append_single, hhcW, Real.sqrt_mul hocc_q₀_nn]
      calc Real.sqrt (occ γ) * (((d : ℝ)⁻¹) ^ γ.length * SCAng.pathW (SCAng.hcW d (fun _ => 0) occ) γ) *
              occ (γ ++ [k])
          = Real.sqrt (occ γ) * (((d : ℝ)⁻¹) ^ γ.length * SCAng.pathW (SCAng.hcW d (fun _ => 0) occ) γ) *
              (Real.sqrt (occ (γ ++ [k])) * Real.sqrt (occ (γ ++ [k]))) := by
            rw [Real.mul_self_sqrt hocc_q_nn]
        _ = Real.sqrt (occ (γ ++ [k])) *
              (((d : ℝ)⁻¹) ^ γ.length * ((d : ℝ)⁻¹ * (d : ℝ)) *
                SCAng.pathW (SCAng.hcW d (fun _ => 0) occ) γ *
                (Real.sqrt (occ γ) * Real.sqrt (occ (γ ++ [k])))) := by
            rw [inv_mul_cancel₀ hd_ne]; ring
        _ = Real.sqrt (occ (γ ++ [k])) *
              (((d : ℝ)⁻¹) ^ γ.length * (d : ℝ)⁻¹ *
                (SCAng.pathW (SCAng.hcW d (fun _ => 0) occ) γ *
                  ((d : ℝ) * (Real.sqrt (occ γ) * Real.sqrt (occ (γ ++ [k])))))) := by ring

open Classical in
/-- Pointwise row bound for `pm_Mmat` in terms of `nbP` on `H[T_J]` (`proof/sparse.md:221–231`). -/
private lemma pm_Mmat_row_le {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, H.degree v ≤ d + 1)
    {b : V → ℝ} (hb0 : ∀ v, 0 ≤ b v) (hb1 : ∀ v, b v ≤ lamc d)
    {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder H ord)
    {pstar : ℝ} (hpstar2 : 2 < pstar)
    (hstopped : ∀ lam t occ : List (Fin d) → ℝ, SCAng.IsHCRows d (pm_pmax d) lam t occ →
      ∀ S : Finset (List (Fin d)), SCAng.PrefixFree S →
        ∑ σ ∈ S, ((d : ℝ)⁻¹) ^ σ.length * SCAng.pathW (SCAng.rowW d lam t occ) σ ^ pstar ≤ 1)
    (J : Finset V) {t : ℕ} (ht : 1 ≤ t) (x : V) (f : V → ℝ) (hf : ∀ y, 0 ≤ f y) :
    let inv_b := 1 - pstar⁻¹
    let T_J := J.filter (Rooted H X)
    ∑ y : V, pm_Mmat H X par b ord J t x y * f y ≤
      ((d : ℝ) + 1) * (∑ y : V, nbP (SCClkRows.restr H T_J) d t x y * f y ^ inv_b⁻¹) ^ inv_b := by
  dsimp only
  set inv_b := 1 - pstar⁻¹
  set b_exp := inv_b⁻¹
  set T_J := J.filter (Rooted H X)
  set G := SCClkRows.restr H T_J
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hdinv0 : (0 : ℝ) ≤ (d : ℝ)⁻¹ := inv_nonneg.2 hd_pos.le
  have hinv_pos : 0 < inv_b := by
    have : pstar⁻¹ < 1 / 2 := by rw [one_div]; exact inv_strictAnti₀ (by norm_num) hpstar2
    linarith
  have hinv_lt1 : inv_b < 1 := by
    have : 0 < pstar⁻¹ := inv_pos.2 (by linarith)
    linarith
  have hb_pos : 0 < b_exp := inv_pos.2 hinv_pos
  have hpq : Real.HolderConjugate pstar b_exp := by
    rw [Real.holderConjugate_iff]
    refine ⟨by linarith, ?_⟩
    dsimp only [b_exp, inv_b]
    rw [inv_inv]; ring
  have hnbP_nn : ∀ y, 0 ≤ nbP G d t x y := fun y => by
    unfold nbP; exact mul_nonneg (pow_nonneg hdinv0 _) (Nat.cast_nonneg _)
  cases hinit : pm_initState H X par ord J x with
  | none =>
    have hzero : ∀ y, pm_Mmat H X par b ord J t x y = 0 := fun y => by
      unfold pm_Mmat; rw [hinit]
    simp_rw [hzero, zero_mul, sum_const_zero]
    exact mul_nonneg (by positivity) (Real.rpow_nonneg
      (sum_nonneg fun y _ => mul_nonneg (hnbP_nn y) (Real.rpow_nonneg (hf y) _)) _)
  | some st =>
    by_cases hgood : st.2 = x ∧ st.2 ∈ st.1 ∧ st.1 ⊆ J ∧ Rooted H X x
    · have hMeq : ∀ y, pm_Mmat H X par b ord J t x y =
          (((descList ord t st.1 st.2).filter (fun Γ => decide ((SCGen.opEnd st Γ).2 = y))).map
            (pm_absW H b)).sum := fun y => by
        unfold pm_Mmat; rw [hinit]; exact if_pos hgood
      simp_rw [hMeq]
      obtain ⟨hst2, hst_mem, hst_sub, hrx⟩ := hgood
      obtain ⟨m, rfl⟩ : ∃ m, t = m + 1 := ⟨t - 1, by omega⟩
      rw [pm_sum_filter_end]
      -- Unfold first step of descList ord (m + 1) st.1 st.2
      change (((SCGen.kids (st.1.erase st.2) (ord st.1 st.2)).flatMap
          (fun p => (descList ord m p.1 p.2).map (fun Γ => p :: Γ))).map
          (fun Γ => pm_absW H b Γ * f (SCGen.opEnd st Γ).2)).sum ≤ _
      rw [pm_sum_flatMap]
      set kidsL := SCGen.kids (st.1.erase st.2) (ord st.1 st.2)
      have hkids_nd : kidsL.Nodup := pm_kids_nodup _ (hord st.1 st.2).1
      set kidsS := kidsL.toFinset
      set S_m : Finset (List (Fin d)) := (univ : Finset (Fin m → Fin d)).image List.ofFn
      have hSm_len : ∀ γ ∈ S_m, γ.length = m := fun γ hγ => by
        obtain ⟨φ, _, rfl⟩ := mem_image.1 hγ; simp
      have hSm_pf : SCAng.PrefixFree S_m := fun a ha b hb hab =>
        hab.eq_of_length ((hSm_len a ha).trans (hSm_len b hb).symm)
      -- Convert outer list sum to Finset sum over kidsS
      have hlist_eq : (kidsL.map (fun p =>
          (((descList ord m p.1 p.2).map (fun Γ => p :: Γ)).map
            (fun Γ => pm_absW H b Γ * f (SCGen.opEnd st Γ).2)).sum)).sum =
          ∑ p ∈ kidsS, SCGen.occf H b p.1 p.2 *
            ((descList ord m p.1 p.2).map (fun Γ' => pm_absW H b Γ' * f (SCGen.opEnd p Γ').2)).sum := by
        rw [← List.sum_toFinset _ hkids_nd]
        refine sum_congr rfl fun p _ => ?_
        rw [List.map_map]
        have hstep : ∀ L : List (List (Finset V × V)),
            (L.map ((fun Γ => pm_absW H b Γ * f (SCGen.opEnd st Γ).2) ∘ (p :: ·))).sum =
            SCGen.occf H b p.1 p.2 * (L.map (fun Γ' => pm_absW H b Γ' * f (SCGen.opEnd p Γ').2)).sum := by
          intro L
          induction L with
          | nil => simp
          | cons Γ' L ih =>
            simp only [List.map_cons, List.sum_cons, Function.comp_apply, ih, pm_opEnd_cons]
            unfold pm_absW; simp only [List.map_cons, List.prod_cons]
            ring
        exact hstep (descList ord m p.1 p.2)
      rw [hlist_eq]
      -- Properties of each child p ∈ kidsS
      have hkid_props : ∀ p ∈ kidsS,
          p.2 ∈ p.1 ∧ p.1 ⊆ st.1.erase st.2 ∧ H.Adj st.2 p.2 ∧ (ord p.1 p.2).length ≤ d := by
        intro p hp
        have hpL : p ∈ kidsL := List.mem_toFinset.1 hp
        have hroot_p : p.2 ∈ p.1 := SCGen.kids_root_mem (fun u hu => by
          have := ((hord st.1 st.2).2 u).1 hu; exact mem_erase.2 ⟨this.2.1, this.1⟩)
          (hord st.1 st.2).1 hpL
        obtain ⟨hsub_p, hmem_ord⟩ := SCGen.mem_kids hpL
        have hadj_p : H.Adj st.2 p.2 := (((hord st.1 st.2).2 p.2).1 hmem_ord).2.2
        have hdeg_p : (ord p.1 p.2).length ≤ d := by
          have hnot : st.2 ∉ p.1 := fun h => (mem_erase.1 (hsub_p h)).1 rfl
          rw [← List.toFinset_card_of_nodup (hord p.1 p.2).1]
          have hs : (ord p.1 p.2).toFinset ⊆ (H.neighborFinset p.2).erase st.2 := by
            intro u hu
            rw [List.mem_toFinset, (hord p.1 p.2).2 u] at hu
            exact mem_erase.2 ⟨fun h => hnot (h ▸ hu.1), (H.mem_neighborFinset _ _).2 hu.2.2⟩
          have hc := card_le_card hs
          rw [card_erase_of_mem ((H.mem_neighborFinset _ _).2 hadj_p.symm),
            H.card_neighborFinset_eq_degree] at hc
          have := hdeg p.2; omega
        exact ⟨hroot_p, hsub_p, hadj_p, hdeg_p⟩
      -- Bound each child's contribution via Hölder + hstopped
      let liveSet : (Finset V × V) → Finset (List (Fin d)) := fun p =>
        S_m.filter (fun γ => (SCGen.opState ord p γ).isSome)
      let endOf : (Finset V × V) → List (Fin d) → V := fun p γ =>
        match SCGen.opState ord p γ with | some q => q.2 | none => x
      have hkid_bound : ∀ p ∈ kidsS,
          SCGen.occf H b p.1 p.2 *
            ((descList ord m p.1 p.2).map (fun Γ' => pm_absW H b Γ' * f (SCGen.opEnd p Γ').2)).sum ≤
          (∑ γ ∈ liveSet p, ((d : ℝ)⁻¹) ^ m * f (endOf p γ) ^ b_exp) ^ inv_b := by
        intro p hp
        obtain ⟨hp_mem, _, _, hp_deg⟩ := hkid_props p hp
        let occ : List (Fin d) → ℝ := fun δ => 1 - SCGen.opZ H b ord p.1 p.2 δ
        have hDesc := pm_isHCDescent_opZ hd hdeg hb0 hb1 hord p hp_mem hp_deg
        have hocc_le1 : ∀ δ, 0 ≤ occ δ ∧ occ δ ≤ 1 := fun δ => by
          have hbds : 1 / (1 + lamc d) ≤ SCGen.opZ H b ord p.1 p.2 δ ∧
              SCGen.opZ H b ord p.1 p.2 δ ≤ 1 := by
            unfold SCGen.opZ; split
            · exact SCGen.vacf_bounds hb0 hb1 _ _
            · exact ⟨by rw [div_le_one (by have := lamc_pos hd; linarith)]; linarith [lamc_pos hd], le_rfl⟩
          have hl := lamc_pos hd
          have : (0 : ℝ) < 1 / (1 + lamc d) := by positivity
          exact ⟨by linarith, by linarith⟩
        -- Express the descList sum as a Finset sum over liveSet p via pm_opPath
        have hnd_desc := pm_descList_nodup hord m p.1 p.2
        have hsum_desc : SCGen.occf H b p.1 p.2 *
            ((descList ord m p.1 p.2).map (fun Γ' => pm_absW H b Γ' * f (SCGen.opEnd p Γ').2)).sum ≤
            ∑ γ ∈ S_m, (((d : ℝ)⁻¹) ^ m * SCAng.pathW (SCAng.hcW d (fun _ => 0) occ) γ) *
              (if γ ∈ liveSet p then f (endOf p γ) else 0) := by
          rw [← List.sum_toFinset _ hnd_desc, mul_sum]
          have hbij : ∑ Γ' ∈ (descList ord m p.1 p.2).toFinset,
              SCGen.occf H b p.1 p.2 * (pm_absW H b Γ' * f (SCGen.opEnd p Γ').2) ≤
              ∑ γ ∈ liveSet p, (((d : ℝ)⁻¹) ^ m * SCAng.pathW (SCAng.hcW d (fun _ => 0) occ) γ) *
                f (endOf p γ) := by
            -- Inject (descList ...).toFinset into liveSet p via pm_opPath_of_isDesc
            have hex : ∀ Γ' ∈ (descList ord m p.1 p.2).toFinset,
                ∃ γ ∈ liveSet p, pm_opPath ord p γ = some Γ' ∧
                  SCGen.opState ord p γ = some (SCGen.opEnd p Γ') := by
              intro Γ' hΓ'
              obtain ⟨hd', hl'⟩ := (pm_mem_descList m p.1 p.2 Γ').1 (List.mem_toFinset.1 hΓ')
              obtain ⟨γ, hγl, hpa, hst⟩ := pm_opPath_of_isDesc hdeg hord Γ' p hp_deg hd'
              have hγSm : γ ∈ S_m := by
                refine mem_image.2 ⟨fun i => γ[i.1]'(by omega), mem_univ _, ?_⟩
                apply List.ext_getElem (by simp; omega)
                intro j _ _; rw [List.getElem_ofFn]
              exact ⟨γ, mem_filter.2 ⟨hγSm, by simp [hst]⟩, hpa, hst⟩
            let toγ : List (Finset V × V) → List (Fin d) := fun Γ' =>
              if h : Γ' ∈ (descList ord m p.1 p.2).toFinset then (hex Γ' h).choose else []
            have hinj : Set.InjOn toγ ((descList ord m p.1 p.2).toFinset : Set (List (Finset V × V))) := by
              intro Γ₁ h₁ Γ₂ h₂ heq
              have h1 := (hex Γ₁ h₁).choose_spec.2.1
              have h2 := (hex Γ₂ h₂).choose_spec.2.1
              have hto1 : toγ Γ₁ = (hex Γ₁ h₁).choose := dif_pos h₁
              have hto2 : toγ Γ₂ = (hex Γ₂ h₂).choose := dif_pos h₂
              rw [hto1, hto2] at heq; rw [heq] at h1
              exact Option.some.inj (h1.symm.trans h2)
            have hsub : (descList ord m p.1 p.2).toFinset.image toγ ⊆ liveSet p := by
              intro γ hγ
              obtain ⟨Γ', hΓ', rfl⟩ := mem_image.1 hγ
              dsimp only [toγ]; rw [dif_pos hΓ']; exact (hex Γ' hΓ').choose_spec.1
            have hterm : ∀ Γ' ∈ (descList ord m p.1 p.2).toFinset,
                SCGen.occf H b p.1 p.2 * (pm_absW H b Γ' * f (SCGen.opEnd p Γ').2) ≤
                (((d : ℝ)⁻¹) ^ m * SCAng.pathW (SCAng.hcW d (fun _ => 0) occ) (toγ Γ')) *
                  f (endOf p (toγ Γ')) := by
              intro Γ' hΓ'
              have hto : toγ Γ' = (hex Γ' hΓ').choose := dif_pos hΓ'
              rw [hto]
              obtain ⟨hγlive, hpa, hst⟩ := (hex Γ' hΓ').choose_spec
              have hγlen : (hex Γ' hΓ').choose.length = m := hSm_len _ (mem_filter.1 hγlive).1
              have hend : endOf p (hex Γ' hΓ').choose = (SCGen.opEnd p Γ').2 := by
                dsimp only [endOf]; rw [hst]
              rw [hend]
              have htele := pm_absW_eq_hcW hd hb0 hord p hp_mem (hex Γ' hΓ').choose (SCGen.opEnd p Γ') Γ' hst hpa
              have hZp : SCGen.Zf H b p.1 ≠ 0 := (lt_of_lt_of_le one_pos (SCGen.one_le_Zf hb0 p.1)).ne'
              have hocc0 : occ [] = SCGen.occf H b p.1 p.2 := by
                dsimp only [occ, SCGen.opZ, SCGen.opState]
                exact (pm_occf_eq_one_sub_vacf b hp_mem hZp).symm
              have hsq0 : Real.sqrt (occ []) ≤ 1 := by
                rw [Real.sqrt_le_one]; exact (hocc_le1 []).2
              have hsqg : Real.sqrt (occ (hex Γ' hΓ').choose) ≤ 1 := by
                rw [Real.sqrt_le_one]; exact (hocc_le1 _).2
              have hpw_nn : 0 ≤ ((d : ℝ)⁻¹) ^ m * SCAng.pathW (SCAng.hcW d (fun _ => 0) occ) (hex Γ' hΓ').choose :=
                mul_nonneg (pow_nonneg hdinv0 _) (SCAng.pathW_nonneg (SCAng.hcW_nonneg _ _ _) _)
              have hprod_le : SCGen.occf H b p.1 p.2 * pm_absW H b Γ' ≤
                  ((d : ℝ)⁻¹) ^ m * SCAng.pathW (SCAng.hcW d (fun _ => 0) occ) (hex Γ' hΓ').choose := by
                calc SCGen.occf H b p.1 p.2 * pm_absW H b Γ'
                    = Real.sqrt (occ []) * (Real.sqrt (occ []) * pm_absW H b Γ') := by
                        rw [← mul_assoc, Real.mul_self_sqrt (hocc_le1 []).1, hocc0]
                  _ = Real.sqrt (occ []) * Real.sqrt (occ (hex Γ' hΓ').choose) *
                        (((d : ℝ)⁻¹) ^ m * SCAng.pathW (SCAng.hcW d (fun _ => 0) occ) (hex Γ' hΓ').choose) := by
                        rw [htele, hγlen]; ring
                  _ ≤ 1 * (((d : ℝ)⁻¹) ^ m * SCAng.pathW (SCAng.hcW d (fun _ => 0) occ) (hex Γ' hΓ').choose) :=
                        mul_le_mul_of_nonneg_right (by nlinarith [Real.sqrt_nonneg (occ []), Real.sqrt_nonneg (occ (hex Γ' hΓ').choose)]) hpw_nn
                  _ = _ := one_mul _
              rw [← mul_assoc]
              exact mul_le_mul_of_nonneg_right hprod_le (hf _)
            calc ∑ Γ' ∈ (descList ord m p.1 p.2).toFinset,
                    SCGen.occf H b p.1 p.2 * (pm_absW H b Γ' * f (SCGen.opEnd p Γ').2)
                ≤ ∑ Γ' ∈ (descList ord m p.1 p.2).toFinset,
                    (((d : ℝ)⁻¹) ^ m * SCAng.pathW (SCAng.hcW d (fun _ => 0) occ) (toγ Γ')) *
                      f (endOf p (toγ Γ')) := sum_le_sum hterm
              _ = ∑ γ ∈ (descList ord m p.1 p.2).toFinset.image toγ,
                    (((d : ℝ)⁻¹) ^ m * SCAng.pathW (SCAng.hcW d (fun _ => 0) occ) γ) *
                      f (endOf p γ) :=
                  (sum_image (f := fun γ => (((d : ℝ)⁻¹) ^ m *
                    SCAng.pathW (SCAng.hcW d (fun _ => 0) occ) γ) * f (endOf p γ)) hinj).symm
              _ ≤ ∑ γ ∈ liveSet p,
                    (((d : ℝ)⁻¹) ^ m * SCAng.pathW (SCAng.hcW d (fun _ => 0) occ) γ) *
                      f (endOf p γ) :=
                  sum_le_sum_of_subset_of_nonneg hsub fun γ _ _ =>
                    mul_nonneg (mul_nonneg (pow_nonneg hdinv0 _)
                      (SCAng.pathW_nonneg (SCAng.hcW_nonneg _ _ _) _)) (hf _)
          refine hbij.trans_eq ?_
          have hsub_l : liveSet p ⊆ S_m := filter_subset _ S_m
          rw [← sum_subset hsub_l fun γ _ hnot => by simp [hnot]]
          exact sum_congr rfl fun γ hγ => by simp [hγ]
        -- Apply Hölder with (pstar, b_exp) on S_m
        set c_m : ℝ := ((d : ℝ)⁻¹) ^ m
        have hcm_nn : 0 ≤ c_m := pow_nonneg hdinv0 m
        have hhold := Real.inner_le_Lp_mul_Lq_of_nonneg (s := S_m)
          (f := fun γ => c_m ^ (1 / pstar) * SCAng.pathW (SCAng.hcW d (fun _ => 0) occ) γ)
          (g := fun γ => c_m ^ (1 / b_exp) * (if γ ∈ liveSet p then f (endOf p γ) else 0)) hpq
          (fun γ _ => mul_nonneg (Real.rpow_nonneg hcm_nn _) (SCAng.pathW_nonneg (SCAng.hcW_nonneg _ _ _) _))
          (fun γ _ => mul_nonneg (Real.rpow_nonneg hcm_nn _) (by split_ifs <;> [exact hf _; exact le_rfl]))
        have hinner : ∑ γ ∈ S_m, (c_m * SCAng.pathW (SCAng.hcW d (fun _ => 0) occ) γ) *
              (if γ ∈ liveSet p then f (endOf p γ) else 0) =
            ∑ γ ∈ S_m, (c_m ^ (1 / pstar) * SCAng.pathW (SCAng.hcW d (fun _ => 0) occ) γ) *
              (c_m ^ (1 / b_exp) * (if γ ∈ liveSet p then f (endOf p γ) else 0)) := by
          refine sum_congr rfl fun γ _ => ?_
          have hcm_split : c_m ^ (1 / pstar) * c_m ^ (1 / b_exp) = c_m := by
            rcases hcm_nn.eq_or_lt with h0 | hpos
            · rw [← h0, Real.zero_rpow (by positivity), zero_mul]
            · rw [← Real.rpow_add hpos, one_div, one_div, hpq.inv_add_inv_eq_one, Real.rpow_one]
          calc c_m * SCAng.pathW (SCAng.hcW d (fun _ => 0) occ) γ *
                  (if γ ∈ liveSet p then f (endOf p γ) else 0)
              = (c_m ^ (1 / pstar) * c_m ^ (1 / b_exp)) *
                  SCAng.pathW (SCAng.hcW d (fun _ => 0) occ) γ *
                  (if γ ∈ liveSet p then f (endOf p γ) else 0) := by rw [hcm_split]
            _ = _ := by ring
        have hF1 : (∑ γ ∈ S_m, (c_m ^ (1 / pstar) * SCAng.pathW (SCAng.hcW d (fun _ => 0) occ) γ) ^ pstar) ^ (1 / pstar) ≤ 1 := by
          have hst_bd := hstopped _ _ _ hDesc.toRows S_m hSm_pf
          rw [← SCAng.hcW_eq_rowW hDesc] at hst_bd
          have heqF : ∑ γ ∈ S_m, (c_m ^ (1 / pstar) * SCAng.pathW (SCAng.hcW d (fun _ => 0) occ) γ) ^ pstar =
              ∑ γ ∈ S_m, ((d : ℝ)⁻¹) ^ γ.length * SCAng.pathW (SCAng.hcW d (fun _ => 0) occ) γ ^ pstar := by
            refine sum_congr rfl fun γ hγ => ?_
            rw [Real.mul_rpow (Real.rpow_nonneg hcm_nn _) (SCAng.pathW_nonneg (SCAng.hcW_nonneg _ _ _) _),
              ← Real.rpow_mul hcm_nn, one_div_mul_cancel (by linarith : pstar ≠ 0), Real.rpow_one,
              hSm_len γ hγ]
          rw [heqF]
          calc (∑ γ ∈ S_m, ((d : ℝ)⁻¹) ^ γ.length * SCAng.pathW (SCAng.hcW d (fun _ => 0) occ) γ ^ pstar) ^ (1 / pstar)
              ≤ (1 : ℝ) ^ (1 / pstar) :=
                Real.rpow_le_rpow (sum_nonneg fun γ _ => mul_nonneg (pow_nonneg hdinv0 _)
                  (Real.rpow_nonneg (SCAng.pathW_nonneg (SCAng.hcW_nonneg _ _ _) _) _)) hst_bd (by positivity)
            _ = 1 := Real.one_rpow _
        have hG_eq : (∑ γ ∈ S_m, (c_m ^ (1 / b_exp) * (if γ ∈ liveSet p then f (endOf p γ) else 0)) ^ b_exp) ^ (1 / b_exp) =
            (∑ γ ∈ liveSet p, c_m * f (endOf p γ) ^ b_exp) ^ inv_b := by
          have h1b : 1 / b_exp = inv_b := by dsimp only [b_exp]; rw [one_div, inv_inv]
          have hsub_l : liveSet p ⊆ S_m := filter_subset _ S_m
          rw [h1b]; congr 1
          rw [← sum_subset hsub_l fun γ _ hnot => by
            simp [hnot, Real.zero_rpow hb_pos.ne']]
          refine sum_congr rfl fun γ hγ => ?_
          rw [if_pos hγ, Real.mul_rpow (Real.rpow_nonneg hcm_nn _) (hf _),
            ← Real.rpow_mul hcm_nn, mul_inv_cancel₀ hinv_pos.ne', Real.rpow_one]
        calc SCGen.occf H b p.1 p.2 *
              ((descList ord m p.1 p.2).map (fun Γ' => pm_absW H b Γ' * f (SCGen.opEnd p Γ').2)).sum
            ≤ ∑ γ ∈ S_m, (c_m ^ (1 / pstar) * SCAng.pathW (SCAng.hcW d (fun _ => 0) occ) γ) *
                (c_m ^ (1 / b_exp) * (if γ ∈ liveSet p then f (endOf p γ) else 0)) :=
              hsum_desc.trans_eq hinner
          _ ≤ (∑ γ ∈ S_m, (c_m ^ (1 / pstar) * SCAng.pathW (SCAng.hcW d (fun _ => 0) occ) γ) ^ pstar) ^ (1 / pstar) *
                (∑ γ ∈ S_m, (c_m ^ (1 / b_exp) * (if γ ∈ liveSet p then f (endOf p γ) else 0)) ^ b_exp) ^ (1 / b_exp) :=
              hhold
          _ ≤ 1 * (∑ γ ∈ liveSet p, c_m * f (endOf p γ) ^ b_exp) ^ inv_b := by
              rw [hG_eq]
              exact mul_le_mul_of_nonneg_right hF1 (Real.rpow_nonneg
                (sum_nonneg fun γ _ => mul_nonneg hcm_nn (Real.rpow_nonneg (hf _) _)) _)
          _ = (∑ γ ∈ liveSet p, ((d : ℝ)⁻¹) ^ m * f (endOf p γ) ^ b_exp) ^ inv_b := one_mul _
      -- Apply discrete Hölder over p ∈ kidsS, then inject (kidsS.sigma liveSet) into nbw G (m + 1)
      let A : (Finset V × V) → ℝ := fun p => ∑ γ ∈ liveSet p, ((d : ℝ)⁻¹) ^ m * f (endOf p γ) ^ b_exp
      have hA_nn : ∀ p, 0 ≤ A p := fun p =>
        sum_nonneg fun γ _ => mul_nonneg (pow_nonneg hdinv0 _) (Real.rpow_nonneg (hf _) _)
      have hhold_kids := Real.inner_le_Lp_mul_Lq_of_nonneg (s := kidsS)
        (f := fun _ => (1 : ℝ)) (g := fun p => A p ^ inv_b) hpq
        (fun _ _ => zero_le_one) (fun p _ => Real.rpow_nonneg (hA_nn p) _)
      have hkids_card : kidsS.card ≤ d + 1 := by
        have hlen_k : kidsL.length = (ord st.1 st.2).length := SCGen.length_kids _ _
        have hsub_n : (ord st.1 st.2).toFinset ⊆ H.neighborFinset st.2 := by
          intro u hu
          rw [List.mem_toFinset, (hord st.1 st.2).2 u] at hu
          exact (H.mem_neighborFinset _ _).2 hu.2.2
        calc kidsS.card ≤ kidsL.length := List.toFinset_card_le kidsL
          _ = (ord st.1 st.2).toFinset.card := by rw [hlen_k, List.toFinset_card_of_nodup (hord st.1 st.2).1]
          _ ≤ (H.neighborFinset st.2).card := card_le_card hsub_n
          _ = H.degree st.2 := H.card_neighborFinset_eq_degree _
          _ ≤ d + 1 := hdeg st.2
      have hsumA_le : ∑ p ∈ kidsS, A p ≤ (d : ℝ) * ∑ y : V, nbP G d (m + 1) x y * f y ^ b_exp := by
        set PairS := kidsS.sigma liveSet
        have hsigma : ∑ p ∈ kidsS, A p =
            ∑ pg ∈ PairS, ((d : ℝ)⁻¹) ^ m * f (endOf pg.1 pg.2) ^ b_exp :=
          sum_sigma' kidsS liveSet fun p γ => ((d : ℝ)⁻¹) ^ m * f (endOf p γ) ^ b_exp
        rw [hsigma, ← sum_fiberwise_of_maps_to (t := (univ : Finset V))
          (g := fun pg => endOf pg.1 pg.2) (fun _ _ => mem_univ _), mul_sum]
        refine sum_le_sum fun y _ => ?_
        set Fy := PairS.filter (fun pg => endOf pg.1 pg.2 = y)
        have hFy_sum : ∑ pg ∈ Fy, ((d : ℝ)⁻¹) ^ m * f (endOf pg.1 pg.2) ^ b_exp =
            (Fy.card : ℝ) * ((d : ℝ)⁻¹) ^ m * f y ^ b_exp := by
          rw [sum_congr rfl fun pg hpg => by rw [(mem_filter.1 hpg).2], sum_const, nsmul_eq_mul]; ring
        rw [hFy_sum]
        -- Map pg = ⟨p, γ⟩ ↦ x :: pm_opWalk ord p γ injectively into nbw G (m + 1) from x to y
        let toWalk : ((_ : Finset V × V) × List (Fin d)) → List V := fun pg =>
          x :: pm_opWalk ord pg.1 pg.2
        have hinjW : Set.InjOn toWalk (Fy : Set ((_ : Finset V × V) × List (Fin d))) := by
          intro pg₁ h₁ pg₂ h₂ heq
          have h1m := mem_sigma.1 (mem_filter.1 h₁).1
          have h2m := mem_sigma.1 (mem_filter.1 h₂).1
          have hp₁_root := (hkid_props pg₁.1 h1m.1).1
          have hp₂_root := (hkid_props pg₂.1 h2m.1).1
          obtain ⟨q₁, hst₁⟩ := Option.isSome_iff_exists.1 (mem_filter.1 h1m.2).2
          obtain ⟨q₂, hst₂⟩ := Option.isSome_iff_exists.1 (mem_filter.1 h2m.2).2
          have htail : pm_opWalk ord pg₁.1 pg₁.2 = pm_opWalk ord pg₂.1 pg₂.2 := (List.cons.inj heq).2
          have hh₁ := (pm_opWalk_spec hord pg₁.2 pg₁.1 q₁ hp₁_root hst₁).2.1
          have hh₂ := (pm_opWalk_spec hord pg₂.2 pg₂.1 q₂ hp₂_root hst₂).2.1
          rw [htail] at hh₁
          have hsnd : pg₁.1.2 = pg₂.1.2 := Option.some.inj (hh₁.symm.trans hh₂)
          have hp_eq : pg₁.1 = pg₂.1 :=
            pm_kids_unique_snd (hord st.1 st.2).1 (List.mem_toFinset.1 h1m.1)
              (List.mem_toFinset.1 h2m.1) hsnd
          rcases pg₁ with ⟨p₁, γ₁⟩; rcases pg₂ with ⟨p₂, γ₂⟩
          dsimp only at hp_eq htail hst₁ hst₂ hp₁_root; subst hp_eq
          have hγ_eq := pm_opWalk_inj hord γ₁ γ₂ p₁ q₁ q₂ hp₁_root hst₁ hst₂ htail
          subst hγ_eq; rfl
        have hsubW : Fy.image toWalk ⊆
            (SCGen.nbw G (m + 1)).filter (fun c => c.head? = some x ∧ c.getLast? = some y) := by
          intro c hc
          obtain ⟨⟨p, γ⟩, hpg, rfl⟩ := mem_image.1 hc
          have hpm := mem_sigma.1 (mem_filter.1 hpg).1
          have hend_y : endOf p γ = y := (mem_filter.1 hpg).2
          obtain ⟨hp_mem, hp_sub, hp_adj, _⟩ := hkid_props p hpm.1
          obtain ⟨q, hst⟩ := Option.isSome_iff_exists.1 (mem_filter.1 hpm.2).2
          have hγlen : γ.length = m := hSm_len γ (mem_filter.1 hpm.2).1
          obtain ⟨hwlen, hwh, hwl, hwnd, hwch, hwmem⟩ := pm_opWalk_spec hord γ p q hp_mem hst
          have hq2 : q.2 = y := by dsimp only [endOf] at hend_y; rw [hst] at hend_y; exact hend_y
          have hlen_c : (x :: pm_opWalk ord p γ).length = (m + 1) + 1 := by simp [hwlen, hγlen]
          have hx_not : x ∉ pm_opWalk ord p γ := fun hx_in =>
            (mem_erase.1 (hp_sub (hwmem x hx_in))).1 hst2.symm
          have hnd_c : (x :: pm_opWalk ord p γ).Nodup := List.nodup_cons.2 ⟨hx_not, hwnd⟩
          have hch_c : (x :: pm_opWalk ord p γ).IsChain H.Adj := by
            cases hw : pm_opWalk ord p γ with
            | nil => rw [hw] at hwh; simp at hwh
            | cons a rest =>
              rw [hw] at hwh hwch
              have ha : a = p.2 := Option.some.inj hwh
              subst ha
              exact List.isChain_cons_cons.2 ⟨hst2 ▸ hp_adj, hwch⟩
          have hTJ_c : ∀ v ∈ x :: pm_opWalk ord p γ, v ∈ T_J := fun v hv => by
            have hroot_v := pm_chain_rooted hch_c rfl hrx v hv
            refine mem_filter.2 ⟨?_, hroot_v⟩
            rcases List.mem_cons.1 hv with rfl | hv'
            · exact hst_sub (hst2 ▸ hst_mem)
            · exact hst_sub (erase_subset _ _ (hp_sub (hwmem v hv')))
          have hlast_c : (x :: pm_opWalk ord p γ).getLast? = some y := by
            cases hw : pm_opWalk ord p γ with
            | nil => rw [hw] at hwh; simp at hwh
            | cons a rest =>
              rw [hw] at hwl
              rw [List.getLast?_cons_cons, hwl, hq2]
          exact mem_filter.2 ⟨pm_mem_nbw_of_nodup_chain hlen_c hnd_c hch_c hTJ_c, rfl, hlast_c⟩
        have hcard_Fy : Fy.card ≤ ((SCGen.nbw G (m + 1)).filter
            (fun c => c.head? = some x ∧ c.getLast? = some y)).card := by
          rw [← card_image_of_injOn hinjW]; exact card_le_card hsubW
        have hd_inv_m : ((d : ℝ)⁻¹) ^ m = (d : ℝ) * ((d : ℝ)⁻¹) ^ (m + 1) := by
          rw [pow_succ', ← mul_assoc, mul_inv_cancel₀ hd_pos.ne', one_mul]
        rw [hd_inv_m]
        have h1 : (Fy.card : ℝ) * ((d : ℝ) * ((d : ℝ)⁻¹) ^ (m + 1)) ≤ (d : ℝ) * nbP G d (m + 1) x y := by
          unfold nbP
          have hcast : (Fy.card : ℝ) ≤ (((SCGen.nbw G (m + 1)).filter
              (fun c => c.head? = some x ∧ c.getLast? = some y)).card : ℝ) := by exact_mod_cast hcard_Fy
          calc (Fy.card : ℝ) * ((d : ℝ) * ((d : ℝ)⁻¹) ^ (m + 1))
              = ((d : ℝ) * ((d : ℝ)⁻¹) ^ (m + 1)) * (Fy.card : ℝ) := by ring
            _ ≤ ((d : ℝ) * ((d : ℝ)⁻¹) ^ (m + 1)) * (((SCGen.nbw G (m + 1)).filter
                (fun c => c.head? = some x ∧ c.getLast? = some y)).card : ℝ) :=
                mul_le_mul_of_nonneg_left hcast (mul_nonneg hd_pos.le (pow_nonneg hdinv0 (m + 1)))
            _ = (d : ℝ) * (((d : ℝ)⁻¹) ^ (m + 1) * (((SCGen.nbw G (m + 1)).filter
                (fun c => c.head? = some x ∧ c.getLast? = some y)).card : ℝ)) := by ring
        calc (Fy.card : ℝ) * ((d : ℝ) * ((d : ℝ)⁻¹) ^ (m + 1)) * f y ^ b_exp
            ≤ (d : ℝ) * nbP G d (m + 1) x y * f y ^ b_exp :=
              mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (hf y) _)
          _ = (d : ℝ) * (nbP G d (m + 1) x y * f y ^ b_exp) := by ring
      have h1_b : 1 / b_exp = inv_b := by dsimp only [b_exp]; rw [one_div, inv_inv]
      have hsum_nb_nn : 0 ≤ ∑ y : V, nbP G d (m + 1) x y * f y ^ b_exp :=
        sum_nonneg fun y _ => mul_nonneg (hnbP_nn y) (Real.rpow_nonneg (hf y) _)
      have hconst_le : ((d : ℝ) + 1) ^ (1 / pstar) * (d : ℝ) ^ inv_b ≤ (d : ℝ) + 1 := by
        calc ((d : ℝ) + 1) ^ (1 / pstar) * (d : ℝ) ^ inv_b
            ≤ ((d : ℝ) + 1) ^ (1 / pstar) * ((d : ℝ) + 1) ^ inv_b :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow hd_pos.le (by linarith) hinv_pos.le) (by positivity)
          _ = ((d : ℝ) + 1) ^ (1 / pstar + inv_b) := (Real.rpow_add (by positivity) _ _).symm
          _ = (d : ℝ) + 1 := by
              rw [show 1 / pstar + inv_b = 1 by dsimp only [inv_b]; rw [one_div]; ring, Real.rpow_one]
      calc ∑ p ∈ kidsS, SCGen.occf H b p.1 p.2 *
              ((descList ord m p.1 p.2).map (fun Γ' => pm_absW H b Γ' * f (SCGen.opEnd p Γ').2)).sum
          ≤ ∑ p ∈ kidsS, (1 : ℝ) * A p ^ inv_b := by
            refine sum_le_sum fun p hp => ?_; rw [one_mul]; exact hkid_bound p hp
        _ ≤ (∑ _p ∈ kidsS, (1 : ℝ) ^ pstar) ^ (1 / pstar) *
              (∑ p ∈ kidsS, (A p ^ inv_b) ^ b_exp) ^ (1 / b_exp) := hhold_kids
        _ = (kidsS.card : ℝ) ^ (1 / pstar) * (∑ p ∈ kidsS, A p) ^ inv_b := by
            rw [h1_b]; congr 1
            · simp [Real.one_rpow]
            · congr 1; refine sum_congr rfl fun p _ => ?_
              rw [← Real.rpow_mul (hA_nn p), show inv_b * b_exp = 1 from mul_inv_cancel₀ hinv_pos.ne',
                Real.rpow_one]
        _ ≤ ((d : ℝ) + 1) ^ (1 / pstar) * ((d : ℝ) * ∑ y : V, nbP G d (m + 1) x y * f y ^ b_exp) ^ inv_b :=
            mul_le_mul
              (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hkids_card) (by positivity))
              (Real.rpow_le_rpow (sum_nonneg fun p _ => hA_nn p) hsumA_le hinv_pos.le)
              (Real.rpow_nonneg (sum_nonneg fun p _ => hA_nn p) _) (by positivity)
        _ = (((d : ℝ) + 1) ^ (1 / pstar) * (d : ℝ) ^ inv_b) *
              (∑ y : V, nbP G d (m + 1) x y * f y ^ b_exp) ^ inv_b := by
            rw [Real.mul_rpow hd_pos.le hsum_nb_nn]; ring
        _ ≤ ((d : ℝ) + 1) * (∑ y : V, nbP G d (m + 1) x y * f y ^ b_exp) ^ inv_b :=
            mul_le_mul_of_nonneg_right hconst_le (Real.rpow_nonneg hsum_nb_nn _)
    · have hzero : ∀ y, pm_Mmat H X par b ord J t x y = 0 := fun y => by
        unfold pm_Mmat; rw [hinit]; exact if_neg hgood
      simp_rw [hzero, zero_mul, sum_const_zero]
      exact mul_nonneg (by positivity) (Real.rpow_nonneg
        (sum_nonneg fun y _ => mul_nonneg (hnbP_nn y) (Real.rpow_nonneg (hf y) _)) _)

open Classical in
/-- **(S14)** (`proof/sparse.md:218–232`): quadratic form bound
`⟨f, M_t f⟩ ≤ C_14 * exp(-c_* t) * ‖f‖₂²` from `c5t_common` and `S7Stmt` at `q = 2(1 - p_*⁻¹)`. -/
private lemma pm_Mmat_quad_le {d L : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, H.degree v ≤ d + 1)
    {b : V → ℝ} (hb0 : ∀ v, 0 ≤ b v) (hb1 : ∀ v, b v ≤ lamc d)
    {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder H ord)
    {pstar : ℝ} (hpstar2 : 2 < pstar)
    (hstopped : ∀ lam t occ : List (Fin d) → ℝ, SCAng.IsHCRows d (pm_pmax d) lam t occ →
      ∀ S : Finset (List (Fin d)), SCAng.PrefixFree S →
        ∑ σ ∈ S, ((d : ℝ)⁻¹) ^ σ.length * SCAng.pathW (SCAng.rowW d lam t occ) σ ^ pstar ≤ 1)
    {c_q C_q : ℝ} (_hc_q : 0 < c_q) (hC_q : 0 ≤ C_q)
    (hs7_q : ∀ T : Finset V, (∀ v ∈ T, Rooted H X v ∧ v ∉ crowdSet H X par L) →
      ∀ (l : ℕ) (g : V → ℝ), (∀ v, 0 ≤ g v) →
        ∑ x, (∑ y, nbP (SCClkRows.restr H T) d l x y * g y) ^ (2 * (1 - pstar⁻¹)) ≤
          (C_q * Real.exp (-(c_q * l))) ^ (2 * (1 - pstar⁻¹)) * ∑ y, g y ^ (2 * (1 - pstar⁻¹)))
    {J : Finset V} (hJ_notD : ∀ v ∈ J, v ∉ crowdSet H X par L)
    {t : ℕ} (ht : 1 ≤ t) (f : V → ℝ) (hf : ∀ x, 0 ≤ f x) :
    let inv_b := 1 - pstar⁻¹
    ∑ x : V, ∑ y : V, f x * pm_Mmat H X par b ord J t x y * f y ≤
      (((d : ℝ) + 1) * C_q ^ inv_b) * Real.exp (-(c_q * inv_b * (t : ℝ))) * ∑ x : V, f x ^ 2 := by
  dsimp only
  set inv_b := 1 - pstar⁻¹
  set b_exp := inv_b⁻¹
  set q := 2 * inv_b
  set T_J := J.filter (Rooted H X)
  have hTJ_ok : ∀ v ∈ T_J, Rooted H X v ∧ v ∉ crowdSet H X par L := fun v hv =>
    ⟨(mem_filter.1 hv).2, hJ_notD v (mem_filter.1 hv).1⟩
  have hinv_pos : 0 < inv_b := by
    have : pstar⁻¹ < 1 / 2 := by rw [one_div]; exact inv_strictAnti₀ (by norm_num) hpstar2
    linarith
  have hnbP_nn : ∀ x y, 0 ≤ nbP (SCClkRows.restr H T_J) d t x y := fun x y => by
    unfold nbP; exact mul_nonneg (pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) _) (Nat.cast_nonneg _)
  set Mf : V → ℝ := fun x => ∑ y : V, pm_Mmat H X par b ord J t x y * f y
  have hMf_nn : ∀ x, 0 ≤ Mf x := fun x =>
    sum_nonneg fun y _ => mul_nonneg (pm_Mmat_nonneg hb0 ord J t x y) (hf y)
  have hL2_Mf : ∑ x : V, Mf x ^ (2 : ℝ) ≤
      (((d : ℝ) + 1) * C_q ^ inv_b * Real.exp (-(c_q * inv_b * (t : ℝ)))) ^ (2 : ℝ) *
        ∑ y : V, f y ^ (2 : ℝ) := by
    have hrow : ∀ x : V, Mf x ^ (2 : ℝ) ≤
        ((d : ℝ) + 1) ^ (2 : ℝ) *
          (∑ y : V, nbP (SCClkRows.restr H T_J) d t x y * f y ^ b_exp) ^ q := by
      intro x
      have h1 := pm_Mmat_row_le (X := X) (par := par) hd hdeg hb0 hb1 hord hpstar2 hstopped J ht x f hf
      have hsum_nn : 0 ≤ ∑ y : V, nbP (SCClkRows.restr H T_J) d t x y * f y ^ b_exp :=
        sum_nonneg fun y _ => mul_nonneg (hnbP_nn x y) (Real.rpow_nonneg (hf y) _)
      calc Mf x ^ (2 : ℝ)
          ≤ (((d : ℝ) + 1) * (∑ y : V, nbP (SCClkRows.restr H T_J) d t x y * f y ^ b_exp) ^ inv_b) ^ (2 : ℝ) :=
            Real.rpow_le_rpow (hMf_nn x) h1 (by norm_num)
        _ = ((d : ℝ) + 1) ^ (2 : ℝ) *
              ((∑ y : V, nbP (SCClkRows.restr H T_J) d t x y * f y ^ b_exp) ^ inv_b) ^ (2 : ℝ) :=
            Real.mul_rpow (by positivity) (Real.rpow_nonneg hsum_nn _)
        _ = ((d : ℝ) + 1) ^ (2 : ℝ) *
              (∑ y : V, nbP (SCClkRows.restr H T_J) d t x y * f y ^ b_exp) ^ q := by
            rw [← Real.rpow_mul hsum_nn, mul_comm inv_b 2]
    have hs7 := hs7_q T_J hTJ_ok t (fun y => f y ^ b_exp) (fun y => Real.rpow_nonneg (hf y) _)
    have hfg : ∑ y : V, (f y ^ b_exp) ^ q = ∑ y : V, f y ^ (2 : ℝ) := by
      refine sum_congr rfl fun y _ => ?_
      rw [← Real.rpow_mul (hf y)]
      congr 1; dsimp only [q, b_exp]; field_simp [hinv_pos.ne']
    rw [hfg] at hs7
    have hcoeff : ((d : ℝ) + 1) ^ (2 : ℝ) * (C_q * Real.exp (-(c_q * (t : ℝ)))) ^ q =
        (((d : ℝ) + 1) * C_q ^ inv_b * Real.exp (-(c_q * inv_b * (t : ℝ)))) ^ (2 : ℝ) := by
      rw [Real.mul_rpow hC_q (Real.exp_pos _).le, ← Real.exp_mul,
        Real.mul_rpow (by positivity) (Real.exp_pos _).le,
        Real.mul_rpow (by positivity) (Real.rpow_nonneg hC_q _),
        ← Real.rpow_mul hC_q, ← Real.exp_mul]
      dsimp only [q]
      ring_nf
    calc ∑ x : V, Mf x ^ (2 : ℝ)
        ≤ ∑ x : V, ((d : ℝ) + 1) ^ (2 : ℝ) *
            (∑ y : V, nbP (SCClkRows.restr H T_J) d t x y * f y ^ b_exp) ^ q := sum_le_sum fun x _ => hrow x
      _ = ((d : ℝ) + 1) ^ (2 : ℝ) *
            ∑ x : V, (∑ y : V, nbP (SCClkRows.restr H T_J) d t x y * f y ^ b_exp) ^ q := (mul_sum _ _ _).symm
      _ ≤ ((d : ℝ) + 1) ^ (2 : ℝ) * ((C_q * Real.exp (-(c_q * (t : ℝ)))) ^ q * ∑ y : V, f y ^ (2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hs7 (by positivity)
      _ = (((d : ℝ) + 1) * C_q ^ inv_b * Real.exp (-(c_q * inv_b * (t : ℝ)))) ^ (2 : ℝ) *
            ∑ y : V, f y ^ (2 : ℝ) := by rw [← mul_assoc, hcoeff]
  have hMf_norm : (∑ x : V, Mf x ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤
      ((d : ℝ) + 1) * C_q ^ inv_b * Real.exp (-(c_q * inv_b * (t : ℝ))) *
        (∑ x : V, f x ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
    have hC14_nn : 0 ≤ ((d : ℝ) + 1) * C_q ^ inv_b * Real.exp (-(c_q * inv_b * (t : ℝ))) :=
      mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hC_q _)) (Real.exp_pos _).le
    have hf2_nn : 0 ≤ ∑ x : V, f x ^ (2 : ℝ) := sum_nonneg fun x _ => Real.rpow_nonneg (hf x) _
    calc (∑ x : V, Mf x ^ (2 : ℝ)) ^ (1 / 2 : ℝ)
        ≤ ((((d : ℝ) + 1) * C_q ^ inv_b * Real.exp (-(c_q * inv_b * (t : ℝ)))) ^ (2 : ℝ) *
            ∑ x : V, f x ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (sum_nonneg fun x _ => Real.rpow_nonneg (hMf_nn x) _) hL2_Mf (by norm_num)
      _ = ((d : ℝ) + 1) * C_q ^ inv_b * Real.exp (-(c_q * inv_b * (t : ℝ))) *
            (∑ x : V, f x ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
          rw [Real.mul_rpow (Real.rpow_nonneg hC14_nn _) hf2_nn, ← Real.rpow_mul hC14_nn,
            show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one]
  have hcs := Real.inner_le_Lp_mul_Lq_of_nonneg (s := (univ : Finset V)) (f := f) (g := Mf)
    (p := 2) (q := 2) (by rw [Real.holderConjugate_iff]; norm_num) (fun x _ => hf x) (fun x _ => hMf_nn x)
  have hquad_eq : ∑ x : V, ∑ y : V, f x * pm_Mmat H X par b ord J t x y * f y =
      ∑ x : V, f x * Mf x := by
    refine sum_congr rfl fun x _ => ?_
    dsimp only [Mf]; rw [mul_sum]; exact sum_congr rfl fun y _ => by ring
  have hf2_eq : ∑ x : V, f x ^ (2 : ℝ) = ∑ x : V, f x ^ 2 :=
    sum_congr rfl fun x _ => Real.rpow_two (f x)
  have hf2_nn : 0 ≤ ∑ x : V, f x ^ 2 := sum_nonneg fun x _ => sq_nonneg (f x)
  rw [hquad_eq]
  calc ∑ x : V, f x * Mf x
      ≤ (∑ x : V, f x ^ (2 : ℝ)) ^ (1 / 2 : ℝ) * (∑ x : V, Mf x ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := hcs
    _ ≤ (∑ x : V, f x ^ (2 : ℝ)) ^ (1 / 2 : ℝ) *
          (((d : ℝ) + 1) * C_q ^ inv_b * Real.exp (-(c_q * inv_b * (t : ℝ))) *
            (∑ x : V, f x ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left hMf_norm
          (Real.rpow_nonneg (sum_nonneg fun x _ => Real.rpow_nonneg (hf x) _) _)
    _ = ((d : ℝ) + 1) * C_q ^ inv_b * Real.exp (-(c_q * inv_b * (t : ℝ))) *
          ((∑ x : V, f x ^ 2) ^ (1 / 2 : ℝ) * (∑ x : V, f x ^ 2) ^ (1 / 2 : ℝ)) := by
        rw [hf2_eq]; ring
    _ = (((d : ℝ) + 1) * C_q ^ inv_b) * Real.exp (-(c_q * inv_b * (t : ℝ))) * ∑ x : V, f x ^ 2 := by
        rcases hf2_nn.eq_or_lt with h0 | hpos
        · rw [← h0, Real.zero_rpow (by norm_num), mul_zero, mul_zero]
        · rw [← Real.rpow_add hpos, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one]

end s14

/-! ## Section 7: Final assembly, `pe_multi_proof`, and `N.pe_multi` -/

section assembly

variable {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]
  {X : Finset V} {par : V → Option V}

private lemma pm_absW_eq_prod_range (b : V → ℝ) (dflt : Finset V × V) :
    ∀ L : List (Finset V × V),
      pm_absW H b L = ∏ k ∈ range L.length, SCGen.occf H b (L.getD k dflt).1 (L.getD k dflt).2 := by
  intro L
  induction L with
  | nil => simp [pm_absW]
  | cons p L ih =>
    rw [show pm_absW H b (p :: L) = SCGen.occf H b p.1 p.2 * pm_absW H b L by simp [pm_absW],
      ih, List.length_cons, prod_range_succ']
    simp only [List.getD_cons_zero, List.getD_cons_succ, mul_comm]

private lemma pm_kFac_comm (a b : ℝ) : kFac a b = kFac b a := by
  unfold kFac; congr 1; ring

private lemma pm_kFac_eq_kEdge (p : V → ℝ) (v w : V) : kFac (p v) (p w) = kEdge p v w := rfl

/-- Initial arm product comparison: expresses `V(p_i) * pm_absW Γ_init` in terms of `gArm x` and
the sum of `|log(occf (R₀ \ D_k) / occf R₀)|` over `k < h₁`. -/
private lemma pm_arm_prod_init {d : ℕ} (hd : 2 ≤ d)
    {b : V → ℝ} (hb0 : ∀ v, 0 ≤ b v) (hb1 : ∀ v, b v ≤ lamc d)
    {J : Finset V} {pmin_val : ℝ} (hpmin_pos : 0 < pmin_val)
    (hlo : ∀ S ⊆ J, ∀ v ∈ S, pmin_val ≤ SCGen.occf H b S v)
    {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder H ord)
    {i x : V} (hiJ : i ∈ J)
    {Γ : List (Finset V × V)} (hdesc : IsDesc ord J i Γ)
    {h₁ : ℕ} (hh₁ : h₁ ≤ Γ.length) (hdx : depth H X x = h₁)
    (harm_x : ∀ k (hk : k ≤ h₁), (opVerts i Γ)[k]'(by simp [opVerts]; omega) = armAt H X par x (h₁ - k)) :
    let L_v := opVerts i Γ
    SCGen.varf H b J i * pm_absW H b (Γ.take h₁) ≤
      gArm H X par (hcOcc H b J) x *
        Real.exp (∑ k ∈ range h₁,
          |Real.log (SCGen.occf H b ((J.erase (L_v.getD k i)) \
              ((J.erase (L_v.getD k i)) \ (Γ.getD k (∅, i)).1)) (L_v.getD (k + 1) i) /
            SCGen.occf H b (J.erase (L_v.getD k i)) (L_v.getD (k + 1) i))|) := by
  set L_v := opVerts i Γ
  have hLv_len : L_v.length = Γ.length + 1 := by simp [L_v, opVerts]
  obtain ⟨hnd, hch, hmemJ, hsubΓ, hdelΓ⟩ := pm_isDesc_inv hord Γ J i hiJ hdesc
  set p : V → ℝ := fun v => SCGen.occf H b J v
  have hp_lt1 : ∀ v ∈ J, 0 < p v ∧ p v < 1 := fun v hv =>
    ⟨lt_of_lt_of_le hpmin_pos (hlo J Subset.rfl v hv),
      lt_of_le_of_lt (pm_occf_le_pmax hd hb0 hb1 J v) (pm_pmax_lt_one hd)⟩
  have htake_len : (Γ.take h₁).length = h₁ := by rw [List.length_take, Nat.min_eq_left hh₁]
  rw [pm_absW_eq_prod_range b (∅, i) (Γ.take h₁), htake_len]
  -- Factor each k ∈ range h₁ into (p v_{k+1} / (1 - p v_k)) * exp(|log(...)|)
  have hfac : ∀ k ∈ range h₁,
      SCGen.occf H b ((Γ.take h₁).getD k (∅, i)).1 ((Γ.take h₁).getD k (∅, i)).2 ≤
        (p (L_v.getD (k + 1) i) / (1 - p (L_v.getD k i))) *
          Real.exp |Real.log (SCGen.occf H b ((J.erase (L_v.getD k i)) \
              ((J.erase (L_v.getD k i)) \ (Γ.getD k (∅, i)).1)) (L_v.getD (k + 1) i) /
            SCGen.occf H b (J.erase (L_v.getD k i)) (L_v.getD (k + 1) i))| := by
    intro k hk
    have hk' : k < h₁ := mem_range.1 hk
    have hkΓ : k < Γ.length := by omega
    have hgk : L_v.getD k i = L_v[k]'(by omega) := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show k < L_v.length by omega)]
    have hgk1 : L_v.getD (k + 1) i = L_v[k + 1]'(by omega) := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show k + 1 < L_v.length by omega)]
    have hgΓ : Γ.getD k (∅, i) = Γ[k]'hkΓ := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkΓ]
    have hgtake : (Γ.take h₁).getD k (∅, i) = Γ[k]'hkΓ := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show k < (Γ.take h₁).length by omega),
        List.getElem_take]
    have hsnd : (Γ[k]'hkΓ).2 = L_v[k + 1]'(by omega) := by simp [L_v, opVerts]
    have hsub_R : (Γ[k]'hkΓ).1 ⊆ J.erase (L_v[k]'(by omega)) := (hdelΓ k hkΓ).1
    have hsdiff_eq : (J.erase (L_v.getD k i)) \ ((J.erase (L_v.getD k i)) \ (Γ.getD k (∅, i)).1) =
        (Γ[k]'hkΓ).1 := by
      rw [hgk, hgΓ]; exact Finset.sdiff_sdiff_eq_self hsub_R
    have hv1_in : L_v[k + 1]'(by omega) ∈ (Γ[k]'hkΓ).1 := by
      rw [← hsnd]; exact (hsubΓ _ (List.getElem_mem _)).1
    have hocc_pos1 : 0 < SCGen.occf H b (Γ[k]'hkΓ).1 (L_v[k + 1]'(by omega)) :=
      lt_of_lt_of_le hpmin_pos (hlo _ (hsub_R.trans (erase_subset _ _)) _ hv1_in)
    have hocc_pos0 : 0 < SCGen.occf H b (J.erase (L_v[k]'(by omega))) (L_v[k + 1]'(by omega)) :=
      lt_of_lt_of_le hpmin_pos (hlo _ (erase_subset _ _) _ (hsub_R hv1_in))
    have hk1_op : k + 1 < (opVerts i Γ).length := by simp [opVerts]; omega
    have hadj : H.Adj (L_v[k]'(by omega)) (L_v[k + 1]'(by omega)) :=
      List.isChain_iff_getElem.1 hch k hk1_op
    have herase_eq : SCGen.occf H b (J.erase (L_v[k]'(by omega))) (L_v[k + 1]'(by omega)) =
        p (L_v[k + 1]'(by omega)) / (1 - p (L_v[k]'(by omega))) :=
      pm_occf_erase_adj b hb0 (hmemJ _ (List.getElem_mem _)) hadj
        (hp_lt1 _ (hmemJ _ (List.getElem_mem _))).2
    rw [hgtake, hsdiff_eq, hsnd, hgk, hgk1, ← herase_eq]
    have hratio : SCGen.occf H b (Γ[k]'hkΓ).1 (L_v[k + 1]'(by omega)) =
        SCGen.occf H b (J.erase (L_v[k]'(by omega))) (L_v[k + 1]'(by omega)) *
          Real.exp (Real.log (SCGen.occf H b (Γ[k]'hkΓ).1 (L_v[k + 1]'(by omega)) /
            SCGen.occf H b (J.erase (L_v[k]'(by omega))) (L_v[k + 1]'(by omega)))) := by
      rw [Real.exp_log (div_pos hocc_pos1 hocc_pos0)]; field_simp [hocc_pos0.ne']
    conv_lhs => rw [hratio]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (le_abs_self _)) hocc_pos0.le
  have hvar_eq : SCGen.varf H b J i = varB (p (L_v.getD 0 i)) := by
    have h0 : L_v.getD 0 i = i := by simp [L_v, opVerts]
    rw [h0]; rfl
  have hvar_nn : 0 ≤ SCGen.varf H b J i := by
    rw [hvar_eq, show L_v.getD 0 i = i by simp [L_v, opVerts]]
    have hpi := hp_lt1 i hiJ; unfold varB; nlinarith
  have hprod_le : ∏ k ∈ range h₁, SCGen.occf H b ((Γ.take h₁).getD k (∅, i)).1 ((Γ.take h₁).getD k (∅, i)).2 ≤
      (∏ k ∈ range h₁, p (L_v.getD (k + 1) i) / (1 - p (L_v.getD k i))) *
        Real.exp (∑ k ∈ range h₁,
          |Real.log (SCGen.occf H b ((J.erase (L_v.getD k i)) \
              ((J.erase (L_v.getD k i)) \ (Γ.getD k (∅, i)).1)) (L_v.getD (k + 1) i) /
            SCGen.occf H b (J.erase (L_v.getD k i)) (L_v.getD (k + 1) i))|) := by
    rw [Real.exp_sum, ← prod_mul_distrib]
    exact prod_le_prod₀ (fun k _ => pm_occf_nonneg hb0 _ _) hfac
  have hs10 := pm_s10 h₁ (fun k => p (L_v.getD k i)) fun k hk => by
    have hgk : L_v.getD k i = L_v[k]'(by omega) := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show k < L_v.length by omega)]
    rw [hgk]; exact hp_lt1 _ (hmemJ _ (List.getElem_mem _))
  -- Identify the kFac product with gArm H X par (hcOcc H b J) x
  have hgArm_eq : ∏ k ∈ range h₁, kFac (p (L_v.getD k i)) (p (L_v.getD (k + 1) i)) =
      gArm H X par (hcOcc H b J) x := by
    unfold gArm; rw [hdx, ← prod_range_reflect]
    refine prod_congr rfl fun k hk => ?_
    have hk' : k < h₁ := mem_range.1 hk
    have hgk : L_v.getD (h₁ - 1 - k) i = armAt H X par x (k + 1) := by
      simp only [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (show h₁ - 1 - k < L_v.length by omega), Option.getD_some]
      rw [harm_x (h₁ - 1 - k) (by omega)]; congr 1; omega
    have hgk1 : L_v.getD (h₁ - 1 - k + 1) i = armAt H X par x k := by
      simp only [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (show h₁ - 1 - k + 1 < L_v.length by omega), Option.getD_some]
      rw [harm_x (h₁ - 1 - k + 1) (by omega)]; congr 1; omega
    have hp_hc : ∀ v, p v = hcOcc H b J v := fun v => SCGen.occf_eq_hcOcc b J v
    rw [hgk, hgk1, pm_kFac_comm, pm_kFac_eq_kEdge, show p = hcOcc H b J from funext hp_hc]
  have hsqrt_le1 : Real.sqrt (varB (p (L_v.getD 0 i)) * varB (p (L_v.getD h₁ i))) ≤ 1 := by
    rw [Real.sqrt_le_one]
    have h0 : 0 < p (L_v.getD 0 i) ∧ p (L_v.getD 0 i) < 1 := by
      rw [show L_v.getD 0 i = i by simp [L_v, opVerts]]; exact hp_lt1 i hiJ
    have h1 : 0 < p (L_v.getD h₁ i) ∧ p (L_v.getD h₁ i) < 1 := by
      have : L_v.getD h₁ i = L_v[h₁]'(by omega) := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show h₁ < L_v.length by omega)]
      rw [this]; exact hp_lt1 _ (hmemJ _ (List.getElem_mem _))
    have hv0 : 0 ≤ varB (p (L_v.getD 0 i)) ∧ varB (p (L_v.getD 0 i)) ≤ 1 := by unfold varB; constructor <;> nlinarith
    have hv1 : 0 ≤ varB (p (L_v.getD h₁ i)) ∧ varB (p (L_v.getD h₁ i)) ≤ 1 := by unfold varB; constructor <;> nlinarith
    nlinarith
  have hgArm_nn : 0 ≤ gArm H X par (hcOcc H b J) x := by
    unfold gArm; exact prod_nonneg fun _ _ => Real.sqrt_nonneg _
  calc SCGen.varf H b J i *
        ∏ k ∈ range h₁, SCGen.occf H b ((Γ.take h₁).getD k (∅, i)).1 ((Γ.take h₁).getD k (∅, i)).2
      ≤ SCGen.varf H b J i *
          ((∏ k ∈ range h₁, p (L_v.getD (k + 1) i) / (1 - p (L_v.getD k i))) *
            Real.exp (∑ k ∈ range h₁, _)) :=
        mul_le_mul_of_nonneg_left hprod_le hvar_nn
    _ = (varB (p (L_v.getD 0 i)) * ∏ k ∈ range h₁, p (L_v.getD (k + 1) i) / (1 - p (L_v.getD k i))) *
          Real.exp (∑ k ∈ range h₁, _) := by rw [hvar_eq]; ring
    _ = Real.sqrt (varB (p (L_v.getD 0 i)) * varB (p (L_v.getD h₁ i))) *
          gArm H X par (hcOcc H b J) x * Real.exp (∑ k ∈ range h₁, _) := by rw [hs10, hgArm_eq]
    _ ≤ 1 * gArm H X par (hcOcc H b J) x * Real.exp (∑ k ∈ range h₁, _) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsqrt_le1 hgArm_nn) (Real.exp_pos _).le
    _ = gArm H X par (hcOcc H b J) x * Real.exp (∑ k ∈ range h₁, _) := by ring

/-- Final arm product comparison: expresses `pm_absW Γ_fin` in terms of `gArm y` and the sum of
`|log(occf (R₀ \ D_k) / occf R₀)|` over `k ∈ Ico (h₂ + 1) Γ.length`. -/
private lemma pm_arm_prod_fin {d : ℕ} (hd : 2 ≤ d)
    {b : V → ℝ} (hb0 : ∀ v, 0 ≤ b v) (hb1 : ∀ v, b v ≤ lamc d)
    {J : Finset V} {pmin_val : ℝ} (hpmin_pos : 0 < pmin_val)
    (hlo : ∀ S ⊆ J, ∀ v ∈ S, pmin_val ≤ SCGen.occf H b S v)
    {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder H ord)
    {i y : V} (hiJ : i ∈ J)
    {Γ : List (Finset V × V)} (hdesc : IsDesc ord J i Γ)
    {h₂ : ℕ} (hh₂ : h₂ + 1 < (opVerts i Γ).length)
    (hdy : depth H X y = Γ.length - (h₂ + 1))
    (harm_y : ∀ k (hk : h₂ + 1 + k < (opVerts i Γ).length),
      (opVerts i Γ)[h₂ + 1 + k]'hk = armAt H X par y k) :
    let L_v := opVerts i Γ
    pm_absW H b (Γ.drop (h₂ + 1)) ≤
      (1 / (pmin_val * (1 - pm_pmax d))) * gArm H X par (hcOcc H b J) y *
        Real.exp (∑ k ∈ Ico (h₂ + 1) Γ.length,
          |Real.log (SCGen.occf H b ((J.erase (L_v.getD k i)) \
              ((J.erase (L_v.getD k i)) \ (Γ.getD k (∅, i)).1)) (L_v.getD (k + 1) i) /
            SCGen.occf H b (J.erase (L_v.getD k i)) (L_v.getD (k + 1) i))|) := by
  set L_v := opVerts i Γ
  have hLv_len : L_v.length = Γ.length + 1 := by simp [L_v, opVerts]
  obtain ⟨hnd, hch, hmemJ, hsubΓ, hdelΓ⟩ := pm_isDesc_inv hord Γ J i hiJ hdesc
  set p : V → ℝ := fun v => SCGen.occf H b J v
  have hp_lt1 : ∀ v ∈ J, 0 < p v ∧ p v < 1 := fun v hv =>
    ⟨lt_of_lt_of_le hpmin_pos (hlo J Subset.rfl v hv),
      lt_of_le_of_lt (pm_occf_le_pmax hd hb0 hb1 J v) (pm_pmax_lt_one hd)⟩
  set m := Γ.length - (h₂ + 1)
  have hdrop_len : (Γ.drop (h₂ + 1)).length = m := by rw [List.length_drop]
  rw [pm_absW_eq_prod_range b (∅, i) (Γ.drop (h₂ + 1)), hdrop_len]
  have hfac : ∀ r ∈ range m,
      SCGen.occf H b ((Γ.drop (h₂ + 1)).getD r (∅, i)).1 ((Γ.drop (h₂ + 1)).getD r (∅, i)).2 ≤
        (p (L_v.getD (h₂ + 1 + r + 1) i) / (1 - p (L_v.getD (h₂ + 1 + r) i))) *
          Real.exp |Real.log (SCGen.occf H b ((J.erase (L_v.getD (h₂ + 1 + r) i)) \
              ((J.erase (L_v.getD (h₂ + 1 + r) i)) \ (Γ.getD (h₂ + 1 + r) (∅, i)).1))
              (L_v.getD (h₂ + 1 + r + 1) i) /
            SCGen.occf H b (J.erase (L_v.getD (h₂ + 1 + r) i)) (L_v.getD (h₂ + 1 + r + 1) i))| := by
    intro r hr
    have hr' : r < m := mem_range.1 hr
    set k := h₂ + 1 + r
    have hkΓ : k < Γ.length := by omega
    have hgk : L_v.getD k i = L_v[k]'(by omega) := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show k < L_v.length by omega)]
    have hgk1 : L_v.getD (k + 1) i = L_v[k + 1]'(by omega) := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show k + 1 < L_v.length by omega)]
    have hgΓ : Γ.getD k (∅, i) = Γ[k]'hkΓ := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkΓ]
    have hgdrop : (Γ.drop (h₂ + 1)).getD r (∅, i) = Γ[k]'hkΓ := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show r < (Γ.drop (h₂ + 1)).length by omega),
        List.getElem_drop, k]
    have hsnd : (Γ[k]'hkΓ).2 = L_v[k + 1]'(by omega) := by simp [L_v, opVerts]
    have hsub_R : (Γ[k]'hkΓ).1 ⊆ J.erase (L_v[k]'(by omega)) := (hdelΓ k hkΓ).1
    have hsdiff_eq : (J.erase (L_v.getD k i)) \ ((J.erase (L_v.getD k i)) \ (Γ.getD k (∅, i)).1) =
        (Γ[k]'hkΓ).1 := by rw [hgk, hgΓ]; exact Finset.sdiff_sdiff_eq_self hsub_R
    have hv1_in : L_v[k + 1]'(by omega) ∈ (Γ[k]'hkΓ).1 := by
      rw [← hsnd]; exact (hsubΓ _ (List.getElem_mem _)).1
    have hocc_pos1 : 0 < SCGen.occf H b (Γ[k]'hkΓ).1 (L_v[k + 1]'(by omega)) :=
      lt_of_lt_of_le hpmin_pos (hlo _ (hsub_R.trans (erase_subset _ _)) _ hv1_in)
    have hocc_pos0 : 0 < SCGen.occf H b (J.erase (L_v[k]'(by omega))) (L_v[k + 1]'(by omega)) :=
      lt_of_lt_of_le hpmin_pos (hlo _ (erase_subset _ _) _ (hsub_R hv1_in))
    have hk1_op : k + 1 < (opVerts i Γ).length := by simp [opVerts]; omega
    have hadj : H.Adj (L_v[k]'(by omega)) (L_v[k + 1]'(by omega)) :=
      List.isChain_iff_getElem.1 hch k hk1_op
    have herase_eq : SCGen.occf H b (J.erase (L_v[k]'(by omega))) (L_v[k + 1]'(by omega)) =
        p (L_v[k + 1]'(by omega)) / (1 - p (L_v[k]'(by omega))) :=
      pm_occf_erase_adj b hb0 (hmemJ _ (List.getElem_mem _)) hadj
        (hp_lt1 _ (hmemJ _ (List.getElem_mem _))).2
    rw [hgdrop, hsdiff_eq, hsnd, hgk, hgk1, ← herase_eq]
    have hratio : SCGen.occf H b (Γ[k]'hkΓ).1 (L_v[k + 1]'(by omega)) =
        SCGen.occf H b (J.erase (L_v[k]'(by omega))) (L_v[k + 1]'(by omega)) *
          Real.exp (Real.log (SCGen.occf H b (Γ[k]'hkΓ).1 (L_v[k + 1]'(by omega)) /
            SCGen.occf H b (J.erase (L_v[k]'(by omega))) (L_v[k + 1]'(by omega)))) := by
      rw [Real.exp_log (div_pos hocc_pos1 hocc_pos0)]; field_simp [hocc_pos0.ne']
    conv_lhs => rw [hratio]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (le_abs_self _)) hocc_pos0.le
  have hsum_shift : ∑ r ∈ range m,
        |Real.log (SCGen.occf H b ((J.erase (L_v.getD (h₂ + 1 + r) i)) \
            ((J.erase (L_v.getD (h₂ + 1 + r) i)) \ (Γ.getD (h₂ + 1 + r) (∅, i)).1))
            (L_v.getD (h₂ + 1 + r + 1) i) /
          SCGen.occf H b (J.erase (L_v.getD (h₂ + 1 + r) i)) (L_v.getD (h₂ + 1 + r + 1) i))| =
      ∑ k ∈ Ico (h₂ + 1) Γ.length,
        |Real.log (SCGen.occf H b ((J.erase (L_v.getD k i)) \
            ((J.erase (L_v.getD k i)) \ (Γ.getD k (∅, i)).1)) (L_v.getD (k + 1) i) /
          SCGen.occf H b (J.erase (L_v.getD k i)) (L_v.getD (k + 1) i))| := by
    refine sum_bij (fun r _ => h₂ + 1 + r) (fun r hr => mem_Ico.2 ⟨by omega, by have := mem_range.1 hr; omega⟩)
      (fun _ _ _ _ h => by omega)
      (fun k hk => ⟨k - (h₂ + 1), mem_range.2 (by have := mem_Ico.1 hk; omega), by have := mem_Ico.1 hk; omega⟩)
      (fun _ _ => rfl)
  have hprod_le : ∏ r ∈ range m,
        SCGen.occf H b ((Γ.drop (h₂ + 1)).getD r (∅, i)).1 ((Γ.drop (h₂ + 1)).getD r (∅, i)).2 ≤
      (∏ r ∈ range m, p (L_v.getD (h₂ + 1 + r + 1) i) / (1 - p (L_v.getD (h₂ + 1 + r) i))) *
        Real.exp (∑ k ∈ Ico (h₂ + 1) Γ.length,
          |Real.log (SCGen.occf H b ((J.erase (L_v.getD k i)) \
              ((J.erase (L_v.getD k i)) \ (Γ.getD k (∅, i)).1)) (L_v.getD (k + 1) i) /
            SCGen.occf H b (J.erase (L_v.getD k i)) (L_v.getD (k + 1) i))|) := by
    rw [← hsum_shift, Real.exp_sum, ← prod_mul_distrib]
    exact prod_le_prod₀ (fun r _ => pm_occf_nonneg hb0 _ _) hfac
  have hs10 := pm_s10 m (fun r => p (L_v.getD (h₂ + 1 + r) i)) fun r hr => by
    have hgr : L_v.getD (h₂ + 1 + r) i = L_v[h₂ + 1 + r]'(by omega) := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show h₂ + 1 + r < L_v.length by omega)]
    rw [hgr]; exact hp_lt1 _ (hmemJ _ (List.getElem_mem _))
  have hgArm_eq : ∏ r ∈ range m, kFac (p (L_v.getD (h₂ + 1 + r) i)) (p (L_v.getD (h₂ + 1 + (r + 1)) i)) =
      gArm H X par (hcOcc H b J) y := by
    unfold gArm; rw [hdy]
    refine prod_congr rfl fun r hr => ?_
    have hr' : r < m := mem_range.1 hr
    have hgr : L_v.getD (h₂ + 1 + r) i = armAt H X par y r := by
      simp only [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (show h₂ + 1 + r < L_v.length by omega), Option.getD_some]
      exact harm_y r (by omega)
    have hgr1 : L_v.getD (h₂ + 1 + (r + 1)) i = armAt H X par y (r + 1) := by
      simp only [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (show h₂ + 1 + (r + 1) < L_v.length by omega), Option.getD_some]
      exact harm_y (r + 1) (by omega)
    have hp_hc : ∀ v, p v = hcOcc H b J v := fun v => SCGen.occf_eq_hcOcc b J v
    rw [hgr, hgr1, pm_kFac_eq_kEdge, show p = hcOcc H b J from funext hp_hc]
  have hvy_mem : L_v.getD (h₂ + 1 + 0) i ∈ J := by
    have : L_v.getD (h₂ + 1 + 0) i = L_v[h₂ + 1]'hh₂ := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hh₂]
    rw [this]; exact hmemJ _ (List.getElem_mem _)
  have hvar_ge : pmin_val * (1 - pm_pmax d) ≤ varB (p (L_v.getD (h₂ + 1 + 0) i)) := by
    have hp_lo : pmin_val ≤ p (L_v.getD (h₂ + 1 + 0) i) := hlo J Subset.rfl _ hvy_mem
    have hp_hi : p (L_v.getD (h₂ + 1 + 0) i) ≤ pm_pmax d := pm_occf_le_pmax hd hb0 hb1 J _
    have h1m : 0 < 1 - pm_pmax d := by linarith [pm_pmax_lt_one hd]
    unfold varB; nlinarith
  have hden_pos : 0 < pmin_val * (1 - pm_pmax d) :=
    mul_pos hpmin_pos (by linarith [pm_pmax_lt_one hd])
  have hvar_pos : 0 < varB (p (L_v.getD (h₂ + 1 + 0) i)) := lt_of_lt_of_le hden_pos hvar_ge
  have hsqrt_le1 : Real.sqrt (varB (p (L_v.getD (h₂ + 1 + 0) i)) * varB (p (L_v.getD (h₂ + 1 + m) i))) ≤ 1 := by
    rw [Real.sqrt_le_one]
    have h0 := hp_lt1 _ hvy_mem
    have h1 : 0 < p (L_v.getD (h₂ + 1 + m) i) ∧ p (L_v.getD (h₂ + 1 + m) i) < 1 := by
      have : L_v.getD (h₂ + 1 + m) i = L_v[h₂ + 1 + m]'(by omega) := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show h₂ + 1 + m < L_v.length by omega)]
      rw [this]; exact hp_lt1 _ (hmemJ _ (List.getElem_mem _))
    have hv0 : 0 ≤ varB (p (L_v.getD (h₂ + 1 + 0) i)) ∧ varB (p (L_v.getD (h₂ + 1 + 0) i)) ≤ 1 := by
      unfold varB; constructor <;> nlinarith
    have hv1 : 0 ≤ varB (p (L_v.getD (h₂ + 1 + m) i)) ∧ varB (p (L_v.getD (h₂ + 1 + m) i)) ≤ 1 := by
      unfold varB; constructor <;> nlinarith
    nlinarith
  have hgArm_nn : 0 ≤ gArm H X par (hcOcc H b J) y := by
    unfold gArm; exact prod_nonneg fun _ _ => Real.sqrt_nonneg _
  have hmid_le : ∏ r ∈ range m, p (L_v.getD (h₂ + 1 + r + 1) i) / (1 - p (L_v.getD (h₂ + 1 + r) i)) ≤
      (1 / (pmin_val * (1 - pm_pmax d))) * gArm H X par (hcOcc H b J) y := by
    have heq_idx : ∏ r ∈ range m, p (L_v.getD (h₂ + 1 + r + 1) i) / (1 - p (L_v.getD (h₂ + 1 + r) i)) =
        ∏ r ∈ range m, p (L_v.getD (h₂ + 1 + (r + 1)) i) / (1 - p (L_v.getD (h₂ + 1 + r) i)) :=
      prod_congr rfl fun r _ => by congr 2
    rw [heq_idx]
    have h1 : varB (p (L_v.getD (h₂ + 1 + 0) i)) *
        ∏ r ∈ range m, p (L_v.getD (h₂ + 1 + (r + 1)) i) / (1 - p (L_v.getD (h₂ + 1 + r) i)) ≤
        gArm H X par (hcOcc H b J) y := by
      rw [hs10, hgArm_eq]
      calc Real.sqrt _ * gArm H X par (hcOcc H b J) y
          ≤ 1 * gArm H X par (hcOcc H b J) y := mul_le_mul_of_nonneg_right hsqrt_le1 hgArm_nn
        _ = gArm H X par (hcOcc H b J) y := one_mul _
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hden_pos, mul_comm]
    have hprod_nn : 0 ≤ ∏ r ∈ range m, p (L_v.getD (h₂ + 1 + (r + 1)) i) / (1 - p (L_v.getD (h₂ + 1 + r) i)) :=
      prod_nonneg fun r hr => by
        have hr' : r < m := mem_range.1 hr
        have hgr : L_v.getD (h₂ + 1 + r) i = L_v[h₂ + 1 + r]'(by omega) := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show h₂ + 1 + r < L_v.length by omega)]
        have hgr1 : L_v.getD (h₂ + 1 + (r + 1)) i = L_v[h₂ + 1 + (r + 1)]'(by omega) := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show h₂ + 1 + (r + 1) < L_v.length by omega)]
        rw [hgr, hgr1]
        have h0 := hp_lt1 (L_v[h₂ + 1 + r]'(by omega)) (hmemJ _ (List.getElem_mem _))
        have h1' := hp_lt1 (L_v[h₂ + 1 + (r + 1)]'(by omega)) (hmemJ _ (List.getElem_mem _))
        exact div_nonneg h1'.1.le (by linarith)
    calc (pmin_val * (1 - pm_pmax d)) *
            ∏ r ∈ range m, p (L_v.getD (h₂ + 1 + (r + 1)) i) / (1 - p (L_v.getD (h₂ + 1 + r) i))
        ≤ varB (p (L_v.getD (h₂ + 1 + 0) i)) *
            ∏ r ∈ range m, p (L_v.getD (h₂ + 1 + (r + 1)) i) / (1 - p (L_v.getD (h₂ + 1 + r) i)) :=
          mul_le_mul_of_nonneg_right hvar_ge hprod_nn
      _ ≤ gArm H X par (hcOcc H b J) y := h1
  exact hprod_le.trans (mul_le_mul_of_nonneg_right hmid_le (Real.exp_pos _).le)

open Classical in
/-- Chosen chord partner of `x` (unique when `x ∉ crowdSet L`). -/
private def pm_partner (H : SimpleGraph V) (X : Finset V) (par : V → Option V) (x : V) : V :=
  if h : ∃ x', s(x, x') ∈ chords H X par then h.choose else x

open Classical in
/-- Usable chord endpoints crowded at scale `t` (`proof/sparse.md:235`). -/
private def pm_St (H : SimpleGraph V) (X : Finset V) (par : V → Option V)
    (J Y' : Finset V) (t : ℕ) : Finset V :=
  univ.filter (fun x =>
    ∃ x', s(x, x') ∈ chords H X par ∧ Usable H X par J Y' (x, x') ∧ Crowded H X par t s(x, x'))

open Classical in
/-- The vector `h_t(x) = g_x exp(C₁ α_x)` supported on `pm_St` (`proof/sparse.md:235`). -/
private def pm_ht (H : SimpleGraph V) [DecidableRel H.Adj] (X : Finset V) (par : V → Option V)
    (b : V → ℝ) (J Y' : Finset V) (C₁ δ : ℝ) (t : ℕ) (x : V) : ℝ :=
  if x ∈ pm_St H X par J Y' t then
    gArm H X par (hcOcc H b J) x *
      Real.exp (C₁ * alphaArm H X par δ (wStar H X par J) x (pm_partner H X par x))
  else 0

open Classical in
/-- Bounding `∑ x, h_t(x)^2` by `s9Lhs + (2 / varB (pZero d)) * crowdW t`
(`proof/sparse.md:235–238`). -/
private lemma pm_ht_sq_sum_le {d L t : ℕ} (hd : 2 ≤ d) {a : ℝ} (ha : 0 < a)
    {Y' Y : Finset V} {u : V → ℝ} (hu : LabelsAdm a X Y' Y u) {ω : Finset V}
    {C₁ A δ : ℝ} (hC₁ : 0 ≤ C₁) (hA : 2 * C₁ ≤ A) :
    let J := jSet H (extAct d X u) (crowdSet H X par L) ω
    ∑ x : V, pm_ht H X par (extAct d X u) J Y' C₁ δ t x ^ 2 ≤
      s9Lhs H X d par u Y' Y (crowdSet H X par L) A δ ω +
        (2 / varB (pZero d)) * crowdW H X d par t := by
  dsimp only
  set J := jSet H (extAct d X u) (crowdSet H X par L) ω
  set p := hcOcc H (extAct d X u) J
  set Wstar := wStar H X par J
  set partner := pm_partner H X par
  set S_t := pm_St H X par J Y' t
  set h_t := pm_ht H X par (extAct d X u) J Y' C₁ δ t
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hdinv0 : (0 : ℝ) ≤ (d : ℝ)⁻¹ := inv_nonneg.2 hd_pos.le
  have hdinv1 : (d : ℝ)⁻¹ ≤ 1 := (inv_lt_one_of_one_lt₀ (by exact_mod_cast (show 1 < d by omega))).le
  have hpart_spec : ∀ x ∈ S_t, s(x, partner x) ∈ chords H X par ∧
      Usable H X par J Y' (x, partner x) ∧ Crowded H X par t s(x, partner x) := by
    intro x hx
    obtain ⟨x', hch', hus', hcr'⟩ := (mem_filter.1 hx).2
    have hex : ∃ z, s(x, z) ∈ chords H X par := ⟨x', hch'⟩
    have hch_p : s(x, partner x) ∈ chords H X par := by
      dsimp only [partner, pm_partner]; rw [dif_pos hex]; exact hex.choose_spec
    have hx_notD : x ∉ crowdSet H X par L := (mem_filter.1 hus'.1).2.1
    have he_eq := pm_chord_unique_of_not_crowd hx_notD hch_p hch' (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)
    have hne : x ≠ x' := by
      have hadj := (mem_filter.1 hch').2.1
      rw [SimpleGraph.mem_edgeSet] at hadj; exact hadj.ne
    have hpx : partner x = x' := by
      rcases Sym2.eq_iff.1 he_eq with ⟨_, h2⟩ | ⟨h1, h2⟩
      · exact h2
      · exact absurd h1 hne
    rw [hpx]; exact ⟨hch', hus', hcr'⟩
  have hsum_St : ∑ x : V, h_t x ^ 2 =
      ∑ x ∈ S_t, (gArm H X par p x * Real.exp (C₁ * alphaArm H X par δ Wstar x (partner x))) ^ 2 := by
    rw [← sum_subset (subset_univ S_t) fun x _ hx => by dsimp only [h_t, pm_ht]; rw [if_neg hx, zero_pow two_ne_zero]]
    exact sum_congr rfl fun x hx => by dsimp only [h_t, pm_ht]; rw [if_pos hx]
  rw [hsum_St]
  have hpt : ∀ x ∈ S_t,
      (gArm H X par p x * Real.exp (C₁ * alphaArm H X par δ Wstar x (partner x))) ^ 2 ≤
        s9Term H X d par u p Wstar A δ (x, partner x) +
          (1 / varB (pZero d)) * ((d : ℝ)⁻¹) ^ (2 * edgeDepth H X s(x, partner x)) := by
    intro x hx
    obtain ⟨hch, hus, _⟩ := hpart_spec x hx
    have hα_nn : 0 ≤ alphaArm H X par δ Wstar x (partner x) :=
      sum_nonneg fun _ _ => expDistWt_nonneg H δ _ _
    have hexp_le : Real.exp (C₁ * alphaArm H X par δ Wstar x (partner x)) ^ 2 ≤
        Real.exp (A * alphaArm H X par δ Wstar x (partner x)) := by
      rw [← Real.exp_nat_mul]
      apply Real.exp_le_exp.2; push_cast; nlinarith
    have hcRef_le : cRef d (u (treeRoot H X par x)) ^ 2 ≤ 1 / varB (pZero d) := by
      have hiY' := hus.2.2.2
      exact pm_cRef_sq_le hd ha (hu.1 _ hiY').1 (hu.1 _ hiY').2
    have hdep_le : edgeDepth H X s(x, partner x) ≤ depth H X x := by
      unfold edgeDepth; simp only [Sym2.lift_mk]; exact min_le_left _ _
    have hpow_le : ((d : ℝ)⁻¹) ^ (2 * depth H X x) ≤ ((d : ℝ)⁻¹) ^ (2 * edgeDepth H X s(x, partner x)) :=
      pow_le_pow_of_le_one hdinv0 hdinv1 (by omega)
    have hVp0 := pm_varB_pZero_pos hd
    have htri : gArm H X par p x ^ 2 ≤
        |gArm H X par p x ^ 2 - cRef d (u (treeRoot H X par x)) ^ 2 * ((d : ℝ)⁻¹) ^ (2 * depth H X x)| +
          cRef d (u (treeRoot H X par x)) ^ 2 * ((d : ℝ)⁻¹) ^ (2 * depth H X x) := by
      have := le_abs_self (gArm H X par p x ^ 2 - cRef d (u (treeRoot H X par x)) ^ 2 * ((d : ℝ)⁻¹) ^ (2 * depth H X x))
      linarith
    have hnom : cRef d (u (treeRoot H X par x)) ^ 2 * ((d : ℝ)⁻¹) ^ (2 * depth H X x) ≤
        (1 / varB (pZero d)) * ((d : ℝ)⁻¹) ^ (2 * edgeDepth H X s(x, partner x)) :=
      mul_le_mul hcRef_le hpow_le (pow_nonneg hdinv0 _) (by positivity)
    have hs9_3 : 0 ≤ ((d : ℝ)⁻¹) ^ (2 * depth H X x) *
        (|p x - pZero d| + |p (treeRoot H X par x) - bRef d (u (treeRoot H X par x))|) :=
      mul_nonneg (pow_nonneg hdinv0 _) (add_nonneg (abs_nonneg _) (abs_nonneg _))
    unfold s9Term
    calc (gArm H X par p x * Real.exp (C₁ * alphaArm H X par δ Wstar x (partner x))) ^ 2
        = gArm H X par p x ^ 2 * Real.exp (C₁ * alphaArm H X par δ Wstar x (partner x)) ^ 2 := mul_pow _ _ _
      _ ≤ gArm H X par p x ^ 2 * Real.exp (A * alphaArm H X par δ Wstar x (partner x)) :=
          mul_le_mul_of_nonneg_left hexp_le (sq_nonneg _)
      _ = gArm H X par p x ^ 2 * (Real.exp (A * alphaArm H X par δ Wstar x (partner x)) - 1) +
            gArm H X par p x ^ 2 := by ring
      _ ≤ _ := by linarith
  -- Sum 1: ≤ s9Lhs
  have hsum1 : ∑ x ∈ S_t, s9Term H X d par u p Wstar A δ (x, partner x) ≤
      s9Lhs H X d par u Y' Y (crowdSet H X par L) A δ ω := by
    have hinj : Set.InjOn (fun x => (x, partner x)) (S_t : Set V) := fun _ _ _ _ h => congrArg Prod.fst h
    have hsub : S_t.image (fun x => (x, partner x)) ⊆
        (chordPairs H X par).filter (Usable H X par J Y') := by
      intro xy hxy
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hxy
      obtain ⟨hch, hus, _⟩ := hpart_spec x hx
      exact mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, hch⟩, hus⟩
    have hs9_nn : ∀ xy : V × V, 0 ≤ s9Term H X d par u p Wstar A δ xy := fun xy => by
      unfold s9Term
      have hα_nn : 0 ≤ alphaArm H X par δ Wstar xy.1 xy.2 :=
        sum_nonneg fun _ _ => expDistWt_nonneg H δ _ _
      have hA_nn : 0 ≤ A := by linarith
      have hexp1 : 1 ≤ Real.exp (A * alphaArm H X par δ Wstar xy.1 xy.2) :=
        Real.one_le_exp (mul_nonneg hA_nn hα_nn)
      exact add_nonneg (add_nonneg (abs_nonneg _) (mul_nonneg (sq_nonneg _) (by linarith)))
        (mul_nonneg (pow_nonneg hdinv0 _) (add_nonneg (abs_nonneg _) (abs_nonneg _)))
    have h2_nn : 0 ≤ ∑ xy ∈ (chordPairs H X par).filter (fun xy =>
        ¬ Usable H X par J Y' xy ∧ treeRoot H X par xy.1 ∉ Y \ Y'),
        ((d : ℝ)⁻¹) ^ (2 * depth H X xy.1) :=
      sum_nonneg fun _ _ => pow_nonneg hdinv0 _
    unfold s9Lhs
    calc ∑ x ∈ S_t, s9Term H X d par u p Wstar A δ (x, partner x)
        = ∑ xy ∈ S_t.image (fun x => (x, partner x)), s9Term H X d par u p Wstar A δ xy :=
          (sum_image hinj).symm
      _ ≤ ∑ xy ∈ (chordPairs H X par).filter (Usable H X par J Y'),
            s9Term H X d par u p Wstar A δ xy :=
          sum_le_sum_of_subset_of_nonneg hsub fun xy _ _ => hs9_nn xy
      _ = ∑ xy ∈ (chordPairs H X par).filter (Usable H X par J Y'),
            s9Term H X d par u p Wstar A δ xy := rfl
      _ ≤ _ := by
          have hcong : ∑ xy ∈ (chordPairs H X par).filter (Usable H X par J Y'),
                s9Term H X d par u p Wstar A δ xy =
              ∑ xy ∈ (chordPairs H X par).filter (fun xy => Usable H X par J Y' xy),
                s9Term H X d par u p Wstar A δ xy :=
            sum_congr (by ext xy; simp) fun _ _ => rfl
          linarith [h2_nn]
  -- Sum 2: ≤ (2 / varB (pZero d)) * crowdW t (each chord e = s(a, b) has at most 2 endpoints)
  have hsum2 : ∑ x ∈ S_t, (1 / varB (pZero d)) * ((d : ℝ)⁻¹) ^ (2 * edgeDepth H X s(x, partner x)) ≤
      (2 / varB (pZero d)) * crowdW H X d par t := by
    rw [← mul_sum]
    have hmaps : ∀ x ∈ S_t, s(x, partner x) ∈ chords H X par := fun x hx => (hpart_spec x hx).1
    rw [← sum_fiberwise_of_maps_to hmaps]
    have hfib : ∑ e ∈ chords H X par, ∑ x ∈ S_t.filter (fun x => s(x, partner x) = e),
          ((d : ℝ)⁻¹) ^ (2 * edgeDepth H X s(x, partner x)) ≤ 2 * crowdW H X d par t := by
      unfold crowdW; rw [mul_sum]
      refine sum_le_sum fun e _ => ?_
      set Fe := S_t.filter (fun x => s(x, partner x) = e)
      by_cases hFe : Fe.Nonempty
      · obtain ⟨x₀, hx₀⟩ := hFe
        have hcr : Crowded H X par t e := (mem_filter.1 hx₀).2 ▸ (hpart_spec x₀ (mem_filter.1 hx₀).1).2.2
        rw [if_pos hcr]
        have hval : ∑ x ∈ Fe, ((d : ℝ)⁻¹) ^ (2 * edgeDepth H X s(x, partner x)) =
            (Fe.card : ℝ) * ((d : ℝ)⁻¹) ^ (2 * edgeDepth H X e) := by
          rw [sum_congr rfl fun x hx => by rw [(mem_filter.1 hx).2], sum_const, nsmul_eq_mul]
        rw [hval]
        have hcard2 : Fe.card ≤ 2 := by
          induction e using Sym2.ind with
          | _ a b =>
            have hsub : Fe ⊆ {a, b} := by
              intro x hx
              have heq := (mem_filter.1 hx).2
              have hmem : x ∈ s(a, b) := heq ▸ Sym2.mem_mk_left x (partner x)
              rw [mem_insert, mem_singleton]; exact Sym2.mem_iff.1 hmem
            exact (card_le_card hsub).trans card_le_two
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard2) (pow_nonneg hdinv0 _)
      · rw [Finset.not_nonempty_iff_eq_empty.1 hFe, sum_empty]
        split_ifs <;> [exact mul_nonneg (by norm_num) (pow_nonneg hdinv0 _); exact mul_nonneg (by norm_num) le_rfl]
    have hVp0 := pm_varB_pZero_pos hd
    calc (1 / varB (pZero d)) * ∑ e ∈ chords H X par, ∑ x ∈ S_t.filter (fun x => s(x, partner x) = e),
            ((d : ℝ)⁻¹) ^ (2 * edgeDepth H X s(x, partner x))
        ≤ (1 / varB (pZero d)) * (2 * crowdW H X d par t) :=
          mul_le_mul_of_nonneg_left hfib (by positivity)
      _ = (2 / varB (pZero d)) * crowdW H X d par t := by ring
  calc ∑ x ∈ S_t, (gArm H X par p x * Real.exp (C₁ * alphaArm H X par δ Wstar x (partner x))) ^ 2
      ≤ ∑ x ∈ S_t, (s9Term H X d par u p Wstar A δ (x, partner x) +
          (1 / varB (pZero d)) * ((d : ℝ)⁻¹) ^ (2 * edgeDepth H X s(x, partner x))) := sum_le_sum hpt
    _ = (∑ x ∈ S_t, s9Term H X d par u p Wstar A δ (x, partner x)) +
          ∑ x ∈ S_t, (1 / varB (pZero d)) * ((d : ℝ)⁻¹) ^ (2 * edgeDepth H X s(x, partner x)) :=
        sum_add_distrib
    _ ≤ s9Lhs H X d par u Y' Y (crowdSet H X par L) A δ ω +
          (2 / varB (pZero d)) * crowdW H X d par t := add_le_add hsum1 hsum2

open Classical in
/-- Per-path decomposition and weight bound for a multiple-crossing ordered path
(`proof/sparse.md:232–245`). Extracted from `pe_multi_proof` to keep elaborator work modular. -/
private lemma pm_path_bound {d L R : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, H.degree v ≤ d + 1)
    (hpar : IsBFSForest H X par) {a : ℝ} (ha : 0 < a)
    {Y' Y : Finset V} (hY'Y : Y' ⊆ Y) (hYX : Y ⊆ X)
    (hfar : FarFromD H (crowdSet H X par L) Y') {u : V → ℝ} (hu : LabelsAdm a X Y' Y u)
    {ω : Finset V} {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder H ord)
    {pstar : ℝ} (hpstar2 : 2 < pstar)
    (hpsh : ∀ lam t occ : List (Fin d) → ℝ, SCAng.IsHCRows d (pm_pmax d) lam t occ →
      ∀ S : Finset (List (Fin d)), SCAng.PrefixFree S →
        ∑ γ ∈ S, SCAng.pathW (fun δ i => (d : ℝ)⁻¹ * SCAng.rowW d lam t occ δ i) γ ≤
          (∑ γ ∈ S, ((d : ℝ)⁻¹) ^ γ.length) ^ (1 - pstar⁻¹))
    {c₂ C₂ : ℝ} (hc₂ : 0 < c₂) (hC₂ : 0 ≤ C₂)
    (hs7_2 : ∀ T : Finset V, (∀ v ∈ T, Rooted H X v ∧ v ∉ crowdSet H X par L) →
      ∀ (l : ℕ) (f : V → ℝ), (∀ v, 0 ≤ f v) →
        ∑ x, (∑ y, nbP (SCClkRows.restr H T) d l x y * f y) ^ (2 : ℝ) ≤
          (C₂ * Real.exp (-(c₂ * l))) ^ (2 : ℝ) * ∑ y, f y ^ (2 : ℝ))
    {δ κ : ℝ} (hδ0 : 0 < δ) (hδ_le : δ ≤ c₂ / (2 * (1 - pstar⁻¹)⁻¹ - 1))
    (hLR : 4 * R + 4 < L) (hL1 : 1 ≤ L)
    (hR_bd : 2 * ((2 * am_A0 d / pm_pmin d a) *
      ((C₂ / (1 - Real.exp (-(c₂ / 2)))) ^ (1 - pstar⁻¹) *
        (((d : ℝ) + 2) * Real.exp c₂) ^ ((1 - pstar⁻¹) / 2))) *
      Real.exp (-δ * ((R : ℝ) + 1)) ≤ κ / 2)
    (hL_lin_le : ((2 * am_A0 d / pm_pmin d a) *
      ((4 * ((d : ℝ) + 2)) ^ (1 - pstar⁻¹) * (2 / (1 - ((d : ℝ)⁻¹) ^ (1 - pstar⁻¹)))) +
      ((2 * am_A0 d / pm_pmin d a) *
        ((C₂ / (1 - Real.exp (-(c₂ / 2)))) ^ (1 - pstar⁻¹) *
          (((d : ℝ) + 2) * Real.exp c₂) ^ ((1 - pstar⁻¹) / 2))) * 24 * (d : ℝ) ^ R) /
      (L : ℝ) ≤ κ / 2)
    {i j : V} (hi : i ∈ Y') (hj : j ∈ Y'.erase i)
    {Γ : List (Finset V × V)}
    (hΓ : Γ ∈ SCGen.opaths ord (jSet H (extAct d X u) (crowdSet H X par L) ω) i j)
    (hnc : nChords H X par i Γ ≠ 1) :
    let b := extAct d X u
    let J := jSet H b (crowdSet H X par L) ω
    let inv_b := 1 - pstar⁻¹
    let C_s12 := 2 * am_A0 d / pm_pmin d a
    let C_P := C₂ / (1 - Real.exp (-(c₂ / 2)))
    let C_A := C_P ^ inv_b * (((d : ℝ) + 2) * Real.exp c₂) ^ (inv_b / 2)
    let C_B := (4 * ((d : ℝ) + 2)) ^ inv_b * (2 / (1 - ((d : ℝ)⁻¹) ^ inv_b))
    let C₁ := C_s12 * C_A
    let C_const := C_s12 * C_B + C₁ * (2 * (Real.exp δ / (1 - Real.exp (-δ))) + 12 * (d : ℝ) ^ R)
    let C_ext := (1 / (pm_pmin d a * (1 - pm_pmax d))) * Real.exp C_const
    ∃ (t : ℕ) (x y : V) (st : Finset V × V) (Γ_mid : List (Finset V × V)),
      t ∈ Icc 1 (Fintype.card V) ∧
      x ∈ pm_St H X par J Y' t ∧ y ∈ pm_St H X par J Y' t ∧
      pm_initState H X par ord J x = some st ∧
      (st.2 = x ∧ st.2 ∈ st.1 ∧ st.1 ⊆ J ∧ Rooted H X x) ∧
      Γ_mid ∈ (descList ord t st.1 st.2).filter (fun Γm => decide ((SCGen.opEnd st Γm).2 = y)) ∧
      i = treeRoot H X par x ∧ j = treeRoot H X par y ∧
      Γ = Γ.take (depth H X x) ++ Γ_mid ++ Γ.drop (depth H X x + t) ∧
      (Γ.take (depth H X x)).map Prod.snd =
        (List.range (depth H X x)).map (fun k => armAt H X par x (depth H X x - 1 - k)) ∧
      (Γ.drop (depth H X x + t)).map Prod.snd =
        (List.range (depth H X y)).map (fun k => armAt H X par y (k + 1)) ∧
      SCGen.varf H b J i * pm_absW H b Γ ≤
        C_ext * Real.exp (κ * (t : ℝ)) *
          (pm_ht H X par b J Y' C₁ δ t x * pm_absW H b Γ_mid * pm_ht H X par b J Y' C₁ δ t y) := by
  dsimp only
  set b := extAct d X u
  set D := crowdSet H X par L
  set J := jSet H b D ω
  set p := hcOcc H b J
  set Wstar := wStar H X par J
  set inv_b := 1 - pstar⁻¹
  set pmin_val := pm_pmin d a
  set C_s12 := 2 * am_A0 d / pmin_val
  set C_P := C₂ / (1 - Real.exp (-(c₂ / 2)))
  set C_A := C_P ^ inv_b * (((d : ℝ) + 2) * Real.exp c₂) ^ (inv_b / 2)
  set C_B := (4 * ((d : ℝ) + 2)) ^ inv_b * (2 / (1 - ((d : ℝ)⁻¹) ^ inv_b))
  set C₁ := C_s12 * C_A
  set C_const := C_s12 * C_B + C₁ * (2 * (Real.exp δ / (1 - Real.exp (-δ))) + 12 * (d : ℝ) ^ R)
  set C_ext := (1 / (pmin_val * (1 - pm_pmax d))) * Real.exp C_const
  have hpmin_pos : 0 < pmin_val := pm_pmin_pos hd ha
  have hinv_half : (1 / 2 : ℝ) < inv_b := by
    have : pstar⁻¹ < 1 / 2 := by rw [one_div]; exact inv_strictAnti₀ (by norm_num) hpstar2
    linarith
  have hinv_lt1 : inv_b < 1 := by
    have : 0 < pstar⁻¹ := inv_pos.2 (by linarith)
    linarith
  have hinv_pos : 0 < inv_b := by linarith
  have hC_s12_nn : 0 ≤ C_s12 := by have := cs_A0_pos hd; positivity
  have hC_P0 : 0 ≤ C_P := div_nonneg hC₂ (by linarith [Real.exp_lt_one_iff.2 (show -(c₂ / 2) < 0 by linarith)])
  have hC_A0 : 0 ≤ C_A := mul_nonneg (Real.rpow_nonneg hC_P0 _) (Real.rpow_nonneg (by positivity) _)
  have hC₁_nn : 0 ≤ C₁ := mul_nonneg hC_s12_nn hC_A0
  have hdinv_lt1 : (d : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (show 1 < d by omega))
  have hrb_lt1 : ((d : ℝ)⁻¹) ^ inv_b < 1 := Real.rpow_lt_one (by positivity) hdinv_lt1 hinv_pos
  have hC_B0 : 0 ≤ C_B := mul_nonneg (Real.rpow_nonneg (by positivity) _) (div_nonneg (by norm_num) (by linarith))
  have hb_mem := extAct_mem (X := X) hd ha hu
  have hb0 : ∀ v, 0 ≤ b v := fun v => (hb_mem v).1
  have hb1 : ∀ v, b v ≤ lamc d := fun v => (hb_mem v).2
  have hJ_notD : ∀ v ∈ J, v ∉ D := fun v hv => (mem_filter.1 hv).2.1
  have hlo : ∀ S ⊆ J, ∀ v ∈ S, pmin_val ≤ SCGen.occf H b S v := fun S hSJ v hv =>
    (pm_occf_bounds hd ha hdeg hu hSJ hv).1
  set ord₀ : Finset V → V → List V := fun T v => ((T.erase v).filter (H.Adj v)).toList
  have hord₀ : SCGen.IsSlotOrder H ord₀ := SCGen.isSlotOrder_canon
  have hjY' : j ∈ Y' := (mem_erase.1 hj).2
  have hiJ : i ∈ J := pm_mem_jSet_of_Y' hd ha hY'Y hYX hfar hu hi
  obtain ⟨hdesc, _⟩ := pm_opathsN_mem (J.card + 1) J i j Γ hΓ
  obtain ⟨hnd, hch, hmemJ, hsubΓ, hdelΓ⟩ := pm_isDesc_inv hord Γ J i hiJ hdesc
  obtain ⟨h₁, h₂, hh₁, hh₂, hcard2, hh₁_lt_h₂, hbounds, hh₁_mem, hh₂_mem, ht1, ht_card,
    hspacing, hx_ch, hy_ch, _, hus_x, hus_y, hcr_x, hcr_y, hdx, htrx, harm_x, hdy, htry, harm_y⟩ :=
    pm_cross_decomp hd ha hpar hY'Y hYX hfar hu hord hi hj hΓ hnc
  set L_v := opVerts i Γ
  have hLv_len : L_v.length = Γ.length + 1 := by simp [L_v, opVerts]
  have hLv_len' : (opVerts i Γ).length = Γ.length + 1 := hLv_len
  set x := L_v[h₁]'(by omega)
  set x' := L_v[h₁ + 1]'hh₁
  set y' := L_v[h₂]'(by omega)
  set y := L_v[h₂ + 1]'hh₂
  set t := h₂ + 1 - h₁
  set Γ_init := Γ.take h₁
  set Γ_mid := (Γ.drop h₁).take t
  set Γ_fin := Γ.drop (h₂ + 1)
  have hΓ_split : Γ = Γ_init ++ Γ_mid ++ Γ_fin := by
    have h1 : Γ_init ++ Γ_mid = Γ.take (h₂ + 1) := by
      dsimp only [Γ_init, Γ_mid]
      rw [← List.take_add, show h₁ + t = h₂ + 1 by omega]
    rw [h1, List.take_append_drop]
  have hh₂_ltΓ : h₂ < Γ.length := by have := hh₂; omega
  have hinit_len : Γ_init.length = h₁ := by simp [Γ_init, List.length_take]; omega
  have hmid_len : Γ_mid.length = t := by simp [Γ_mid, List.length_take, List.length_drop]; omega
  have hfin_len : Γ_fin.length = depth H X y := by simp [Γ_fin, List.length_drop]; omega
  have hdesc_split1 : IsDesc ord J i (Γ_init ++ (Γ_mid ++ Γ_fin)) := by
    rwa [← List.append_assoc, ← hΓ_split]
  obtain ⟨hdesc_init, hdesc_rest⟩ := (pm_isDesc_append J i Γ_init (Γ_mid ++ Γ_fin)).1 hdesc_split1
  set st := SCGen.opEnd (J, i) Γ_init
  obtain ⟨hdesc_mid, _⟩ := (pm_isDesc_append st.1 st.2 Γ_mid Γ_fin).1 hdesc_rest
  have hinit_verts : Γ_init.map Prod.snd =
      (List.range (depth H X x)).map (fun k => armAt H X par x (depth H X x - 1 - k)) := by
    apply List.ext_getElem
    · simp [hinit_len, hdx]
    · intro k hk1 hk2
      simp only [List.getElem_map, List.getElem_range]
      have hk' : k < h₁ := by simp [hinit_len] at hk1; exact hk1
      have h1 : (Γ_init[k]'(by omega)).2 = L_v[k + 1]'(by omega) := by
        simp [Γ_init, List.getElem_take, L_v, opVerts]
      rw [h1, harm_x (k + 1) (by omega), hdx]
      congr 1; omega
  have hinit_st : pm_initState H X par ord J x = some st := by
    unfold pm_initState
    dsimp only
    rw [htrx, ← hinit_verts]
    exact pm_follow_of_isDesc hord Γ_init J i hdesc_init
  have hst_good : st.2 = x ∧ st.2 ∈ st.1 ∧ st.1 ⊆ J ∧ Rooted H X x := by
    have hrx : Rooted H X x := (a7_unus_chordPair (mem_filter.2 ⟨mem_univ (x, x'), hx_ch⟩)).2.1
    cases hh₁0 : h₁ with
    | zero =>
      have hΓ0 : Γ_init = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hst_eq : st = (J, i) := by dsimp only [st]; rw [hΓ0]; rfl
      have hxi : x = i := by
        have h0 : L_v[0]'(by omega) = i := by simp [L_v, opVerts]
        have hx0 : x = L_v[0]'(by omega) := by dsimp only [x]; congr 1
        exact hx0.trans h0
      rw [hst_eq]; exact ⟨hxi.symm, hiJ, Subset.rfl, hrx⟩
    | succ h₁' =>
      have hgl : Γ_init.getLast? = some (Γ_init[h₁']'(by omega)) := by
        rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]; congr 2; omega
      have hst_eq : st = Γ_init[h₁']'(by omega) := by
        dsimp only [st, SCGen.opEnd]; rw [hgl]; rfl
      have hmem_Γ : st ∈ Γ := by
        rw [hst_eq]; dsimp only [Γ_init]; rw [List.getElem_take]; exact List.getElem_mem _
      have hst2_eq : st.2 = x := by
        rw [hst_eq]; dsimp only [Γ_init]; rw [List.getElem_take]
        have h1 : (Γ[h₁']'(by omega)).2 = L_v[h₁' + 1]'(by omega) := by simp [L_v, opVerts]
        rw [h1]; dsimp only [x]; congr 1; exact hh₁0.symm
      exact ⟨hst2_eq, (hsubΓ st hmem_Γ).1, (hsubΓ st hmem_Γ).2.trans (erase_subset _ _), hrx⟩
  have hmid_end : (SCGen.opEnd st Γ_mid).2 = y := by
    have hgl : Γ_mid.getLast? = some (Γ_mid[t - 1]'(by omega)) := by
      rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]; congr 2; omega
    dsimp only [SCGen.opEnd]; rw [hgl]; simp only [Option.getD_some]
    dsimp only [Γ_mid]; rw [List.getElem_take, List.getElem_drop]
    have h1 : (Γ[h₁ + (t - 1)]'(by omega)).2 = L_v[h₁ + (t - 1) + 1]'(by omega) := by simp [L_v, opVerts]
    rw [h1]; dsimp only [y]; congr 1; omega
  have hmid_mem : Γ_mid ∈ (descList ord t st.1 st.2).filter (fun Γm => decide ((SCGen.opEnd st Γm).2 = y)) :=
    List.mem_filter.2 ⟨(pm_mem_descList t st.1 st.2 Γ_mid).2 ⟨hdesc_mid, hmid_len⟩, by simp [hmid_end]⟩
  have hx_St : x ∈ pm_St H X par J Y' t := mem_filter.2 ⟨mem_univ _, x', hx_ch, hus_x, hcr_x⟩
  have hy_ch' : s(y, y') ∈ chords H X par := by rwa [Sym2.eq_swap]
  have hcr_y' : Crowded H X par t s(y, y') := by rwa [Sym2.eq_swap]
  have hy_St : y ∈ pm_St H X par J Y' t := mem_filter.2 ⟨mem_univ _, y', hy_ch', hus_y, hcr_y'⟩
  have hpx : pm_partner H X par x = x' := by
    have hex : ∃ z, s(x, z) ∈ chords H X par := ⟨x', hx_ch⟩
    have hch_p : s(x, pm_partner H X par x) ∈ chords H X par := by
      unfold pm_partner; rw [dif_pos hex]; exact hex.choose_spec
    have he_eq := pm_chord_unique_of_not_crowd (hJ_notD x hus_x.1) hch_p hx_ch
      (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)
    have hne : x ≠ x' := by
      have hadj := (mem_filter.1 hx_ch).2.1; rw [SimpleGraph.mem_edgeSet] at hadj; exact hadj.ne
    rcases Sym2.eq_iff.1 he_eq with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact h2
    · exact absurd h1 hne
  have hpy : pm_partner H X par y = y' := by
    have hex : ∃ z, s(y, z) ∈ chords H X par := ⟨y', hy_ch'⟩
    have hch_p : s(y, pm_partner H X par y) ∈ chords H X par := by
      unfold pm_partner; rw [dif_pos hex]; exact hex.choose_spec
    have he_eq := pm_chord_unique_of_not_crowd (hJ_notD y hus_y.1) hch_p hy_ch'
      (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)
    have hne : y ≠ y' := by
      have hadj := (mem_filter.1 hy_ch').2.1; rw [SimpleGraph.mem_edgeSet] at hadj; exact hadj.ne
    rcases Sym2.eq_iff.1 he_eq with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact h2
    · exact absurd h1 hne
  set K_init := range h₁
  set K_fin := Ico (h₂ + 1) Γ.length
  set K_idx := K_init ∪ K_fin
  have hK_disj : Disjoint K_init K_fin := by
    rw [Finset.disjoint_left]; intro k hk1 hk2
    have := mem_range.1 hk1; have := (mem_Ico.1 hk2).1; omega
  have hK_lt : ∀ k ∈ K_idx, k < Γ.length := fun k hk => by
    rcases mem_union.1 hk with h | h
    · have := mem_range.1 h; omega
    · exact (mem_Ico.1 h).2
  let logTerm : ℕ → ℝ := fun k =>
    |Real.log (SCGen.occf H b ((J.erase (L_v.getD k i)) \
        ((J.erase (L_v.getD k i)) \ (Γ.getD k (∅, i)).1)) (L_v.getD (k + 1) i) /
      SCGen.occf H b (J.erase (L_v.getD k i)) (L_v.getD (k + 1) i))|
  let classATerm : ℕ → ℝ := fun k =>
    (∑ σ ∈ (pm_s12Stop ord₀ d (J.erase (L_v.getD k i))
        ((J.erase (L_v.getD k i)) \ (Γ.getD k (∅, i)).1) (L_v.getD (k + 1) i)).filter
        (fun σ => ∃ u ∈ pm_opWalk ord₀ (J.erase (L_v.getD k i), L_v.getD (k + 1) i) σ, u ∈ Wstar),
      ((d : ℝ)⁻¹) ^ σ.length) ^ inv_b
  let classBTerm : ℕ → ℝ := fun k =>
    (∑ σ ∈ (pm_s12Stop ord₀ d (J.erase (L_v.getD k i))
        ((J.erase (L_v.getD k i)) \ (Γ.getD k (∅, i)).1) (L_v.getD (k + 1) i)).filter
        (fun σ => ∀ u ∈ pm_opWalk ord₀ (J.erase (L_v.getD k i), L_v.getD (k + 1) i) σ, u ∉ Wstar),
      ((d : ℝ)⁻¹) ^ σ.length) ^ inv_b
  have hlog_le : ∀ k ∈ K_idx, logTerm k ≤ C_s12 * (classATerm k + classBTerm k) := by
    intro k hk
    have hkΓ : k < Γ.length := hK_lt k hk
    have hgk : L_v.getD k i = L_v[k]'(by omega) := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show k < L_v.length by omega)]
    have hgk1 : L_v.getD (k + 1) i = L_v[k + 1]'(by omega) := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show k + 1 < L_v.length by omega)]
    have hgΓ : Γ.getD k (∅, i) = Γ[k]'hkΓ := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkΓ]
    set R₀ := J.erase (L_v.getD k i)
    set D_k := R₀ \ (Γ.getD k (∅, i)).1
    set v_cur := L_v.getD (k + 1) i
    have hsub_R : (Γ.getD k (∅, i)).1 ⊆ R₀ := by
      dsimp only [R₀]; rw [hgk, hgΓ]; exact (hdelΓ k hkΓ).1
    have hsdiff_eq : R₀ \ D_k = (Γ.getD k (∅, i)).1 := Finset.sdiff_sdiff_eq_self hsub_R
    have hv_in_Γk : v_cur ∈ (Γ.getD k (∅, i)).1 := by
      have h2 : (Γ[k]'hkΓ).2 = v_cur := by rw [hgk1]; simp [L_v, opVerts]
      rw [hgΓ, ← h2]; exact (hsubΓ _ (List.getElem_mem _)).1
    have hv_sdiff : v_cur ∈ R₀ \ D_k := hsdiff_eq ▸ hv_in_Γk
    have hroot_le : (ord₀ R₀ v_cur).length ≤ d := by
      have hadj : H.Adj (L_v.getD k i) v_cur := by
        rw [hgk, hgk1]; exact List.isChain_iff_getElem.1 hch k (by omega)
      have hnot : L_v.getD k i ∉ R₀ := notMem_erase _ _
      rw [← List.toFinset_card_of_nodup (hord₀ R₀ v_cur).1]
      have hs : (ord₀ R₀ v_cur).toFinset ⊆ (H.neighborFinset v_cur).erase (L_v.getD k i) := by
        intro w hw
        rw [List.mem_toFinset, (hord₀ R₀ v_cur).2 w] at hw
        exact mem_erase.2 ⟨fun h => hnot (h ▸ hw.1), (H.mem_neighborFinset _ _).2 hw.2.2⟩
      have hc := card_le_card hs
      rw [card_erase_of_mem ((H.mem_neighborFinset _ _).2 hadj.symm),
        H.card_neighborFinset_eq_degree] at hc
      have := hdeg v_cur; omega
    have hlo0 : pmin_val ≤ SCGen.occf H b R₀ v_cur :=
      hlo R₀ (erase_subset _ _) v_cur (hsub_R hv_in_Γk)
    have hlo1 : pmin_val ≤ SCGen.occf H b (R₀ \ D_k) v_cur :=
      hlo (R₀ \ D_k) (sdiff_subset.trans (erase_subset _ _)) v_cur hv_sdiff
    have hs12 := pm_s12_split hd hdeg hb0 hb1 (by linarith : 1 ≤ pstar) hpsh hv_sdiff hord₀ hroot_le
      hpmin_pos hlo0 hlo1 (fun σ => ∃ u ∈ pm_opWalk ord₀ (R₀, v_cur) σ, u ∈ Wstar)
    have hnot_eq : (pm_s12Stop ord₀ d R₀ D_k v_cur).filter
        (fun σ => ¬ ∃ u ∈ pm_opWalk ord₀ (R₀, v_cur) σ, u ∈ Wstar) =
        (pm_s12Stop ord₀ d R₀ D_k v_cur).filter
          (fun σ => ∀ u ∈ pm_opWalk ord₀ (R₀, v_cur) σ, u ∉ Wstar) := by
      ext σ; simp only [mem_filter, not_exists, not_and]
    rw [hnot_eq] at hs12
    dsimp only [logTerm, classATerm, classBTerm, C_s12, inv_b]
    refine hs12.trans_eq ?_
    congr 1; congr 1; congr 1; refine sum_congr ?_ (fun _ _ => rfl); ext σ; simp only [mem_filter]; rfl
  have hB_init : ∑ k ∈ K_init, classBTerm k = 0 := by
    refine sum_eq_zero fun k hk => ?_
    have hk' : k < h₁ := mem_range.1 hk
    have hno_ch : ∀ m < h₁, m ∉ pm_chordIdxs H X par i Γ := fun m hm hmem => by
      have := (hbounds m hmem).1; omega
    have hempty := pm_s11_classB_init (d := d) hpar hord hord₀ hiJ (hYX (hY'Y hi)) hdesc (by omega) hno_ch hk'
    have hgk : L_v.getD k i = L_v[k]'(by omega) := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show k < L_v.length by omega)]
    have hgk1 : L_v.getD (k + 1) i = L_v[k + 1]'(by omega) := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show k + 1 < L_v.length by omega)]
    have hgΓ : Γ.getD k (∅, i) = Γ[k]'(by omega) := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show k < Γ.length by omega)]
    dsimp only [classBTerm]
    rw [hgk, hgk1, hgΓ]
    have heq : (pm_s12Stop ord₀ d (J.erase (L_v[k]'(by omega)))
          (J.erase (L_v[k]'(by omega)) \ (Γ[k]'(by omega)).1) (L_v[k + 1]'(by omega))).filter
          (fun σ => ∀ u ∈ pm_opWalk ord₀ (J.erase (L_v[k]'(by omega)), L_v[k + 1]'(by omega)) σ,
            u ∉ Wstar) = ∅ := by
      convert hempty using 1
    rw [heq, sum_empty, Real.zero_rpow hinv_pos.ne']
  have hB_fin : ∑ k ∈ K_fin, classBTerm k ≤ C_B * ((pm_chordIdxs H X par i Γ).card : ℝ) := by
    convert pm_s11_classB_fin hd hdeg hpar hord hord₀ hiJ (hYX (hY'Y hi)) (hYX (hY'Y hjY')) hdesc hh₂
      (fun h hh => (hbounds h hh).2) hh₂_mem rfl hdy htry harm_y hinv_pos hinv_lt1.le using 1
  have hA_tot : ∑ k ∈ K_idx, classATerm k ≤ C_A * ∑ u ∈ L_v.toFinset, expDistWt H δ u Wstar := by
    convert pm_s11_classA hd hdeg hpar hc₂ hC₂ hs7_2 hord hord₀ hJ_notD
      hiJ (hYX (hY'Y hi)) hdesc hinv_half hinv_lt1 hδ0 hδ_le K_idx hK_lt using 1
  set midL := (L_v.drop h₁).take (t + 1)
  have hmidL_len : midL.length = t + 1 := by simp [midL, List.length_take, List.length_drop]; omega
  have hmidL_nd : midL.Nodup :=
    List.Nodup.sublist (List.take_sublist _ _) (List.Nodup.sublist (List.drop_sublist _ _) hnd)
  have hmidL_ch : midL.IsChain H.Adj := (hch.drop h₁).take (t + 1)
  have hLv_cov : L_v.toFinset ⊆ armSet H X par x ∪ midL.toFinset ∪ armSet H X par y := by
    intro v hv
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.1 hv)
    have hidx' : idx < Γ.length + 1 := by omega
    rw [mem_union, mem_union]
    by_cases h1 : idx ≤ h₁
    · left; left
      rw [harm_x idx h1]; exact mem_image.2 ⟨h₁ - idx, mem_range.2 (by omega), rfl⟩
    · by_cases h2 : idx ≤ h₂ + 1
      · left; right; rw [List.mem_toFinset]
        have hsub_idx : idx - h₁ < midL.length := by omega
        have hget : midL[idx - h₁]'hsub_idx = L_v[idx]'hidx := by
          dsimp only [midL]; rw [List.getElem_take, List.getElem_drop]; congr 1; omega
        rw [← hget]; exact List.getElem_mem hsub_idx
      · right
        have hget := harm_y (idx - (h₂ + 1)) (by omega)
        have hidx_eq : h₂ + 1 + (idx - (h₂ + 1)) = idx := by omega
        simp only [hidx_eq] at hget
        rw [hget]; exact mem_image.2 ⟨idx - (h₂ + 1), mem_range.2 (by omega), rfl⟩
  have hsum_Lv : ∑ u ∈ L_v.toFinset, expDistWt H δ u Wstar ≤
      (alphaArm H X par δ Wstar x x' + Real.exp δ / (1 - Real.exp (-δ))) +
      (6 * (d : ℝ) ^ R * (2 + 4 * (t : ℝ) / (L : ℝ)) + ((t : ℝ) + 1) * Real.exp (-δ * ((R : ℝ) + 1))) +
      (alphaArm H X par δ Wstar y y' + Real.exp δ / (1 - Real.exp (-δ))) := by
    have h1 := pm_arm_own_chord_le hpar hx_ch hδ0 (Wstar := Wstar)
    have h2 := pm_mid_spacing_le hd hdeg hJ_notD hLR hδ0 hmidL_len hmidL_nd hmidL_ch
    have h3 := pm_arm_own_chord_le hpar hy_ch' hδ0 (Wstar := Wstar)
    have hu1 : ∀ A B : Finset V,
        ∑ u ∈ A ∪ B, expDistWt H δ u Wstar ≤
          (∑ u ∈ A, expDistWt H δ u Wstar) + ∑ u ∈ B, expDistWt H δ u Wstar := fun A B => by
      rw [← sdiff_union_self_eq_union, sum_union disjoint_sdiff_self_left]
      exact add_le_add (sum_le_sum_of_subset_of_nonneg sdiff_subset fun _ _ _ =>
        expDistWt_nonneg H δ _ _) le_rfl
    have hsplit : ∑ u ∈ L_v.toFinset, expDistWt H δ u Wstar ≤
        (∑ u ∈ armSet H X par x, expDistWt H δ u Wstar) +
        (∑ u ∈ midL.toFinset, expDistWt H δ u Wstar) +
        (∑ u ∈ armSet H X par y, expDistWt H δ u Wstar) :=
      (sum_le_sum_of_subset_of_nonneg hLv_cov fun _ _ _ => expDistWt_nonneg H δ _ _).trans
        ((hu1 _ _).trans (add_le_add (hu1 _ _) le_rfl))
    linarith only [hsplit, h1, h2, h3]
  have hkstar_le : ((pm_chordIdxs H X par i Γ).card : ℝ) ≤ 1 + (t : ℝ) / (L : ℝ) := by
    have hLpos : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
    have h1 : ((pm_chordIdxs H X par i Γ).card - 1) * L ≤ t := by
      have h2 : ((pm_chordIdxs H X par i Γ).card - 1) * L ≤
          ((pm_chordIdxs H X par i Γ).card - 1) * (L + 2) := Nat.mul_le_mul_left _ (by omega)
      omega
    have h1r : (((pm_chordIdxs H X par i Γ).card : ℝ) - 1) * (L : ℝ) ≤ (t : ℝ) := by
      have hcast : (((pm_chordIdxs H X par i Γ).card - 1 : ℕ) : ℝ) * (L : ℝ) ≤ (t : ℝ) := by
        exact_mod_cast h1
      rwa [Nat.cast_sub (by omega : 1 ≤ (pm_chordIdxs H X par i Γ).card), Nat.cast_one] at hcast
    rw [← sub_le_iff_le_add', le_div_iff₀ hLpos]; exact h1r
  have hexp_tot : ∑ k ∈ K_idx, logTerm k ≤
      C_const + κ * (t : ℝ) + C₁ * alphaArm H X par δ Wstar x x' + C₁ * alphaArm H X par δ Wstar y y' := by
    have hsum_K : ∑ k ∈ K_idx, logTerm k ≤
        C_s12 * (∑ k ∈ K_idx, classATerm k) + C_s12 * (∑ k ∈ K_idx, classBTerm k) := by
      calc ∑ k ∈ K_idx, logTerm k
          ≤ ∑ k ∈ K_idx, C_s12 * (classATerm k + classBTerm k) := sum_le_sum hlog_le
        _ = C_s12 * ∑ k ∈ K_idx, (classATerm k + classBTerm k) := (mul_sum _ _ _).symm
        _ = C_s12 * (∑ k ∈ K_idx, classATerm k) + C_s12 * (∑ k ∈ K_idx, classBTerm k) := by
            rw [sum_add_distrib, mul_add]
    have hB_tot : ∑ k ∈ K_idx, classBTerm k ≤ C_B * (1 + (t : ℝ) / (L : ℝ)) := by
      rw [sum_union hK_disj, hB_init, zero_add]
      exact hB_fin.trans (mul_le_mul_of_nonneg_left hkstar_le hC_B0)
    have ht_ge1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht1
    have ht1_le : ((t : ℝ) + 1) * Real.exp (-δ * ((R : ℝ) + 1)) ≤
        2 * (t : ℝ) * Real.exp (-δ * ((R : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_right (by linarith only [ht_ge1]) (Real.exp_pos _).le
    have hlin_t : ((C_s12 * C_B + C₁ * 24 * (d : ℝ) ^ R) / (L : ℝ) +
        2 * C₁ * Real.exp (-δ * ((R : ℝ) + 1))) * (t : ℝ) ≤ κ * (t : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith only [hL_lin_le, hR_bd]) (by linarith only [ht_ge1])
    have hA_comb : C_s12 * (∑ k ∈ K_idx, classATerm k) ≤
        C₁ * (alphaArm H X par δ Wstar x x' + alphaArm H X par δ Wstar y y' +
          2 * (Real.exp δ / (1 - Real.exp (-δ))) + 12 * (d : ℝ) ^ R +
          24 * (d : ℝ) ^ R * ((t : ℝ) / (L : ℝ)) +
          2 * (t : ℝ) * Real.exp (-δ * ((R : ℝ) + 1))) := by
      have h1 : C_s12 * (∑ k ∈ K_idx, classATerm k) ≤
          C₁ * ∑ u ∈ L_v.toFinset, expDistWt H δ u Wstar := by
        dsimp only [C₁]; rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hA_tot hC_s12_nn
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ hC₁_nn)
      have hmid_alg : 6 * (d : ℝ) ^ R * (2 + 4 * (t : ℝ) / (L : ℝ)) =
          12 * (d : ℝ) ^ R + 24 * (d : ℝ) ^ R * ((t : ℝ) / (L : ℝ)) := by ring
      linarith only [hsum_Lv, ht1_le, hmid_alg]
    have hB_comb : C_s12 * (∑ k ∈ K_idx, classBTerm k) ≤
        C_s12 * C_B + C_s12 * C_B * ((t : ℝ) / (L : ℝ)) := by
      calc C_s12 * ∑ k ∈ K_idx, classBTerm k
          ≤ C_s12 * (C_B * (1 + (t : ℝ) / (L : ℝ))) := mul_le_mul_of_nonneg_left hB_tot hC_s12_nn
        _ = C_s12 * C_B + C_s12 * C_B * ((t : ℝ) / (L : ℝ)) := by ring
    calc ∑ k ∈ K_idx, logTerm k
        ≤ C_s12 * (∑ k ∈ K_idx, classATerm k) + C_s12 * (∑ k ∈ K_idx, classBTerm k) := hsum_K
      _ ≤ C₁ * (alphaArm H X par δ Wstar x x' + alphaArm H X par δ Wstar y y' +
            2 * (Real.exp δ / (1 - Real.exp (-δ))) + 12 * (d : ℝ) ^ R +
            24 * (d : ℝ) ^ R * ((t : ℝ) / (L : ℝ)) +
            2 * (t : ℝ) * Real.exp (-δ * ((R : ℝ) + 1))) +
          (C_s12 * C_B + C_s12 * C_B * ((t : ℝ) / (L : ℝ))) := add_le_add hA_comb hB_comb
      _ = C_const + ((C_s12 * C_B + C₁ * 24 * (d : ℝ) ^ R) / (L : ℝ) +
            2 * C₁ * Real.exp (-δ * ((R : ℝ) + 1))) * (t : ℝ) +
          C₁ * alphaArm H X par δ Wstar x x' + C₁ * alphaArm H X par δ Wstar y y' := by
            dsimp only [C_const]; ring
      _ ≤ C_const + κ * (t : ℝ) + C₁ * alphaArm H X par δ Wstar x x' +
            C₁ * alphaArm H X par δ Wstar y y' := by linarith only [hlin_t]
  have hprod_init := pm_arm_prod_init hd hb0 hb1 hpmin_pos hlo hord hiJ hdesc (by omega) hdx harm_x
  have hprod_fin := pm_arm_prod_fin hd hb0 hb1 hpmin_pos hlo hord hiJ hdesc hh₂ hdy harm_y
  have hW_split : pm_absW H b Γ = pm_absW H b Γ_init * pm_absW H b Γ_mid * pm_absW H b Γ_fin := by
    conv_lhs => rw [hΓ_split]
    rw [pm_absW_append, pm_absW_append]
  have hmid_nn : 0 ≤ pm_absW H b Γ_mid := pm_absW_nonneg hb0 Γ_mid
  have hfin_nn : 0 ≤ pm_absW H b Γ_fin := pm_absW_nonneg hb0 Γ_fin
  have hg_nn : ∀ v, 0 ≤ gArm H X par p v := fun v => by
    unfold gArm; exact prod_nonneg fun _ _ => Real.sqrt_nonneg _
  have hbound_final : SCGen.varf H b J i * pm_absW H b Γ ≤
      C_ext * Real.exp (κ * (t : ℝ)) *
        (pm_ht H X par b J Y' C₁ δ t x * pm_absW H b Γ_mid * pm_ht H X par b J Y' C₁ δ t y) := by
    have hhtx : pm_ht H X par b J Y' C₁ δ t x =
        gArm H X par p x * Real.exp (C₁ * alphaArm H X par δ Wstar x x') := by
      unfold pm_ht; rw [if_pos hx_St, hpx]
    have hhty : pm_ht H X par b J Y' C₁ δ t y =
        gArm H X par p y * Real.exp (C₁ * alphaArm H X par δ Wstar y y') := by
      unfold pm_ht; rw [if_pos hy_St, hpy]
    rw [hW_split, hhtx, hhty]
    have h1 : SCGen.varf H b J i * (pm_absW H b Γ_init * pm_absW H b Γ_mid * pm_absW H b Γ_fin) =
        (SCGen.varf H b J i * pm_absW H b Γ_init) * pm_absW H b Γ_fin * pm_absW H b Γ_mid := by ring
    rw [h1]
    have h2 : (SCGen.varf H b J i * pm_absW H b Γ_init) * pm_absW H b Γ_fin ≤
        (gArm H X par p x * Real.exp (∑ k ∈ K_init, logTerm k)) *
          ((1 / (pmin_val * (1 - pm_pmax d))) * gArm H X par p y * Real.exp (∑ k ∈ K_fin, logTerm k)) :=
      mul_le_mul hprod_init hprod_fin hfin_nn (mul_nonneg (hg_nn x) (Real.exp_pos _).le)
    have h3 : Real.exp (∑ k ∈ K_init, logTerm k) * Real.exp (∑ k ∈ K_fin, logTerm k) ≤
        Real.exp C_const * Real.exp (κ * (t : ℝ)) *
          Real.exp (C₁ * alphaArm H X par δ Wstar x x') * Real.exp (C₁ * alphaArm H X par δ Wstar y y') := by
      rw [← Real.exp_add, ← sum_union hK_disj, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.2 hexp_tot
    have hden_pos : 0 < 1 / (pmin_val * (1 - pm_pmax d)) := by
      have : 0 < 1 - pm_pmax d := by linarith [pm_pmax_lt_one hd]
      positivity
    calc (SCGen.varf H b J i * pm_absW H b Γ_init) * pm_absW H b Γ_fin * pm_absW H b Γ_mid
        ≤ (gArm H X par p x * Real.exp (∑ k ∈ K_init, logTerm k)) *
            ((1 / (pmin_val * (1 - pm_pmax d))) * gArm H X par p y * Real.exp (∑ k ∈ K_fin, logTerm k)) *
            pm_absW H b Γ_mid := mul_le_mul_of_nonneg_right h2 hmid_nn
      _ = (1 / (pmin_val * (1 - pm_pmax d))) * gArm H X par p x * gArm H X par p y * pm_absW H b Γ_mid *
            (Real.exp (∑ k ∈ K_init, logTerm k) * Real.exp (∑ k ∈ K_fin, logTerm k)) := by ring
      _ ≤ (1 / (pmin_val * (1 - pm_pmax d))) * gArm H X par p x * gArm H X par p y * pm_absW H b Γ_mid *
            (Real.exp C_const * Real.exp (κ * (t : ℝ)) *
              Real.exp (C₁ * alphaArm H X par δ Wstar x x') *
              Real.exp (C₁ * alphaArm H X par δ Wstar y y')) :=
          mul_le_mul_of_nonneg_left h3 (mul_nonneg (mul_nonneg (mul_nonneg hden_pos.le (hg_nn x)) (hg_nn y)) hmid_nn)
      _ = C_ext * Real.exp (κ * (t : ℝ)) *
            ((gArm H X par p x * Real.exp (C₁ * alphaArm H X par δ Wstar x x')) *
              pm_absW H b Γ_mid *
              (gArm H X par p y * Real.exp (C₁ * alphaArm H X par δ Wstar y y'))) := by
          dsimp only [C_ext]; ring
  have hfin_verts : Γ_fin.map Prod.snd =
      (List.range (depth H X y)).map (fun k => armAt H X par y (k + 1)) := by
    apply List.ext_getElem
    · simp [hfin_len]
    · intro k hk1 hk2
      simp only [List.getElem_map, List.getElem_range]
      have hk' : k < Γ_fin.length := by simp at hk1; exact hk1
      have hk_lv : h₂ + 1 + (k + 1) < (opVerts i Γ).length := by
        have hk'' : k < Γ.length - (h₂ + 1) := by rw [← hdy, ← hfin_len]; exact hk'
        rw [hLv_len']; omega
      have h1 : (Γ_fin[k]'hk').2 = L_v[h₂ + 1 + (k + 1)]'hk_lv := by
        have hidx : h₂ + 1 + (k + 1) = (h₂ + 1 + k) + 1 := by omega
        dsimp only [Γ_fin, L_v, opVerts]
        rw [List.getElem_drop]
        simp only [hidx, List.getElem_cons_succ, List.getElem_map]
      rw [h1, harm_y (k + 1) hk_lv]
  exact ⟨t, x, y, st, Γ_mid, mem_Icc.2 ⟨ht1, ht_card⟩, hx_St, hy_St, hinit_st, hst_good, hmid_mem,
    htrx.symm, htry.symm, by rw [hdx, show h₁ + t = h₂ + 1 by omega]; exact hΓ_split,
    by dsimp only [Γ_init] at hinit_verts; rw [hdx] at hinit_verts ⊢; exact hinit_verts,
    by rw [hdx, show h₁ + t = h₂ + 1 by omega]; exact hfin_verts,
    hbound_final⟩

private structure PmDecomp (W : Type*) where
  t : ℕ
  x : W
  y : W
  st : Finset W × W
  mid : List (Finset W × W)

open Classical in
private lemma pm_step2_bound {b : V → ℝ} (hb0 : ∀ v, 0 ≤ b v)
    {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder H ord) {J : Finset V}
    {C_ext κ : ℝ} (hC_ext_nn : 0 ≤ C_ext)
    {h_t : ℕ → V → ℝ} (hht_nn : ∀ t x, 0 ≤ h_t t x)
    (AllP : Finset (V × V × List (Finset V × V)))
    (hAllP_desc : ∀ tri ∈ AllP, IsDesc ord J tri.1 tri.2.2)
    (hpath : ∀ tri ∈ AllP, ∃ d : PmDecomp V,
      d.t ∈ Icc 1 (Fintype.card V) ∧
      pm_initState H X par ord J d.x = some d.st ∧
      (d.st.2 = d.x ∧ d.st.2 ∈ d.st.1 ∧ d.st.1 ⊆ J ∧ Rooted H X d.x) ∧
      d.mid ∈ (descList ord d.t d.st.1 d.st.2).filter (fun Γm => decide ((SCGen.opEnd d.st Γm).2 = d.y)) ∧
      tri.1 = treeRoot H X par d.x ∧ tri.2.1 = treeRoot H X par d.y ∧
      tri.2.2 = tri.2.2.take (depth H X d.x) ++ d.mid ++ tri.2.2.drop (depth H X d.x + d.t) ∧
      (tri.2.2.take (depth H X d.x)).map Prod.snd =
        (List.range (depth H X d.x)).map (fun k => armAt H X par d.x (depth H X d.x - 1 - k)) ∧
      (tri.2.2.drop (depth H X d.x + d.t)).map Prod.snd =
        (List.range (depth H X d.y)).map (fun k => armAt H X par d.y (k + 1)) ∧
      SCGen.varf H b J tri.1 * pm_absW H b tri.2.2 ≤
        C_ext * Real.exp (κ * (d.t : ℝ)) * (h_t d.t d.x * pm_absW H b d.mid * h_t d.t d.y)) :
    ∑ tri ∈ AllP, SCGen.varf H b J tri.1 * pm_absW H b tri.2.2 ≤
      C_ext * ∑ t ∈ Icc 1 (Fintype.card V), Real.exp (κ * (t : ℝ)) *
        ∑ x : V, ∑ y : V, h_t t x * pm_Mmat H X par b ord J t x y * h_t t y := by
  let keyOf : (V × V × List (Finset V × V)) → ℕ × V × V := fun tri =>
    if h : tri ∈ AllP then
      let d := (hpath tri h).choose
      (d.t, d.x, d.y)
    else (1, tri.1, tri.2.1)
  have hkey_maps : ∀ tri ∈ AllP, keyOf tri ∈ Icc 1 (Fintype.card V) ×ˢ ((univ : Finset V) ×ˢ univ) := by
    intro tri htri
    dsimp only [keyOf]; rw [dif_pos htri]
    exact mem_product.2 ⟨(hpath tri htri).choose_spec.1, mem_product.2 ⟨mem_univ _, mem_univ _⟩⟩
  rw [← sum_fiberwise_of_maps_to hkey_maps]
  calc ∑ txy ∈ Icc 1 (Fintype.card V) ×ˢ ((univ : Finset V) ×ˢ (univ : Finset V)),
          ∑ tri ∈ AllP.filter (fun tri => keyOf tri = txy),
            SCGen.varf H b J tri.1 * pm_absW H b tri.2.2
      ≤ ∑ txy ∈ Icc 1 (Fintype.card V) ×ˢ ((univ : Finset V) ×ˢ (univ : Finset V)),
          C_ext * Real.exp (κ * (txy.1 : ℝ)) *
            (h_t txy.1 txy.2.1 * pm_Mmat H X par b ord J txy.1 txy.2.1 txy.2.2 * h_t txy.1 txy.2.2) := by
        refine sum_le_sum fun txy _ => ?_
        set F := AllP.filter (fun tri => keyOf tri = txy)
        by_cases hFne : F.Nonempty
        · obtain ⟨tri₀, htri₀⟩ := hFne
          have htri₀A := (mem_filter.1 htri₀).1
          have htri₀k : keyOf tri₀ = txy := (mem_filter.1 htri₀).2
          set d₀ := (hpath tri₀ htri₀A).choose
          obtain ⟨_, hinit₀, hgood₀, _, _, _, _, _, _, _⟩ := (hpath tri₀ htri₀A).choose_spec
          have hkey₀ : (d₀.t, d₀.x, d₀.y) = txy := by
            dsimp only [keyOf] at htri₀k; rw [dif_pos htri₀A] at htri₀k; exact htri₀k
          have hx₀ : d₀.x = txy.2.1 := congrArg (fun p => p.2.1) hkey₀
          let toMid : (V × V × List (Finset V × V)) → List (Finset V × V) := fun tri =>
            if h : tri ∈ AllP then (hpath tri h).choose.mid else []
          have hinj_mid : Set.InjOn toMid (F : Set (V × V × List (Finset V × V))) := by
            intro tri₁ h₁ tri₂ h₂ hmeq
            have h1A := (mem_filter.1 h₁).1; have h1k : keyOf tri₁ = txy := (mem_filter.1 h₁).2
            have h2A := (mem_filter.1 h₂).1; have h2k : keyOf tri₂ = txy := (mem_filter.1 h₂).2
            dsimp only [toMid] at hmeq; rw [dif_pos h1A, dif_pos h2A] at hmeq
            set d₁ := (hpath tri₁ h1A).choose
            set d₂ := (hpath tri₂ h2A).choose
            obtain ⟨_, _, _, _, hi1, hj1, hsp1, hvi1, hvf1, _⟩ := (hpath tri₁ h1A).choose_spec
            obtain ⟨_, _, _, _, hi2, hj2, hsp2, hvi2, hvf2, _⟩ := (hpath tri₂ h2A).choose_spec
            have hk1 : (d₁.t, d₁.x, d₁.y) = txy := by dsimp only [keyOf] at h1k; rw [dif_pos h1A] at h1k; exact h1k
            have hk2 : (d₂.t, d₂.x, d₂.y) = txy := by dsimp only [keyOf] at h2k; rw [dif_pos h2A] at h2k; exact h2k
            have ht12 : d₁.t = d₂.t := (congrArg Prod.fst hk1).trans (congrArg Prod.fst hk2).symm
            have hx12 : d₁.x = d₂.x := (congrArg (fun p => p.2.1) hk1).trans (congrArg (fun p => p.2.1) hk2).symm
            have hy12 : d₁.y = d₂.y := (congrArg (fun p => p.2.2) hk1).trans (congrArg (fun p => p.2.2) hk2).symm
            have hi12 : tri₁.1 = tri₂.1 := hi1.trans (by rw [hx12]; exact hi2.symm)
            have hj12 : tri₁.2.1 = tri₂.2.1 := hj1.trans (by rw [hy12]; exact hj2.symm)
            have hd1 := hAllP_desc tri₁ h1A
            have hd2 := hAllP_desc tri₂ h2A
            rw [← hi12] at hd2
            rw [← hx12, ← ht12] at hsp2
            have hhd1 : IsDesc ord J tri₁.1
                (tri₁.2.2.take (depth H X d₁.x) ++ (d₁.mid ++ tri₁.2.2.drop (depth H X d₁.x + d₁.t))) := by
              rwa [← List.append_assoc, ← hsp1]
            have hhd2 : IsDesc ord J tri₁.1
                (tri₂.2.2.take (depth H X d₁.x) ++ (d₂.mid ++ tri₂.2.2.drop (depth H X d₁.x + d₁.t))) := by
              rwa [← List.append_assoc, ← hsp2]
            obtain ⟨hdi1, _⟩ := (pm_isDesc_append J tri₁.1 _ _).1 hhd1
            obtain ⟨hdi2, _⟩ := (pm_isDesc_append J tri₁.1 _ _).1 hhd2
            have hinit_eq : tri₁.2.2.take (depth H X d₁.x) = tri₂.2.2.take (depth H X d₁.x) := by
              refine pm_isDesc_unique_of_verts hord J tri₁.1 _ _ hdi1 hdi2 ?_
              rw [← hx12] at hvi2
              exact hvi1.trans hvi2.symm
            have hend_mid_eq : SCGen.opEnd (J, tri₁.1) (tri₁.2.2.take (depth H X d₁.x) ++ d₁.mid) =
                SCGen.opEnd (J, tri₁.1) (tri₂.2.2.take (depth H X d₁.x) ++ d₂.mid) := by
              rw [hinit_eq, hmeq]
            have hfin1 : IsDesc ord (SCGen.opEnd (J, tri₁.1) (tri₁.2.2.take (depth H X d₁.x) ++ d₁.mid)).1
                (SCGen.opEnd (J, tri₁.1) (tri₁.2.2.take (depth H X d₁.x) ++ d₁.mid)).2
                (tri₁.2.2.drop (depth H X d₁.x + d₁.t)) :=
              ((pm_isDesc_append J tri₁.1 (tri₁.2.2.take (depth H X d₁.x) ++ d₁.mid)
                (tri₁.2.2.drop (depth H X d₁.x + d₁.t))).1 (by rwa [← hsp1])).2
            have hfin2 : IsDesc ord (SCGen.opEnd (J, tri₁.1) (tri₁.2.2.take (depth H X d₁.x) ++ d₁.mid)).1
                (SCGen.opEnd (J, tri₁.1) (tri₁.2.2.take (depth H X d₁.x) ++ d₁.mid)).2
                (tri₂.2.2.drop (depth H X d₁.x + d₁.t)) := by
              rw [hend_mid_eq]
              exact ((pm_isDesc_append J tri₁.1 (tri₂.2.2.take (depth H X d₁.x) ++ d₂.mid)
                (tri₂.2.2.drop (depth H X d₁.x + d₁.t))).1 (by rwa [← hsp2])).2
            have hfin_eq : tri₁.2.2.drop (depth H X d₁.x + d₁.t) = tri₂.2.2.drop (depth H X d₁.x + d₁.t) := by
              refine pm_isDesc_unique_of_verts hord _ _ _ _ hfin1 hfin2 ?_
              rw [← hx12, ← ht12, ← hy12] at hvf2
              exact hvf1.trans hvf2.symm
            have hΓ12 : tri₁.2.2 = tri₂.2.2 := by
              rw [hsp1, hsp2, hinit_eq, hmeq, hfin_eq]
            rcases tri₁ with ⟨a₁, b₁, c₁⟩; rcases tri₂ with ⟨a₂, b₂, c₂⟩
            dsimp only at hi12 hj12 hΓ12; subst hi12; subst hj12; subst hΓ12; rfl
          set candL := (descList ord txy.1 d₀.st.1 d₀.st.2).filter
            (fun Γm => decide ((SCGen.opEnd d₀.st Γm).2 = txy.2.2))
          have hM_eq : pm_Mmat H X par b ord J txy.1 txy.2.1 txy.2.2 = (candL.map (pm_absW H b)).sum := by
            unfold pm_Mmat
            have hinit_x : pm_initState H X par ord J txy.2.1 = some d₀.st := by rwa [← hx₀]
            have hgood_x : d₀.st.2 = txy.2.1 ∧ d₀.st.2 ∈ d₀.st.1 ∧ d₀.st.1 ⊆ J ∧ Rooted H X txy.2.1 := by
              rwa [← hx₀]
            rw [hinit_x]; dsimp only; rw [if_pos hgood_x]
          have hcand_nd : candL.Nodup := (pm_descList_nodup hord txy.1 d₀.st.1 d₀.st.2).filter _
          have hsub_mid : F.image toMid ⊆ candL.toFinset := by
            intro Γm hΓm
            obtain ⟨tri, htriF, rfl⟩ := mem_image.1 hΓm
            have htriA := (mem_filter.1 htriF).1
            have htrik : keyOf tri = txy := (mem_filter.1 htriF).2
            dsimp only [toMid]; rw [dif_pos htriA]
            set d_t := (hpath tri htriA).choose
            obtain ⟨_, hinit, _, hmid, _, _, _, _, _, _⟩ := (hpath tri htriA).choose_spec
            have hk : (d_t.t, d_t.x, d_t.y) = txy := by
              dsimp only [keyOf] at htrik; rw [dif_pos htriA] at htrik; exact htrik
            have ht' : d_t.t = txy.1 := congrArg Prod.fst hk
            have hx' : d_t.x = txy.2.1 := congrArg (fun p => p.2.1) hk
            have hy' : d_t.y = txy.2.2 := congrArg (fun p => p.2.2) hk
            have hst_eq : d_t.st = d₀.st := by
              rw [hx', ← hx₀] at hinit
              exact Option.some.inj (hinit.symm.trans hinit₀)
            rw [List.mem_toFinset]
            rwa [ht', hy', hst_eq] at hmid
          have hterm_F : ∀ tri ∈ F, SCGen.varf H b J tri.1 * pm_absW H b tri.2.2 ≤
              C_ext * Real.exp (κ * (txy.1 : ℝ)) *
                (h_t txy.1 txy.2.1 * pm_absW H b (toMid tri) * h_t txy.1 txy.2.2) := by
            intro tri htriF
            have htriA := (mem_filter.1 htriF).1
            have htrik : keyOf tri = txy := (mem_filter.1 htriF).2
            dsimp only [toMid]; rw [dif_pos htriA]
            set d_t := (hpath tri htriA).choose
            obtain ⟨_, _, _, _, _, _, _, _, _, hbd⟩ := (hpath tri htriA).choose_spec
            have hk : (d_t.t, d_t.x, d_t.y) = txy := by
              dsimp only [keyOf] at htrik; rw [dif_pos htriA] at htrik; exact htrik
            have ht' : d_t.t = txy.1 := congrArg Prod.fst hk
            have hx' : d_t.x = txy.2.1 := congrArg (fun p => p.2.1) hk
            have hy' : d_t.y = txy.2.2 := congrArg (fun p => p.2.2) hk
            rwa [ht', hx', hy'] at hbd
          calc ∑ tri ∈ F, SCGen.varf H b J tri.1 * pm_absW H b tri.2.2
              ≤ ∑ tri ∈ F, C_ext * Real.exp (κ * (txy.1 : ℝ)) *
                  (h_t txy.1 txy.2.1 * pm_absW H b (toMid tri) * h_t txy.1 txy.2.2) := sum_le_sum hterm_F
            _ = ∑ Γm ∈ F.image toMid, C_ext * Real.exp (κ * (txy.1 : ℝ)) *
                  (h_t txy.1 txy.2.1 * pm_absW H b Γm * h_t txy.1 txy.2.2) :=
                (sum_image (f := fun Γm => C_ext * Real.exp (κ * (txy.1 : ℝ)) *
                  (h_t txy.1 txy.2.1 * pm_absW H b Γm * h_t txy.1 txy.2.2)) hinj_mid).symm
            _ ≤ ∑ Γm ∈ candL.toFinset, C_ext * Real.exp (κ * (txy.1 : ℝ)) *
                  (h_t txy.1 txy.2.1 * pm_absW H b Γm * h_t txy.1 txy.2.2) :=
                sum_le_sum_of_subset_of_nonneg hsub_mid fun Γm _ _ =>
                  mul_nonneg (mul_nonneg hC_ext_nn (Real.exp_pos _).le)
                    (mul_nonneg (mul_nonneg (hht_nn _ _) (pm_absW_nonneg hb0 Γm)) (hht_nn _ _))
            _ = C_ext * Real.exp (κ * (txy.1 : ℝ)) *
                  (h_t txy.1 txy.2.1 * (∑ Γm ∈ candL.toFinset, pm_absW H b Γm) * h_t txy.1 txy.2.2) := by
                rw [mul_sum, sum_mul, mul_sum]
            _ = C_ext * Real.exp (κ * (txy.1 : ℝ)) *
                  (h_t txy.1 txy.2.1 * pm_Mmat H X par b ord J txy.1 txy.2.1 txy.2.2 * h_t txy.1 txy.2.2) := by
                rw [hM_eq, ← List.sum_toFinset _ hcand_nd]
        · rw [Finset.not_nonempty_iff_eq_empty.1 hFne, sum_empty]
          exact mul_nonneg (mul_nonneg hC_ext_nn (Real.exp_pos _).le)
            (mul_nonneg (mul_nonneg (hht_nn _ _) (pm_Mmat_nonneg hb0 ord J _ _ _)) (hht_nn _ _))
    _ = C_ext * ∑ t ∈ Icc 1 (Fintype.card V), Real.exp (κ * (t : ℝ)) *
          ∑ x : V, ∑ y : V, h_t t x * pm_Mmat H X par b ord J t x y * h_t t y := by
        rw [sum_product, mul_sum]
        refine sum_congr rfl fun t _ => ?_
        rw [sum_product, ← mul_assoc, mul_sum]
        refine sum_congr rfl fun x _ => ?_
        rw [mul_sum]

/-- **[PE-MULTI] (`pe_multi_proof`)** (`SCSparseDefsPlan.lean:137`, `proof/sparse.md` §§4–5):
proves `PEMultiStmt d` from `S7Stmt d`. -/
theorem pe_multi_proof {d : ℕ} (hd : 2 ≤ d) (H_s7_nb : S7Stmt d) : PEMultiStmt d := by
  -- Extract one common exponent p_* > 2 serving both (S12) PSH and (S14) stopped moment
  obtain ⟨pstar, _, hpstar2, _, _, _, _, hstopped_all, hpsh_all, _⟩ :=
    SCAng.c5t_common hd (pm_pmax_nonneg hd) (pm_pmax_lt_one hd)
  have hstopped : ∀ lam t occ : List (Fin d) → ℝ, SCAng.IsHCRows d (pm_pmax d) lam t occ →
      ∀ S : Finset (List (Fin d)), SCAng.PrefixFree S →
        ∑ σ ∈ S, ((d : ℝ)⁻¹) ^ σ.length * SCAng.pathW (SCAng.rowW d lam t occ) σ ^ pstar ≤ 1 :=
    hstopped_all pstar (by linarith) le_rfl
  have hpsh : ∀ lam t occ : List (Fin d) → ℝ, SCAng.IsHCRows d (pm_pmax d) lam t occ →
      ∀ S : Finset (List (Fin d)), SCAng.PrefixFree S →
        ∑ γ ∈ S, SCAng.pathW (fun δ i => (d : ℝ)⁻¹ * SCAng.rowW d lam t occ δ i) γ ≤
          (∑ γ ∈ S, ((d : ℝ)⁻¹) ^ γ.length) ^ (1 - pstar⁻¹) :=
    hpsh_all pstar (by linarith) le_rfl
  set inv_b := 1 - pstar⁻¹
  set b_exp := inv_b⁻¹
  have hinv_half : (1 / 2 : ℝ) < inv_b := by
    have : pstar⁻¹ < 1 / 2 := by rw [one_div]; exact inv_strictAnti₀ (by norm_num) hpstar2
    linarith
  have hinv_lt1 : inv_b < 1 := by
    have : 0 < pstar⁻¹ := inv_pos.2 (by linarith)
    linarith
  have hinv_pos : 0 < inv_b := by linarith
  have hb_gt1 : 1 < b_exp := one_lt_inv_iff₀.2 ⟨hinv_pos, hinv_lt1⟩
  have h2b1_pos : 0 < 2 * b_exp - 1 := by linarith
  -- Extract (S7) at q = 2 (for (S11) Class A) and at q = 2 * inv_b > 1 (for (S14))
  obtain ⟨L₂, c₂, C₂, hc₂, hC₂, hs7_2⟩ := H_s7_nb 2 (by norm_num)
  obtain ⟨L_q, c_q, C_q, hc_q, hC_q, hs7_q⟩ := H_s7_nb (2 * inv_b) (by linarith)
  set c_star := c_q * inv_b
  have hc_star : 0 < c_star := mul_pos hc_q hinv_pos
  set κ := c_star / 2
  have hκ : 0 < κ := by positivity
  set C_P := C₂ / (1 - Real.exp (-(c₂ / 2)))
  have hC_P0 : 0 ≤ C_P := div_nonneg hC₂ (by linarith [Real.exp_lt_one_iff.2 (show -(c₂ / 2) < 0 by linarith)])
  set C_A := C_P ^ inv_b * (((d : ℝ) + 2) * Real.exp c₂) ^ (inv_b / 2)
  have hC_A0 : 0 ≤ C_A := mul_nonneg (Real.rpow_nonneg hC_P0 _) (Real.rpow_nonneg (by positivity) _)
  set C_B := (4 * ((d : ℝ) + 2)) ^ inv_b * (2 / (1 - ((d : ℝ)⁻¹) ^ inv_b))
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hdinv_lt1 : (d : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (show 1 < d by omega))
  have hrb_lt1 : ((d : ℝ)⁻¹) ^ inv_b < 1 := Real.rpow_lt_one (by positivity) hdinv_lt1 hinv_pos
  have hC_B0 : 0 ≤ C_B := mul_nonneg (Real.rpow_nonneg (by positivity) _) (div_nonneg (by norm_num) (by linarith))
  set C_14 := ((d : ℝ) + 1) * C_q ^ inv_b
  have hC_14_nn : 0 ≤ C_14 := mul_nonneg (by positivity) (Real.rpow_nonneg hC_q _)
  -- Begin PEMultiStmt d quantifiers
  intro a ha
  set pmin_val := pm_pmin d a
  have hpmin_pos : 0 < pmin_val := pm_pmin_pos hd ha
  set C_s12 := 2 * am_A0 d / pmin_val
  have hC_s12_nn : 0 ≤ C_s12 := by have := cs_A0_pos hd; positivity
  set C₁ := C_s12 * C_A
  have hC₁_nn : 0 ≤ C₁ := mul_nonneg hC_s12_nn hC_A0
  refine ⟨2 * C₁ + 1, c₂ / (2 * b_exp - 1), by positivity, div_pos hc₂ h2b1_pos, ?_⟩
  intro A δ hA hδ0 hδ_le
  refine ⟨κ, hκ, ?_⟩
  -- Choose R so that 2 * C₁ * exp(-δ * (R + 1)) ≤ c_star / 4
  obtain ⟨R, hR⟩ := exists_nat_gt (Real.log (8 * C₁ / c_star + 1) / δ)
  have hR_bd : 2 * C₁ * Real.exp (-δ * ((R : ℝ) + 1)) ≤ c_star / 4 := by
    have hlog_lt : Real.log (8 * C₁ / c_star + 1) < δ * ((R : ℝ) + 1) := by
      have h1 : Real.log (8 * C₁ / c_star + 1) < (R : ℝ) * δ := (div_lt_iff₀ hδ0).1 hR
      linarith
    have hexp_pos_arg : 0 < 8 * C₁ / c_star + 1 := by positivity
    have h2 : 8 * C₁ / c_star + 1 < Real.exp (δ * ((R : ℝ) + 1)) := by
      rw [← Real.exp_log hexp_pos_arg]; exact Real.exp_lt_exp.2 hlog_lt
    have h3 : Real.exp (-δ * ((R : ℝ) + 1)) ≤ 1 / (8 * C₁ / c_star + 1) := by
      rw [show -δ * ((R : ℝ) + 1) = -(δ * ((R : ℝ) + 1)) by ring, Real.exp_neg, one_div]
      exact inv_anti₀ hexp_pos_arg h2.le
    calc 2 * C₁ * Real.exp (-δ * ((R : ℝ) + 1))
        ≤ 2 * C₁ * (1 / (8 * C₁ / c_star + 1)) := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ ≤ c_star / 4 := by
          rw [mul_one_div, div_le_div_iff₀ hexp_pos_arg (by norm_num)]
          have : 8 * C₁ / c_star * c_star = 8 * C₁ := div_mul_cancel₀ _ hc_star.ne'
          nlinarith
  -- Choose L₀ large enough for S7, spacing 4*R + 4 < L, and linear t-coefficient ≤ c_star / 4
  obtain ⟨L_lin, hL_lin⟩ := exists_nat_gt ((C_s12 * C_B + C₁ * 24 * (d : ℝ) ^ R) / (c_star / 4))
  set L₀ := max (max L₂ L_q) (max (4 * R + 5) (max 1 L_lin))
  refine ⟨L₀, fun L hL => ?_⟩
  have hL₂ : L₂ ≤ L := (le_max_left _ _).trans ((le_max_left _ _).trans hL)
  have hLq : L_q ≤ L := (le_max_right _ _).trans ((le_max_left _ _).trans hL)
  have hLR : 4 * R + 4 < L := by
    have : 4 * R + 5 ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans hL); omega
  have hL1 : 1 ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hL))
  have hL_lin_le : (C_s12 * C_B + C₁ * 24 * (d : ℝ) ^ R) / (L : ℝ) ≤ c_star / 4 := by
    have hLpos : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
    have hLL : (L_lin : ℝ) ≤ (L : ℝ) := by
      exact_mod_cast ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hL)))
    rw [div_le_iff₀ hLpos]
    have h1 := (div_lt_iff₀ (show (0 : ℝ) < c_star / 4 by positivity)).1 hL_lin
    nlinarith [show (0 : ℝ) < c_star / 4 by positivity]
  -- Define final constant C
  set C_const := C_s12 * C_B + C₁ * (2 * (Real.exp δ / (1 - Real.exp (-δ))) + 12 * (d : ℝ) ^ R)
  set C_ext := (1 / (pmin_val * (1 - pm_pmax d))) * Real.exp C_const
  have hC_ext_nn : 0 ≤ C_ext := by
    have : 0 < 1 - pm_pmax d := by linarith [pm_pmax_lt_one hd]
    positivity
  set C_geom := 1 / (1 - Real.exp (-κ))
  have hC_geom_nn : 0 ≤ C_geom :=
    div_nonneg zero_le_one (by linarith [Real.exp_lt_one_iff.2 (show -κ < 0 by linarith)])
  set C_tot := (1 / a + 1) ^ 2 * C_ext * C_14 * max C_geom (2 / varB (pZero d))
  have hC_tot_nn : 0 ≤ C_tot :=
    mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) hC_ext_nn) hC_14_nn)
      (le_trans hC_geom_nn (le_max_left _ _))
  refine ⟨C_tot, hC_tot_nn, ?_⟩
  intro V _ _ H _ X par hdeg hpar Y' Y hY'Y hYX hfar u hu ω ord hord
  classical
  set D := crowdSet H X par L
  set b := extAct d X u
  set J := jSet H b D ω
  set p := hcOcc H b J
  set Wstar := wStar H X par J
  have hb_mem := extAct_mem (X := X) hd ha hu
  have hb0 : ∀ v, 0 ≤ b v := fun v => (hb_mem v).1
  have hb1 : ∀ v, b v ≤ lamc d := fun v => (hb_mem v).2
  have hJ_notD : ∀ v ∈ J, v ∉ D := fun v hv => (mem_filter.1 hv).2.1
  have hlo : ∀ S ⊆ J, ∀ v ∈ S, pmin_val ≤ SCGen.occf H b S v := fun S hSJ v hv =>
    (pm_occf_bounds hd ha hdeg hu hSJ hv).1
  have hact_eq : actLab X d u Y' (cl u) = fun v => (b v : ℂ) :=
    pm_actLab_cl_u (hY'Y.trans hYX) u
  -- Define canonical slot order ord₀ for (S12) / (S11)
  set ord₀ : Finset V → V → List V := fun T v => ((T.erase v).filter (H.Adj v)).toList
  have hord₀ : SCGen.IsSlotOrder H ord₀ := SCGen.isSlotOrder_canon
  -- Define partner, S_t, h_t for each t
  set partner := pm_partner H X par
  set S_t := pm_St H X par J Y'
  set h_t := pm_ht H X par b J Y' C₁ δ
  have hht_nn : ∀ t x, 0 ≤ h_t t x := fun t x => by
    dsimp only [h_t, pm_ht]; split_ifs
    · exact mul_nonneg (by unfold gArm; exact prod_nonneg fun _ _ => Real.sqrt_nonneg _) (Real.exp_pos _).le
    · exact le_rfl
  -- Step 1: Bound ∑ i ∈ Y', ∑ j ∈ Y'.erase i, ‖covMulti ...‖ by (1/a + 1)^2 * ∑ (i, j, Γ) ∈ AllP, varf * absW
  set AllP : Finset (V × V × List (Finset V × V)) :=
    Y'.biUnion (fun i => (Y'.erase i).biUnion (fun j =>
      ((SCGen.opaths ord J i j).filter (fun Γ => decide (nChords H X par i Γ ≠ 1))).toFinset.image
        (fun Γ => (i, j, Γ))))
  have hstep1 : ∑ i ∈ Y', ∑ j ∈ Y'.erase i,
        ‖covMulti H X d par (actLab X d u Y' (cl u)) ord J (cl u) i j‖ ≤
      (1 / a + 1) ^ 2 * ∑ tri ∈ AllP, SCGen.varf H b J tri.1 * pm_absW H b tri.2.2 := by
    have hinner_bd : ∀ i ∈ Y', ∀ j ∈ Y'.erase i,
        ‖covMulti H X d par (actLab X d u Y' (cl u)) ord J (cl u) i j‖ ≤
          (1 / a + 1) ^ 2 * ∑ Γ ∈ ((SCGen.opaths ord J i j).filter
            (fun Γ => decide (nChords H X par i Γ ≠ 1))).toFinset,
            SCGen.varf H b J i * pm_absW H b Γ := by
      intro i hi j hj
      have hjY' : j ∈ Y' := (mem_erase.1 hj).2
      unfold covMulti
      rw [hact_eq, pm_varf_ofReal]
      unfold cl
      rw [pm_kappaC_ofReal, pm_kappaC_ofReal]
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hki : |pm_kappaR d (u i)| ≤ 1 / a + 1 := pm_abs_kappaR_le hd ha (hu.1 i hi).1 (hu.1 i hi).2
      have hkj : |pm_kappaR d (u j)| ≤ 1 / a + 1 := pm_abs_kappaR_le hd ha (hu.1 j hjY').1 (hu.1 j hjY').2
      have hvar_nn : 0 ≤ SCGen.varf H b J i := by
        unfold SCGen.varf
        have hlo_i := pm_occf_nonneg (G := H) hb0 J i
        have hhi_i := (pm_occf_le_pmax (G := H) hd hb0 hb1 J i).trans (pm_pmax_lt_one hd).le
        exact mul_nonneg hlo_i (sub_nonneg.2 hhi_i)
      have hlist_tri : ∀ L : List (List (Finset V × V)),
          ‖(L.map (SCGen.opathW H (fun v => (b v : ℂ)))).sum‖ ≤ (L.map (pm_absW H b)).sum := by
        intro L
        induction L with
        | nil => simp
        | cons Γ L ih =>
          simp only [List.map_cons, List.sum_cons]
          exact (norm_add_le _ _).trans (add_le_add (le_of_eq (pm_norm_opathW_eq_absW hb0 Γ)) ih)
      have hnd_op : ((SCGen.opaths ord J i j).filter (fun Γ => decide (nChords H X par i Γ ≠ 1))).Nodup :=
        (pm_opathsN_nodup hord _ J i j).filter _
      have hsum_list : (((SCGen.opaths ord J i j).filter
            (fun Γ => decide (nChords H X par i Γ ≠ 1))).map (pm_absW H b)).sum =
          ∑ Γ ∈ ((SCGen.opaths ord J i j).filter
            (fun Γ => decide (nChords H X par i Γ ≠ 1))).toFinset, pm_absW H b Γ :=
        (List.sum_toFinset _ hnd_op).symm
      have hsum_nn : 0 ≤ ∑ Γ ∈ ((SCGen.opaths ord J i j).filter
            (fun Γ => decide (nChords H X par i Γ ≠ 1))).toFinset, pm_absW H b Γ :=
        sum_nonneg fun Γ _ => pm_absW_nonneg hb0 Γ
      have hfilt_eq : (SCGen.opaths ord J i j).filter (fun Γ => nChords H X par i Γ ≠ 1) =
          (SCGen.opaths ord J i j).filter (fun Γ => decide (nChords H X par i Γ ≠ 1)) := rfl
      rw [hfilt_eq, ← mul_sum, abs_of_nonneg hvar_nn]
      calc |pm_kappaR d (u i)| * |pm_kappaR d (u j)| * SCGen.varf H b J i *
              ‖(((SCGen.opaths ord J i j).filter (fun Γ => decide (nChords H X par i Γ ≠ 1))).map
                (SCGen.opathW H (fun v => (b v : ℂ)))).sum‖
          ≤ ((1 / a + 1) * (1 / a + 1)) * SCGen.varf H b J i *
              ∑ Γ ∈ ((SCGen.opaths ord J i j).filter
                (fun Γ => decide (nChords H X par i Γ ≠ 1))).toFinset, pm_absW H b Γ := by
            have hk_prod : |pm_kappaR d (u i)| * |pm_kappaR d (u j)| ≤ (1 / a + 1) * (1 / a + 1) :=
              mul_le_mul hki hkj (abs_nonneg _) (by positivity)
            have h1 := mul_le_mul_of_nonneg_right hk_prod hvar_nn
            exact mul_le_mul h1 ((hlist_tri _).trans_eq hsum_list) (norm_nonneg _)
              (mul_nonneg (by positivity) hvar_nn)
        _ = (1 / a + 1) ^ 2 * (SCGen.varf H b J i * _) := by ring
    have hAllP_eq : ∑ i ∈ Y', ∑ j ∈ Y'.erase i,
          ∑ Γ ∈ ((SCGen.opaths ord J i j).filter
            (fun Γ => decide (nChords H X par i Γ ≠ 1))).toFinset,
            SCGen.varf H b J i * pm_absW H b Γ =
        ∑ tri ∈ AllP, SCGen.varf H b J tri.1 * pm_absW H b tri.2.2 := by
      dsimp only [AllP]
      rw [sum_biUnion]
      · refine sum_congr rfl fun i _ => ?_
        rw [sum_biUnion]
        · refine sum_congr rfl fun j _ => ?_
          rw [sum_image]
          intro _ _ _ _ h; exact (Prod.mk.inj (Prod.mk.inj h).2).2
        · intro j₁ _ j₂ _ hne
          simp only [Function.onFun, Finset.disjoint_left]
          intro tri h1 h2
          obtain ⟨_, _, rfl⟩ := mem_image.1 h1
          obtain ⟨_, _, h2'⟩ := mem_image.1 h2
          exact hne (Prod.mk.inj (Prod.mk.inj h2').2).1.symm
      · intro i₁ _ i₂ _ hne
        simp only [Function.onFun, Finset.disjoint_left]
        intro tri h1 h2
        obtain ⟨_, _, h1'⟩ := mem_biUnion.1 h1
        obtain ⟨_, _, h2'⟩ := mem_biUnion.1 h2
        obtain ⟨_, _, rfl⟩ := mem_image.1 h1'
        obtain ⟨_, _, h2''⟩ := mem_image.1 h2'
        exact hne (Prod.mk.inj h2'').1.symm
    rw [← hAllP_eq, mul_sum]
    refine sum_le_sum fun i hi => ?_
    rw [mul_sum]
    exact sum_le_sum fun j hj => hinner_bd i hi j hj
  -- Step 2: Per-path decomposition and weight bound for each tri = (i, j, Γ) ∈ AllP
  have hAllP_mem : ∀ tri ∈ AllP, tri.1 ∈ Y' ∧ tri.2.1 ∈ Y'.erase tri.1 ∧
      tri.2.2 ∈ SCGen.opaths ord J tri.1 tri.2.1 ∧ nChords H X par tri.1 tri.2.2 ≠ 1 := by
    intro tri htri
    obtain ⟨i, hi, h1⟩ := mem_biUnion.1 htri
    obtain ⟨j, hj, h2⟩ := mem_biUnion.1 h1
    obtain ⟨Γ, hΓ, rfl⟩ := mem_image.1 h2
    rw [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hΓ
    exact ⟨hi, hj, hΓ.1, hΓ.2⟩
  have hAllP_desc : ∀ tri ∈ AllP, IsDesc ord J tri.1 tri.2.2 := fun tri htri =>
    (pm_opathsN_mem (J.card + 1) J tri.1 tri.2.1 tri.2.2 (hAllP_mem tri htri).2.2.1).1
  have hpath_decomp : ∀ tri ∈ AllP, ∃ d : PmDecomp V,
      d.t ∈ Icc 1 (Fintype.card V) ∧
      pm_initState H X par ord J d.x = some d.st ∧
      (d.st.2 = d.x ∧ d.st.2 ∈ d.st.1 ∧ d.st.1 ⊆ J ∧ Rooted H X d.x) ∧
      d.mid ∈ (descList ord d.t d.st.1 d.st.2).filter (fun Γm => decide ((SCGen.opEnd d.st Γm).2 = d.y)) ∧
      tri.1 = treeRoot H X par d.x ∧ tri.2.1 = treeRoot H X par d.y ∧
      tri.2.2 = tri.2.2.take (depth H X d.x) ++ d.mid ++ tri.2.2.drop (depth H X d.x + d.t) ∧
      (tri.2.2.take (depth H X d.x)).map Prod.snd =
        (List.range (depth H X d.x)).map (fun k => armAt H X par d.x (depth H X d.x - 1 - k)) ∧
      (tri.2.2.drop (depth H X d.x + d.t)).map Prod.snd =
        (List.range (depth H X d.y)).map (fun k => armAt H X par d.y (k + 1)) ∧
      SCGen.varf H b J tri.1 * pm_absW H b tri.2.2 ≤
        C_ext * Real.exp (κ * (d.t : ℝ)) * (h_t d.t d.x * pm_absW H b d.mid * h_t d.t d.y) := by
    intro ⟨i, j, Γ⟩ htri
    obtain ⟨hi, hj, hΓ, hnc⟩ := hAllP_mem (i, j, Γ) htri
    obtain ⟨t, x, y, st, Γ_mid, ht, _, _, hinit, hgood, hmid, hi_eq, hj_eq, hsp, hvi, hvf, hbd⟩ :=
      pm_path_bound hd hdeg hpar ha hY'Y hYX hfar hu hord hpstar2 hpsh hc₂ hC₂
        (hs7_2 L hL₂ V H X par hdeg hpar) (κ := κ) hδ0 hδ_le hLR hL1
        (hR_bd.trans_eq (by dsimp only [κ]; ring)) (hL_lin_le.trans_eq (by dsimp only [κ]; ring))
        hi hj hΓ hnc
    exact ⟨⟨t, x, y, st, Γ_mid⟩, ht, hinit, hgood, hmid, hi_eq, hj_eq, hsp, hvi, hvf, hbd⟩
  -- Step 3: Inject AllP into ∑ t ∈ Icc 1 |V|, exp(κ t) * ∑ x, ∑ y, h_t t x * M_t x y * h_t t y
  have hstep2 : ∑ tri ∈ AllP, SCGen.varf H b J tri.1 * pm_absW H b tri.2.2 ≤
      C_ext * ∑ t ∈ Icc 1 (Fintype.card V), Real.exp (κ * (t : ℝ)) *
        ∑ x : V, ∑ y : V, h_t t x * pm_Mmat H X par b ord J t x y * h_t t y :=
    pm_step2_bound hb0 hord hC_ext_nn hht_nn AllP hAllP_desc hpath_decomp
  -- Step 4: Apply (S14) and pm_ht_sq_sum_le to each t ∈ Icc 1 |V|, then sum geometric series
  have hstep3 : ∑ t ∈ Icc 1 (Fintype.card V), Real.exp (κ * (t : ℝ)) *
        ∑ x : V, ∑ y : V, h_t t x * pm_Mmat H X par b ord J t x y * h_t t y ≤
      C_14 * max C_geom (2 / varB (pZero d)) * peBudget H X d par u Y' Y D A δ κ ω := by
    have hterm_t : ∀ t ∈ Icc 1 (Fintype.card V),
        Real.exp (κ * (t : ℝ)) *
          ∑ x : V, ∑ y : V, h_t t x * pm_Mmat H X par b ord J t x y * h_t t y ≤
        C_14 * Real.exp (-(κ * (t : ℝ))) *
          (s9Lhs H X d par u Y' Y D A δ ω + (2 / varB (pZero d)) * crowdW H X d par t) := by
      intro t ht
      have ht1 : 1 ≤ t := (mem_Icc.1 ht).1
      have hquad := pm_Mmat_quad_le hd hdeg hb0 hb1 hord hpstar2 hstopped hc_q hC_q
        (hs7_q L hLq V H X par hdeg hpar) hJ_notD ht1 (h_t t) (hht_nn t)
      have hht2 : ∑ x : V, h_t t x ^ 2 ≤
          s9Lhs H X d par u Y' Y D A δ ω + (2 / varB (pZero d)) * crowdW H X d par t :=
        pm_ht_sq_sum_le (H := H) (par := par) hd ha hu hC₁_nn (by linarith : 2 * C₁ ≤ A)
          (L := L) (t := t) (ω := ω) (δ := δ)
      have hexp_comb : Real.exp (κ * (t : ℝ)) * Real.exp (-(c_q * inv_b * (t : ℝ))) =
          Real.exp (-(κ * (t : ℝ))) := by
        rw [← Real.exp_add]; congr 1; dsimp only [κ, c_star]; ring
      calc Real.exp (κ * (t : ℝ)) *
              ∑ x : V, ∑ y : V, h_t t x * pm_Mmat H X par b ord J t x y * h_t t y
          ≤ Real.exp (κ * (t : ℝ)) *
              (C_14 * Real.exp (-(c_q * inv_b * (t : ℝ))) * ∑ x : V, h_t t x ^ 2) :=
            mul_le_mul_of_nonneg_left hquad (Real.exp_pos _).le
        _ = C_14 * (Real.exp (κ * (t : ℝ)) * Real.exp (-(c_q * inv_b * (t : ℝ)))) *
              ∑ x : V, h_t t x ^ 2 := by ring
        _ = C_14 * Real.exp (-(κ * (t : ℝ))) * ∑ x : V, h_t t x ^ 2 := by rw [hexp_comb]
        _ ≤ C_14 * Real.exp (-(κ * (t : ℝ))) *
              (s9Lhs H X d par u Y' Y D A δ ω + (2 / varB (pZero d)) * crowdW H X d par t) :=
            mul_le_mul_of_nonneg_left hht2 (mul_nonneg hC_14_nn (Real.exp_pos _).le)
    have hs9_nn : 0 ≤ s9Lhs H X d par u Y' Y D A δ ω := by
      unfold s9Lhs
      refine add_nonneg (sum_nonneg fun xy _ => ?_) (sum_nonneg fun _ _ => pow_nonneg (by positivity) _)
      unfold s9Term
      have hα_nn : 0 ≤ alphaArm H X par δ (wStar H X par (jSet H (extAct d X u) D ω)) xy.1 xy.2 :=
        sum_nonneg fun _ _ => expDistWt_nonneg H δ _ _
      have hexp1 : 1 ≤ Real.exp (A * alphaArm H X par δ (wStar H X par (jSet H (extAct d X u) D ω)) xy.1 xy.2) :=
        Real.one_le_exp (mul_nonneg (by linarith) hα_nn)
      exact add_nonneg (add_nonneg (abs_nonneg _) (mul_nonneg (sq_nonneg _) (by linarith)))
        (mul_nonneg (pow_nonneg (by positivity) _) (add_nonneg (abs_nonneg _) (abs_nonneg _)))
    have hcw_nn : ∀ t, 0 ≤ crowdW H X d par t := fun t => by
      unfold crowdW; exact sum_nonneg fun _ _ => by split_ifs <;> [exact pow_nonneg (by positivity) _; exact le_rfl]
    have hgeom_sum : ∑ t ∈ Icc 1 (Fintype.card V), Real.exp (-(κ * (t : ℝ))) ≤ C_geom := by
      have hsub : Icc 1 (Fintype.card V) ⊆ range (Fintype.card V + 1) := fun t ht =>
        mem_range.2 (by have := (mem_Icc.1 ht).2; omega)
      calc ∑ t ∈ Icc 1 (Fintype.card V), Real.exp (-(κ * (t : ℝ)))
          ≤ ∑ t ∈ range (Fintype.card V + 1), Real.exp (-(κ * (t : ℝ))) :=
            sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => (Real.exp_pos _).le
        _ = ∑ t ∈ range (Fintype.card V + 1), Real.exp (-κ) ^ t := by
            refine sum_congr rfl fun t _ => ?_; rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ C_geom := pm_geom_range_le (Real.exp_pos _).le (Real.exp_lt_one_iff.2 (by linarith)) _
    have hcw_sum_nn : 0 ≤ ∑ t ∈ Icc 1 (Fintype.card V), Real.exp (-(κ * (t : ℝ))) * crowdW H X d par t :=
      sum_nonneg fun t _ => mul_nonneg (Real.exp_pos _).le (hcw_nn t)
    calc ∑ t ∈ Icc 1 (Fintype.card V), Real.exp (κ * (t : ℝ)) *
            ∑ x : V, ∑ y : V, h_t t x * pm_Mmat H X par b ord J t x y * h_t t y
        ≤ ∑ t ∈ Icc 1 (Fintype.card V), C_14 * Real.exp (-(κ * (t : ℝ))) *
            (s9Lhs H X d par u Y' Y D A δ ω + (2 / varB (pZero d)) * crowdW H X d par t) :=
          sum_le_sum hterm_t
      _ = C_14 * ((∑ t ∈ Icc 1 (Fintype.card V), Real.exp (-(κ * (t : ℝ)))) *
            s9Lhs H X d par u Y' Y D A δ ω +
          (2 / varB (pZero d)) *
            ∑ t ∈ Icc 1 (Fintype.card V), Real.exp (-(κ * (t : ℝ))) * crowdW H X d par t) := by
          rw [mul_add, mul_sum, sum_mul, mul_sum, mul_sum, ← sum_add_distrib]
          exact sum_congr rfl fun t _ => by ring
      _ ≤ C_14 * (C_geom * s9Lhs H X d par u Y' Y D A δ ω +
          (2 / varB (pZero d)) *
            ∑ t ∈ Icc 1 (Fintype.card V), Real.exp (-(κ * (t : ℝ))) * crowdW H X d par t) :=
          mul_le_mul_of_nonneg_left (add_le_add
            (mul_le_mul_of_nonneg_right hgeom_sum hs9_nn) le_rfl) hC_14_nn
      _ ≤ C_14 * (max C_geom (2 / varB (pZero d)) * s9Lhs H X d par u Y' Y D A δ ω +
          max C_geom (2 / varB (pZero d)) *
            ∑ t ∈ Icc 1 (Fintype.card V), Real.exp (-(κ * (t : ℝ))) * crowdW H X d par t) :=
          mul_le_mul_of_nonneg_left (add_le_add
            (mul_le_mul_of_nonneg_right (le_max_left _ _) hs9_nn)
            (mul_le_mul_of_nonneg_right (le_max_right _ _) hcw_sum_nn)) hC_14_nn
      _ = C_14 * max C_geom (2 / varB (pZero d)) * peBudget H X d par u Y' Y D A δ κ ω := by
          unfold peBudget; ring
  -- Combine Steps 1, 2, 3
  calc ∑ i ∈ Y', ∑ j ∈ Y'.erase i,
        ‖covMulti H X d par (actLab X d u Y' (cl u)) ord J (cl u) i j‖
      ≤ (1 / a + 1) ^ 2 * ∑ tri ∈ AllP, SCGen.varf H b J tri.1 * pm_absW H b tri.2.2 := hstep1
    _ ≤ (1 / a + 1) ^ 2 * (C_ext * ∑ t ∈ Icc 1 (Fintype.card V), Real.exp (κ * (t : ℝ)) *
          ∑ x : V, ∑ y : V, h_t t x * pm_Mmat H X par b ord J t x y * h_t t y) :=
        mul_le_mul_of_nonneg_left hstep2 (sq_nonneg _)
    _ ≤ (1 / a + 1) ^ 2 * (C_ext * (C_14 * max C_geom (2 / varB (pZero d)) *
          peBudget H X d par u Y' Y D A δ κ ω)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hstep3 hC_ext_nn) (sq_nonneg _)
    _ = C_tot * peBudget H X d par u Y' Y D A δ κ ω := by dsimp only [C_tot]; ring

end assembly

namespace N

/-- **[PE-MULTI]** (`PlanSigs.lean:87`, `SCSparseSubNodes.lean:39`, `proof/sparse.md` §§4–5). -/
theorem pe_multi {d : ℕ} (hd : 2 ≤ d)
    (H_s7_nb : S7Stmt d)
    (H_root_paths : RPCStmt d) :
    PEMultiStmt d := by
  let _ := H_root_paths
  exact pe_multi_proof hd H_s7_nb

end N

end SCSparse
end CritFPTAS
