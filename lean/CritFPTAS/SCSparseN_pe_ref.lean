import CritFPTAS.SCSparseDefsPlan
import CritFPTAS.SCArmsAssembly
import CritFPTAS.SCArmsN_geo_space
import CritFPTAS.SCArmsN_a7_unus
import CritFPTAS.SCArmsN_geo_cnt
import CritFPTAS.SCGenAPI
import CritFPTAS.snangFinal
import Mathlib.Analysis.MeanInequalities

/-!
# SPARSE-CORE node [PE-REF] `pe_ref`

Proves `PERefStmt d` (`SCSparseDefsNodes.lean:176`; `proof/sparse.md` §§4–5) from `S7Stmt d` and
`HessCovStmt d`, together with `N.pe_ref` matching `PlanSigs.lean:87`.
-/

set_option linter.unusedSectionVars false
set_option autoImplicit false

noncomputable section

namespace CritFPTAS
namespace SCSparse

open Finset Walks SimpleGraph SCGreen SCForest SCObs SCClock SCArms SCArms.N

/-! ## Section 1: Elementary algebra, real/complex bridges, occupancy bounds, and (S10) -/

section alg

/-- Real conversion factor `κ(u) = -1/(1 - u) - 1/(d - 1 + u)` (`proof/sparse.md:206`). -/
private def pe_ref_kappaR (d : ℕ) (u : ℝ) : ℝ :=
  -(1 / (1 - u)) - 1 / (((d : ℝ) - 1) + u)

private lemma pe_ref_kappaC_ofReal (d : ℕ) (u : ℝ) :
    kappaC d (u : ℂ) = (pe_ref_kappaR d u : ℂ) := by
  unfold kappaC pe_ref_kappaR
  push_cast
  rfl

/-- Endpoint identity `κ(u) V(b^0(u)) = -1/d` (`proof/sparse.md:226`). -/
private lemma pe_ref_kappaR_mul_varB_bRef {d : ℕ} (hd : 2 ≤ d) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    pe_ref_kappaR d u * varB (bRef d u) = -(1 / (d : ℝ)) := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (d : ℝ) ≠ 0 := by linarith
  have h1u : (1 : ℝ) - u ≠ 0 := by linarith
  have hdu : ((d : ℝ) - 1) + u ≠ 0 := by linarith
  unfold pe_ref_kappaR varB bRef
  field_simp
  ring

private lemma pe_ref_abs_kappaR_le {d : ℕ} (hd : 2 ≤ d) {a u : ℝ} (ha : 0 < a) (hu0 : 0 ≤ u)
    (hu1 : u ≤ 1 - a) : |pe_ref_kappaR d u| ≤ 1 / a + 1 := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h1u : a ≤ 1 - u := by linarith
  have h1u_pos : 0 < 1 - u := by linarith
  have hdu : 1 ≤ ((d : ℝ) - 1) + u := by linarith
  have hdu_pos : 0 < ((d : ℝ) - 1) + u := by linarith
  unfold pe_ref_kappaR
  rw [show -(1 / (1 - u)) - 1 / (((d : ℝ) - 1) + u) =
      -(1 / (1 - u) + 1 / (((d : ℝ) - 1) + u)) by ring, abs_neg,
    abs_of_nonneg (add_nonneg (div_nonneg zero_le_one h1u_pos.le) (div_nonneg zero_le_one hdu_pos.le))]
  have h1 : 1 / (1 - u) ≤ 1 / a := one_div_le_one_div_of_le ha h1u
  have h2 : 1 / (((d : ℝ) - 1) + u) ≤ 1 := by
    rw [div_le_one hdu_pos]; exact hdu
  linarith

private lemma pe_ref_varB_pZero_pos {d : ℕ} (hd : 2 ≤ d) : 0 < varB (pZero d) := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  unfold varB pZero
  have h1 : 0 < 1 / ((d : ℝ) + 1) := by positivity
  have h2 : 0 < 1 - 1 / ((d : ℝ) + 1) := by
    rw [sub_pos, div_lt_one (by linarith)]; linarith
  exact mul_pos h1 h2

private lemma pe_ref_bRef_bounds {d : ℕ} (hd : 2 ≤ d) {a u : ℝ} (hu0 : 0 ≤ u)
    (hu1 : u ≤ 1 - a) : a / (d : ℝ) ≤ bRef d u ∧ bRef d u ≤ 1 / (d : ℝ) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  unfold bRef
  exact ⟨div_le_div_of_nonneg_right (by linarith) hd0.le,
    div_le_div_of_nonneg_right (by linarith) hd0.le⟩

private lemma pe_ref_cRef_bounds {d : ℕ} (hd : 2 ≤ d) {a : ℝ} (ha : 0 < a) :
    ∃ cmin cmax : ℝ, 0 < cmin ∧ cmin ≤ cmax ∧
      ∀ u : ℝ, 0 ≤ u → u ≤ 1 - a → cmin ≤ cRef d u ∧ cRef d u ≤ cmax := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hVp0 := pe_ref_varB_pZero_pos hd
  refine ⟨Real.sqrt (min (a / (2 * d)) (1 / (4 * d)) / varB (pZero d)),
    Real.sqrt (1 / varB (pZero d)),
    Real.sqrt_pos.2 (div_pos (lt_min (by positivity) (by positivity)) hVp0),
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
      (le_trans (min_le_right _ _) (by rw [div_le_one (by positivity)]; linarith)) hVp0.le),
    fun u hu0 hu1 => ?_⟩
  obtain ⟨hb0, hb1⟩ := pe_ref_bRef_bounds hd hu0 hu1
  have hb_half : bRef d u ≤ 1 / 2 := hb1.trans (by
    rw [div_le_div_iff₀ hd0 (by norm_num)]; linarith)
  have hb_nn : 0 ≤ bRef d u := le_trans (div_nonneg ha.le hd0.le) hb0
  have hVlo : a / (2 * d) ≤ varB (bRef d u) := by
    unfold varB
    have h1 : 1 / 2 ≤ 1 - bRef d u := by linarith
    calc a / (2 * d) = (a / d) * (1 / 2) := by ring
      _ ≤ bRef d u * (1 - bRef d u) := mul_le_mul hb0 h1 (by norm_num) hb_nn
  have hVhi : varB (bRef d u) ≤ 1 := by
    unfold varB
    have hb_nn : 0 ≤ bRef d u := le_trans (by positivity) hb0
    nlinarith
  unfold cRef
  refine ⟨Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
      (le_trans (min_le_left _ _) hVlo) hVp0.le),
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hVhi hVp0.le)⟩

/-- Minimum positive activity on `J` (`proof/sparse.md:13`). -/
private def pe_ref_lmin (d : ℕ) (a : ℝ) : ℝ := lamc d * min 1 (a / 2)

private lemma pe_ref_lmin_pos {d : ℕ} (hd : 2 ≤ d) {a : ℝ} (ha : 0 < a) :
    0 < pe_ref_lmin d a :=
  mul_pos (lamc_pos hd) (lt_min one_pos (by positivity))

private lemma pe_ref_rootAct_pos_of_le {d : ℕ} (hd : 2 ≤ d) {a u : ℝ} (ha : 0 < a)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1 - a) : pe_ref_lmin d a ≤ rootAct d u := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd1 : (1 : ℝ) ≤ (d : ℝ) - 1 := by linarith
  have hu_le1 : u ≤ 1 := by linarith
  have hden_pos : 0 < 1 + u / ((d : ℝ) - 1) := by positivity
  have hden_le : 1 + u / ((d : ℝ) - 1) ≤ 2 := by
    have : u / ((d : ℝ) - 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith
  have hlam := (lamc_pos hd).le
  calc pe_ref_lmin d a = lamc d * min 1 (a / 2) := rfl
    _ ≤ lamc d * (a / 2) := mul_le_mul_of_nonneg_left (min_le_right _ _) hlam
    _ = lamc d * a / 2 := by ring
    _ ≤ lamc d * (1 - u) / (1 + u / ((d : ℝ) - 1)) := by
        rw [div_le_div_iff₀ (by norm_num) hden_pos]
        have : lamc d * a ≤ lamc d * (1 - u) := mul_le_mul_of_nonneg_left (by linarith) hlam
        nlinarith [mul_nonneg hlam ha.le]

private lemma pe_ref_extAct_ge_lmin {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V}
    [DecidableRel H.Adj] {X Y' Y D ω : Finset V} {d : ℕ} (hd : 2 ≤ d) {a : ℝ} (ha : 0 < a)
    {u : V → ℝ} (hu : LabelsAdm a X Y' Y u) {v : V} (hv : v ∈ jSet H (extAct d X u) D ω) :
    pe_ref_lmin d a ≤ extAct d X u v := by
  have hne : extAct d X u v ≠ 0 := (mem_filter.1 hv).2.2.1
  unfold extAct at hne ⊢
  split_ifs with hvX
  · rw [if_pos hvX] at hne
    obtain ⟨h1, h2, h3⟩ := hu
    by_cases hvY : v ∈ Y
    · by_cases hvY' : v ∈ Y'
      · exact pe_ref_rootAct_pos_of_le hd ha (h1 v hvY').1 (h1 v hvY').2
      · exfalso; apply hne
        rw [h2 v (mem_sdiff.2 ⟨hvY, hvY'⟩)]; simp [rootAct]
    · rcases h3 v (mem_sdiff.2 ⟨hvX, hvY⟩) with ⟨h0, hle⟩ | h1'
      · exact pe_ref_rootAct_pos_of_le hd ha h0 hle
      · exfalso; apply hne; rw [h1']; simp [rootAct]
  · calc pe_ref_lmin d a = lamc d * min 1 (a / 2) := rfl
      _ ≤ lamc d * 1 := mul_le_mul_of_nonneg_left (min_le_left _ _) (lamc_pos hd).le
      _ = lamc d := mul_one _

/-- Uniform lower and upper occupancy bounds on every subset of `J` (`proof/sparse.md:13`). -/
private def pe_ref_pmin (d : ℕ) (a : ℝ) : ℝ :=
  pe_ref_lmin d a * (1 / (1 + lamc d)) ^ (d + 1) /
    (1 + pe_ref_lmin d a * (1 / (1 + lamc d)) ^ (d + 1))

private def pe_ref_pmax (d : ℕ) : ℝ := lamc d / (1 + lamc d)

private lemma pe_ref_pmin_pos {d : ℕ} (hd : 2 ≤ d) {a : ℝ} (ha : 0 < a) :
    0 < pe_ref_pmin d a := by
  have h1 := pe_ref_lmin_pos hd ha
  have h2 := lamc_pos hd
  unfold pe_ref_pmin
  positivity

private lemma pe_ref_pmax_lt_one {d : ℕ} (hd : 2 ≤ d) : pe_ref_pmax d < 1 := by
  have h := lamc_pos hd
  unfold pe_ref_pmax
  rw [div_lt_one (by linarith)]; linarith

private lemma pe_ref_pmax_nonneg {d : ℕ} (hd : 2 ≤ d) : 0 ≤ pe_ref_pmax d := by
  have h := lamc_pos hd
  unfold pe_ref_pmax; positivity

private lemma pe_ref_occf_eq_one_sub_vacf {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {K : Type*} [Field K] (b : V → K) {T : Finset V} {v : V}
    (hv : v ∈ T) (hZ : SCGen.Zf G b T ≠ 0) :
    SCGen.occf G b T v = 1 - SCGen.vacf G b T v := by
  rw [SCGen.occf_self b hv, SCGen.vacf]
  have hdel := SCGen.Zf_delete (G := G) b hv
  rw [hdel] at hZ ⊢
  field_simp
  ring

private lemma pe_ref_occf_bounds {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V}
    [DecidableRel H.Adj] {X Y' Y D ω : Finset V} {d : ℕ} (hd : 2 ≤ d) {a : ℝ} (ha : 0 < a)
    (hdeg : ∀ v, H.degree v ≤ d + 1) {u : V → ℝ} (hu : LabelsAdm a X Y' Y u)
    {R : Finset V} (hRJ : R ⊆ jSet H (extAct d X u) D ω) {v : V} (hv : v ∈ R) :
    pe_ref_pmin d a ≤ SCGen.occf H (extAct d X u) R v ∧
      SCGen.occf H (extAct d X u) R v ≤ pe_ref_pmax d := by
  set b := extAct d X u
  have hb := extAct_mem (X := X) hd ha hu
  have hb0 : ∀ x, 0 ≤ b x := fun x => (hb x).1
  have hb1 : ∀ x, b x ≤ lamc d := fun x => (hb x).2
  have hZ : ∀ S ⊆ R, SCGen.Zf H b S ≠ 0 := fun S _ =>
    (lt_of_lt_of_le one_pos (SCGen.one_le_Zf hb0 S)).ne'
  rw [pe_ref_occf_eq_one_sub_vacf b hv (hZ R subset_rfl)]
  have hvb := SCGen.vacf_bounds (G := H) hb0 hb1 R v
  constructor
  · have hord := SCGen.isSlotOrder_canon (G := H)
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
    have hq_pos : 0 < 1 / (1 + lamc d) := by positivity
    have hq_le1 : 1 / (1 + lamc d) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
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
          exact mul_le_mul (SCGen.vacf_bounds hb0 hb1 p.1 p.2).1 ih
            (pow_nonneg hq_pos.le _) (le_trans hq_pos.le (SCGen.vacf_bounds hb0 hb1 p.1 p.2).1)
      exact le_trans (pow_le_pow_of_le_one hq_pos.le hq_le1 hlen) h1
    have hbv : pe_ref_lmin d a ≤ b v := pe_ref_extAct_ge_lmin hd ha hu (hRJ hv)
    set t := pe_ref_lmin d a * (1 / (1 + lamc d)) ^ (d + 1)
    have ht_pos : 0 < t := mul_pos (pe_ref_lmin_pos hd ha) (pow_pos hq_pos _)
    have hinv_ge : 1 + t ≤ 1 / SCGen.vacf H b R v := by
      rw [hrec]
      linarith [mul_le_mul hbv hprod_ge (pow_nonneg hq_pos.le _) (hb0 v)]
    have hvac_pos : 0 < SCGen.vacf H b R v := lt_of_lt_of_le hq_pos hvb.1
    have hvac_le : SCGen.vacf H b R v ≤ 1 / (1 + t) := by
      rw [le_div_iff₀ (by linarith)]
      rw [le_div_iff₀ hvac_pos] at hinv_ge
      linarith
    unfold pe_ref_pmin
    calc t / (1 + t) = 1 - 1 / (1 + t) := by field_simp; ring
      _ ≤ 1 - SCGen.vacf H b R v := by linarith
  · have hlam := lamc_pos hd
    unfold pe_ref_pmax
    have : lamc d / (1 + lamc d) = 1 - 1 / (1 + lamc d) := by field_simp; ring
    linarith [hvb.1]

/-- `p_w^{J - v} = p_w^J / (1 - p_v^J)` for adjacent `v, w ∈ J` (`proof/sparse.md:149`). -/
private lemma pe_ref_occf_erase_adj {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (b : V → ℝ) (hb : ∀ v, 0 ≤ b v) {T : Finset V} {v w : V}
    (hv : v ∈ T) (hvw : G.Adj v w) (hp1 : SCGen.occf G b T v < 1) :
    SCGen.occf G b (T.erase v) w = SCGen.occf G b T w / (1 - SCGen.occf G b T v) := by
  have hZ : ∀ R ⊆ T, SCGen.Zf G b R ≠ 0 := fun R _ =>
    (lt_of_lt_of_le one_pos (SCGen.one_le_Zf hb R)).ne'
  have htot := SCGen.occf_total (G := G) b hv (G.ne_of_adj hvw).symm hZ
  have hnot : w ∉ delN G T v := by
    unfold delN; simp [hvw]
  rw [SCGen.occf_of_notMem b hnot, mul_zero, zero_add] at htot
  have hne : 1 - SCGen.occf G b T v ≠ 0 := by linarith
  rw [htot, mul_div_cancel_left₀ _ hne]

/-- Coercion bridges: real-valued `Zf`, `occf`, `varf`, `opathW` agree with their `ℂ`-valued versions. -/
private lemma pe_ref_actLab_cl_u {V : Type*} [DecidableEq V] {X Y' : Finset V} {d : ℕ}
    (hY' : Y' ⊆ X) (u : V → ℝ) :
    actLab X d u Y' (cl u) = fun v => (extAct d X u v : ℂ) := by
  funext v
  unfold actLab cl extAct rootActC rootAct
  by_cases hv : v ∈ Y'
  · rw [if_pos hv, if_pos (hY' hv)]
    push_cast; rfl
  · rw [if_neg hv]

private lemma pe_ref_Zf_ofReal {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (b : V → ℝ) (T : Finset V) :
    SCGen.Zf G (fun v => (b v : ℂ)) T = (SCGen.Zf (K := ℝ) G b T : ℂ) := by
  unfold SCGen.Zf
  push_cast
  rfl

private lemma pe_ref_occf_ofReal {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (b : V → ℝ) (T : Finset V) (j : V) :
    SCGen.occf G (fun v => (b v : ℂ)) T j = (SCGen.occf (K := ℝ) G b T j : ℂ) := by
  unfold SCGen.occf
  rw [pe_ref_Zf_ofReal]
  push_cast
  rfl

private lemma pe_ref_varf_ofReal {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (b : V → ℝ) (T : Finset V) (i : V) :
    SCGen.varf G (fun v => (b v : ℂ)) T i = (SCGen.varf (K := ℝ) G b T i : ℂ) := by
  unfold SCGen.varf
  rw [pe_ref_occf_ofReal]
  push_cast
  rfl

private lemma pe_ref_opathW_ofReal {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (b : V → ℝ) (Γ : List (Finset V × V)) :
    SCGen.opathW G (fun v => (b v : ℂ)) Γ = (SCGen.opathW (K := ℝ) G b Γ : ℂ) := by
  induction Γ with
  | nil => simp [SCGen.opathW]
  | cons p Γ ih =>
    unfold SCGen.opathW at ih ⊢
    simp only [List.map_cons, List.prod_cons]
    rw [pe_ref_occf_ofReal, ih]
    push_cast
    rfl

private lemma pe_ref_list_sum_ofReal (L : List ℝ) :
    (L.map (fun x : ℝ => (x : ℂ))).sum = (L.sum : ℂ) := by
  induction L with
  | nil => simp
  | cons a L ih => simp [ih]

/-- Private proof of (S10) (`proof/sparse.md:150`). -/
private lemma pe_ref_s10_sq (m : ℕ) (p : ℕ → ℝ) (hp : ∀ k ≤ m, 0 < p k ∧ p k < 1) :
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
        varB (p n) * (p (n + 1) / (1 - p n)) ^ 2 := by
      unfold varB; field_simp
    calc varB (p (n + 1)) * ((∏ h ∈ range n, p h * p (h + 1) / ((1 - p h) * (1 - p (h + 1)))) *
          (p n * p (n + 1) / ((1 - p n) * (1 - p (n + 1)))))
        = (varB (p (n + 1)) * (p n * p (n + 1) / ((1 - p n) * (1 - p (n + 1))))) *
            (∏ h ∈ range n, p h * p (h + 1) / ((1 - p h) * (1 - p (h + 1)))) := by ring
      _ = (p (n + 1) / (1 - p n)) ^ 2 *
            (varB (p n) * ∏ h ∈ range n, p h * p (h + 1) / ((1 - p h) * (1 - p (h + 1)))) := by
          rw [hstep]; ring
      _ = varB (p 0) * ((∏ h ∈ range n, (p (h + 1) / (1 - p h)) ^ 2) *
            (p (n + 1) / (1 - p n)) ^ 2) := by rw [ih]; ring

private lemma pe_ref_s10 (m : ℕ) (p : ℕ → ℝ) (hp : ∀ k ≤ m, 0 < p k ∧ p k < 1) :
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
  exact (sq_eq_sq₀ hL hR).1 (by rw [hsqL, hsqR, pe_ref_s10_sq m p hp m le_rfl])

/-- Two-square inequality `|uv - ab| ≤ M(|u² - a²| + |v² - b²|)` (`proof/sparse.md:221`). -/
private lemma pe_ref_two_sq_ineq {u v a b M : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (ha : 0 < a)
    (hb : 0 < b) (hab : a / b ≤ M) (hba : b / a ≤ M) :
    |u * v - a * b| ≤ M * (|u ^ 2 - a ^ 2| + |v ^ 2 - b ^ 2|) := by
  set s := u / a
  set t := v / b
  have hs : 0 ≤ s := div_nonneg hu ha.le
  have ht : 0 ≤ t := div_nonneg hv hb.le
  have hmin : min (s ^ 2) (t ^ 2) ≤ s * t := by
    rcases le_total s t with h | h
    · exact le_trans (min_le_left _ _) (by nlinarith)
    · exact le_trans (min_le_right _ _) (by nlinarith)
  have hmax : s * t ≤ max (s ^ 2) (t ^ 2) := by
    rcases le_total s t with h | h
    · exact le_trans (by nlinarith) (le_max_right _ _)
    · exact le_trans (by nlinarith) (le_max_left _ _)
  have hst : |s * t - 1| ≤ |s ^ 2 - 1| + |t ^ 2 - 1| := by
    rw [abs_le]
    have h1 := le_abs_self (s ^ 2 - 1)
    have h2 := le_abs_self (t ^ 2 - 1)
    have h3 := neg_le_abs (s ^ 2 - 1)
    have h4 := neg_le_abs (t ^ 2 - 1)
    constructor
    · rcases min_cases (s ^ 2) (t ^ 2) with ⟨hm, _⟩ | ⟨hm, _⟩ <;> linarith [abs_nonneg (s ^ 2 - 1), abs_nonneg (t ^ 2 - 1)]
    · rcases max_cases (s ^ 2) (t ^ 2) with ⟨hm, _⟩ | ⟨hm, _⟩ <;> linarith [abs_nonneg (s ^ 2 - 1), abs_nonneg (t ^ 2 - 1)]
  have heq : u * v - a * b = a * b * (s * t - 1) := by
    simp only [s, t]; field_simp
  have hs_eq : a * b * |s ^ 2 - 1| = (b / a) * |u ^ 2 - a ^ 2| := by
    have : s ^ 2 - 1 = (u ^ 2 - a ^ 2) / a ^ 2 := by simp only [s]; field_simp
    rw [this, abs_div, abs_of_pos (sq_pos_of_pos ha)]
    field_simp
  have ht_eq : a * b * |t ^ 2 - 1| = (a / b) * |v ^ 2 - b ^ 2| := by
    have : t ^ 2 - 1 = (v ^ 2 - b ^ 2) / b ^ 2 := by simp only [t]; field_simp
    rw [this, abs_div, abs_of_pos (sq_pos_of_pos hb)]
    field_simp
  calc |u * v - a * b| = a * b * |s * t - 1| := by
        rw [heq, abs_mul, abs_of_pos (mul_pos ha hb)]
    _ ≤ a * b * (|s ^ 2 - 1| + |t ^ 2 - 1|) :=
        mul_le_mul_of_nonneg_left hst (mul_pos ha hb).le
    _ = (b / a) * |u ^ 2 - a ^ 2| + (a / b) * |v ^ 2 - b ^ 2| := by
        rw [mul_add, hs_eq, ht_eq]
    _ ≤ M * |u ^ 2 - a ^ 2| + M * |v ^ 2 - b ^ 2| :=
        add_le_add (mul_le_mul_of_nonneg_right hba (abs_nonneg _))
          (mul_le_mul_of_nonneg_right hab (abs_nonneg _))
    _ = M * (|u ^ 2 - a ^ 2| + |v ^ 2 - b ^ 2|) := by ring

/-- `|e^z - 1| ≤ e^{|z|} - 1` for all real `z`. -/
private lemma pe_ref_abs_exp_sub_one_le (z : ℝ) : |Real.exp z - 1| ≤ Real.exp |z| - 1 := by
  rcases le_total 0 z with hz | hz
  · rw [abs_of_nonneg hz, abs_of_nonneg (by linarith [Real.one_le_exp hz])]
  · rw [abs_of_nonpos hz, abs_of_nonpos (by linarith [Real.exp_le_one_iff.2 hz])]
    have h1 : 0 ≤ Real.exp (-z) - 1 := by linarith [Real.one_le_exp (neg_nonneg.2 hz)]
    have h2 : Real.exp z ≤ 1 := Real.exp_le_one_iff.2 hz
    have h3 : 1 - Real.exp z = Real.exp z * (Real.exp (-z) - 1) := by
      rw [mul_sub, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    nlinarith

/-- `|log(x / y)| ≤ |x - y| / m` for `x, y ≥ m > 0`. -/
private lemma pe_ref_abs_log_div_le {m x y : ℝ} (hm : 0 < m) (hx : m ≤ x) (hy : m ≤ y) :
    |Real.log (x / y)| ≤ |x - y| / m := by
  have hx0 : 0 < x := lt_of_lt_of_le hm hx
  have hy0 : 0 < y := lt_of_lt_of_le hm hy
  rw [Real.log_div hx0.ne' hy0.ne']
  have hle : ∀ a b : ℝ, m ≤ a → m ≤ b → Real.log a - Real.log b ≤ |a - b| / m := by
    intro a b ha hb
    have ha0 : 0 < a := lt_of_lt_of_le hm ha
    have hb0 : 0 < b := lt_of_lt_of_le hm hb
    rw [← Real.log_div ha0.ne' hb0.ne']
    have h1 := Real.log_le_sub_one_of_pos (div_pos ha0 hb0)
    have h2 : a / b - 1 = (a - b) / b := by field_simp
    rw [h2] at h1
    rcases le_total a b with hab | hab
    · have hneg : (a - b) / b ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hb0.le
      exact h1.trans (hneg.trans (div_nonneg (abs_nonneg _) hm.le))
    · have hpos : (a - b) / b ≤ (a - b) / m := div_le_div_of_nonneg_left (by linarith) hm hb
      have habs : a - b ≤ |a - b| := le_abs_self _
      exact h1.trans (hpos.trans (div_le_div_of_nonneg_right habs hm.le))
  rw [abs_le]
  refine ⟨?_, hle x y hx hy⟩
  have h := hle y x hy hx
  rw [abs_sub_comm] at h
  linarith

/-- Lipschitz bounds for `√(V(p))` and `√(p / (1 - p))` on `[lo, hi] ⊂ (0, 1)`. -/
private lemma pe_ref_sqrt_varB_lip {lo hi x y : ℝ} (hlo : 0 < lo) (hhi : hi < 1)
    (hx0 : lo ≤ x) (hx1 : x ≤ hi) (hy0 : lo ≤ y) (hy1 : y ≤ hi) :
    |Real.sqrt (varB x) - Real.sqrt (varB y)| ≤
      (1 / (2 * Real.sqrt (lo * (1 - hi)))) * |x - y| := by
  have hVx : lo * (1 - hi) ≤ varB x := by
    unfold varB; exact mul_le_mul hx0 (by linarith) (by linarith) (by linarith)
  have hVy : lo * (1 - hi) ≤ varB y := by
    unfold varB; exact mul_le_mul hy0 (by linarith) (by linarith) (by linarith)
  have hbase : 0 < lo * (1 - hi) := mul_pos hlo (by linarith)
  have hsqx : Real.sqrt (lo * (1 - hi)) ≤ Real.sqrt (varB x) := Real.sqrt_le_sqrt hVx
  have hsqy : Real.sqrt (lo * (1 - hi)) ≤ Real.sqrt (varB y) := Real.sqrt_le_sqrt hVy
  have hsum : 0 < Real.sqrt (varB x) + Real.sqrt (varB y) := by
    have := Real.sqrt_pos.2 hbase; linarith
  have hdiff : Real.sqrt (varB x) - Real.sqrt (varB y) =
      (varB x - varB y) / (Real.sqrt (varB x) + Real.sqrt (varB y)) := by
    have hsq : (Real.sqrt (varB x) - Real.sqrt (varB y)) *
        (Real.sqrt (varB x) + Real.sqrt (varB y)) = varB x - varB y := by
      have hring : (Real.sqrt (varB x) - Real.sqrt (varB y)) *
          (Real.sqrt (varB x) + Real.sqrt (varB y)) =
          Real.sqrt (varB x) ^ 2 - Real.sqrt (varB y) ^ 2 := by ring
      rw [hring, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]
    exact eq_div_of_mul_eq hsum.ne' hsq
  have hVdiff : |varB x - varB y| ≤ |x - y| := by
    have heq : varB x - varB y = (1 - x - y) * (x - y) := by unfold varB; ring
    rw [heq, abs_mul]
    have h1 : |1 - x - y| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    calc |1 - x - y| * |x - y| ≤ 1 * |x - y| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
      _ = |x - y| := one_mul _
  rw [hdiff, abs_div, abs_of_pos hsum]
  calc |varB x - varB y| / (Real.sqrt (varB x) + Real.sqrt (varB y))
      ≤ |x - y| / (2 * Real.sqrt (lo * (1 - hi))) :=
        div_le_div₀ (abs_nonneg _) hVdiff (by have := Real.sqrt_pos.2 hbase; linarith) (by linarith)
    _ = (1 / (2 * Real.sqrt (lo * (1 - hi)))) * |x - y| := by ring

private lemma pe_ref_sqrt_odds_lip {lo hi x y : ℝ} (hlo : 0 < lo) (hhi : hi < 1)
    (hx0 : lo ≤ x) (hx1 : x ≤ hi) (hy0 : lo ≤ y) (hy1 : y ≤ hi) :
    |Real.sqrt (x / (1 - x)) - Real.sqrt (y / (1 - y))| ≤
      (1 / (2 * Real.sqrt lo * (1 - hi) ^ 2)) * |x - y| := by
  have hx_pos : 0 < 1 - x := by linarith
  have hy_pos : 0 < 1 - y := by linarith
  have hox : lo ≤ x / (1 - x) := by
    rw [le_div_iff₀ hx_pos]; nlinarith
  have hoy : lo ≤ y / (1 - y) := by
    rw [le_div_iff₀ hy_pos]; nlinarith
  have hsqx : Real.sqrt lo ≤ Real.sqrt (x / (1 - x)) := Real.sqrt_le_sqrt hox
  have hsqy : Real.sqrt lo ≤ Real.sqrt (y / (1 - y)) := Real.sqrt_le_sqrt hoy
  have hsum : 0 < Real.sqrt (x / (1 - x)) + Real.sqrt (y / (1 - y)) := by
    have := Real.sqrt_pos.2 hlo; linarith
  have hdiff : Real.sqrt (x / (1 - x)) - Real.sqrt (y / (1 - y)) =
      (x / (1 - x) - y / (1 - y)) / (Real.sqrt (x / (1 - x)) + Real.sqrt (y / (1 - y))) := by
    have hsq : (Real.sqrt (x / (1 - x)) - Real.sqrt (y / (1 - y))) *
        (Real.sqrt (x / (1 - x)) + Real.sqrt (y / (1 - y))) = x / (1 - x) - y / (1 - y) := by
      have hring : (Real.sqrt (x / (1 - x)) - Real.sqrt (y / (1 - y))) *
          (Real.sqrt (x / (1 - x)) + Real.sqrt (y / (1 - y))) =
          Real.sqrt (x / (1 - x)) ^ 2 - Real.sqrt (y / (1 - y)) ^ 2 := by ring
      rw [hring, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]
    exact eq_div_of_mul_eq hsum.ne' hsq
  have hodds : |x / (1 - x) - y / (1 - y)| ≤ |x - y| / (1 - hi) ^ 2 := by
    have heq : x / (1 - x) - y / (1 - y) = (x - y) / ((1 - x) * (1 - y)) := by
      field_simp; ring
    rw [heq, abs_div, abs_of_pos (mul_pos hx_pos hy_pos)]
    exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (by nlinarith)
  rw [hdiff, abs_div, abs_of_pos hsum]
  calc |x / (1 - x) - y / (1 - y)| / (Real.sqrt (x / (1 - x)) + Real.sqrt (y / (1 - y)))
      ≤ (|x - y| / (1 - hi) ^ 2) / (2 * Real.sqrt lo) :=
        div_le_div₀ (by positivity) hodds (by have := Real.sqrt_pos.2 hlo; linarith) (by linarith)
    _ = (1 / (2 * Real.sqrt lo * (1 - hi) ^ 2)) * |x - y| := by
        have h1 : (1 - hi) ^ 2 ≠ 0 := by positivity
        have h2 : Real.sqrt lo ≠ 0 := (Real.sqrt_pos.2 hlo).ne'
        field_simp

end alg

/-! ## Section 2: Forest geometry, acyclicity, and `opaths` structure -/

section forest_geo

variable {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V} {X : Finset V}
  {par : V → Option V}

private lemma pe_ref_par_some (hpar : IsBFSForest H X par) {x y : V} (h : par x = some y) :
    Rooted H X x ∧ x ∉ X ∧ H.Adj x y ∧ depth H X y + 1 = depth H X x := by
  have hx : Rooted H X x ∧ x ∉ X := by
    by_contra hc
    have h' : x ∈ X ∨ ¬ Rooted H X x := by tauto
    rw [(hpar x).2 h'] at h
    simp at h
  obtain ⟨y', hy', hadj, hdep⟩ := (hpar x).1 hx
  obtain rfl := Option.some.inj (h.symm.trans hy')
  exact ⟨hx.1, hx.2, hadj, hdep⟩

private lemma pe_ref_treeRoot_of_par (hpar : IsBFSForest H X par) {x y : V} (h : par x = some y) :
    treeRoot H X par x = treeRoot H X par y := by
  obtain ⟨_, _, _, hdep⟩ := pe_ref_par_some hpar h
  unfold treeRoot
  rw [← hdep, Function.iterate_succ_apply]
  simp [h]

private lemma pe_ref_treeRoot_of_forestAdj (hpar : IsBFSForest H X par) {x y : V}
    (h : (forestG H par).Adj x y) : treeRoot H X par x = treeRoot H X par y := by
  rcases h.2 with hp | hp
  · exact pe_ref_treeRoot_of_par hpar hp
  · exact (pe_ref_treeRoot_of_par hpar hp).symm

private lemma pe_ref_treeRoot_of_mem_X (_hpar : IsBFSForest H X par) {i : V} (hi : i ∈ X) :
    treeRoot H X par i = i := by
  simp [treeRoot, a7_unus_depth_of_mem hi]

private lemma pe_ref_depth_adj_le {x y : V} (hxy : H.Adj x y)
    (hx : Rooted H X x) : depth H X y ≤ depth H X x + 1 ∧ depth H X x ≤ depth H X y + 1 := by
  have hy : Rooted H X y := a7_unus_rooted_of_adj hx hxy.symm
  have h1 := geo_space_depth_le_walk_add hx (Walk.cons hxy.symm Walk.nil)
  have h2 := geo_space_depth_le_walk_add hy (Walk.cons hxy Walk.nil)
  simp only [Walk.length_cons, Walk.length_nil] at h1 h2
  omega

private lemma pe_ref_forestAdj_of_not_chord {x y : V}
    (hxy : H.Adj x y) (hx : Rooted H X x) (hnc : s(x, y) ∉ chords H X par) :
    (forestG H par).Adj x y := by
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

/-- A vertex in `J` (hence outside `D = crowdSet L`) belongs to at most one chord. -/
private lemma pe_ref_chord_unique_of_not_crowd {L : ℕ} {z : V}
    (hz : z ∉ crowdSet H X par L) {e f : Sym2 V} (he : e ∈ chords H X par)
    (hf : f ∈ chords H X par) (hze : z ∈ e) (hzf : z ∈ f) : e = f := by
  classical
  by_contra hne
  apply hz
  simp only [crowdSet, mem_filter, mem_univ, true_and]
  exact ⟨e, he, ⟨f, hf, Ne.symm hne, z, hze, z, hzf, Walk.nil, Nat.zero_le L⟩, hze⟩

/-- Distinct chords whose endpoints avoid `crowdSet L` are at distance `> L`. -/
private lemma pe_ref_chord_dist_gt_L {L : ℕ} {e f : Sym2 V} (he : e ∈ chords H X par)
    (hf : f ∈ chords H X par) (hne : e ≠ f) {a b : V} (ha : a ∈ e) (hb : b ∈ f)
    (haD : a ∉ crowdSet H X par L) (p : H.Walk a b) : L < p.length := by
  classical
  by_contra hle
  push Not at hle
  apply haD
  simp only [crowdSet, mem_filter, mem_univ, true_and]
  exact ⟨e, he, ⟨f, hf, Ne.symm hne, a, ha, b, hb, p, hle⟩, ha⟩

/-- Down-direction persistence along a simple path in `forestG`: once a step goes down
(`par w_{k+1} = some w_k`), all subsequent steps go down. -/
private lemma pe_ref_forest_down_persist :
    ∀ (L : List V), L.Nodup → L.IsChain (forestG H par).Adj →
      ∀ (a b : V) (rest : List V), L = a :: b :: rest → par b = some a →
        ∀ k (hk : k + 1 < L.length), par L[k + 1] = some L[k] := by
  intro L hnd hch a b rest hL hba
  subst hL
  intro k hk
  induction k with
  | zero => simpa using hba
  | succ k ih =>
    have hk' : k + 1 < (a :: b :: rest).length := by omega
    have hprev := ih hk'
    have hadj : (forestG H par).Adj (a :: b :: rest)[k + 1] (a :: b :: rest)[k + 2] :=
      List.isChain_iff_getElem.1 hch (k + 1) hk
    rcases hadj.2 with hup | hdn
    · exfalso
      have heq : (a :: b :: rest)[k + 2] = (a :: b :: rest)[k] :=
        Option.some.inj (hup.symm.trans hprev)
      have hidx := (List.nodup_iff_injective_getElem.1 hnd)
        (a₁ := ⟨k + 2, hk⟩) (a₂ := ⟨k, by omega⟩) heq
      have : k + 2 = k := congrArg Fin.val hidx
      omega
    · exact hdn

/-- A simple path in `forestG` starting at a root `i ∈ X` goes strictly down (`par v_{k+1} = some v_k`). -/
private lemma pe_ref_forest_from_root_down (hpar : IsBFSForest H X par)
    {L : List V} (hnd : L.Nodup) (hch : L.IsChain (forestG H par).Adj)
    {i : V} (hi : i ∈ X) (hhead : L.head? = some i) :
    ∀ k (hk : k + 1 < L.length), par L[k + 1] = some L[k] := by
  cases L with
  | nil => simp at hhead
  | cons a rest =>
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    cases rest with
    | nil => intro k hk; simp at hk
    | cons b rest' =>
      have hadj : (forestG H par).Adj a b := List.isChain_iff_getElem.1 hch 0 (by simp)
      have hba : par b = some a := by
        rcases hadj.2 with hup | hdn
        · exfalso; rw [(hpar a).2 (Or.inl hi)] at hup; simp at hup
        · exact hdn
      exact pe_ref_forest_down_persist (a :: b :: rest') hnd hch a b rest' rfl hba

/-- A simple path in `forestG` starting at a root `i ∈ X` is the reversed arm of its endpoint `x`. -/
private lemma pe_ref_forest_from_root_arm (hpar : IsBFSForest H X par)
    {L : List V} (hnd : L.Nodup) (hch : L.IsChain (forestG H par).Adj)
    {i x : V} (hi : i ∈ X) (hhead : L.head? = some i) (hlast : L.getLast? = some x) :
    Rooted H X x ∧ depth H X x = L.length - 1 ∧ treeRoot H X par x = i ∧
      ∀ k (hk : k < L.length), L[k] = armAt H X par x (L.length - 1 - k) := by
  have hne : L ≠ [] := by intro h; rw [h] at hhead; simp at hhead
  have hdn := pe_ref_forest_from_root_down hpar hnd hch hi hhead
  have hlen_pos : 0 < L.length := List.length_pos_of_ne_nil hne
  have hL0 : L[0] = i := by
    cases L with
    | nil => exact absurd rfl hne
    | cons a _ => simpa using hhead
  have hLast : L[L.length - 1] = x := by
    rw [List.getLast?_eq_getElem?] at hlast
    have hlt : L.length - 1 < L.length := by omega
    rw [List.getElem?_eq_getElem hlt] at hlast
    exact Option.some.inj hlast
  have hprop : ∀ k (hk : k < L.length),
      Rooted H X L[k] ∧ depth H X L[k] = k ∧ treeRoot H X par L[k] = i := by
    intro k
    induction k with
    | zero =>
      intro hk
      rw [hL0]
      exact ⟨⟨i, hi, Reachable.refl i⟩, a7_unus_depth_of_mem hi, pe_ref_treeRoot_of_mem_X hpar hi⟩
    | succ k ih =>
      intro hk
      obtain ⟨hrk, hdk, htk⟩ := ih (by omega)
      have hp := hdn k hk
      obtain ⟨hr', _, _, hdep'⟩ := pe_ref_par_some hpar hp
      refine ⟨hr', by omega, ?_⟩
      rw [pe_ref_treeRoot_of_par hpar hp, htk]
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
      have hm1 : m + 1 ≤ depth H X x := by omega
      have hspec1 := (geo_space_arm_spec hpar hrx (m + 1) hm1).1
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
private lemma pe_ref_forest_to_root_arm (hpar : IsBFSForest H X par)
    {L : List V} (hnd : L.Nodup) (hch : L.IsChain (forestG H par).Adj)
    {y j : V} (hj : j ∈ X) (hhead : L.head? = some y) (hlast : L.getLast? = some j) :
    Rooted H X y ∧ depth H X y = L.length - 1 ∧ treeRoot H X par y = j ∧
      ∀ k (hk : k < L.length), L[k] = armAt H X par y k := by
  have hndR : L.reverse.Nodup := List.nodup_reverse.2 hnd
  have hchR : L.reverse.IsChain (forestG H par).Adj :=
    List.isChain_reverse.2 (hch.imp fun _ _ h => h.symm)
  have hhR : L.reverse.head? = some j := by rw [List.head?_reverse]; exact hlast
  have hlR : L.reverse.getLast? = some y := by rw [List.getLast?_reverse]; exact hhead
  obtain ⟨hry, hdy, hty, harm⟩ := pe_ref_forest_from_root_arm hpar hndR hchR hj hhR hlR
  rw [List.length_reverse] at hdy
  refine ⟨hry, hdy, hty, fun k hk => ?_⟩
  have h1 := harm (L.length - 1 - k) (by rw [List.length_reverse]; omega)
  rw [List.getElem_reverse] at h1
  have hidx1 : L.length - 1 - (L.length - 1 - k) = k := by omega
  have hidx2 : L.reverse.length - 1 - (L.length - 1 - k) = k := by rw [List.length_reverse]; omega
  simpa [hidx1, hidx2] using h1

/-- Acyclicity of `forestG`: a `Nodup` chain of length `≥ 3` in `forestG` has no closing edge
from its last vertex to its first vertex. -/
private lemma pe_ref_forest_no_cycle (hpar : IsBFSForest H X par)
    {L : List V} (hnd : L.Nodup) (hch : L.IsChain (forestG H par).Adj) (hlen : 3 ≤ L.length) :
    ¬ (forestG H par).Adj L[L.length - 1] L[0] := by
  intro hclose
  have hne : (Finset.univ : Finset (Fin L.length)).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨m, _, hm_max⟩ := Finset.exists_max_image Finset.univ
    (fun k : Fin L.length => depth H X L[k.1]) hne
  let prev : Fin L.length := if h0 : m.1 = 0 then ⟨L.length - 1, by omega⟩ else ⟨m.1 - 1, by omega⟩
  let next : Fin L.length := if hl : m.1 + 1 = L.length then ⟨0, by omega⟩ else ⟨m.1 + 1, by omega⟩
  have hprev_val : prev.1 = if m.1 = 0 then L.length - 1 else m.1 - 1 := by
    simp only [prev]; split_ifs <;> rfl
  have hnext_val : next.1 = if m.1 + 1 = L.length then 0 else m.1 + 1 := by
    simp only [next]; split_ifs <;> rfl
  have hprev_ne_next : prev ≠ next := by
    intro heq
    have hv : prev.1 = next.1 := congrArg Fin.val heq
    rw [hprev_val, hnext_val] at hv
    split_ifs at hv <;> omega
  have hL_ne : L[prev.1] ≠ L[next.1] := fun h =>
    hprev_ne_next ((List.nodup_iff_injective_getElem.1 hnd) h)
  have hadj_prev : (forestG H par).Adj L[m.1] L[prev.1] := by
    simp only [prev]
    split_ifs with h0
    · simp only [h0]; exact hclose.symm
    · have h := List.isChain_iff_getElem.1 hch (m.1 - 1) (by omega)
      have hidx : m.1 - 1 + 1 = m.1 := by omega
      simp only [hidx] at h
      exact h.symm
  have hadj_next : (forestG H par).Adj L[m.1] L[next.1] := by
    simp only [next]
    split_ifs with hl
    · have hm_eq : m.1 = L.length - 1 := by omega
      simp only [hm_eq]; exact hclose
    · exact List.isChain_iff_getElem.1 hch m.1 (by omega)
  have hpar_of_adj : ∀ k : Fin L.length, (forestG H par).Adj L[m.1] L[k.1] →
      par L[m.1] = some L[k.1] := by
    intro k hadj
    rcases hadj.2 with h1 | h2
    · exact h1
    · exfalso
      obtain ⟨_, _, _, hdep⟩ := pe_ref_par_some hpar h2
      have hle := hm_max k (Finset.mem_univ k)
      omega
  have hp1 := hpar_of_adj prev hadj_prev
  have hp2 := hpar_of_adj next hadj_next
  exact hL_ne (Option.some.inj (hp1.symm.trans hp2))

private lemma pe_ref_getLast?_cons_of_ne_nil {α : Type*} (a : α) {l : List α} (hl : l ≠ []) :
    (a :: l).getLast? = l.getLast? := by
  cases l with
  | nil => exact absurd rfl hl
  | cons b l' => simp

/-- Uniqueness of simple paths in `forestG`: two `Nodup` chains with the same start and end
vertices are equal. -/
private lemma pe_ref_forest_path_unique (hpar : IsBFSForest H X par) :
    ∀ n : ℕ, ∀ L₁ L₂ : List V, L₁.length + L₂.length ≤ n →
      L₁.Nodup → L₂.Nodup →
      L₁.IsChain (forestG H par).Adj → L₂.IsChain (forestG H par).Adj →
      L₁.head? = L₂.head? → L₁.getLast? = L₂.getLast? → L₁ = L₂ := by
  intro n
  induction n with
  | zero =>
    intro L₁ L₂ hlen _ _ _ _ _ _
    have h1 : L₁.length = 0 := by omega
    have h2 : L₂.length = 0 := by omega
    rw [List.eq_nil_of_length_eq_zero h1, List.eq_nil_of_length_eq_zero h2]
  | succ n ih =>
    intro L₁ L₂ hlen hnd₁ hnd₂ hch₁ hch₂ hh hl
    cases L₁ with
    | nil =>
      cases L₂ with
      | nil => rfl
      | cons _ _ => simp at hh
    | cons a r₁ =>
      cases L₂ with
      | nil => simp at hh
      | cons a' r₂ =>
        simp only [List.head?_cons, Option.some.injEq] at hh
        subst hh
        cases r₁ with
        | nil =>
          cases r₂ with
          | nil => rfl
          | cons b r₂' =>
            exfalso
            simp only [List.getLast?_singleton, List.getLast?_cons_cons] at hl
            have ha_mem : a ∈ b :: r₂' := by
              have hne : (b :: r₂') ≠ [] := List.cons_ne_nil _ _
              have : (b :: r₂').getLast hne = a := by
                rw [List.getLast?_eq_some_getLast hne] at hl
                exact Option.some.inj hl.symm
              rw [← this]; exact List.getLast_mem hne
            exact (List.nodup_cons.1 hnd₂).1 ha_mem
        | cons b₁ r₁' =>
          cases r₂ with
          | nil =>
            exfalso
            simp only [List.getLast?_singleton, List.getLast?_cons_cons] at hl
            have ha_mem : a ∈ b₁ :: r₁' := by
              have hne : (b₁ :: r₁') ≠ [] := List.cons_ne_nil _ _
              have : (b₁ :: r₁').getLast hne = a := by
                rw [List.getLast?_eq_some_getLast hne] at hl
                exact Option.some.inj hl
              rw [← this]; exact List.getLast_mem hne
            exact (List.nodup_cons.1 hnd₁).1 ha_mem
          | cons b₂ r₂' =>
            by_cases hb : b₁ = b₂
            · subst hb
              congr 1
              refine ih (b₁ :: r₁') (b₁ :: r₂') (by simp at hlen ⊢; omega)
                (List.nodup_cons.1 hnd₁).2 (List.nodup_cons.1 hnd₂).2
                (List.isChain_cons.1 hch₁).2 (List.isChain_cons.1 hch₂).2 rfl ?_
              simpa only [List.getLast?_cons_cons] using hl
            · exfalso
              set A := b₁ :: r₁'
              set B := b₂ :: r₂'
              have hAne : A ≠ [] := List.cons_ne_nil _ _
              have hBne : B ≠ [] := List.cons_ne_nil _ _
              have hlast_eq : A.getLast hAne = B.getLast hBne := by
                have hl' : A.getLast? = B.getLast? := by
                  simpa only [A, B, List.getLast?_cons_cons] using hl
                rw [List.getLast?_eq_some_getLast hAne, List.getLast?_eq_some_getLast hBne] at hl'
                exact Option.some.inj hl'
              have hex : ∃ k : Fin A.length, A[k.1] ∈ B := by
                refine ⟨⟨A.length - 1, by simp [A]⟩, ?_⟩
                have : A[A.length - 1]'(by simp [A]) = A.getLast hAne := by
                  rw [List.getLast_eq_getElem]
                rw [this, hlast_eq]
                exact List.getLast_mem hBne
              let S := Finset.univ.filter (fun k : Fin A.length => A[k.1] ∈ B)
              have hSne : S.Nonempty := by
                obtain ⟨k, hk⟩ := hex; exact ⟨k, Finset.mem_filter.2 ⟨Finset.mem_univ _, hk⟩⟩
              let k₀ := S.min' hSne
              have hk₀_mem : A[k₀.1] ∈ B := (Finset.mem_filter.1 (Finset.min'_mem S hSne)).2
              have hk₀_min : ∀ j : Fin A.length, j.1 < k₀.1 → A[j.1] ∉ B := by
                intro j hj hmem
                have hle : k₀ ≤ j := Finset.min'_le S j (Finset.mem_filter.2 ⟨Finset.mem_univ _, hmem⟩)
                exact absurd hle (not_le.2 hj)
              obtain ⟨m, hm_lt, hm_eq⟩ := List.getElem_of_mem hk₀_mem
              let C₁ := a :: A.take (k₀.1 + 1)
              let C₂ := (B.take m).reverse
              let C := C₁ ++ C₂
              have ha_notA : a ∉ A := (List.nodup_cons.1 hnd₁).1
              have ha_notB : a ∉ B := (List.nodup_cons.1 hnd₂).1
              have hndA : A.Nodup := (List.nodup_cons.1 hnd₁).2
              have hndB : B.Nodup := (List.nodup_cons.1 hnd₂).2
              have hC_nd : C.Nodup := by
                refine List.nodup_append.2 ⟨?_, ?_, ?_⟩
                · exact List.nodup_cons.2 ⟨fun h => ha_notA (List.mem_of_mem_take h), hndA.take⟩
                · exact List.nodup_reverse.2 hndB.take
                · intro x hx₁ y hy₂ hxy
                  subst hxy
                  rw [List.mem_reverse] at hy₂
                  have hxB : x ∈ B := List.mem_of_mem_take hy₂
                  rcases List.mem_cons.1 hx₁ with rfl | hx₁
                  · exact ha_notB hxB
                  · obtain ⟨j, hj_lt, hj_eq⟩ := List.getElem_of_mem hx₁
                    rw [List.length_take] at hj_lt
                    rw [List.getElem_take] at hj_eq
                    have hjA : j < A.length := by omega
                    by_cases hjk : j < k₀.1
                    · exact hk₀_min ⟨j, hjA⟩ hjk (hj_eq ▸ hxB)
                    · have hjeq : j = k₀.1 := by omega
                      subst hjeq
                      obtain ⟨t, ht_lt, ht_eq⟩ := List.getElem_of_mem hy₂
                      rw [List.length_take] at ht_lt
                      rw [List.getElem_take] at ht_eq
                      have heqB : B[t]'(by omega) = B[m] := by rw [ht_eq, ← hj_eq, hm_eq]
                      have ht_eq_m : t = m := congrArg Fin.val
                        ((List.nodup_iff_injective_getElem.1 hndB)
                          (a₁ := ⟨t, by omega⟩) (a₂ := ⟨m, hm_lt⟩) heqB)
                      omega
              have hC₁_ch : C₁.IsChain (forestG H par).Adj := by
                have := hch₁.take (k₀.1 + 2)
                simpa [C₁, A] using this
              have hC₂_ch : C₂.IsChain (forestG H par).Adj :=
                List.isChain_reverse.2 (((List.isChain_cons.1 hch₂).2.take m).imp fun _ _ h => h.symm)
              have hC_ch : C.IsChain (forestG H par).Adj := by
                refine hC₁_ch.append hC₂_ch ?_
                intro u hu v hv
                have hu_eq : u = A[k₀.1] := by
                  have hlenT : (A.take (k₀.1 + 1)).length = k₀.1 + 1 := by
                    rw [List.length_take]; omega
                  have hneT : A.take (k₀.1 + 1) ≠ [] := by
                    intro h; rw [h] at hlenT; simp at hlenT
                  have hlastC₁ : C₁.getLast? = (A.take (k₀.1 + 1)).getLast? :=
                    pe_ref_getLast?_cons_of_ne_nil a hneT
                  have hu' : (A.take (k₀.1 + 1)).getLast? = some u := by
                    simpa [hlastC₁] using hu
                  rw [List.getLast?_eq_getElem?, hlenT, Nat.add_sub_cancel,
                    List.getElem?_eq_getElem (by rw [hlenT]; omega), List.getElem_take,
                    Option.some.injEq] at hu'
                  exact hu'.symm
                have hm_pos : 0 < m := by
                  by_contra h0
                  have hm0 : m = 0 := by omega
                  subst hm0
                  simp [C₂] at hv
                have hv_eq : v = B[m - 1]'(by omega) := by
                  have hv' : C₂.head? = some v := by simpa using hv
                  rw [show C₂ = (B.take m).reverse from rfl, List.head?_reverse,
                    List.getLast?_eq_getElem?] at hv'
                  have hlenT : (B.take m).length = m := by rw [List.length_take]; omega
                  rw [hlenT, List.getElem?_eq_getElem (by rw [hlenT]; omega), List.getElem_take,
                    Option.some.injEq] at hv'
                  exact hv'.symm
                rw [hu_eq, hv_eq, ← hm_eq]
                have hadjB := List.isChain_iff_getElem.1 (List.isChain_cons.1 hch₂).2 (m - 1) (by omega)
                have hidx : m - 1 + 1 = m := by omega
                simp only [hidx] at hadjB
                exact hadjB.symm
              have hC_len : 3 ≤ C.length := by
                have hlen1 : C₁.length = k₀.1 + 2 := by
                  simp only [C₁, List.length_cons, List.length_take]; omega
                have hlen2 : C₂.length = m := by
                  simp only [C₂, List.length_reverse, List.length_take]; omega
                have hsum_ge : 1 ≤ k₀.1 + m := by
                  by_contra h0
                  have hk0 : k₀.1 = 0 := by omega
                  have hm0 : m = 0 := by omega
                  have := hm_eq
                  simp only [hk0, hm0, A, B, List.getElem_cons_zero] at this
                  exact hb this.symm
                simp only [C, List.length_append, hlen1, hlen2]; omega
              have hC0 : C[0]'(by omega) = a := by simp [C, C₁]
              have hClast_adj : (forestG H par).Adj (C[C.length - 1]'(by omega)) (C[0]'(by omega)) := by
                rw [hC0]
                by_cases hm0 : m = 0
                · have hC₂_nil : C₂ = [] := by simp [C₂, hm0]
                  have hC_eq : C = C₁ := by simp [C, hC₂_nil]
                  have hlen1 : C₁.length = k₀.1 + 2 := by
                    simp only [C₁, List.length_cons, List.length_take]; omega
                  have hlast_val : C[C.length - 1]'(by omega) = b₂ := by
                    have h1 : C[C.length - 1]'(by omega) = C₁[k₀.1 + 1]'(by omega) := by
                      simp only [hC_eq, hlen1]
                      rfl
                    rw [h1]
                    simp only [C₁, List.getElem_cons_succ, List.getElem_take]
                    rw [← hm_eq]
                    simp [hm0, B]
                  rw [hlast_val]
                  exact ((List.isChain_cons.1 hch₂).1 b₂ (by simp [B])).symm
                · have hlen2 : C₂.length = m := by
                    simp only [C₂, List.length_reverse, List.length_take]; omega
                  have hlast_val : C[C.length - 1]'(by omega) = b₂ := by
                    rw [List.getElem_append_right (by simp only [C, List.length_append]; omega)]
                    have hidx : C.length - 1 - C₁.length = m - 1 := by
                      simp only [C, List.length_append, hlen2]; omega
                    simp only [hidx, C₂, List.getElem_reverse, List.length_take,
                      Nat.min_eq_left hm_lt.le, List.getElem_take]
                    simp [B]
                  rw [hlast_val]
                  exact ((List.isChain_cons.1 hch₂).1 b₂ (by simp [B])).symm
              exact pe_ref_forest_no_cycle hpar hC_nd hC_ch hC_len hClast_adj

/-- Every `forestG`-chain preserves `treeRoot`. -/
private lemma pe_ref_treeRoot_of_forestChain (hpar : IsBFSForest H X par) :
    ∀ {L : List V}, L.IsChain (forestG H par).Adj →
      ∀ x ∈ L, ∀ y ∈ L, treeRoot H X par x = treeRoot H X par y := by
  intro L hch
  induction L with
  | nil => intro x hx; simp at hx
  | cons a rest ih =>
    cases rest with
    | nil =>
      intro x hx y hy
      simp only [List.mem_singleton] at hx hy
      rw [hx, hy]
    | cons b rest' =>
      have hadj : (forestG H par).Adj a b := (List.isChain_cons.1 hch).1 b (by simp)
      have hab : treeRoot H X par a = treeRoot H X par b := pe_ref_treeRoot_of_forestAdj hpar hadj
      have ih' := ih (List.isChain_cons.1 hch).2
      intro x hx y hy
      rcases List.mem_cons.1 hx with rfl | hx' <;> rcases List.mem_cons.1 hy with rfl | hy'
      · rfl
      · exact hab.trans (ih' b (List.mem_cons_self) y hy')
      · exact (ih' x hx' b (List.mem_cons_self)).trans hab.symm
      · exact ih' x hx' y hy'

/-- The augmented forest `forestG H par` plus one chord `s(x, y)` between distinct trees. -/
private def pe_ref_augG (H : SimpleGraph V) (par : V → Option V) (x y : V) : SimpleGraph V where
  Adj u v := (forestG H par).Adj u v ∨ (u ≠ v ∧ s(u, v) = s(x, y))
  symm := ⟨fun u v h => h.elim (fun h1 => Or.inl h1.symm)
    (fun ⟨hne, h2⟩ => Or.inr ⟨hne.symm, by rw [Sym2.eq_swap]; exact h2⟩)⟩
  loopless := ⟨fun u h => h.elim (fun h1 => (forestG H par).loopless.irrefl u h1)
    (fun ⟨hne, _⟩ => hne rfl)⟩

/-- Any `Nodup` chain in `pe_ref_augG H par x y` with `treeRoot x ≠ treeRoot y` uses the edge
`s(x, y)` at most once, so `pe_ref_augG` has unique simple paths. -/
private lemma pe_ref_augG_path_unique (hpar : IsBFSForest H X par) {x y : V}
    (htr : treeRoot H X par x ≠ treeRoot H X par y)
    {L₁ L₂ : List V} (hnd₁ : L₁.Nodup) (hnd₂ : L₂.Nodup)
    (hch₁ : L₁.IsChain (pe_ref_augG H par x y).Adj)
    (hch₂ : L₂.IsChain (pe_ref_augG H par x y).Adj)
    (hh : L₁.head? = L₂.head?) (hl : L₁.getLast? = L₂.getLast?) : L₁ = L₂ := by
  classical
  have hsplit : ∀ L : List V, L.Nodup → L.IsChain (pe_ref_augG H par x y).Adj →
      L.IsChain (forestG H par).Adj ∨
      ∃ (k : ℕ) (hk : k + 1 < L.length),
        s(L[k], L[k + 1]) = s(x, y) ∧
        (L.take (k + 1)).IsChain (forestG H par).Adj ∧
        (L.drop (k + 1)).IsChain (forestG H par).Adj := by
    intro L hnd hch
    by_cases hf : L.IsChain (forestG H par).Adj
    · exact Or.inl hf
    · right
      have hex : ∃ k : Fin L.length, ∃ hk : k.1 + 1 < L.length,
          ¬ (forestG H par).Adj L[k.1] L[k.1 + 1] := by
        by_contra hnone
        push Not at hnone
        apply hf
        rw [List.isChain_iff_getElem]
        intro k hk
        exact hnone ⟨k, by omega⟩ hk
      let S := Finset.univ.filter (fun k : Fin L.length => ∃ hk : k.1 + 1 < L.length,
        ¬ (forestG H par).Adj L[k.1] L[k.1 + 1])
      have hSne : S.Nonempty := by
        obtain ⟨k, hk⟩ := hex; exact ⟨k, Finset.mem_filter.2 ⟨Finset.mem_univ _, hk⟩⟩
      let k₀ := S.min' hSne
      obtain ⟨hk₀_lt, hk₀_nf⟩ := (Finset.mem_filter.1 (Finset.min'_mem S hSne)).2
      have hk₀_eq : s(L[k₀.1], L[k₀.1 + 1]) = s(x, y) := by
        rcases List.isChain_iff_getElem.1 hch k₀.1 hk₀_lt with h1 | ⟨_, h2⟩
        · exact absurd h1 hk₀_nf
        · exact h2
      refine ⟨k₀.1, hk₀_lt, hk₀_eq, ?_, ?_⟩
      · rw [List.isChain_iff_getElem]
        intro j hj
        simp only [List.length_take] at hj
        have hj1 : j + 1 < k₀.1 + 1 := (Nat.lt_min.1 hj).1
        have hj2 : j + 1 < L.length := (Nat.lt_min.1 hj).2
        rw [List.getElem_take, List.getElem_take]
        by_contra hnf
        have hle : k₀ ≤ ⟨j, by omega⟩ :=
          Finset.min'_le S ⟨j, by omega⟩ (Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨hj2, hnf⟩⟩)
        exact absurd hle (not_le.2 (show j < k₀.1 by omega))
      · rw [List.isChain_iff_getElem]
        intro j hj
        simp only [List.length_drop] at hj
        rw [List.getElem_drop, List.getElem_drop]
        have hadj := List.isChain_iff_getElem.1 hch (k₀.1 + 1 + j) (by omega)
        rcases hadj with h1 | ⟨_, h2⟩
        · exact h1
        · exfalso
          have h2' : s(L[k₀.1 + 1 + j]'(by omega), L[k₀.1 + 1 + j + 1]'(by omega)) =
              s(L[k₀.1], L[k₀.1 + 1]) := h2.trans hk₀_eq.symm
          rcases Sym2.eq_iff.1 h2' with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · have hval : k₀.1 + 1 + j = k₀.1 := congrArg Fin.val ((List.nodup_iff_injective_getElem.1 hnd)
              (a₁ := ⟨k₀.1 + 1 + j, by omega⟩) (a₂ := ⟨k₀.1, by omega⟩) ha)
            omega
          · have hval : k₀.1 + 1 + j + 1 = k₀.1 := congrArg Fin.val ((List.nodup_iff_injective_getElem.1 hnd)
              (a₁ := ⟨k₀.1 + 1 + j + 1, by omega⟩) (a₂ := ⟨k₀.1, by omega⟩) hb)
            omega
  cases L₁ with
  | nil =>
    cases L₂ with
    | nil => rfl
    | cons _ _ => simp at hh
  | cons a r₁ =>
    cases L₂ with
    | nil => simp at hh
    | cons a' r₂ =>
      simp only [List.head?_cons, Option.some.injEq] at hh
      subst hh
      set L₁ := a :: r₁
      set L₂ := a :: r₂
      have hne₁ : L₁ ≠ [] := List.cons_ne_nil _ _
      have hne₂ : L₂ ≠ [] := List.cons_ne_nil _ _
      set b := L₁.getLast hne₁
      have hb₁ : L₁.getLast? = some b := List.getLast?_eq_some_getLast hne₁
      have hb₂ : L₂.getLast? = some b := hl.symm.trans hb₁
      have ha₁ : a ∈ L₁ := List.mem_cons_self
      have ha₂ : a ∈ L₂ := List.mem_cons_self
      have hb₁_mem : b ∈ L₁ := List.getLast_mem hne₁
      have hb₂_mem : b ∈ L₂ := by
        rw [List.getLast?_eq_some_getLast hne₂] at hb₂
        rw [← Option.some.inj hb₂]; exact List.getLast_mem hne₂
      have hdir : ∀ L : List V, L.head? = some a → L.getLast? = some b →
          ∀ k (hk : k + 1 < L.length), s(L[k], L[k + 1]) = s(x, y) →
          (L.take (k + 1)).IsChain (forestG H par).Adj →
          (L.drop (k + 1)).IsChain (forestG H par).Adj →
          (treeRoot H X par a = treeRoot H X par x ∧ treeRoot H X par b = treeRoot H X par y ∧
            L[k] = x ∧ L[k + 1] = y) ∨
          (treeRoot H X par a = treeRoot H X par y ∧ treeRoot H X par b = treeRoot H X par x ∧
            L[k] = y ∧ L[k + 1] = x) := by
        intro L hhL hlL k hk heq ht hd
        have haT : a ∈ L.take (k + 1) := by
          cases L with
          | nil => simp at hhL
          | cons u _ =>
            simp only [List.head?_cons, Option.some.injEq] at hhL; subst hhL; simp
        have hLkT : L[k] ∈ L.take (k + 1) := by
          have : L[k] = (L.take (k + 1))[k]'(by rw [List.length_take]; omega) := by
            rw [List.getElem_take]
          rw [this]; exact List.getElem_mem _
        have hLknD : L[k + 1] ∈ L.drop (k + 1) := by
          have : L[k + 1] = (L.drop (k + 1))[0]'(by rw [List.length_drop]; omega) := by
            simp [List.getElem_drop]
          rw [this]; exact List.getElem_mem _
        have hbD : b ∈ L.drop (k + 1) := by
          have hneL : L ≠ [] := by intro h; rw [h] at hhL; simp at hhL
          have hlast_eq : L[L.length - 1]'(by omega) = b := by
            rw [List.getLast?_eq_some_getLast hneL] at hlL
            rw [← Option.some.inj hlL, List.getLast_eq_getElem]
          have : L[L.length - 1]'(by omega) =
              (L.drop (k + 1))[L.length - 1 - (k + 1)]'(by rw [List.length_drop]; omega) := by
            rw [List.getElem_drop]; congr 1; omega
          rw [← hlast_eq, this]; exact List.getElem_mem _
        have hta := pe_ref_treeRoot_of_forestChain hpar ht a haT L[k] hLkT
        have htb := pe_ref_treeRoot_of_forestChain hpar hd b hbD L[k + 1] hLknD
        rcases Sym2.eq_iff.1 heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨hta.trans (by rw [h1]), htb.trans (by rw [h2]), h1, h2⟩
        · exact Or.inr ⟨hta.trans (by rw [h1]), htb.trans (by rw [h2]), h1, h2⟩
      rcases hsplit L₁ hnd₁ hch₁ with hf₁ | ⟨k₁, hk₁, heq₁, ht₁, hd₁⟩
      · rcases hsplit L₂ hnd₂ hch₂ with hf₂ | ⟨k₂, hk₂, heq₂, ht₂, hd₂⟩
        · exact pe_ref_forest_path_unique hpar (L₁.length + L₂.length) L₁ L₂ le_rfl
            hnd₁ hnd₂ hf₁ hf₂ rfl hl
        · exfalso
          have htr_eq := pe_ref_treeRoot_of_forestChain hpar hf₁ a ha₁ b hb₁_mem
          rcases hdir L₂ rfl hb₂ k₂ hk₂ heq₂ ht₂ hd₂ with ⟨h1, h2, _, _⟩ | ⟨h1, h2, _, _⟩
          · exact htr (h1.symm.trans (htr_eq.trans h2))
          · exact htr (h2.symm.trans (htr_eq.symm.trans h1))
      · rcases hsplit L₂ hnd₂ hch₂ with hf₂ | ⟨k₂, hk₂, heq₂, ht₂, hd₂⟩
        · exfalso
          have htr_eq := pe_ref_treeRoot_of_forestChain hpar hf₂ a ha₂ b hb₂_mem
          rcases hdir L₁ rfl hb₁ k₁ hk₁ heq₁ ht₁ hd₁ with ⟨h1, h2, _, _⟩ | ⟨h1, h2, _, _⟩
          · exact htr (h1.symm.trans (htr_eq.trans h2))
          · exact htr (h2.symm.trans (htr_eq.symm.trans h1))
        · have hsame : L₁[k₁] = L₂[k₂] ∧ L₁[k₁ + 1] = L₂[k₂ + 1] := by
            rcases hdir L₁ rfl hb₁ k₁ hk₁ heq₁ ht₁ hd₁ with ⟨h1a, h1b, h1x, h1y⟩ | ⟨h1a, h1b, h1y, h1x⟩ <;>
            rcases hdir L₂ rfl hb₂ k₂ hk₂ heq₂ ht₂ hd₂ with ⟨h2a, h2b, h2x, h2y⟩ | ⟨h2a, h2b, h2y, h2x⟩
            · exact ⟨h1x.trans h2x.symm, h1y.trans h2y.symm⟩
            · exfalso; exact htr (h1a.symm.trans h2a)
            · exfalso; exact htr (h2a.symm.trans h1a)
            · exact ⟨h1y.trans h2y.symm, h1x.trans h2x.symm⟩
          have hT_eq : L₁.take (k₁ + 1) = L₂.take (k₂ + 1) := by
            refine pe_ref_forest_path_unique hpar _ _ _ le_rfl hnd₁.take hnd₂.take ht₁ ht₂ ?_ ?_
            · simp [L₁, L₂]
            · rw [List.getLast?_eq_getElem?, List.getLast?_eq_getElem?]
              have hl1 : (L₁.take (k₁ + 1)).length = k₁ + 1 := by rw [List.length_take]; omega
              have hl2 : (L₂.take (k₂ + 1)).length = k₂ + 1 := by rw [List.length_take]; omega
              rw [hl1, hl2, Nat.add_sub_cancel, Nat.add_sub_cancel,
                List.getElem?_eq_getElem (by rw [hl1]; omega),
                List.getElem?_eq_getElem (by rw [hl2]; omega),
                List.getElem_take, List.getElem_take, hsame.1]
          have hD_eq : L₁.drop (k₁ + 1) = L₂.drop (k₂ + 1) := by
            refine pe_ref_forest_path_unique hpar _ _ _ le_rfl hnd₁.drop hnd₂.drop hd₁ hd₂ ?_ ?_
            · rw [List.head?_eq_getElem?, List.head?_eq_getElem?,
                List.getElem?_eq_getElem (by rw [List.length_drop]; omega),
                List.getElem?_eq_getElem (by rw [List.length_drop]; omega),
                List.getElem_drop, List.getElem_drop]
              simpa using congrArg some hsame.2
            · rw [List.getLast?_drop, List.getLast?_drop, if_neg (by omega), if_neg (by omega), hl]
          rw [← List.take_append_drop (k₁ + 1) L₁, ← List.take_append_drop (k₂ + 1) L₂, hT_eq, hD_eq]

/-- Unique bridge between two disjoint nonempty simple paths `A` and `B` in `forestG`:
if some `forestG`-path connects a vertex of `A` to a vertex of `B`, there are attachment indices
`i₀ < A.length` and `j₀ < B.length` such that every simple `forestG`-path from `A[i]` to `B[j]`
has length (number of edges) at least `|i - i₀| + 1 + |j - j₀|`. -/
private lemma pe_ref_tree_bridge (hpar : IsBFSForest H X par)
    {A B : List V} (hndA : A.Nodup) (hndB : B.Nodup)
    (hchA : A.IsChain (forestG H par).Adj) (hchB : B.IsChain (forestG H par).Adj)
    (hdisj : ∀ x ∈ A, x ∉ B)
    (hconn : ∃ i : Fin A.length, ∃ j : Fin B.length, ∃ P : List V,
      P.Nodup ∧ P.IsChain (forestG H par).Adj ∧ P.head? = some A[i.1] ∧ P.getLast? = some B[j.1]) :
    ∃ (i₀ : Fin A.length) (j₀ : Fin B.length),
      ∀ (i : Fin A.length) (j : Fin B.length) (P : List V),
        P.Nodup → P.IsChain (forestG H par).Adj → P.head? = some A[i.1] → P.getLast? = some B[j.1] →
          ((i.1 - i₀.1) + (i₀.1 - i.1)) + 1 + ((j.1 - j₀.1) + (j₀.1 - j.1)) ≤ P.length - 1 := by
  let HasPath : ℕ → Prop := fun len =>
    ∃ (i : Fin A.length) (j : Fin B.length) (P : List V),
      P.Nodup ∧ P.IsChain (forestG H par).Adj ∧ P.head? = some A[i.1] ∧
        P.getLast? = some B[j.1] ∧ P.length = len
  have hexLen : ∃ len, HasPath len := by
    obtain ⟨i, j, P, h1, h2, h3, h4⟩ := hconn
    exact ⟨P.length, i, j, P, h1, h2, h3, h4, rfl⟩
  classical
  obtain ⟨i₀, j₀, P₀, hP₀_nd, hP₀_ch, hP₀_h, hP₀_l, hP₀_len⟩ := Nat.find_spec hexLen
  have hm₀_min : ∀ (i : Fin A.length) (j : Fin B.length) (P : List V),
      P.Nodup → P.IsChain (forestG H par).Adj → P.head? = some A[i.1] → P.getLast? = some B[j.1] →
        P₀.length ≤ P.length := fun i j P h1 h2 h3 h4 => by
    rw [hP₀_len]; exact Nat.find_min' hexLen ⟨i, j, P, h1, h2, h3, h4, rfl⟩
  have hP₀_ge2 : 2 ≤ P₀.length := by
    cases P₀ with
    | nil => simp at hP₀_h
    | cons u rest =>
      cases rest with
      | nil =>
        simp only [List.head?_cons, List.getLast?_singleton, Option.some.injEq] at hP₀_h hP₀_l
        have heqAB : A[i₀.1] = B[j₀.1] := hP₀_h.symm.trans hP₀_l
        have hmemB : A[i₀.1] ∈ B := by rw [heqAB]; exact List.getElem_mem _
        exact absurd hmemB (hdisj _ (List.getElem_mem _))
      | cons _ _ => simp
  have hP₀_avoidA : ∀ k (hk : 0 < k) (hklt : k < P₀.length), P₀[k] ∉ A := by
    intro k hk hklt hmem
    obtain ⟨i', hi', hi'_eq⟩ := List.getElem_of_mem hmem
    have hle := hm₀_min ⟨i', hi'⟩ j₀ (P₀.drop k) hP₀_nd.drop (hP₀_ch.drop k)
      (by rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by rw [List.length_drop]; omega)]
          simp [List.getElem_drop, hi'_eq])
      (by rw [List.getLast?_drop, if_neg (by omega), hP₀_l])
    rw [List.length_drop] at hle; omega
  have hP₀_avoidB : ∀ k (hklt : k + 1 < P₀.length), P₀[k] ∉ B := by
    intro k hklt hmem
    obtain ⟨j', hj', hj'_eq⟩ := List.getElem_of_mem hmem
    have htake_len : (P₀.take (k + 1)).length = k + 1 := by rw [List.length_take]; omega
    have hle := hm₀_min i₀ ⟨j', hj'⟩ (P₀.take (k + 1)) hP₀_nd.take (hP₀_ch.take (k + 1))
      (by cases P₀ with
          | nil => simp at hP₀_h
          | cons u _ => simpa using hP₀_h)
      (by rw [List.getLast?_eq_getElem?, htake_len, Nat.add_sub_cancel,
            List.getElem?_eq_getElem (by rw [htake_len]; omega), List.getElem_take, hj'_eq])
    rw [htake_len] at hle; omega
  have hslice : ∀ (C : List V), C.Nodup → C.IsChain (forestG H par).Adj →
      ∀ (p q : Fin C.length), ∃ S : List V, S.Nodup ∧ S.IsChain (forestG H par).Adj ∧
        S.head? = some C[p.1] ∧ S.getLast? = some C[q.1] ∧
        (∀ x ∈ S, x ∈ C) ∧ S.length = ((p.1 - q.1) + (q.1 - p.1)) + 1 := by
    intro C hndC hchC p q
    by_cases hpq : p.1 ≤ q.1
    · let S := (C.drop p.1).take (q.1 - p.1 + 1)
      have hlenS : S.length = q.1 - p.1 + 1 := by
        simp only [S, List.length_take, List.length_drop]; omega
      refine ⟨S, hndC.drop.take, (hchC.drop p.1).take _, ?_, ?_, ?_, ?_⟩
      · rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
        simp [S, List.getElem_take, List.getElem_drop]
      · rw [List.getLast?_eq_getElem?, hlenS, Nat.add_sub_cancel,
          List.getElem?_eq_getElem (by omega)]
        simp only [S, List.getElem_take, List.getElem_drop, Option.some.injEq]
        congr 1; omega
      · intro x hx; exact List.mem_of_mem_drop (List.mem_of_mem_take hx)
      · rw [hlenS]; omega
    · push Not at hpq
      let S0 := (C.drop q.1).take (p.1 - q.1 + 1)
      have hlenS0 : S0.length = p.1 - q.1 + 1 := by
        simp only [S0, List.length_take, List.length_drop]; omega
      let S := S0.reverse
      refine ⟨S, List.nodup_reverse.2 hndC.drop.take,
        List.isChain_reverse.2 (((hchC.drop q.1).take _).imp fun _ _ h => h.symm),
        ?_, ?_, ?_, ?_⟩
      · rw [show S = S0.reverse from rfl, List.head?_reverse, List.getLast?_eq_getElem?, hlenS0,
          Nat.add_sub_cancel, List.getElem?_eq_getElem (by omega)]
        simp only [S0, List.getElem_take, List.getElem_drop, Option.some.injEq]
        congr 1; omega
      · rw [show S = S0.reverse from rfl, List.getLast?_reverse, List.head?_eq_getElem?,
          List.getElem?_eq_getElem (by omega)]
        simp [S0, List.getElem_take, List.getElem_drop]
      · intro x hx
        rw [List.mem_reverse] at hx
        exact List.mem_of_mem_drop (List.mem_of_mem_take hx)
      · rw [List.length_reverse, hlenS0]; omega
  refine ⟨i₀, j₀, fun i j P hP_nd hP_ch hP_h hP_l => ?_⟩
  obtain ⟨SA, hSA_nd, hSA_ch, hSA_h, hSA_l, hSA_sub, hSA_len⟩ := hslice A hndA hchA i i₀
  obtain ⟨SB, hSB_nd, hSB_ch, hSB_h, hSB_l, hSB_sub, hSB_len⟩ := hslice B hndB hchB j₀ j
  have hP₀_cons : ∃ u r, P₀ = u :: r := by
    cases P₀ with
    | nil => simp at hP₀_ge2
    | cons u r => exact ⟨u, r, rfl⟩
  obtain ⟨u₀, r₀, hP₀_eq⟩ := hP₀_cons
  have hu₀_eq : u₀ = A[i₀.1] := by rw [hP₀_eq] at hP₀_h; simpa using hP₀_h
  have hr₀_ne : r₀ ≠ [] := by intro h; rw [hP₀_eq, h] at hP₀_ge2; simp at hP₀_ge2
  have hSB_cons : ∃ v s, SB = v :: s := by
    cases SB with
    | nil => simp at hSB_h
    | cons v s => exact ⟨v, s, rfl⟩
  obtain ⟨v₀, s₀, hSB_eq⟩ := hSB_cons
  have hv₀_eq : v₀ = B[j₀.1] := by rw [hSB_eq] at hSB_h; simpa using hSB_h
  have hr₀_last : r₀.getLast? = some B[j₀.1] := by
    rw [hP₀_eq, pe_ref_getLast?_cons_of_ne_nil u₀ hr₀_ne] at hP₀_l; exact hP₀_l
  let Q := SA ++ r₀ ++ s₀
  have hr₀_notA : ∀ x ∈ r₀, x ∉ A := by
    intro x hx
    obtain ⟨k, hk, hkeq⟩ := List.getElem_of_mem hx
    have h1 := hP₀_avoidA (k + 1) (Nat.succ_pos k) (by rw [hP₀_eq]; simp; omega)
    have hget : P₀[k + 1]'(by rw [hP₀_eq]; simp; omega) = r₀[k] := by simp [hP₀_eq]
    rw [hget, hkeq] at h1
    exact h1
  have hr₀_memB_last : ∀ x ∈ r₀, x ∈ B → x = B[j₀.1] := by
    intro x hx hxB
    obtain ⟨k, hk, hkeq⟩ := List.getElem_of_mem hx
    by_cases hlast : k + 1 = r₀.length
    · have hrl := hr₀_last
      rw [List.getLast?_eq_getElem?] at hrl
      have hk' : r₀.length - 1 = k := by omega
      rw [hk', List.getElem?_eq_getElem hk, Option.some.injEq] at hrl
      exact hkeq.symm.trans hrl
    · exfalso
      have h1 := hP₀_avoidB (k + 1) (by rw [hP₀_eq]; simp; omega)
      have hget : P₀[k + 1]'(by rw [hP₀_eq]; simp; omega) = r₀[k] := by simp [hP₀_eq]
      rw [hget, hkeq] at h1
      exact h1 hxB
  have hQ_nd : Q.Nodup := by
    have hnd_r₀ : r₀.Nodup := by rw [hP₀_eq] at hP₀_nd; exact (List.nodup_cons.1 hP₀_nd).2
    have hnd_s₀ : s₀.Nodup := by rw [hSB_eq] at hSB_nd; exact (List.nodup_cons.1 hSB_nd).2
    have hv₀_nots₀ : B[j₀.1] ∉ s₀ := by
      rw [hSB_eq, hv₀_eq] at hSB_nd; exact (List.nodup_cons.1 hSB_nd).1
    refine List.nodup_append.2 ⟨List.nodup_append.2 ⟨hSA_nd, hnd_r₀, ?_⟩, hnd_s₀, ?_⟩
    · intro x hx1 y hy2 hxy; subst hxy; exact hr₀_notA x hy2 (hSA_sub x hx1)
    · intro x hx1 y hy2 hxy; subst hxy
      have hxB : x ∈ B := hSB_sub x (by rw [hSB_eq]; exact List.mem_cons_of_mem _ hy2)
      rcases List.mem_append.1 hx1 with hxA | hxr
      · exact hdisj x (hSA_sub x hxA) hxB
      · exact hv₀_nots₀ (hr₀_memB_last x hxr hxB ▸ hy2)
  have hQ_ch : Q.IsChain (forestG H par).Adj := by
    have hr₀_ch : r₀.IsChain (forestG H par).Adj := by
      rw [hP₀_eq] at hP₀_ch; exact (List.isChain_cons.1 hP₀_ch).2
    have hs₀_ch : s₀.IsChain (forestG H par).Adj := by
      rw [hSB_eq] at hSB_ch; exact (List.isChain_cons.1 hSB_ch).2
    have h1 : (SA ++ r₀).IsChain (forestG H par).Adj := by
      refine hSA_ch.append hr₀_ch ?_
      intro a' ha' b' hb'
      have ha'' : SA.getLast? = some a' := by simpa using ha'
      rw [hSA_l, Option.some.injEq] at ha''; subst ha''
      rw [hP₀_eq] at hP₀_ch
      have := (List.isChain_cons.1 hP₀_ch).1 b' hb'
      rwa [hu₀_eq] at this
    refine h1.append hs₀_ch ?_
    intro a' ha' b' hb'
    have hlast1 : (SA ++ r₀).getLast? = r₀.getLast? := List.getLast?_append_of_ne_nil SA hr₀_ne
    have ha'' : r₀.getLast? = some a' := by simpa [hlast1] using ha'
    rw [hr₀_last, Option.some.injEq] at ha''; subst ha''
    rw [hSB_eq] at hSB_ch
    have := (List.isChain_cons.1 hSB_ch).1 b' hb'
    rwa [hv₀_eq] at this
  have hSA_ne : SA ≠ [] := by intro h; rw [h] at hSA_h; simp at hSA_h
  have hQ_h : Q.head? = some A[i.1] := by
    simp only [Q, List.append_assoc]
    rw [List.head?_append_of_ne_nil _ hSA_ne, hSA_h]
  have hQ_l : Q.getLast? = some B[j.1] := by
    by_cases hs₀ : s₀ = []
    · simp only [Q, hs₀, List.append_nil, List.getLast?_append_of_ne_nil SA hr₀_ne, hr₀_last]
      rw [hSB_eq, hs₀, List.getLast?_singleton] at hSB_l
      exact hv₀_eq.symm.trans (Option.some.inj hSB_l) ▸ rfl
    · rw [List.getLast?_append_of_ne_nil _ hs₀]
      rw [hSB_eq, pe_ref_getLast?_cons_of_ne_nil v₀ hs₀] at hSB_l
      exact hSB_l
  have hPQ : P = Q := pe_ref_forest_path_unique hpar (P.length + Q.length) P Q le_rfl
    hP_nd hQ_nd hP_ch hQ_ch (hP_h.trans hQ_h.symm) (hP_l.trans hQ_l.symm)
  have hQ_len : Q.length = SA.length + r₀.length + s₀.length := by
    simp [Q, List.length_append, Nat.add_assoc]
  have hr₀_len : r₀.length = P₀.length - 1 := by rw [hP₀_eq]; simp
  have hs₀_len : s₀.length = SB.length - 1 := by rw [hSB_eq]; simp
  rw [hPQ, hQ_len, hSA_len, hr₀_len, hs₀_len, hSB_len]
  omega

/-! ### `opaths` structural invariants -/

/-- Vertices visited by `Γ ∈ opathsN ord n T i j`: `Nodup`, `H`-adjacent, in `T`, ending at `j`. -/
private lemma pe_ref_opathsN_spec [DecidableRel H.Adj] {ord : Finset V → V → List V}
    (hord : SCGen.IsSlotOrder H ord) :
    ∀ (n : ℕ) (T : Finset V) (i j : V) (Γ : List (Finset V × V)),
      i ∈ T → Γ ∈ SCGen.opathsN ord n T i j →
      (opVerts i Γ).Nodup ∧ (opVerts i Γ).IsChain H.Adj ∧
      (∀ v ∈ opVerts i Γ, v ∈ T) ∧ (opVerts i Γ).getLast? = some j ∧
      (∀ k (hk : k < Γ.length), Γ[k].2 ∈ Γ[k].1 ∧ Γ[k].1 ⊆ T.erase i) ∧
      (∀ k (hk : k < Γ.length), ∀ w ∈ (T.erase i) \ Γ[k].1,
        (∃ (t : ℕ) (ht : t ≤ k), (opVerts i Γ)[t]'(by simp [opVerts]; omega) = w) ∨
        (∃ (t : ℕ) (ht : t ≤ k), H.Adj ((opVerts i Γ)[t]'(by simp [opVerts]; omega)) w ∧
          w ≠ (opVerts i Γ)[t + 1]'(by simp [opVerts]; omega) ∧
          ∀ s (hs : s ≤ t), w ≠ (opVerts i Γ)[s]'(by simp [opVerts]; omega))) := by
  intro n
  induction n with
  | zero => intro T i j Γ _ h; simp [SCGen.opathsN] at h
  | succ n ih =>
    intro T i j Γ hi hmem
    unfold SCGen.opathsN at hmem
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl, List.mem_singleton] at hmem
      subst hmem
      refine ⟨List.nodup_singleton i, List.isChain_singleton i,
        fun v hv => by
          have : v = i := by simpa [opVerts] using hv
          rw [this]; exact hi,
        by simp [opVerts], fun k hk => by simp at hk, fun k hk => by simp at hk⟩
    · rw [if_neg hij, List.mem_flatMap] at hmem
      obtain ⟨p, hp_kids, hγ_mem⟩ := hmem
      rw [List.mem_map] at hγ_mem
      obtain ⟨γ, hγ_op, rfl⟩ := hγ_mem
      obtain ⟨hp_sub, hp_ord⟩ := SCGen.mem_kids hp_kids
      have hp_mem : p.2 ∈ p.1 := SCGen.kids_root_mem (fun x hx => by
        have := ((hord T i).2 x).1 hx; exact mem_erase.2 ⟨this.2.1, this.1⟩) (hord T i).1 hp_kids
      have hip_adj : H.Adj i p.2 := (((hord T i).2 p.2).1 hp_ord).2.2
      obtain ⟨hnd, hch, hsub, hlast, hkv, hdel⟩ := ih p.1 p.2 j γ hp_mem hγ_op
      have hkids_diff : ∀ (R : Finset V) (l : List V), l.Nodup → ∀ q ∈ SCGen.kids R l,
          ∀ w ∈ R \ q.1, w ∈ l ∧ w ≠ q.2 := by
        intro R l
        induction l generalizing R with
        | nil => intro _ q hq; simp [SCGen.kids] at hq
        | cons u l ihL =>
          intro hndl q hq w hw
          simp only [SCGen.kids, List.mem_cons] at hq
          rcases hq with rfl | hq
          · simp at hw
          · rw [mem_sdiff] at hw
            by_cases hwu : w = u
            · subst hwu
              refine ⟨List.mem_cons_self, ?_⟩
              intro h
              have hmeml := (SCGen.mem_kids hq).2
              exact (List.nodup_cons.1 hndl).1 (h ▸ hmeml)
            · have hw' : w ∈ (R.erase u) \ q.1 :=
                mem_sdiff.2 ⟨mem_erase.2 ⟨hwu, hw.1⟩, hw.2⟩
              obtain ⟨h1, h2⟩ := ihL (R.erase u) (List.nodup_cons.1 hndl).2 q hq w hw'
              exact ⟨List.mem_cons_of_mem u h1, h2⟩
      have hi_not_p1 : i ∉ p.1 := fun h => (mem_erase.1 (hp_sub h)).1 rfl
      have hi_not_γ : i ∉ opVerts p.2 γ := fun h => hi_not_p1 (hsub i h)
      have hVerts_eq : opVerts i (p :: γ) = i :: opVerts p.2 γ := rfl
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hVerts_eq]; exact List.nodup_cons.2 ⟨hi_not_γ, hnd⟩
      · rw [hVerts_eq]
        exact List.isChain_cons.2 ⟨fun b hb => by
          have : p.2 = b := by simpa [opVerts] using hb
          rw [← this]; exact hip_adj, hch⟩
      · intro v hv
        rw [hVerts_eq, List.mem_cons] at hv
        rcases hv with rfl | hv
        · exact hi
        · exact (mem_erase.1 (hp_sub (hsub v hv))).2
      · rw [hVerts_eq, pe_ref_getLast?_cons_of_ne_nil i (by simp [opVerts])]; exact hlast
      · intro k hk
        cases k with
        | zero => exact ⟨hp_mem, hp_sub⟩
        | succ k =>
          obtain ⟨h1, h2⟩ := hkv k (by simp at hk; omega)
          exact ⟨h1, h2.trans ((erase_subset _ _).trans hp_sub)⟩
      · intro k hk w hw
        rw [mem_sdiff] at hw
        cases k with
        | zero =>
          obtain ⟨hw_ord, hw_ne⟩ := hkids_diff (T.erase i) (ord T i) (hord T i).1 p hp_kids w
            (mem_sdiff.2 hw)
          have hwi := ((hord T i).2 w).1 hw_ord
          right
          refine ⟨0, le_rfl, ?_, ?_, ?_⟩
          · simpa [opVerts] using hwi.2.2
          · simpa [opVerts] using hw_ne
          · intro s hs
            have hs0 : s = 0 := Nat.le_zero.1 hs
            subst hs0
            simpa [opVerts] using hwi.2.1
        | succ k =>
          have hk' : k < γ.length := by simp at hk; omega
          by_cases hwp1 : w ∈ p.1
          · by_cases hwp2 : w = p.2
            · left
              refine ⟨1, by omega, ?_⟩
              simp [opVerts, hwp2]
            · have hw' : w ∈ (p.1.erase p.2) \ γ[k].1 :=
                mem_sdiff.2 ⟨mem_erase.2 ⟨hwp2, hwp1⟩, hw.2⟩
              rcases hdel k hk' w hw' with ⟨t, ht, hteq⟩ | ⟨t, ht, hadj, hne1, hne2⟩
              · left; exact ⟨t + 1, by omega, by simpa [opVerts] using hteq⟩
              · right
                refine ⟨t + 1, by omega, by simpa [opVerts] using hadj,
                  by simpa [opVerts] using hne1, fun s hs => ?_⟩
                cases s with
                | zero => simpa [opVerts] using (mem_erase.1 hw.1).1
                | succ s => simpa [opVerts] using hne2 s (by omega)
          · obtain ⟨hw_ord, hw_ne⟩ := hkids_diff (T.erase i) (ord T i) (hord T i).1 p hp_kids w
              (mem_sdiff.2 ⟨hw.1, hwp1⟩)
            have hwi := ((hord T i).2 w).1 hw_ord
            right
            refine ⟨0, Nat.zero_le _, ?_, ?_, ?_⟩
            · simpa [opVerts] using hwi.2.2
            · simpa [opVerts] using hw_ne
            · intro s hs
              have hs0 : s = 0 := Nat.le_zero.1 hs
              subst hs0
              simpa [opVerts] using hwi.2.1

/-- Vertex lists are pairwise distinct across `opathsN ord n T i j` (`(opathsN ...).map (·.map Prod.snd)` is `Nodup`). -/
private lemma pe_ref_opathsN_nodup_verts [DecidableRel H.Adj] {ord : Finset V → V → List V}
    (hord : SCGen.IsSlotOrder H ord) :
    ∀ (n : ℕ) (T : Finset V) (i j : V),
      ((SCGen.opathsN ord n T i j).map (fun Γ => Γ.map Prod.snd)).Nodup := by
  intro n
  induction n with
  | zero => intro T i j; simp [SCGen.opathsN]
  | succ n ih =>
    intro T i j
    unfold SCGen.opathsN
    by_cases hij : i = j
    · rw [if_pos hij]; simp
    · rw [if_neg hij]
      have hkids_snd : ∀ (R : Finset V) (l : List V), (SCGen.kids R l).map Prod.snd = l := by
        intro R l
        induction l generalizing R with
        | nil => rfl
        | cons u l ihL => simp [SCGen.kids, ihL]
      have hkids_nd : ((SCGen.kids (T.erase i) (ord T i)).map Prod.snd).Nodup := by
        rw [hkids_snd]; exact (hord T i).1
      rw [List.map_flatMap]
      refine List.nodup_flatMap.2 ⟨?_, ?_⟩
      · intro p _
        rw [List.map_map]
        have hcomp : ((fun Γ : List (Finset V × V) => Γ.map Prod.snd) ∘ fun γ => p :: γ) =
            (fun l => p.2 :: l) ∘ (fun γ : List (Finset V × V) => γ.map Prod.snd) := by
          funext γ; simp
        rw [hcomp, ← List.map_map]
        exact (ih p.1 p.2 j).map (List.cons_injective)
      · rw [List.pairwise_iff_getElem]
        intro a b ha hb hab L hLa hLb
        rw [List.mem_map] at hLa hLb
        obtain ⟨γa, hγa, rfl⟩ := hLa
        obtain ⟨γb, hγb, heq⟩ := hLb
        rw [List.mem_map] at hγa hγb
        obtain ⟨γa', _, rfl⟩ := hγa
        obtain ⟨γb', _, rfl⟩ := hγb
        simp only [List.map_cons, List.cons.injEq] at heq
        have hne_snd : (SCGen.kids (T.erase i) (ord T i))[a].2 ≠
            (SCGen.kids (T.erase i) (ord T i))[b].2 := by
          intro h
          have hinj := List.nodup_iff_injective_getElem.1 hkids_nd
          have heq' : ((SCGen.kids (T.erase i) (ord T i)).map Prod.snd)[a]'(by simp; omega) =
              ((SCGen.kids (T.erase i) (ord T i)).map Prod.snd)[b]'(by simp; omega) := by
            simpa using h
          have hval : a = b := congrArg Fin.val
            (hinj (a₁ := ⟨a, by simp; omega⟩) (a₂ := ⟨b, by simp; omega⟩) heq')
          omega
        exact hne_snd heq.1.symm

/-- Consequence: `(opaths ord T i j).Nodup`, and two paths in `opaths` with the same vertex list are equal. -/
private lemma pe_ref_opaths_nodup [DecidableRel H.Adj] {ord : Finset V → V → List V}
    (hord : SCGen.IsSlotOrder H ord) (T : Finset V) (i j : V) :
    (SCGen.opaths ord T i j).Nodup :=
  List.Nodup.of_map _ (pe_ref_opathsN_nodup_verts hord (T.card + 1) T i j)

private lemma pe_ref_opaths_eq_of_verts [DecidableRel H.Adj] {ord : Finset V → V → List V}
    (hord : SCGen.IsSlotOrder H ord) {T : Finset V} {i j : V}
    {Γ₁ Γ₂ : List (Finset V × V)} (h₁ : Γ₁ ∈ SCGen.opaths ord T i j)
    (h₂ : Γ₂ ∈ SCGen.opaths ord T i j) (hv : Γ₁.map Prod.snd = Γ₂.map Prod.snd) : Γ₁ = Γ₂ := by
  have hnd := pe_ref_opathsN_nodup_verts hord (T.card + 1) T i j
  obtain ⟨k₁, hk₁, rfl⟩ := List.getElem_of_mem h₁
  obtain ⟨k₂, hk₂, rfl⟩ := List.getElem_of_mem h₂
  have hinj := List.nodup_iff_injective_getElem.1 hnd
  have heq : ((SCGen.opathsN ord (T.card + 1) T i j).map (fun Γ => Γ.map Prod.snd))[k₁]'(by simp; exact hk₁) =
      ((SCGen.opathsN ord (T.card + 1) T i j).map (fun Γ => Γ.map Prod.snd))[k₂]'(by simp; exact hk₂) := by
    simpa [SCGen.opaths] using hv
  have hk : k₁ = k₂ := congrArg Fin.val
    (hinj (a₁ := ⟨k₁, by simp; exact hk₁⟩) (a₂ := ⟨k₂, by simp; exact hk₂⟩) heq)
  subst hk; rfl

end forest_geo

/-! ## Section 3: (S12) Deletion change bound via MVT, `superMean_le`, and `psh_hc` -/

section s12

private lemma pe_ref_tanh_mono {a b : ℝ} (hab : a ≤ b) : Real.tanh a ≤ Real.tanh b := by
  rcases hab.eq_or_lt with rfl | hlt
  · exact le_rfl
  · have hcont : Continuous Real.tanh :=
      continuous_iff_continuousAt.2 fun x => (am_hasDerivAt_tanh x).continuousAt
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope Real.tanh (fun x => 1 / Real.cosh x ^ 2)
      hlt hcont.continuousOn (fun x _ => am_hasDerivAt_tanh x)
    have hpos : 0 < 1 / Real.cosh c ^ 2 := by have := Real.cosh_pos c; positivity
    have hdiv : 0 < (Real.tanh b - Real.tanh a) / (b - a) := hc ▸ hpos
    have hsub : 0 < Real.tanh b - Real.tanh a := by
      rwa [div_pos_iff_of_pos_right (by linarith)] at hdiv
    linarith

private lemma pe_ref_tanh_sq_am_A0 {d : ℕ} (hd : 2 ≤ d) :
    Real.tanh (am_A0 d) ^ 2 = pe_ref_pmax d := by
  have hlam := lamc_pos hd
  have hsinh : Real.sinh (am_A0 d) = Real.sqrt (lamc d) := by
    unfold am_A0; exact Real.sinh_arsinh _
  have hcosh2 : Real.cosh (am_A0 d) ^ 2 = 1 + lamc d := by
    rw [Real.cosh_sq', hsinh, Real.sq_sqrt hlam.le]
  rw [Real.tanh_eq_sinh_div_cosh, div_pow, hsinh, Real.sq_sqrt hlam.le, hcosh2]
  unfold pe_ref_pmax
  rw [add_comm]

/-- Mean value bound for `CriticalCounting.angF` with row weights `√(P_γ q_k)` (`proof/sparse.md:155`). -/
private lemma pe_ref_angF_mvt {d : ℕ} (hd : 2 ≤ d) {lam : ℝ} (hl0 : 0 ≤ lam) (_hl1 : lam ≤ lamc d)
    (a b : Fin d → ℝ) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ am_A0 d) (hb : ∀ i, 0 ≤ b i ∧ b i ≤ am_A0 d) :
    ∃ q : Fin d → ℝ, (∀ i, 0 ≤ q i ∧ q i ≤ pe_ref_pmax d) ∧
      |CriticalCounting.angF lam a - CriticalCounting.angF lam b| ≤
        ∑ i : Fin d, Real.sqrt (parentOcc lam q * q i) * |a i - b i| := by
  let f : ℝ → ℝ := fun t => CriticalCounting.angF lam (fun i => a i + t * (b i - a i))
  let df : ℝ → ℝ := fun t =>
    (Real.sqrt (1 + (Real.sqrt lam * ∏ i, (Real.cosh (a i + t * (b i - a i)))⁻¹) ^ 2))⁻¹ *
      (Real.sqrt lam * ((∏ i, (Real.cosh (a i + t * (b i - a i)))⁻¹) *
        -∑ i, Real.tanh (a i + t * (b i - a i)) * (b i - a i)))
  have hderiv : ∀ t : ℝ, HasDerivAt f (df t) t := fun t =>
    CriticalCounting.hasDerivAt_angF_line lam a (fun i => b i - a i) t
  have hcont : ContinuousOn f (Set.Icc 0 1) := fun t _ =>
    (hderiv t).continuousAt.continuousWithinAt
  obtain ⟨t, ht, hslope⟩ := exists_hasDerivAt_eq_slope f df zero_lt_one hcont
    (fun t _ => hderiv t)
  set z : Fin d → ℝ := fun i => a i + t * (b i - a i)
  set q : Fin d → ℝ := fun i => Real.tanh (z i) ^ 2
  have hz0 : ∀ i, 0 ≤ z i := fun i => by
    have : z i = (1 - t) * a i + t * b i := by simp only [z]; ring
    rw [this]
    exact add_nonneg (mul_nonneg (by linarith [ht.2]) (ha i).1)
      (mul_nonneg ht.1.le (hb i).1)
  have hzA : ∀ i, z i ≤ am_A0 d := fun i => by
    have : z i = (1 - t) * a i + t * b i := by simp only [z]; ring
    rw [this]
    have h1 := mul_le_mul_of_nonneg_left (ha i).2 (show 0 ≤ 1 - t by linarith [ht.2])
    have h2 := mul_le_mul_of_nonneg_left (hb i).2 ht.1.le
    linarith
  have hq : ∀ i, 0 ≤ q i ∧ q i ≤ pe_ref_pmax d := fun i => by
    refine ⟨sq_nonneg _, ?_⟩
    rw [← pe_ref_tanh_sq_am_A0 hd]
    exact pow_le_pow_left₀ (cs_tanh_nonneg (hz0 i)) (pe_ref_tanh_mono (hzA i)) 2
  refine ⟨q, hq, ?_⟩
  have hf0 : f 0 = CriticalCounting.angF lam a := by simp [f]
  have hf1 : f 1 = CriticalCounting.angF lam b := by
    simp only [f, one_mul, add_sub_cancel]
  have hfeq : CriticalCounting.angF lam a - CriticalCounting.angF lam b = -df t := by
    rw [← hf0, ← hf1]
    simp only [sub_zero, div_one] at hslope
    linarith
  set S : ℝ := ∏ i, (Real.cosh (z i))⁻¹
  have hS_pos : 0 < S := prod_pos fun i _ => inv_pos.2 (Real.cosh_pos _)
  have hS2 : S ^ 2 = ∏ i, (1 - q i) := by
    simp only [S, q, ← prod_pow]
    exact prod_congr rfl fun i _ => (CriticalCounting.one_sub_tanh_sq (z i)).symm
  have hS2_inv : (S ^ 2)⁻¹ = ∏ i, (1 - q i)⁻¹ := by
    rw [hS2, prod_inv_distrib]
  have hP_eq : (Real.sqrt (1 + (Real.sqrt lam * S) ^ 2))⁻¹ * (Real.sqrt lam * S) =
      Real.sqrt (parentOcc lam q) := by
    have hL0 : 0 ≤ (Real.sqrt (1 + (Real.sqrt lam * S) ^ 2))⁻¹ * (Real.sqrt lam * S) := by positivity
    have hR0 : 0 ≤ Real.sqrt (parentOcc lam q) := Real.sqrt_nonneg _
    have hS2_pos : 0 < S ^ 2 := sq_pos_of_pos hS_pos
    have hden_pos : 0 < 1 + (Real.sqrt lam * S) ^ 2 := by positivity
    have hP_nn : 0 ≤ parentOcc lam q := by
      unfold parentOcc
      have h1 : 0 < ∏ i, (1 - q i)⁻¹ := by rw [← hS2_inv]; exact inv_pos.2 hS2_pos
      positivity
    refine (sq_eq_sq₀ hL0 hR0).1 ?_
    rw [mul_pow, inv_pow, Real.sq_sqrt hden_pos.le, Real.sq_sqrt hP_nn, mul_pow, Real.sq_sqrt hl0]
    unfold parentOcc
    rw [← hS2_inv]
    have h1 : S ^ 2 ≠ 0 := hS2_pos.ne'
    have h2 : 1 + lam * S ^ 2 ≠ 0 := by positivity
    have h3 : (S ^ 2)⁻¹ + lam ≠ 0 := by positivity
    field_simp
  have hP_nn : 0 ≤ parentOcc lam q := by
    unfold parentOcc
    have h1 : 0 < ∏ i, (1 - q i)⁻¹ := by rw [← hS2_inv]; exact inv_pos.2 (sq_pos_of_pos hS_pos)
    positivity
  have hdf_eq : |df t| = Real.sqrt (parentOcc lam q) * |∑ i, Real.tanh (z i) * (b i - a i)| := by
    have h1 : df t = -(((Real.sqrt (1 + (Real.sqrt lam * S) ^ 2))⁻¹ * (Real.sqrt lam * S)) *
        (∑ i, Real.tanh (z i) * (b i - a i))) := by
      simp only [df, S, z]; ring
    rw [h1, abs_neg, hP_eq, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  rw [hfeq, abs_neg, hdf_eq]
  calc Real.sqrt (parentOcc lam q) * |∑ i, Real.tanh (z i) * (b i - a i)|
      ≤ Real.sqrt (parentOcc lam q) * ∑ i, |Real.tanh (z i) * (b i - a i)| :=
        mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (Real.sqrt_nonneg _)
    _ = ∑ i, Real.sqrt (parentOcc lam q * q i) * |a i - b i| := by
        rw [mul_sum]
        refine sum_congr rfl fun i _ => ?_
        rw [abs_mul, abs_of_nonneg (cs_tanh_nonneg (hz0 i)), abs_sub_comm,
          Real.sqrt_mul hP_nn (q i),
          show Real.sqrt (q i) = Real.tanh (z i) from Real.sqrt_sq (cs_tanh_nonneg (hz0 i))]
        ring

/-- Setting activities to `0` on `D` equals deleting `D` from the graph. -/
private lemma pe_ref_Zf_zero_on {V : Type*} [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (b : V → ℝ) (R D : Finset V) :
    SCGen.Zf H (fun x => if x ∈ D then 0 else b x) R = SCGen.Zf H b (R \ D) := by
  unfold SCGen.Zf
  have hsub : indepSets H (R \ D) ⊆ indepSets H R := by
    intro I hI
    rw [SCGen.op_mem_indepSets] at hI ⊢
    exact ⟨hI.1.trans sdiff_subset, hI.2⟩
  rw [← sum_subset hsub]
  · refine sum_congr rfl fun I hI => prod_congr rfl fun x hx => ?_
    have hxD : x ∉ D := (mem_sdiff.1 ((SCGen.op_mem_indepSets.1 hI).1 hx)).2
    dsimp only
    rw [if_neg hxD]
  · intro I hIR hInot
    have hex : ∃ x ∈ I, x ∈ D := by
      by_contra hnone
      push Not at hnone
      apply hInot
      rw [SCGen.op_mem_indepSets] at hIR ⊢
      exact ⟨fun x hx => mem_sdiff.2 ⟨hIR.1 hx, hnone x hx⟩, hIR.2⟩
    obtain ⟨x, hxI, hxD⟩ := hex
    exact prod_eq_zero hxI (if_pos hxD)

private lemma pe_ref_vacf_zero_on {V : Type*} [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (b : V → ℝ) (R D : Finset V) (v : V) :
    SCGen.vacf H (fun x => if x ∈ D then 0 else b x) R v = SCGen.vacf H b (R \ D) v := by
  unfold SCGen.vacf
  rw [pe_ref_Zf_zero_on, pe_ref_Zf_zero_on]
  congr 2
  ext x; simp only [mem_sdiff, mem_erase]; tauto

/-- Live depth bound for `opState`: every step shrinks `p.1.card` by at least `1`. -/
private lemma pe_ref_opState_card_le {V : Type*} [DecidableEq V] {H : SimpleGraph V}
    [DecidableRel H.Adj] {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder H ord) {d : ℕ} :
    ∀ (γ : List (Fin d)) (p q : Finset V × V), p.2 ∈ p.1 → SCGen.opState ord p γ = some q →
      q.1.card + γ.length ≤ p.1.card ∧ q.2 ∈ q.1 := by
  intro γ
  induction γ with
  | nil =>
    intro p q hp h
    simp only [SCGen.opState, Option.some.injEq] at h
    subst h
    exact ⟨by simp, hp⟩
  | cons k γ ih =>
    intro p q hp h
    simp only [SCGen.opState] at h
    cases hk : (SCGen.kids (p.1.erase p.2) (ord p.1 p.2))[(k : ℕ)]? with
    | none => rw [hk] at h; simp at h
    | some p' =>
      rw [hk] at h
      have hmem : p' ∈ SCGen.kids (p.1.erase p.2) (ord p.1 p.2) := List.mem_of_getElem? hk
      have hp'root : p'.2 ∈ p'.1 := SCGen.kids_root_mem (fun x hx => by
        have := ((hord p.1 p.2).2 x).1 hx; exact mem_erase.2 ⟨this.2.1, this.1⟩)
        (hord p.1 p.2).1 hmem
      have hp'sub : p'.1 ⊆ p.1.erase p.2 := (SCGen.mem_kids hmem).1
      obtain ⟨hcard, hqroot⟩ := ih p' q hp'root h
      have hle : p'.1.card + 1 ≤ p.1.card := by
        have := card_le_card hp'sub
        have hpos := card_pos.2 ⟨p.2, hp⟩
        rw [card_erase_of_mem hp] at this
        omega
      exact ⟨by simp; omega, hqroot⟩

private lemma pe_ref_opState_none_of_card {V : Type*} [DecidableEq V] {H : SimpleGraph V}
    [DecidableRel H.Adj] {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder H ord) {d : ℕ}
    {R : Finset V} {v : V} (hv : v ∈ R) {γ : List (Fin d)} (hlen : R.card ≤ γ.length) :
    SCGen.opState ord (R, v) γ = none := by
  cases h : SCGen.opState ord (R, v) γ with
  | none => rfl
  | some q =>
    obtain ⟨hcard, hqroot⟩ := pe_ref_opState_card_le hord γ (R, v) q hv h
    dsimp only at hcard
    have hqpos : 1 ≤ q.1.card := card_pos.2 ⟨q.2, hqroot⟩
    omega

/-- Vertex trace of a word `γ : List (Fin d)` in the ordered-deletion tree `(R, v)`. -/
private def pe_ref_opTrace {V : Type*} [DecidableEq V] (ord : Finset V → V → List V) {d : ℕ} :
    Finset V × V → List (Fin d) → List V
  | p, [] => [p.2]
  | p, k :: γ =>
    match (SCGen.kids (p.1.erase p.2) (ord p.1 p.2))[(k : ℕ)]? with
    | some p' => p.2 :: pe_ref_opTrace ord p' γ
    | none => [p.2]

private lemma pe_ref_opTrace_spec {V : Type*} [DecidableEq V] {H : SimpleGraph V}
    [DecidableRel H.Adj] {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder H ord) {d : ℕ} :
    ∀ (γ : List (Fin d)) (p q : Finset V × V), p.2 ∈ p.1 → SCGen.opState ord p γ = some q →
      (pe_ref_opTrace ord p γ).length = γ.length + 1 ∧
      (pe_ref_opTrace ord p γ).head? = some p.2 ∧
      (pe_ref_opTrace ord p γ).getLast? = some q.2 ∧
      (pe_ref_opTrace ord p γ).Nodup ∧
      (pe_ref_opTrace ord p γ).IsChain (SCClkRows.restr H p.1).Adj ∧
      (∀ u ∈ pe_ref_opTrace ord p γ, u ∈ p.1) := by
  intro γ
  induction γ with
  | nil =>
    intro p q hp h
    simp only [SCGen.opState, Option.some.injEq] at h
    subst h
    refine ⟨rfl, rfl, rfl, List.nodup_singleton _, List.isChain_singleton _, fun u hu => ?_⟩
    have hEq : u = p.2 := by simpa [pe_ref_opTrace] using hu
    rw [hEq]
    exact hp
  | cons k γ ih =>
    intro p q hp h
    simp only [SCGen.opState] at h
    cases hk : (SCGen.kids (p.1.erase p.2) (ord p.1 p.2))[(k : ℕ)]? with
    | none => rw [hk] at h; simp at h
    | some p' =>
      rw [hk] at h
      have hmem : p' ∈ SCGen.kids (p.1.erase p.2) (ord p.1 p.2) := List.mem_of_getElem? hk
      obtain ⟨hp'sub, hp'ord⟩ := SCGen.mem_kids hmem
      have hp'root : p'.2 ∈ p'.1 := SCGen.kids_root_mem (fun x hx => by
        have := ((hord p.1 p.2).2 x).1 hx; exact mem_erase.2 ⟨this.2.1, this.1⟩)
        (hord p.1 p.2).1 hmem
      have hadj : H.Adj p.2 p'.2 := (((hord p.1 p.2).2 p'.2).1 hp'ord).2.2
      have hp'_in_p : p'.2 ∈ p.1 := (mem_erase.1 (hp'sub hp'root)).2
      obtain ⟨hlen, hhead, hlast, hnd, hch, hsub⟩ := ih p' q hp'root h
      have htr : pe_ref_opTrace ord p (k :: γ) = p.2 :: pe_ref_opTrace ord p' γ := by
        simp [pe_ref_opTrace, hk]
      have hne : pe_ref_opTrace ord p' γ ≠ [] := by
        intro hnil; rw [hnil] at hhead; simp at hhead
      have hp_not_tr : p.2 ∉ pe_ref_opTrace ord p' γ := fun hm =>
        (mem_erase.1 (hp'sub (hsub p.2 hm))).1 rfl
      rw [htr]
      refine ⟨by simp [hlen], rfl, by rw [pe_ref_getLast?_cons_of_ne_nil p.2 hne, hlast],
        List.nodup_cons.2 ⟨hp_not_tr, hnd⟩, ?_, ?_⟩
      · refine List.isChain_cons.2 ⟨fun b hb => ?_, ?_⟩
        · have hb' : p'.2 = b := by simpa [hhead] using hb
          rw [← hb']
          exact ⟨hadj, hp, hp'_in_p⟩
        · exact hch.imp fun a b hab =>
            ⟨hab.1, (mem_erase.1 (hp'sub hab.2.1)).2, (mem_erase.1 (hp'sub hab.2.2)).2⟩
      · intro u hu
        rcases List.mem_cons.1 hu with rfl | hu
        · exact hp
        · exact (mem_erase.1 (hp'sub (hsub u hu))).2

/-- Injectivity of `pe_ref_opTrace` on live words. -/
private lemma pe_ref_opTrace_inj {V : Type*} [DecidableEq V] {H : SimpleGraph V}
    [DecidableRel H.Adj] {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder H ord) {d : ℕ} :
    ∀ (γ₁ γ₂ : List (Fin d)) (p q₁ q₂ : Finset V × V),
      p.2 ∈ p.1 → SCGen.opState ord p γ₁ = some q₁ → SCGen.opState ord p γ₂ = some q₂ →
      pe_ref_opTrace ord p γ₁ = pe_ref_opTrace ord p γ₂ → γ₁ = γ₂ := by
  intro γ₁
  induction γ₁ with
  | nil =>
    intro γ₂ p q₁ q₂ hp h1 h2 heq
    have hl1 := (pe_ref_opTrace_spec hord [] p q₁ hp h1).1
    have hl2 := (pe_ref_opTrace_spec hord γ₂ p q₂ hp h2).1
    have : γ₂.length = 0 := by
      have := congrArg List.length heq; simp only [hl1, hl2, List.length_nil] at this; omega
    exact (List.eq_nil_of_length_eq_zero this).symm
  | cons k₁ γ₁ ih =>
    intro γ₂ p q₁ q₂ hp h1 h2 heq
    cases γ₂ with
    | nil =>
      have hl1 := (pe_ref_opTrace_spec hord (k₁ :: γ₁) p q₁ hp h1).1
      have hl2 := (pe_ref_opTrace_spec hord [] p q₂ hp h2).1
      have := congrArg List.length heq
      simp only [hl1, hl2, List.length_cons, List.length_nil] at this
      omega
    | cons k₂ γ₂ =>
      simp only [SCGen.opState] at h1 h2
      cases hk₁ : (SCGen.kids (p.1.erase p.2) (ord p.1 p.2))[(k₁ : ℕ)]? with
      | none => rw [hk₁] at h1; simp at h1
      | some p₁' =>
        cases hk₂ : (SCGen.kids (p.1.erase p.2) (ord p.1 p.2))[(k₂ : ℕ)]? with
        | none => rw [hk₂] at h2; simp at h2
        | some p₂' =>
          rw [hk₁] at h1; rw [hk₂] at h2
          simp only [pe_ref_opTrace, hk₁, hk₂, List.cons.injEq] at heq
          have hp₁_root : p₁'.2 ∈ p₁'.1 := SCGen.kids_root_mem (fun x hx => by
            have := ((hord p.1 p.2).2 x).1 hx; exact mem_erase.2 ⟨this.2.1, this.1⟩)
            (hord p.1 p.2).1 (List.mem_of_getElem? hk₁)
          have hp₂_root : p₂'.2 ∈ p₂'.1 := SCGen.kids_root_mem (fun x hx => by
            have := ((hord p.1 p.2).2 x).1 hx; exact mem_erase.2 ⟨this.2.1, this.1⟩)
            (hord p.1 p.2).1 (List.mem_of_getElem? hk₂)
          have hh1 := (pe_ref_opTrace_spec hord γ₁ p₁' q₁ hp₁_root h1).2.1
          have hh2 := (pe_ref_opTrace_spec hord γ₂ p₂' q₂ hp₂_root h2).2.1
          have hhead_eq : p₁'.2 = p₂'.2 := by
            have := congrArg List.head? heq.2
            rw [hh1, hh2, Option.some.injEq] at this
            exact this
          -- Since (kids ...).map Prod.snd = ord p.1 p.2 is Nodup, k₁ = k₂!
          have hkids_snd : ∀ (R : Finset V) (l : List V), (SCGen.kids R l).map Prod.snd = l := by
            intro R l
            induction l generalizing R with
            | nil => rfl
            | cons u l ihL => simp [SCGen.kids, ihL]
          have hlt₁ : (k₁ : ℕ) < (SCGen.kids (p.1.erase p.2) (ord p.1 p.2)).length :=
            (List.getElem?_eq_some_iff.1 hk₁).1
          have hlt₂ : (k₂ : ℕ) < (SCGen.kids (p.1.erase p.2) (ord p.1 p.2)).length :=
            (List.getElem?_eq_some_iff.1 hk₂).1
          have hget₁ := (List.getElem?_eq_some_iff.1 hk₁).2
          have hget₂ := (List.getElem?_eq_some_iff.1 hk₂).2
          have hnd : ((SCGen.kids (p.1.erase p.2) (ord p.1 p.2)).map Prod.snd).Nodup := by
            rw [hkids_snd]; exact (hord p.1 p.2).1
          have hinj := List.nodup_iff_injective_getElem.1 hnd
          have heq_snd :
              ((SCGen.kids (p.1.erase p.2) (ord p.1 p.2)).map Prod.snd)[(k₁ : ℕ)]'(by simp; exact hlt₁) =
              ((SCGen.kids (p.1.erase p.2) (ord p.1 p.2)).map Prod.snd)[(k₂ : ℕ)]'(by simp; exact hlt₂) := by
            simp only [List.getElem_map, hget₁, hget₂, hhead_eq]
          have hfin : (⟨(k₁ : ℕ), by simp; exact hlt₁⟩ :
              Fin ((SCGen.kids (p.1.erase p.2) (ord p.1 p.2)).map Prod.snd).length) =
              ⟨(k₂ : ℕ), by simp; exact hlt₂⟩ := hinj heq_snd
          have hk_val : (k₁ : ℕ) = (k₂ : ℕ) := Fin.mk.inj hfin
          have hk_eq : k₁ = k₂ := Fin.ext hk_val
          subst hk_eq
          have hp'_eq : p₁' = p₂' := Option.some.inj (hk₁.symm.trans hk₂)
          subst hp'_eq
          exact congrArg (k₁ :: ·) (ih γ₂ p₁' q₁ q₂ hp₁_root h1 h2 heq.2)

/-- A `Nodup` `IsChain G.Adj` list of length `l + 1` is a nonbacktracking walk in `SCGen.nbw G l`. -/
private lemma pe_ref_mem_nbw_of_nodup_chain {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {L : List V} {l : ℕ}
    (hlen : L.length = l + 1) (hnd : L.Nodup) (hch : L.IsChain G.Adj) :
    L ∈ SCGen.nbw G l := by
  classical
  have hnbw : ∀ M : List V, M ≠ [] → M.Nodup → M.IsChain G.Adj →
      CritFPTAS.IntersectionBound.IsNBW G M := by
    intro M
    induction M with
    | nil => intro h; exact absurd rfl h
    | cons a rest ih =>
      intro _ hndM hchM
      cases rest with
      | nil => trivial
      | cons b rest' =>
        cases rest' with
        | nil =>
          exact (List.isChain_cons.1 hchM).1 b (by simp)
        | cons c rest'' =>
          refine ⟨(List.isChain_cons.1 hchM).1 b (by simp), ?_,
            ih (List.cons_ne_nil _ _) (List.nodup_cons.1 hndM).2 (List.isChain_cons.1 hchM).2⟩
          intro hac
          subst hac
          exact (List.nodup_cons.1 hndM).1 (List.mem_cons_of_mem b List.mem_cons_self)
  unfold SCGen.nbw
  refine mem_filter.2 ⟨mem_image.2 ⟨fun k : Fin (l + 1) => L[k.1]'(by omega), mem_univ _, ?_⟩,
    hnbw L (by intro h; rw [h] at hlen; simp at hlen) hnd hch⟩
  refine List.ext_getElem (by simp [hlen]) fun i hi1 hi2 => by rw [List.getElem_ofFn]

/-- First-hit predicate in the ordered-deletion tree `(R₂, v)` for hitting `D`. -/
private def pe_ref_hitD {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] {d : ℕ} (R₂ : Finset V) (v : V) (D : Finset V) (γ : List (Fin d)) : Prop :=
  ∃ p, SCGen.opState (canonOrd H) (R₂, v) γ = some p ∧ p.2 ∈ D

private def pe_ref_firstHitD {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] {d : ℕ} (R₂ : Finset V) (v : V) (D : Finset V) (γ : List (Fin d)) : Prop :=
  pe_ref_hitD H R₂ v D γ ∧ ∀ γ', γ' <+: γ → γ' ≠ γ → ¬ pe_ref_hitD H R₂ v D γ'

private lemma pe_ref_mem_wordsLe {d R : ℕ} {γ : List (Fin d)} (h : γ.length ≤ R) :
    γ ∈ wordsLe d R := by
  unfold wordsLe
  refine mem_biUnion.2 ⟨γ.length, mem_range.2 (by omega),
    mem_image.2 ⟨fun k : Fin γ.length => γ[k.1], mem_univ _, ?_⟩⟩
  refine List.ext_getElem (by simp) fun i hi1 hi2 => by simp

private noncomputable def pe_ref_firstHitSet {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (d : ℕ) (R₂ : Finset V) (v : V) (D : Finset V) :
    Finset (List (Fin d)) := by
  classical exact (wordsLe d R₂.card).filter (pe_ref_firstHitD (d := d) H R₂ v D)

private lemma pe_ref_mem_firstHitSet {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {d : ℕ} {R₂ : Finset V} {v : V} {D : Finset V}
    {σ : List (Fin d)} :
    σ ∈ pe_ref_firstHitSet H d R₂ v D ↔
      σ ∈ wordsLe d R₂.card ∧ pe_ref_firstHitD (d := d) H R₂ v D σ := by
  classical
  simp [pe_ref_firstHitSet]

/-- **(S12) via MVT + `superMean_le` + `psh_hc`** (`proof/sparse.md:155–161`):
deleting `D` from `R₂` changes the angle at `v ∈ R₂ \ D` (having `≤ d` alive neighbors in `R₂`)
by at most `am_A0 d` times the sum of `(∑ d^{-|σ|})^{1 - 1/p_*}` over any bipartition of the
first-hit stopping set `S`. -/
private lemma pe_ref_s12_bound {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V}
    [DecidableRel H.Adj] {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, H.degree v ≤ d + 1)
    {b : V → ℝ} (hb0 : ∀ v, 0 ≤ b v) (hb1 : ∀ v, b v ≤ lamc d)
    {R₂ D : Finset V} {v : V} (hv : v ∈ R₂)
    (hroot : (canonOrd H R₂ v).length ≤ d)
    {s : ℝ}
    (hpsh : ∀ (lam t occ : List (Fin d) → ℝ), SCAng.IsHCRows d (pe_ref_pmax d) lam t occ →
      ∀ S : Finset (List (Fin d)), SCAng.PrefixFree S →
        ∑ γ ∈ S, SCAng.pathW (fun δ i => (d : ℝ)⁻¹ * SCAng.rowW d lam t occ δ i) γ ≤
          (∑ γ ∈ S, ((d : ℝ)⁻¹) ^ γ.length) ^ (1 - (2 + 2 * s)⁻¹))
    (P : List (Fin d) → Prop) [DecidablePred P] :
    |am_ang (SCGen.vacf H b (R₂ \ D) v) - am_ang (SCGen.vacf H b R₂ v)| ≤
      am_A0 d *
        ((∑ σ ∈ (pe_ref_firstHitSet H d R₂ v D).filter P,
            ((d : ℝ)⁻¹) ^ σ.length) ^ (1 - (2 + 2 * s)⁻¹) +
          (∑ σ ∈ (pe_ref_firstHitSet H d R₂ v D).filter (fun σ => ¬ P σ),
            ((d : ℝ)⁻¹) ^ σ.length) ^ (1 - (2 + 2 * s)⁻¹)) := by
  classical
  set ord := canonOrd H
  have hord : SCGen.IsSlotOrder H ord := SCGen.isSlotOrder_canon
  set b₁ : V → ℝ := fun x => if x ∈ D then 0 else b x
  have hb₁0 : ∀ x, 0 ≤ b₁ x := fun x => by simp only [b₁]; split_ifs <;> [exact le_rfl; exact hb0 x]
  have hb₁1 : ∀ x, b₁ x ≤ lamc d := fun x => by
    simp only [b₁]; split_ifs <;> [exact (lamc_pos hd).le; exact hb1 x]
  set R := R₂.card
  have hvt₁ := SCGen.op_isVacTree hd hdeg b₁ hb₁0 hb₁1 hord R₂ hv hroot R
  have hvt₂ := SCGen.op_isVacTree hd hdeg b hb0 hb1 hord R₂ hv hroot R
  have hat₁ := hvt₁.toAng hd
  have hat₂ := hvt₂.toAng hd
  set y₁ : List (Fin d) → ℝ := fun γ => am_ang (SCGen.opZ H b₁ ord R₂ v γ)
  set y₂ : List (Fin d) → ℝ := fun γ => am_ang (SCGen.opZ H b ord R₂ v γ)
  have hy₁_range : ∀ γ, γ.length ≤ R → 0 ≤ y₁ γ ∧ y₁ γ ≤ am_A0 d := fun γ hγ =>
    ⟨am_ang_nonneg _, am_ang_le hd (hvt₁.range hd γ hγ).1⟩
  have hy₂_range : ∀ γ, γ.length ≤ R → 0 ≤ y₂ γ ∧ y₂ γ ≤ am_A0 d := fun γ hγ =>
    ⟨am_ang_nonneg _, am_ang_le hd (hvt₂.range hd γ hγ).1⟩
  set S : Finset (List (Fin d)) := pe_ref_firstHitSet H d R₂ v D
  have hS_pf : SCAng.PrefixFree S := by
    intro σ₁ h₁ σ₂ h₂ hpre
    by_contra hne
    exact (pe_ref_mem_firstHitSet.1 h₂).2.2 σ₁ hpre hne (pe_ref_mem_firstHitSet.1 h₁).2.1
  have hS_len : ∀ σ ∈ S, σ.length ≤ R := by
    intro σ hσ
    have hmem := (pe_ref_mem_firstHitSet.1 hσ).1
    unfold wordsLe at hmem
    obtain ⟨k, hk, hmemk⟩ := mem_biUnion.1 hmem
    obtain ⟨f, _, rfl⟩ := mem_image.1 hmemk
    simp only [List.length_ofFn]
    exact Nat.lt_succ_iff.1 (mem_range.1 hk)
  -- At every γ of length < R with no prefix in S, we get a row q_γ via pe_ref_angF_mvt
  have hstep_exists : ∀ γ : List (Fin d),
      ∃ q : Fin d → ℝ, (∀ i, 0 ≤ q i ∧ q i ≤ pe_ref_pmax d) ∧
        (γ.length < R → (∀ σ ∈ S, ¬ σ <+: γ) →
          |y₁ γ - y₂ γ| ≤ ∑ i : Fin d,
            Real.sqrt (parentOcc (SCGen.opAct b ord R₂ v γ) q * q i) *
              |y₁ (γ ++ [i]) - y₂ (γ ++ [i])|) := by
    intro γ
    by_cases hcond : γ.length < R ∧ ∀ σ ∈ S, ¬ σ <+: γ
    · have hact_eq : SCGen.opAct b₁ ord R₂ v γ = SCGen.opAct b ord R₂ v γ := by
        unfold SCGen.opAct
        cases hst : SCGen.opState ord (R₂, v) γ with
        | none => rfl
        | some p =>
          have hpD : p.2 ∉ D := by
            intro hpD
            -- γ hits D, so its shortest prefix hitting D lies in S!
            have hex : ∃ n, ∃ hle : n ≤ γ.length, pe_ref_hitD H R₂ v D (γ.take n) :=
              ⟨γ.length, le_rfl, by rw [List.take_length]; exact ⟨p, hst, hpD⟩⟩
            let n₀ := Nat.find hex
            obtain ⟨hn₀_le, hn₀_hit⟩ := Nat.find_spec hex
            have hfh : pe_ref_firstHitD H R₂ v D (γ.take n₀) := by
              refine ⟨hn₀_hit, fun γ' hpre hne hhit' => ?_⟩
              have hlt : γ'.length < n₀ := by
                have hle' := hpre.length_le
                have hlenT : (γ.take n₀).length = n₀ := by rw [List.length_take]; omega
                have hne_len : γ'.length ≠ n₀ := fun heq => hne (hpre.eq_of_length (by omega))
                omega
              have hγ'_eq : γ' = γ.take γ'.length :=
                List.prefix_iff_eq_take.1 (hpre.trans (List.take_prefix n₀ γ))
              exact Nat.find_min hex hlt ⟨by omega, hγ'_eq ▸ hhit'⟩
            have hmemS : γ.take n₀ ∈ S :=
              pe_ref_mem_firstHitSet.2 ⟨pe_ref_mem_wordsLe (by rw [List.length_take]; omega), hfh⟩
            exact hcond.2 (γ.take n₀) hmemS (List.take_prefix n₀ γ)
          simp only [b₁, if_neg hpD]
      have ha_r : ∀ i, 0 ≤ y₁ (γ ++ [i]) ∧ y₁ (γ ++ [i]) ≤ am_A0 d := fun i =>
        hy₁_range (γ ++ [i]) (by simp; omega)
      have hb_r : ∀ i, 0 ≤ y₂ (γ ++ [i]) ∧ y₂ (γ ++ [i]) ≤ am_A0 d := fun i =>
        hy₂_range (γ ++ [i]) (by simp; omega)
      obtain ⟨q, hq, hmvt⟩ := pe_ref_angF_mvt hd (hat₂.act_nonneg γ hcond.1) (hat₂.act_le γ hcond.1)
        (fun i => y₁ (γ ++ [i])) (fun i => y₂ (γ ++ [i])) ha_r hb_r
      refine ⟨q, hq, fun _ _ => ?_⟩
      have hr₁ := hat₁.recur γ hcond.1
      have hr₂ := hat₂.recur γ hcond.1
      rw [hact_eq] at hr₁
      rw [hr₁, hr₂]
      exact hmvt
    · refine ⟨fun _ => 0, fun _ => ⟨le_rfl, pe_ref_pmax_nonneg hd⟩, fun h1 h2 => absurd ⟨h1, h2⟩ hcond⟩
  choose qRow hqRow_mem hqRow_step using hstep_exists
  -- Package qRow into `occ : List (Fin d) → ℝ` via `occ (γ ++ [i]) = qRow γ i`
  let occ : List (Fin d) → ℝ := fun w =>
    match w.reverse with
    | [] => 0
    | i :: r => qRow r.reverse i
  have hocc_child : ∀ γ (i : Fin d), occ (γ ++ [i]) = qRow γ i := by
    intro γ i; simp [occ]
  let lam : List (Fin d) → ℝ := SCGen.opAct b ord R₂ v
  have hrows : SCAng.IsHCRows d (pe_ref_pmax d) lam (fun _ => 0) occ :=
    { lam_nonneg := fun γ => by unfold lam SCGen.opAct; split <;> [exact hb0 _; exact le_rfl]
      lam_le := fun γ => by unfold lam SCGen.opAct; split <;> [exact hb1 _; exact (lamc_pos hd).le]
      t_nonneg := fun _ => le_rfl
      child_nonneg := fun γ i => by rw [hocc_child]; exact (hqRow_mem γ i).1
      child_le := fun γ i => by rw [hocc_child]; exact (hqRow_mem γ i).2 }
  let ν : List (Fin d) → Fin d → ℝ := fun γ i =>
    (d : ℝ)⁻¹ * SCAng.rowW d lam (fun _ => 0) occ γ i
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hν_eq : ∀ γ i, ν γ i = Real.sqrt (parentOcc (lam γ) (qRow γ) * qRow γ i) := by
    intro γ i
    simp only [ν, SCAng.rowW, SCAng.infW, SCAng.angW, mul_zero, neg_zero, Real.exp_zero, one_mul,
      mul_one, hocc_child]
    field_simp
  have hν0 : ∀ γ i, 0 ≤ ν γ i := fun γ i => mul_nonneg (inv_nonneg.2 hd_pos.le) (SCAng.rowW_nonneg ..)
  have hsuper := SCAng.superMean_le R ν (fun γ => |y₁ γ - y₂ γ|) S hν0 hS_pf hS_len
    (fun γ hγ hγS => by
      simp_rw [hν_eq]
      exact hqRow_step γ hγ hγS)
    (fun γ hγ _ => by
      have hnone := pe_ref_opState_none_of_card hord hv (by omega : R₂.card ≤ γ.length)
      have hz1 : SCGen.opZ H b₁ ord R₂ v γ = 1 := by unfold SCGen.opZ; rw [hnone]
      have hz2 : SCGen.opZ H b ord R₂ v γ = 1 := by unfold SCGen.opZ; rw [hnone]
      simp [y₁, y₂, hz1, hz2])
  have hroot_eq : |y₁ [] - y₂ []| =
      |am_ang (SCGen.vacf H b (R₂ \ D) v) - am_ang (SCGen.vacf H b R₂ v)| := by
    dsimp only [y₁, y₂, SCGen.opZ, SCGen.opState, b₁]
    rw [pe_ref_vacf_zero_on H b R₂ D v]
  have hdiff_le : ∀ σ ∈ S, |y₁ σ - y₂ σ| ≤ am_A0 d := fun σ hσ => by
    have h1 := hy₁_range σ (hS_len σ hσ)
    have h2 := hy₂_range σ (hS_len σ hσ)
    rw [abs_le]; constructor <;> linarith
  have hS1_pf : SCAng.PrefixFree (S.filter P) := fun a ha b hb =>
    hS_pf a (mem_filter.1 ha).1 b (mem_filter.1 hb).1
  have hS2_pf : SCAng.PrefixFree (S.filter fun σ => ¬ P σ) := fun a ha b hb =>
    hS_pf a (mem_filter.1 ha).1 b (mem_filter.1 hb).1
  have hsum_split : ∑ σ ∈ S, SCAng.pathW ν σ =
      ∑ σ ∈ S.filter P, SCAng.pathW ν σ + ∑ σ ∈ S.filter (fun σ => ¬ P σ), SCAng.pathW ν σ :=
    (sum_filter_add_sum_filter_not S P _).symm
  have hA0_nn : 0 ≤ am_A0 d := (hy₁_range [] (Nat.zero_le _)).1.trans (hy₁_range [] (Nat.zero_le _)).2
  rw [← hroot_eq]
  calc |y₁ [] - y₂ []|
      ≤ ∑ σ ∈ S, SCAng.pathW ν σ * |y₁ σ - y₂ σ| := hsuper
    _ ≤ ∑ σ ∈ S, SCAng.pathW ν σ * am_A0 d :=
        sum_le_sum fun σ hσ => mul_le_mul_of_nonneg_left (hdiff_le σ hσ) (SCAng.pathW_nonneg hν0 σ)
    _ = am_A0 d * ∑ σ ∈ S, SCAng.pathW ν σ := by rw [← sum_mul, mul_comm]
    _ = am_A0 d * (∑ σ ∈ S.filter P, SCAng.pathW ν σ +
          ∑ σ ∈ S.filter (fun σ => ¬ P σ), SCAng.pathW ν σ) := by rw [hsum_split]
    _ ≤ am_A0 d * ((∑ σ ∈ S.filter P, ((d : ℝ)⁻¹) ^ σ.length) ^ (1 - (2 + 2 * s)⁻¹) +
          (∑ σ ∈ S.filter (fun σ => ¬ P σ), ((d : ℝ)⁻¹) ^ σ.length) ^ (1 - (2 + 2 * s)⁻¹)) :=
        mul_le_mul_of_nonneg_left
          (add_le_add (hpsh lam (fun _ => 0) occ hrows (S.filter P) hS1_pf)
            (hpsh lam (fun _ => 0) occ hrows (S.filter fun σ => ¬ P σ) hS2_pf)) hA0_nn

end s12

/-! ## Section 4: (S11) Path-sum error bounds (single-crossing and multiple-crossing) -/

section s11

/-! ### Elementary `rpow`, Minkowski, and geometric-sum helpers -/

private lemma pe_ref_rpow_add_le {a b r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hr0 : 0 < r) (hr1 : r ≤ 1) :
    (a + b) ^ r ≤ a ^ r + b ^ r := by
  rcases eq_or_lt_of_le (add_nonneg ha hb) with h0 | hpos
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    subst ha0; subst hb0
    simp [Real.zero_rpow hr0.ne']
  · have hta : a / (a + b) ≤ (a / (a + b)) ^ r := by
      rcases ha.eq_or_lt with rfl | hap
      · simp [Real.zero_rpow hr0.ne']
      · have hle1 : a / (a + b) ≤ 1 := (div_le_one hpos).2 (by linarith)
        simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge (div_pos hap hpos) hle1 hr1
    have htb : b / (a + b) ≤ (b / (a + b)) ^ r := by
      rcases hb.eq_or_lt with rfl | hbp
      · simp [Real.zero_rpow hr0.ne']
      · have hle1 : b / (a + b) ≤ 1 := (div_le_one hpos).2 (by linarith)
        simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge (div_pos hbp hpos) hle1 hr1
    have h1 : (1 : ℝ) ≤ (a / (a + b)) ^ r + (b / (a + b)) ^ r := by
      have hsum : a / (a + b) + b / (a + b) = 1 := by field_simp [hpos.ne']
      linarith
    rw [Real.div_rpow ha hpos.le, Real.div_rpow hb hpos.le, ← add_div] at h1
    have hpr : 0 < (a + b) ^ r := Real.rpow_pos_of_pos hpos r
    rwa [le_div_iff₀ hpr, one_mul] at h1

private lemma pe_ref_rpow_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    (∑ i ∈ s, f i) ^ r ≤ ∑ i ∈ s, f i ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Real.zero_rpow hr0.ne']
  | @insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    have hfa : 0 ≤ f a := hf a (mem_insert_self a s)
    have hfs : ∀ i ∈ s, 0 ≤ f i := fun i hi => hf i (mem_insert_of_mem hi)
    exact (pe_ref_rpow_add_le hfa (sum_nonneg hfs) hr0 hr1).trans
      (add_le_add le_rfl (ih hfs))

private lemma pe_ref_l2_sum_le {ι V : Type*} [Fintype V] (s : Finset ι) (F : ι → V → ℝ)
    (hF : ∀ i ∈ s, ∀ x, 0 ≤ F i x) :
    (∑ x : V, (∑ i ∈ s, F i x) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤
      ∑ i ∈ s, (∑ x : V, F i x ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Real.zero_rpow (by norm_num : (2 : ℝ) ≠ 0)]
  | @insert a s ha ih =>
    simp_rw [sum_insert ha]
    have hFa : ∀ x ∈ (univ : Finset V), 0 ≤ F a x := fun x _ => hF a (mem_insert_self a s) x
    have hFs : ∀ x ∈ (univ : Finset V), 0 ≤ ∑ i ∈ s, F i x := fun x _ =>
      sum_nonneg fun i hi => hF i (mem_insert_of_mem hi) x
    exact (Real.Lp_add_le_of_nonneg (s := univ) (p := 2) (by norm_num) hFa hFs).trans
      (add_le_add le_rfl (ih fun i hi => hF i (mem_insert_of_mem hi)))

private lemma pe_ref_geom_sum_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (n : ℕ) :
    ∑ k ∈ range n, q ^ k ≤ 1 / (1 - q) := by
  rw [geom_sum_eq hq1.ne]
  have h1q : 0 < 1 - q := by linarith
  have hq1' : q - 1 ≠ 0 := by linarith
  have hqn : 0 ≤ q ^ n := pow_nonneg hq0 n
  rw [show (q ^ n - 1) / (q - 1) = (1 - q ^ n) / (1 - q) by field_simp [h1q.ne', hq1']; ring]
  exact div_le_div_of_nonneg_right (by linarith) h1q.le

private lemma pe_ref_sym_geom_sum_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (n i₀ : ℕ) :
    ∑ i ∈ range n, q ^ ((i - i₀) + (i₀ - i)) ≤ 2 / (1 - q) := by
  have hsplit : ∑ i ∈ range n, q ^ ((i - i₀) + (i₀ - i)) =
      ∑ i ∈ (range n).filter (fun i => i ≤ i₀), q ^ ((i - i₀) + (i₀ - i)) +
      ∑ i ∈ (range n).filter (fun i => ¬ i ≤ i₀), q ^ ((i - i₀) + (i₀ - i)) :=
    (sum_filter_add_sum_filter_not (range n) (fun i => i ≤ i₀) _).symm
  rw [hsplit]
  have hleft : ∑ i ∈ (range n).filter (fun i => i ≤ i₀), q ^ ((i - i₀) + (i₀ - i)) ≤ 1 / (1 - q) := by
    calc ∑ i ∈ (range n).filter (fun i => i ≤ i₀), q ^ ((i - i₀) + (i₀ - i))
        = ∑ i ∈ (range n).filter (fun i => i ≤ i₀), q ^ (i₀ - i) :=
          sum_congr rfl fun i hi => by
            have hle : i ≤ i₀ := (mem_filter.1 hi).2
            rw [Nat.sub_eq_zero_of_le hle, zero_add]
      _ ≤ ∑ k ∈ range (i₀ + 1), q ^ k := by
          rw [← sum_image (f := fun k => q ^ k) (g := fun i => i₀ - i)]
          · exact sum_le_sum_of_subset_of_nonneg (fun k hk => by
              obtain ⟨i, hi, rfl⟩ := mem_image.1 hk
              exact mem_range.2 (by omega)) (fun _ _ _ => pow_nonneg hq0 _)
          · intro a ha b hb hab
            dsimp only at hab
            have ha' := (mem_filter.1 ha).2
            have hb' := (mem_filter.1 hb).2
            omega
      _ ≤ 1 / (1 - q) := pe_ref_geom_sum_le hq0 hq1 _
  have hright : ∑ i ∈ (range n).filter (fun i => ¬ i ≤ i₀), q ^ ((i - i₀) + (i₀ - i)) ≤ 1 / (1 - q) := by
    calc ∑ i ∈ (range n).filter (fun i => ¬ i ≤ i₀), q ^ ((i - i₀) + (i₀ - i))
        = ∑ i ∈ (range n).filter (fun i => ¬ i ≤ i₀), q ^ (i - i₀) :=
          sum_congr rfl fun i hi => by
            have hgt : i₀ < i := Nat.lt_of_not_ge (mem_filter.1 hi).2
            rw [Nat.sub_eq_zero_of_le hgt.le, add_zero]
      _ ≤ ∑ k ∈ range (n + 1), q ^ k := by
          rw [← sum_image (f := fun k => q ^ k) (g := fun i => i - i₀)]
          · exact sum_le_sum_of_subset_of_nonneg (fun k hk => by
              obtain ⟨i, hi, rfl⟩ := mem_image.1 hk
              have hin := mem_range.1 (mem_filter.1 hi).1
              exact mem_range.2 (by omega)) (fun _ _ _ => pow_nonneg hq0 _)
          · intro a ha b hb hab
            dsimp only at hab
            have ha' : i₀ < a := Nat.lt_of_not_ge (mem_filter.1 ha).2
            have hb' : i₀ < b := Nat.lt_of_not_ge (mem_filter.1 hb).2
            omega
      _ ≤ 1 / (1 - q) := pe_ref_geom_sum_le hq0 hq1 _
  calc _ ≤ 1 / (1 - q) + 1 / (1 - q) := add_le_add hleft hright
    _ = 2 / (1 - q) := by ring

private lemma pe_ref_sum_union_le {α : Type*} [DecidableEq α] {s t : Finset α}
    (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s ∪ t, f x ≤ ∑ x ∈ s, f x + ∑ x ∈ t, f x := by
  have h := sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  have hnn : 0 ≤ ∑ x ∈ s ∩ t, f x := sum_nonneg fun x _ => hf x
  linarith

private lemma pe_ref_sum_biUnion_le {α β : Type*} [DecidableEq β] {s : Finset α} {t : α → Finset β}
    (f : β → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ a ∈ s, ∑ x ∈ t a, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [biUnion_insert, sum_insert ha]
    exact (pe_ref_sum_union_le f hf).trans (add_le_add le_rfl ih)

private lemma pe_ref_isSlotOrder_canon {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V}
    [DecidableRel H.Adj] : SCGen.IsSlotOrder H (canonOrd H) := SCGen.isSlotOrder_canon

private lemma pe_ref_am_A0_nonneg {d : ℕ} (hd : 2 ≤ d) : 0 ≤ am_A0 d := by
  have h1 : 1 / (1 + lamc d) ≤ (1 : ℝ) := by
    have := lamc_pos hd; rw [div_le_one (by linarith)]; linarith
  exact (am_ang_nonneg 1).trans (am_ang_le hd h1)

/-! ### Graph chain distance and `expDistWt` helpers -/

private lemma pe_ref_chain_edist_le {V : Type*} {H : SimpleGraph V} {L : List V}
    (hch : L.IsChain H.Adj) :
    ∀ {a b : ℕ} (ha : a ≤ b) (hb : b < L.length),
      H.edist (L[a]'(by omega)) (L[b]'hb) ≤ ((b - a : ℕ) : ℕ∞) := by
  intro a b ha
  induction b, ha using Nat.le_induction with
  | base => intro _; simp
  | succ b hab ih =>
    intro hb
    have hprev := ih (by omega)
    have hadj : H.Adj (L[b]'(by omega)) (L[b + 1]'hb) :=
      (List.isChain_iff_getElem.1 hch) b (by omega)
    calc H.edist (L[a]'(by omega)) (L[b + 1]'hb)
        ≤ H.edist (L[a]'(by omega)) (L[b]'(by omega)) + H.edist (L[b]'(by omega)) (L[b + 1]'hb) :=
          SimpleGraph.edist_triangle
      _ ≤ ((b - a : ℕ) : ℕ∞) + 1 := add_le_add hprev (SimpleGraph.edist_eq_one_iff_adj.2 hadj).le
      _ = ((b + 1 - a : ℕ) : ℕ∞) := by rw [show b + 1 - a = (b - a) + 1 by omega]; push_cast; rfl

private lemma pe_ref_expDistWt_le_of_touch {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} {L : List V} {x y u : V} {B : Finset V} {κ : ℝ} (hκ : 0 ≤ κ)
    (hch : L.IsChain H.Adj) (hh : L.head? = some x) (hl : L.getLast? = some y)
    (huL : u ∈ L) (huB : u ∈ B) :
    1 ≤ Real.exp (κ * ((L.length - 1 : ℕ) : ℝ)) * expDistWt H κ x B * expDistWt H κ y B := by
  obtain ⟨k, hk, hkeq⟩ := List.getElem_of_mem huL
  have hne : 0 < L.length := by omega
  have h0 : L[0]'hne = x := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hne, Option.some.injEq] at hh; exact hh
  have hlast : L[L.length - 1]'(by omega) = y := by
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega), Option.some.injEq] at hl
    exact hl
  have hdx : setEDist H x B ≤ (k : ℕ∞) := by
    calc setEDist H x B ≤ H.edist x u := SCArms.N.a7_unus_setEDist_le huB
      _ = H.edist (L[0]'hne) (L[k]'hk) := by rw [h0, hkeq]
      _ ≤ ((k - 0 : ℕ) : ℕ∞) := pe_ref_chain_edist_le hch (Nat.zero_le k) hk
      _ = (k : ℕ∞) := by simp
  have hdy : setEDist H y B ≤ ((L.length - 1 - k : ℕ) : ℕ∞) := by
    calc setEDist H y B ≤ H.edist y u := SCArms.N.a7_unus_setEDist_le huB
      _ = H.edist u y := SimpleGraph.edist_comm
      _ = H.edist (L[k]'hk) (L[L.length - 1]'(by omega)) := by rw [hkeq, hlast]
      _ ≤ ((L.length - 1 - k : ℕ) : ℕ∞) := pe_ref_chain_edist_le hch (by omega) (by omega)
  have hxne : setEDist H x B ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top _) hdx
  have hyne : setEDist H y B ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top _) hdy
  have hnx : (setEDist H x B).toNat ≤ k := ENat.toNat_le_of_le_natCast hdx
  have hny : (setEDist H y B).toNat ≤ L.length - 1 - k := ENat.toNat_le_of_le_natCast hdy
  have hsum : ((setEDist H x B).toNat : ℝ) + ((setEDist H y B).toNat : ℝ) ≤
      ((L.length - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : (setEDist H x B).toNat + (setEDist H y B).toNat ≤ L.length - 1)
  unfold expDistWt
  rw [if_neg hxne, if_neg hyne, ← Real.exp_add, ← Real.exp_add]
  have hexp : 0 ≤ κ * ((L.length - 1 : ℕ) : ℝ) +
      -κ * ((setEDist H x B).toNat : ℝ) + -κ * ((setEDist H y B).toNat : ℝ) := by nlinarith
  exact Real.one_le_exp hexp

private lemma pe_ref_expDistWt_adj_le {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} {x y : V} {B : Finset V} {κ : ℝ} (hκ : 0 ≤ κ) (hadj : H.Adj x y) :
    expDistWt H κ y B ≤ Real.exp κ * expDistWt H κ x B := by
  unfold expDistWt
  by_cases hy : setEDist H y B = ⊤
  · rw [if_pos hy]
    split_ifs
    · simp
    · exact mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  · have hBne : B.Nonempty := by
      by_contra hem
      rw [not_nonempty_iff_eq_empty] at hem
      subst hem; simp [setEDist] at hy
    obtain ⟨z, hzB, hzeq⟩ := exists_mem_eq_inf B hBne (fun z => H.edist y z)
    have hxy : setEDist H x B ≤ setEDist H y B + 1 := by
      calc setEDist H x B ≤ H.edist x z := SCArms.N.a7_unus_setEDist_le hzB
        _ ≤ H.edist x y + H.edist y z := SimpleGraph.edist_triangle
        _ = 1 + setEDist H y B := by rw [SimpleGraph.edist_eq_one_iff_adj.2 hadj, ← hzeq]; rfl
        _ = setEDist H y B + 1 := add_comm _ _
    have hxne : setEDist H x B ≠ ⊤ := ne_top_of_le_ne_top (by simp [hy]) hxy
    rw [if_neg hy, if_neg hxne, ← Real.exp_add]
    apply Real.exp_le_exp.2
    obtain ⟨ny, hny⟩ := ENat.ne_top_iff_exists.1 hy
    obtain ⟨nx, hnx⟩ := ENat.ne_top_iff_exists.1 hxne
    rw [← hny, ← hnx] at hxy ⊢
    have hle : nx ≤ ny + 1 := by exact_mod_cast hxy
    simp only [ENat.toNat_natCast]
    have hleR : (nx : ℝ) ≤ (ny : ℝ) + 1 := by exact_mod_cast hle
    nlinarith

private lemma pe_ref_expDistWt_rpow_le {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} {v : V} {B : Finset V} {κ δ c : ℝ}
    (hc : 0 < c) (hδ : δ ≤ c * κ) :
    expDistWt H κ v B ^ c ≤ expDistWt H δ v B := by
  unfold expDistWt
  split_ifs with htop
  · rw [Real.zero_rpow hc.ne']
  · rw [← Real.exp_mul]
    apply Real.exp_le_exp.2
    have hnn : (0 : ℝ) ≤ ((setEDist H v B).toNat : ℝ) := Nat.cast_nonneg _
    nlinarith

/-! ### Step-level invariants of `opaths` and angle-to-log conversion -/

private lemma pe_ref_opathsN_not_mem_set {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V}
    [DecidableRel H.Adj] {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder H ord) :
    ∀ (n : ℕ) (T : Finset V) (i j : V) (Γ : List (Finset V × V)),
      i ∈ T → Γ ∈ SCGen.opathsN ord n T i j →
      ∀ k (hk : k < Γ.length), ∀ t (ht : t ≤ k),
        (opVerts i Γ)[t]'(by simp [opVerts]; omega) ∉ Γ[k].1 := by
  intro n
  induction n with
  | zero => intro T i j Γ _ h; simp [SCGen.opathsN] at h
  | succ n ih =>
    intro T i j Γ hi hmem
    unfold SCGen.opathsN at hmem
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl, List.mem_singleton] at hmem
      subst hmem
      intro k hk; simp at hk
    · rw [if_neg hij, List.mem_flatMap] at hmem
      obtain ⟨p, hp_kids, hγ_mem⟩ := hmem
      rw [List.mem_map] at hγ_mem
      obtain ⟨γ, hγ_op, rfl⟩ := hγ_mem
      obtain ⟨hp_sub, _⟩ := SCGen.mem_kids hp_kids
      have hp_mem : p.2 ∈ p.1 := SCGen.kids_root_mem (fun x hx => by
        have := ((hord T i).2 x).1 hx; exact mem_erase.2 ⟨this.2.1, this.1⟩) (hord T i).1 hp_kids
      intro k hk t ht
      cases t with
      | zero =>
        have hsubk : (p :: γ)[k].1 ⊆ T.erase i :=
          (pe_ref_opathsN_spec hord (n + 1) T i j (p :: γ) hi (by
            unfold SCGen.opathsN; rw [if_neg hij, List.mem_flatMap]
            exact ⟨p, hp_kids, List.mem_map.2 ⟨γ, hγ_op, rfl⟩⟩)).2.2.2.2.1 k hk |>.2
        intro hmi
        have : i ∈ T.erase i := hsubk (by simpa [opVerts] using hmi)
        exact (mem_erase.1 this).1 rfl
      | succ t' =>
        cases k with
        | zero => omega
        | succ k' =>
          have hih := ih p.1 p.2 j γ hp_mem hγ_op k' (by simp at hk; omega) t' (by omega)
          simpa [opVerts] using hih

private lemma pe_ref_opaths_step_spec {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {d : ℕ} (hdeg : ∀ v, H.degree v ≤ d + 1)
    {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder H ord)
    {J : Finset V} {i j : V} {Γ : List (Finset V × V)}
    (hi : i ∈ J) (hΓ : Γ ∈ SCGen.opaths ord J i j)
    {k : ℕ} (hk : k < Γ.length) :
    let vk := (opVerts i Γ)[k]'(by simp [opVerts]; omega)
    let vk1 := Γ[k].2
    let R₂ := J.erase vk
    let Dk := R₂ \ Γ[k].1
    vk ∈ J ∧ vk1 ∈ Γ[k].1 ∧ Γ[k].1 ⊆ R₂ ∧ vk1 ∈ R₂ ∧ vk1 ∉ Dk ∧ H.Adj vk vk1 ∧
    (canonOrd H R₂ vk1).length ≤ d ∧
    (∀ w ∈ Dk,
      (∃ (t : ℕ) (ht : t ≤ k), (opVerts i Γ)[t]'(by simp [opVerts]; omega) = w) ∨
      (∃ (t : ℕ) (ht : t ≤ k), H.Adj ((opVerts i Γ)[t]'(by simp [opVerts]; omega)) w ∧
        w ≠ (opVerts i Γ)[t + 1]'(by simp [opVerts]; omega) ∧
        ∀ s (hs : s ≤ t), w ≠ (opVerts i Γ)[s]'(by simp [opVerts]; omega))) := by
  obtain ⟨hnd, hch, hsub, _, hkv, hdel⟩ := pe_ref_opathsN_spec hord (J.card + 1) J i j Γ hi hΓ
  have hvk_mem : (opVerts i Γ)[k]'(by simp [opVerts]; omega) ∈ J := hsub _ (List.getElem_mem _)
  have hvk1_eq : Γ[k].2 = (opVerts i Γ)[k + 1]'(by simp [opVerts]; omega) := by simp [opVerts]
  have hadj : H.Adj ((opVerts i Γ)[k]'(by simp [opVerts]; omega)) Γ[k].2 := by
    rw [hvk1_eq]; exact (List.isChain_iff_getElem.1 hch) k (by simp [opVerts]; omega)
  have hvk_not : (opVerts i Γ)[k]'(by simp [opVerts]; omega) ∉ Γ[k].1 :=
    pe_ref_opathsN_not_mem_set hord (J.card + 1) J i j Γ hi hΓ k hk k le_rfl
  have hsubR2 : Γ[k].1 ⊆ J.erase ((opVerts i Γ)[k]'(by simp [opVerts]; omega)) := by
    intro w hw
    refine mem_erase.2 ⟨fun heq => hvk_not (heq ▸ hw), ?_⟩
    exact (mem_erase.1 ((hkv k hk).2 hw)).2
  have hvk1_R2 : Γ[k].2 ∈ J.erase ((opVerts i Γ)[k]'(by simp [opVerts]; omega)) :=
    hsubR2 (hkv k hk).1
  have hvk1_notD : Γ[k].2 ∉ (J.erase ((opVerts i Γ)[k]'(by simp [opVerts]; omega))) \ Γ[k].1 :=
    fun hm => (mem_sdiff.1 hm).2 (hkv k hk).1
  have hdeg_le : (canonOrd H (J.erase ((opVerts i Γ)[k]'(by simp [opVerts]; omega))) Γ[k].2).length ≤ d := by
    have hcanon := pe_ref_isSlotOrder_canon (H := H)
      (J.erase ((opVerts i Γ)[k]'(by simp [opVerts]; omega))) Γ[k].2
    rw [← List.toFinset_card_of_nodup hcanon.1]
    have hsubN : (canonOrd H (J.erase ((opVerts i Γ)[k]'(by simp [opVerts]; omega))) Γ[k].2).toFinset ⊆
        (H.neighborFinset Γ[k].2).erase ((opVerts i Γ)[k]'(by simp [opVerts]; omega)) := by
      intro u hu
      have hu' := (hcanon.2 u).1 (List.mem_toFinset.1 hu)
      refine mem_erase.2 ⟨(mem_erase.1 hu'.1).1, (mem_neighborFinset _ _ _).2 hu'.2.2⟩
    have hcard := card_le_card hsubN
    have hmemN : (opVerts i Γ)[k]'(by simp [opVerts]; omega) ∈ H.neighborFinset Γ[k].2 :=
      (mem_neighborFinset _ _ _).2 hadj.symm
    rw [card_erase_of_mem hmemN, card_neighborFinset_eq_degree] at hcard
    have := hdeg Γ[k].2
    omega
  refine ⟨hvk_mem, (hkv k hk).1, hsubR2, hvk1_R2, hvk1_notD, hadj, hdeg_le, fun w hw => ?_⟩
  by_cases hwi : w = i
  · left; exact ⟨0, Nat.zero_le k, by simp [opVerts, hwi]⟩
  · have hw' : w ∈ (J.erase i) \ Γ[k].1 := by
      rw [mem_sdiff] at hw ⊢
      exact ⟨mem_erase.2 ⟨hwi, (mem_erase.1 hw.1).2⟩, hw.2⟩
    exact hdel k hk w hw'

/-- Converting angle difference to log-ratio of occupancies on `J`. -/
private lemma pe_ref_log_ratio_le_ang {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {X Y' Y D ω : Finset V} {d : ℕ} {a : ℝ}
    (hd : 2 ≤ d) (ha : 0 < a) (hdeg : ∀ v, H.degree v ≤ d + 1)
    {u : V → ℝ} (hu : LabelsAdm a X Y' Y u)
    {R₁ R₂ : Finset V} {v : V}
    (hR₁ : R₁ ⊆ jSet H (extAct d X u) D ω) (hR₂ : R₂ ⊆ jSet H (extAct d X u) D ω)
    (hv₁ : v ∈ R₁) (hv₂ : v ∈ R₂) :
    let act := extAct d X u
    |Real.log (SCGen.occf H act R₁ v / SCGen.occf H act R₂ v)| ≤
      (2 / pe_ref_pmin d a) *
        |am_ang (SCGen.vacf H act R₁ v) - am_ang (SCGen.vacf H act R₂ v)| := by
  intro act
  obtain ⟨hp1_lo, hp1_hi⟩ := pe_ref_occf_bounds hd ha hdeg hu hR₁ hv₁
  obtain ⟨hp2_lo, hp2_hi⟩ := pe_ref_occf_bounds hd ha hdeg hu hR₂ hv₂
  have hpmin_pos := pe_ref_pmin_pos hd ha
  have hpmax_lt := pe_ref_pmax_lt_one hd
  have hact0 : ∀ x, 0 ≤ act x := fun x => (extAct_mem (X := X) hd ha hu x).1
  have hZ1 : SCGen.Zf H act R₁ ≠ 0 := (lt_of_lt_of_le one_pos (SCGen.one_le_Zf hact0 R₁)).ne'
  have hZ2 : SCGen.Zf H act R₂ ≠ 0 := (lt_of_lt_of_le one_pos (SCGen.one_le_Zf hact0 R₂)).ne'
  have hv1_eq : SCGen.occf H act R₁ v = 1 - SCGen.vacf H act R₁ v :=
    pe_ref_occf_eq_one_sub_vacf act hv₁ hZ1
  have hv2_eq : SCGen.occf H act R₂ v = 1 - SCGen.vacf H act R₂ v :=
    pe_ref_occf_eq_one_sub_vacf act hv₂ hZ2
  have hvac1_pos : 0 < SCGen.vacf H act R₁ v := by linarith
  have hvac1_le : SCGen.vacf H act R₁ v ≤ 1 := by linarith
  have hvac2_pos : 0 < SCGen.vacf H act R₂ v := by linarith
  have hvac2_le : SCGen.vacf H act R₂ v ≤ 1 := by linarith
  have ht1 : Real.tanh (am_ang (SCGen.vacf H act R₁ v)) ^ 2 = SCGen.occf H act R₁ v := by
    linarith [cs_v_eq hvac1_pos hvac1_le]
  have ht2 : Real.tanh (am_ang (SCGen.vacf H act R₂ v)) ^ 2 = SCGen.occf H act R₂ v := by
    linarith [cs_v_eq hvac2_pos hvac2_le]
  have hdiff : |SCGen.occf H act R₁ v - SCGen.occf H act R₂ v| ≤
      2 * |am_ang (SCGen.vacf H act R₁ v) - am_ang (SCGen.vacf H act R₂ v)| := by
    rw [← ht1, ← ht2]
    exact cs_tanh_sq_lip _ _
  calc |Real.log (SCGen.occf H act R₁ v / SCGen.occf H act R₂ v)|
      ≤ |SCGen.occf H act R₁ v - SCGen.occf H act R₂ v| / pe_ref_pmin d a :=
        pe_ref_abs_log_div_le hpmin_pos hp1_lo hp2_lo
    _ ≤ (2 * |am_ang (SCGen.vacf H act R₁ v) - am_ang (SCGen.vacf H act R₂ v)|) / pe_ref_pmin d a :=
        div_le_div_of_nonneg_right hdiff hpmin_pos.le
    _ = (2 / pe_ref_pmin d a) *
          |am_ang (SCGen.vacf H act R₁ v) - am_ang (SCGen.vacf H act R₂ v)| := by ring

/-! ### `P'` `L²` operator norm bound from `(S7)` and touching-path sum -/

private lemma pe_ref_s11_pprime_l2 {V : Type} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj]
    {d : ℕ} {c₂ C₂ : ℝ} (hc₂ : 0 < c₂) (hC₂ : 0 ≤ C₂)
    {T : Finset V}
    (hs7 : ∀ (l : ℕ) (f : V → ℝ), (∀ v, 0 ≤ f v) →
      ∑ x, (∑ y, nbP (SCClkRows.restr H T) d l x y * f y) ^ (2 : ℝ) ≤
        (C₂ * Real.exp (-(c₂ * l))) ^ (2 : ℝ) * ∑ y, f y ^ (2 : ℝ))
    (g : V → ℝ) (hg : ∀ v, 0 ≤ g v) :
    let κ₁ := c₂ / 2
    let P' : (V → ℝ) → V → ℝ := fun f x =>
      ∑ l ∈ range (Fintype.card V + 1),
        Real.exp (κ₁ * l) * ∑ y, nbP (SCClkRows.restr H T) d l x y * f y
    ∑ x : V, P' g x ^ 2 ≤ (C₂ / (1 - Real.exp (-κ₁))) ^ 2 * ∑ y : V, g y ^ 2 := by
  intro κ₁ P'
  have hκ₁ : 0 < κ₁ := by positivity
  have hnbP0 : ∀ l x y, 0 ≤ nbP (SCClkRows.restr H T) d l x y := fun l x y => by
    unfold nbP; positivity
  let F : ℕ → V → ℝ := fun l x =>
    Real.exp (κ₁ * l) * ∑ y, nbP (SCClkRows.restr H T) d l x y * g y
  have hF0 : ∀ l ∈ range (Fintype.card V + 1), ∀ x, 0 ≤ F l x := fun l _ x =>
    mul_nonneg (Real.exp_pos _).le (sum_nonneg fun y _ => mul_nonneg (hnbP0 l x y) (hg y))
  have hmink := pe_ref_l2_sum_le (range (Fintype.card V + 1)) F hF0
  have hgnorm : 0 ≤ ∑ y : V, g y ^ (2 : ℝ) := sum_nonneg fun y _ => Real.rpow_nonneg (hg y) _
  have hterm : ∀ l : ℕ, (∑ x : V, F l x ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤
      C₂ * Real.exp (-κ₁) ^ l * (∑ y : V, g y ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
    intro l
    have hexp_nn : 0 ≤ Real.exp (κ₁ * l) := (Real.exp_pos _).le
    have hsum_eq : ∑ x : V, F l x ^ (2 : ℝ) =
        Real.exp (κ₁ * l) ^ (2 : ℝ) *
          ∑ x : V, (∑ y, nbP (SCClkRows.restr H T) d l x y * g y) ^ (2 : ℝ) := by
      rw [mul_sum]
      refine sum_congr rfl fun x _ => ?_
      exact Real.mul_rpow hexp_nn (sum_nonneg fun y _ => mul_nonneg (hnbP0 l x y) (hg y))
    rw [hsum_eq]
    have hbd : Real.exp (κ₁ * l) ^ (2 : ℝ) *
        ∑ x : V, (∑ y, nbP (SCClkRows.restr H T) d l x y * g y) ^ (2 : ℝ) ≤
        (Real.exp (κ₁ * l) * (C₂ * Real.exp (-(c₂ * l)))) ^ (2 : ℝ) *
          ∑ y : V, g y ^ (2 : ℝ) := by
      rw [Real.mul_rpow hexp_nn (mul_nonneg hC₂ (Real.exp_pos _).le), mul_assoc]
      exact mul_le_mul_of_nonneg_left (hs7 l g hg) (Real.rpow_nonneg hexp_nn _)
    have hsq_rpow := Real.rpow_le_rpow (mul_nonneg (Real.rpow_nonneg hexp_nn _)
      (sum_nonneg fun x _ => Real.rpow_nonneg
        (sum_nonneg fun y _ => mul_nonneg (hnbP0 l x y) (hg y)) _)) hbd (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have hcoeff_nn : 0 ≤ Real.exp (κ₁ * l) * (C₂ * Real.exp (-(c₂ * l))) := by positivity
    rw [Real.mul_rpow (Real.rpow_nonneg hcoeff_nn _) hgnorm,
      ← Real.rpow_mul hcoeff_nn, show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one] at hsq_rpow
    have heq_coeff : Real.exp (κ₁ * l) * (C₂ * Real.exp (-(c₂ * l))) =
        C₂ * Real.exp (-κ₁) ^ l := by
      rw [← Real.exp_nat_mul]
      calc Real.exp (κ₁ * l) * (C₂ * Real.exp (-(c₂ * l)))
          = C₂ * (Real.exp (κ₁ * l) * Real.exp (-(c₂ * l))) := by ring
        _ = C₂ * Real.exp (κ₁ * l + -(c₂ * l)) := by rw [← Real.exp_add]
        _ = C₂ * Real.exp (l * -κ₁) := by congr 2; dsimp only [κ₁]; ring
    rwa [heq_coeff] at hsq_rpow
  have hq0 : 0 ≤ Real.exp (-κ₁) := (Real.exp_pos _).le
  have hq1 : Real.exp (-κ₁) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hnorm_le : (∑ x : V, P' g x ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤
      (C₂ / (1 - Real.exp (-κ₁))) * (∑ y : V, g y ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
    calc (∑ x : V, P' g x ^ (2 : ℝ)) ^ (1 / 2 : ℝ)
        ≤ ∑ l ∈ range (Fintype.card V + 1), (∑ x : V, F l x ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := hmink
      _ ≤ ∑ l ∈ range (Fintype.card V + 1),
            C₂ * Real.exp (-κ₁) ^ l * (∑ y : V, g y ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
          sum_le_sum fun l _ => hterm l
      _ = C₂ * (∑ l ∈ range (Fintype.card V + 1), Real.exp (-κ₁) ^ l) *
            (∑ y : V, g y ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
          rw [← sum_mul, ← mul_sum]
      _ ≤ C₂ * (1 / (1 - Real.exp (-κ₁))) * (∑ y : V, g y ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (pe_ref_geom_sum_le hq0 hq1 _) hC₂)
            (Real.rpow_nonneg hgnorm _)
      _ = (C₂ / (1 - Real.exp (-κ₁))) * (∑ y : V, g y ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by ring
  have hP0 : ∀ x, 0 ≤ P' g x := fun x => sum_nonneg fun l hl => hF0 l hl x
  have hsq_eq : ∀ (f : V → ℝ), ∑ x : V, f x ^ (2 : ℝ) = ∑ x : V, f x ^ 2 := fun f =>
    sum_congr rfl fun x _ => Real.rpow_two (f x)
  rw [hsq_eq, hsq_eq] at hnorm_le
  have hlhs_nn : 0 ≤ (∑ x : V, P' g x ^ 2) ^ (1 / 2 : ℝ) :=
    Real.rpow_nonneg (sum_nonneg fun x _ => sq_nonneg _) _
  have hsq := pow_le_pow_left₀ hlhs_nn hnorm_le 2
  have hpow_half : ∀ x : ℝ, 0 ≤ x → (x ^ (1 / 2 : ℝ)) ^ 2 = x := fun x hx => by
    rw [← Real.rpow_two, ← Real.rpow_mul hx, show (1 / 2 : ℝ) * 2 = 1 by norm_num, Real.rpow_one]
  rw [mul_pow, hpow_half _ (sum_nonneg fun x _ => sq_nonneg _),
    hpow_half _ (sum_nonneg fun y _ => sq_nonneg _)] at hsq
  exact hsq

/-- Predicate that the trace of `σ` from `(R₂, v)` touches `B`. -/
private def pe_ref_touches {V : Type*} [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    {d : ℕ} (R₂ : Finset V) (v : V) (B : Finset V) (σ : List (Fin d)) : Prop :=
  ∃ u ∈ pe_ref_opTrace (canonOrd H) (R₂, v) σ, u ∈ B

/-- **(S11) touching-path sum** (`proof/sparse.md:160–165`): summing `(∑_{σ ∈ S₁(k)} d^{-|σ|})^r`
over any subset of steps `k` of `Γ ∈ opaths ord J i j` gives `≤ C_touch * a_B(Γ)` whenever
`0 < δ ≤ κ₁ * (2 * r / (2 - r))`. -/
private lemma pe_ref_s11_touch_sum {V : Type} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {X : Finset V}
    {d : ℕ} (hdeg : ∀ v, H.degree v ≤ d + 1)
    {c₂ C₂ r δ : ℝ} (hc₂ : 0 < c₂) (hC₂ : 0 ≤ C₂)
    (hr_lo : 1 / 2 < r) (hr_hi : r < 1)
    (_hδ0 : 0 < δ) (hδ : δ ≤ (c₂ / 2) * (2 * r / (2 - r)))
    {D J : Finset V} (hJD : ∀ v ∈ J, v ∉ D)
    (hs7 : ∀ (T : Finset V), (∀ v ∈ T, Rooted H X v ∧ v ∉ D) →
      ∀ (l : ℕ) (f : V → ℝ), (∀ v, 0 ≤ f v) →
        ∑ x, (∑ y, nbP (SCClkRows.restr H T) d l x y * f y) ^ (2 : ℝ) ≤
          (C₂ * Real.exp (-(c₂ * l))) ^ (2 : ℝ) * ∑ y, f y ^ (2 : ℝ))
    {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder H ord)
    {i j : V} {Γ : List (Finset V × V)} (hiX : i ∈ X) (hiJ : i ∈ J)
    (hΓ : Γ ∈ SCGen.opaths ord J i j) (B : Finset V) (Kidx : Finset ℕ) (hK : Kidx ⊆ range Γ.length) :
    let κ₁ := c₂ / 2
    let C' := C₂ / (1 - Real.exp (-κ₁))
    let C_touch := C' ^ r * (((d : ℝ) + 2) * Real.exp (2 * κ₁)) ^ (r / 2)
    ∑ k ∈ Kidx,
      (if hk : k < Γ.length then
        let vk := (opVerts i Γ)[k]'(by simp [opVerts]; omega)
        let R₂ := J.erase vk
        let Dk := R₂ \ Γ[k].1
        letI := Classical.decPred (pe_ref_touches (d := d) H R₂ Γ[k].2 B)
        (∑ σ ∈ (pe_ref_firstHitSet H d R₂ Γ[k].2 Dk).filter
            (pe_ref_touches (d := d) H R₂ Γ[k].2 B), ((d : ℝ)⁻¹) ^ σ.length) ^ r
      else 0) ≤
      C_touch * ∑ v ∈ (opVerts i Γ).toFinset, expDistWt H δ v B := by
  classical
  intro κ₁ C' C_touch
  have hκ₁ : 0 < κ₁ := by positivity
  have hr0 : 0 < r := by linarith
  have h2mr : 0 < 2 - r := by linarith
  have hC'0 : 0 ≤ C' := div_nonneg hC₂ (by linarith [Real.exp_lt_one_iff.2 (show -κ₁ < 0 by linarith)])
  -- Set T_root := J.filter (Rooted H X)
  let T_root : Finset V := J.filter (Rooted H X)
  have hT_root : ∀ v ∈ T_root, Rooted H X v ∧ v ∉ D := fun v hv =>
    ⟨(mem_filter.1 hv).2, hJD v (mem_filter.1 hv).1⟩
  obtain ⟨hnd, hch, hsub, _, _, _⟩ := pe_ref_opathsN_spec hord (J.card + 1) J i j Γ hiJ hΓ
  have hΓ_rooted : ∀ v ∈ opVerts i Γ, Rooted H X v := by
    intro v hv
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hv
    have h0 : (opVerts i Γ)[0]'(by omega) = i := rfl
    have hdist : H.edist i ((opVerts i Γ)[idx]'hidx) ≤ (idx : ℕ∞) := by
      simpa [h0] using pe_ref_chain_edist_le hch (Nat.zero_le idx) hidx
    have hne : H.edist i ((opVerts i Γ)[idx]'hidx) ≠ ⊤ :=
      ne_top_of_le_ne_top (ENat.natCast_ne_top _) hdist
    obtain ⟨w, _⟩ := SimpleGraph.exists_walk_of_edist_ne_top hne
    exact ⟨i, hiX, w.reverse.reachable⟩
  -- Closed neighborhood of Γ in H
  let SΓ : Finset V := (opVerts i Γ).toFinset
  let NΓ : Finset V := SΓ ∪ SΓ.biUnion (fun v => H.neighborFinset v)
  let aWt : V → ℝ := fun v => expDistWt H κ₁ v B
  let g : V → ℝ := fun y => if y ∈ NΓ then aWt y else 0
  have haWt0 : ∀ v, 0 ≤ aWt v := fun v => expDistWt_nonneg H κ₁ v B
  have hg0 : ∀ y, 0 ≤ g y := fun y => by dsimp only [g]; split_ifs <;> [exact haWt0 y; exact le_rfl]
  let P' : (V → ℝ) → V → ℝ := fun f x =>
    ∑ l ∈ range (Fintype.card V + 1),
      Real.exp (κ₁ * l) * ∑ y, nbP (SCClkRows.restr H T_root) d l x y * f y
  have hP'0 : ∀ x, 0 ≤ P' g x := fun x => sum_nonneg fun l _ =>
    mul_nonneg (Real.exp_pos _).le (sum_nonneg fun y _ =>
      mul_nonneg (by unfold nbP; positivity) (hg0 y))
  -- Step 1: pointwise bound for each k ∈ Kidx: ∑_{σ ∈ S₁(k)} d^{-|σ|} ≤ aWt(v_{k+1}) * P' g (v_{k+1})
  have hpt : ∀ k ∈ Kidx, (hk : k < Γ.length) →
      let vk := (opVerts i Γ)[k]'(by simp [opVerts]; omega)
      let R₂ := J.erase vk
      let Dk := R₂ \ Γ[k].1
      letI := Classical.decPred (pe_ref_touches (d := d) H R₂ Γ[k].2 B)
      ∑ σ ∈ (pe_ref_firstHitSet H d R₂ Γ[k].2 Dk).filter
          (pe_ref_touches (d := d) H R₂ Γ[k].2 B), ((d : ℝ)⁻¹) ^ σ.length ≤
        aWt Γ[k].2 * P' g Γ[k].2 := by
    intro k _ hk vk R₂ Dk
    obtain ⟨_, hvk1_in, _, hvk1_R2, _, _, _, hDk_spec⟩ :=
      pe_ref_opaths_step_spec hdeg hord hiJ hΓ hk
    set S₁ := (pe_ref_firstHitSet H d R₂ Γ[k].2 Dk).filter
      (pe_ref_touches (d := d) H R₂ Γ[k].2 B)
    have hvk1_root : Rooted H X Γ[k].2 :=
      hΓ_rooted Γ[k].2 (by simp only [opVerts, List.mem_cons, List.mem_map]; right; exact ⟨Γ[k], List.getElem_mem hk, rfl⟩)
    -- Every σ ∈ S₁ has an endpoint y(σ) ∈ Dk ⊆ NΓ and trace in nbw (restr H T_root) σ.length
    have hσ_spec : ∀ σ ∈ S₁, ∃ p, SCGen.opState (canonOrd H) (R₂, Γ[k].2) σ = some p ∧
        p.2 ∈ NΓ ∧ σ.length < Fintype.card V + 1 ∧
        pe_ref_opTrace (canonOrd H) (R₂, Γ[k].2) σ ∈
          (SCGen.nbw (SCClkRows.restr H T_root) σ.length).filter
            (fun c => c.head? = some Γ[k].2 ∧ c.getLast? = some p.2) ∧
        1 ≤ Real.exp (κ₁ * σ.length) * aWt Γ[k].2 * aWt p.2 := by
      intro σ hσ
      obtain ⟨hfh_mem, htouch⟩ := mem_filter.1 hσ
      obtain ⟨hwords, ⟨p, hst, hpD⟩, _⟩ := pe_ref_mem_firstHitSet.1 hfh_mem
      have hpN : p.2 ∈ NΓ := by
        rcases hDk_spec p.2 hpD with ⟨t, ht, hteq⟩ | ⟨t, ht, hadj, _, _⟩
        · exact mem_union_left _ (List.mem_toFinset.2 (hteq ▸ List.getElem_mem _))
        · exact mem_union_right _ (mem_biUnion.2 ⟨(opVerts i Γ)[t]'(by simp [opVerts]; omega),
            List.mem_toFinset.2 (List.getElem_mem _), (mem_neighborFinset _ _ _).2 hadj⟩)
      obtain ⟨hlen, hhead, hlast, hnd_tr, hch_tr, hsub_tr⟩ :=
        pe_ref_opTrace_spec (pe_ref_isSlotOrder_canon (H := H)) σ (R₂, Γ[k].2) p hvk1_R2 hst
      have htr_Troot : ∀ z ∈ pe_ref_opTrace (canonOrd H) (R₂, Γ[k].2) σ, z ∈ T_root := by
        intro z hz
        have hzJ : z ∈ J := (mem_erase.1 (hsub_tr z hz)).2
        obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hz
        have hchH : (pe_ref_opTrace (canonOrd H) (R₂, Γ[k].2) σ).IsChain H.Adj :=
          hch_tr.imp fun _ _ h => h.1
        have h0 : (pe_ref_opTrace (canonOrd H) (R₂, Γ[k].2) σ)[0]'(by omega) = Γ[k].2 := by
          rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega), Option.some.injEq] at hhead
          exact hhead
        have hdist := pe_ref_chain_edist_le hchH (Nat.zero_le idx) hidx
        rw [h0] at hdist
        obtain ⟨w, _⟩ := SimpleGraph.exists_walk_of_edist_ne_top
          (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hdist)
        obtain ⟨i₀, hi₀, hr₀⟩ := hvk1_root
        exact mem_filter.2 ⟨hzJ, ⟨i₀, hi₀, w.reverse.reachable.trans hr₀⟩⟩
      have hch_Troot : (pe_ref_opTrace (canonOrd H) (R₂, Γ[k].2) σ).IsChain
          (SCClkRows.restr H T_root).Adj := by
        rw [List.isChain_iff_getElem]
        intro idx hidx
        have h1 := (List.isChain_iff_getElem.1 hch_tr) idx hidx
        exact ⟨h1.1, htr_Troot _ (List.getElem_mem _), htr_Troot _ (List.getElem_mem _)⟩
      have hmem_nbw := pe_ref_mem_nbw_of_nodup_chain hlen hnd_tr hch_Troot
      have hcard_le : σ.length < Fintype.card V + 1 := by
        have hle := (pe_ref_opState_card_le (pe_ref_isSlotOrder_canon (H := H)) σ (R₂, Γ[k].2) p
          hvk1_R2 hst).1
        dsimp only at hle
        have hR2c : R₂.card ≤ Fintype.card V := card_le_univ R₂
        omega
      obtain ⟨u, huL, huB⟩ := htouch
      have htouch_ineq := pe_ref_expDistWt_le_of_touch hκ₁.le (hch_tr.imp fun _ _ h => h.1)
        hhead hlast huL huB
      rw [hlen, Nat.add_sub_cancel] at htouch_ineq
      exact ⟨p, hst, hpN, hcard_le, mem_filter.2 ⟨hmem_nbw, hhead, hlast⟩, htouch_ineq⟩
    -- Define endpoint map for σ ∈ S₁
    let endV : List (Fin d) → V := fun σ =>
      match SCGen.opState (canonOrd H) (R₂, Γ[k].2) σ with
      | some p => p.2
      | none => Γ[k].2
    have hbound1 : ∑ σ ∈ S₁, ((d : ℝ)⁻¹) ^ σ.length ≤
        ∑ σ ∈ S₁, Real.exp (κ₁ * σ.length) * aWt Γ[k].2 * g (endV σ) * ((d : ℝ)⁻¹) ^ σ.length := by
      refine sum_le_sum fun σ hσ => ?_
      obtain ⟨p, hst, hpN, _, _, hti⟩ := hσ_spec σ hσ
      have hend : endV σ = p.2 := by simp [endV, hst]
      rw [hend, show g p.2 = aWt p.2 from if_pos hpN]
      have hd0 : 0 ≤ ((d : ℝ)⁻¹) ^ σ.length := pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) _
      simpa [one_mul] using mul_le_mul_of_nonneg_right hti hd0
    -- Fiber over (l, y) ∈ range (|V| + 1) × univ
    have hfiber : ∑ σ ∈ S₁,
          Real.exp (κ₁ * σ.length) * aWt Γ[k].2 * g (endV σ) * ((d : ℝ)⁻¹) ^ σ.length =
        aWt Γ[k].2 * ∑ l ∈ range (Fintype.card V + 1), Real.exp (κ₁ * l) *
          ∑ y : V, (((S₁.filter (fun σ => (σ.length, endV σ) = (l, y))).card : ℝ) *
            ((d : ℝ)⁻¹) ^ l) * g y := by
      rw [mul_sum]
      simp_rw [mul_sum]
      rw [← sum_product']
      rw [← sum_fiberwise_of_maps_to (t := range (Fintype.card V + 1) ×ˢ (univ : Finset V))
        (g := fun σ => (σ.length, endV σ))
        (fun σ hσ => mem_product.2 ⟨mem_range.2 (hσ_spec σ hσ).choose_spec.2.2.1, mem_univ _⟩)]
      refine sum_congr rfl fun ly _ => ?_
      have heq : ∀ σ ∈ S₁.filter (fun σ => (σ.length, endV σ) = ly),
          Real.exp (κ₁ * σ.length) * aWt Γ[k].2 * g (endV σ) * ((d : ℝ)⁻¹) ^ σ.length =
          aWt Γ[k].2 * (Real.exp (κ₁ * ly.1) * (((d : ℝ)⁻¹) ^ ly.1 * g ly.2)) := by
        intro σ hσ
        have hpair := (mem_filter.1 hσ).2
        have h1 : σ.length = ly.1 := congrArg Prod.fst hpair
        have h2 : endV σ = ly.2 := congrArg Prod.snd hpair
        rw [h1, h2]; ring
      rw [sum_congr rfl heq, sum_const, nsmul_eq_mul]; ring
    refine hbound1.trans (hfiber.le.trans ?_)
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun l _ =>
      mul_le_mul_of_nonneg_left (sum_le_sum fun y _ =>
        mul_le_mul_of_nonneg_right ?_ (hg0 y)) (Real.exp_pos _).le) (haWt0 _)
    -- Card of fiber ≤ card of nbw filter by injectivity of pe_ref_opTrace
    unfold nbP
    rw [mul_comm (((d : ℝ)⁻¹) ^ l)]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) _)
    exact_mod_cast card_le_card_of_injOn (pe_ref_opTrace (canonOrd H) (R₂, Γ[k].2))
      (fun σ hσ => by
        obtain ⟨hσ1, hpair⟩ := mem_filter.1 (mem_coe.1 hσ)
        have hl : σ.length = l := congrArg Prod.fst hpair
        have hy : endV σ = y := congrArg Prod.snd hpair
        obtain ⟨p, hst, _, _, hmem, _⟩ := hσ_spec σ hσ1
        have hp2 : p.2 = y := by simpa [endV, hst] using hy
        rw [← hl, ← hp2]
        exact mem_coe.2 hmem)
      (fun σ₁ h₁ σ₂ h₂ htr => by
        obtain ⟨p₁, hst₁, _, _, _, _⟩ := hσ_spec σ₁ (mem_filter.1 (mem_coe.1 h₁)).1
        obtain ⟨p₂, hst₂, _, _, _, _⟩ := hσ_spec σ₂ (mem_filter.1 (mem_coe.1 h₂)).1
        exact pe_ref_opTrace_inj (pe_ref_isSlotOrder_canon (H := H)) σ₁ σ₂ (R₂, Γ[k].2) p₁ p₂
          hvk1_R2 hst₁ hst₂ htr)
  -- Step 2: sum over k ∈ Kidx, map k ↦ Γ[k].2 injectively into SΓ, then apply Hölder!
  have hsum_k :
      ∑ k ∈ Kidx,
        (if hk : k < Γ.length then
          let vk := (opVerts i Γ)[k]'(by simp [opVerts]; omega)
          let R₂ := J.erase vk
          let Dk := R₂ \ Γ[k].1
          letI := Classical.decPred (pe_ref_touches (d := d) H R₂ Γ[k].2 B)
          (∑ σ ∈ (pe_ref_firstHitSet H d R₂ Γ[k].2 Dk).filter
              (pe_ref_touches (d := d) H R₂ Γ[k].2 B), ((d : ℝ)⁻¹) ^ σ.length) ^ r
        else 0) ≤
      ∑ v ∈ SΓ, (aWt v * P' g v) ^ r := by
    have hstep1 :
        ∑ k ∈ Kidx,
          (if hk : k < Γ.length then
            let vk := (opVerts i Γ)[k]'(by simp [opVerts]; omega)
            let R₂ := J.erase vk
            let Dk := R₂ \ Γ[k].1
            letI := Classical.decPred (pe_ref_touches (d := d) H R₂ Γ[k].2 B)
            (∑ σ ∈ (pe_ref_firstHitSet H d R₂ Γ[k].2 Dk).filter
                (pe_ref_touches (d := d) H R₂ Γ[k].2 B), ((d : ℝ)⁻¹) ^ σ.length) ^ r
          else 0) ≤
        ∑ k ∈ Kidx, (if hk : k < Γ.length then (aWt Γ[k].2 * P' g Γ[k].2) ^ r else 0) := by
      refine sum_le_sum fun k hkK => ?_
      have hk : k < Γ.length := mem_range.1 (hK hkK)
      rw [dif_pos hk, dif_pos hk]
      exact Real.rpow_le_rpow
        (sum_nonneg fun σ _ => pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) _)
        (hpt k hkK hk) hr0.le
    refine hstep1.trans ?_
    let fK : ℕ → V := fun k => if hk : k < Γ.length then Γ[k].2 else i
    have hEq : ∑ k ∈ Kidx, (if hk : k < Γ.length then (aWt Γ[k].2 * P' g Γ[k].2) ^ r else 0) =
        ∑ k ∈ Kidx, (aWt (fK k) * P' g (fK k)) ^ r :=
      sum_congr rfl fun k hkK => by
        have hk : k < Γ.length := mem_range.1 (hK hkK)
        simp [fK, hk]
    rw [hEq]
    have hinj : Set.InjOn fK Kidx := by
      intro k₁ hk₁ k₂ hk₂ heq
      have h1 : k₁ < Γ.length := mem_range.1 (hK hk₁)
      have h2 : k₂ < Γ.length := mem_range.1 (hK hk₂)
      simp only [fK, dif_pos h1, dif_pos h2] at heq
      have hget : (opVerts i Γ)[k₁ + 1]'(by simp [opVerts]; omega) =
          (opVerts i Γ)[k₂ + 1]'(by simp [opVerts]; omega) := by simpa [opVerts] using heq
      have hinjL := List.nodup_iff_injective_getElem.1 hnd
      have hfin : (⟨k₁ + 1, by simp [opVerts]; omega⟩ : Fin (opVerts i Γ).length) =
          ⟨k₂ + 1, by simp [opVerts]; omega⟩ := hinjL hget
      have := Fin.mk.inj hfin
      omega
    rw [← sum_image (f := fun v => (aWt v * P' g v) ^ r) hinj]
    refine sum_le_sum_of_subset_of_nonneg (fun v hv => ?_)
      (fun v _ _ => Real.rpow_nonneg (mul_nonneg (haWt0 v) (hP'0 v)) _)
    obtain ⟨k, hkK, rfl⟩ := mem_image.1 hv
    have hk : k < Γ.length := mem_range.1 (hK hkK)
    simp only [fK, dif_pos hk]
    exact List.mem_toFinset.2 (by simp only [opVerts, List.mem_cons, List.mem_map]; right; exact ⟨Γ[k], List.getElem_mem hk, rfl⟩)
  -- Step 3: Hölder on SΓ with q₁ = 2 / (2 - r), q₂ = 2 / r
  let q₁ : ℝ := 2 / (2 - r)
  let q₂ : ℝ := 2 / r
  have hconj : Real.HolderConjugate q₁ q₂ :=
    ⟨by dsimp only [q₁, q₂]; field_simp [h2mr.ne', hr0.ne']; ring, by positivity, by positivity⟩
  have hholder : ∑ v ∈ SΓ, (aWt v * P' g v) ^ r ≤
      (∑ v ∈ SΓ, aWt v ^ (r * q₁)) ^ (1 / q₁) *
      (∑ v ∈ SΓ, P' g v ^ 2) ^ (1 / q₂) := by
    have hmul : ∀ v ∈ SΓ, (aWt v * P' g v) ^ r = aWt v ^ r * P' g v ^ r := fun v _ =>
      Real.mul_rpow (haWt0 v) (hP'0 v)
    rw [sum_congr rfl hmul]
    have hh := Real.inner_le_Lp_mul_Lq_of_nonneg (s := SΓ) (f := fun v => aWt v ^ r)
      (g := fun v => P' g v ^ r) hconj
      (fun v _ => Real.rpow_nonneg (haWt0 v) _) (fun v _ => Real.rpow_nonneg (hP'0 v) _)
    refine hh.trans_eq ?_
    congr 1
    · congr 1; refine sum_congr rfl fun v _ => (Real.rpow_mul (haWt0 v) r q₁).symm
    · congr 1; refine sum_congr rfl fun v _ => ?_
      rw [← Real.rpow_mul (hP'0 v) r q₂, show r * q₂ = (2 : ℝ) by dsimp only [q₂]; field_simp [hr0.ne'],
        Real.rpow_two]
  -- Step 4: bound ‖g‖₂² ≤ (d + 2) exp(2 κ₁) ∑_{v ∈ SΓ} aWt v ^ 2
  have hg_l2 : ∑ y : V, g y ^ 2 ≤ ((d : ℝ) + 2) * Real.exp (2 * κ₁) * ∑ v ∈ SΓ, aWt v ^ 2 := by
    have hsumN : ∑ y : V, g y ^ 2 = ∑ y ∈ NΓ, aWt y ^ 2 := by
      calc ∑ y : V, g y ^ 2 = ∑ y ∈ univ.filter (· ∈ NΓ), aWt y ^ 2 := by
            rw [sum_filter]; refine sum_congr rfl fun y _ => by dsimp only [g]; split_ifs <;> simp
        _ = ∑ y ∈ NΓ, aWt y ^ 2 := by congr 1; ext y; simp
    rw [hsumN]
    have hN_split : ∑ y ∈ NΓ, aWt y ^ 2 ≤
        ∑ v ∈ SΓ, aWt v ^ 2 + ∑ v ∈ SΓ, ∑ y ∈ H.neighborFinset v, aWt y ^ 2 := by
      calc ∑ y ∈ NΓ, aWt y ^ 2
          ≤ ∑ y ∈ SΓ, aWt y ^ 2 + ∑ y ∈ SΓ.biUnion (fun v => H.neighborFinset v), aWt y ^ 2 :=
            pe_ref_sum_union_le (fun y => aWt y ^ 2) (fun y => sq_nonneg _)
        _ ≤ ∑ v ∈ SΓ, aWt v ^ 2 + ∑ v ∈ SΓ, ∑ y ∈ H.neighborFinset v, aWt y ^ 2 :=
            add_le_add le_rfl (pe_ref_sum_biUnion_le (fun y => aWt y ^ 2) (fun y => sq_nonneg _))
    have hnb : ∀ v ∈ SΓ, ∑ y ∈ H.neighborFinset v, aWt y ^ 2 ≤
        ((d : ℝ) + 1) * Real.exp (2 * κ₁) * aWt v ^ 2 := by
      intro v _
      calc ∑ y ∈ H.neighborFinset v, aWt y ^ 2
          ≤ ∑ _y ∈ H.neighborFinset v, Real.exp (2 * κ₁) * aWt v ^ 2 := by
            refine sum_le_sum fun y hy => ?_
            have hadj := (mem_neighborFinset _ _ _).1 hy
            have h1 := pe_ref_expDistWt_adj_le (B := B) hκ₁.le hadj
            have h2 := pow_le_pow_left₀ (haWt0 y) h1 2
            rwa [mul_pow, ← Real.exp_nat_mul, show (2 : ℕ) * κ₁ = 2 * κ₁ by norm_num] at h2
        _ = ((H.neighborFinset v).card : ℝ) * (Real.exp (2 * κ₁) * aWt v ^ 2) := by
            rw [sum_const, nsmul_eq_mul]
        _ ≤ ((d : ℝ) + 1) * (Real.exp (2 * κ₁) * aWt v ^ 2) := by
            refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
            rw [card_neighborFinset_eq_degree]
            exact_mod_cast hdeg v
        _ = ((d : ℝ) + 1) * Real.exp (2 * κ₁) * aWt v ^ 2 := by ring
    have hexp1 : 1 ≤ Real.exp (2 * κ₁) := Real.one_le_exp (by positivity)
    calc ∑ y ∈ NΓ, aWt y ^ 2
        ≤ ∑ v ∈ SΓ, aWt v ^ 2 + ∑ v ∈ SΓ, ((d : ℝ) + 1) * Real.exp (2 * κ₁) * aWt v ^ 2 :=
          hN_split.trans (add_le_add le_rfl (sum_le_sum hnb))
      _ ≤ ∑ v ∈ SΓ, Real.exp (2 * κ₁) * aWt v ^ 2 +
            ∑ v ∈ SΓ, ((d : ℝ) + 1) * Real.exp (2 * κ₁) * aWt v ^ 2 :=
          add_le_add (sum_le_sum fun v _ => by nlinarith [sq_nonneg (aWt v)]) le_rfl
      _ = ((d : ℝ) + 2) * Real.exp (2 * κ₁) * ∑ v ∈ SΓ, aWt v ^ 2 := by
          rw [mul_sum, ← sum_add_distrib]; refine sum_congr rfl fun v _ => by ring
  -- Step 5: compare aWt v ^ (r * q₁) and aWt v ^ 2 with expDistWt H δ v B
  let A_sum : ℝ := ∑ v ∈ SΓ, expDistWt H δ v B
  have hA0 : 0 ≤ A_sum := sum_nonneg fun v _ => expDistWt_nonneg H δ v B
  have hA1 : ∑ v ∈ SΓ, aWt v ^ (r * q₁) ≤ A_sum := by
    refine sum_le_sum fun v _ => pe_ref_expDistWt_rpow_le (mul_pos hr0 (by positivity)) ?_
    have hrq : r * q₁ = 2 * r / (2 - r) := by dsimp only [q₁]; ring
    rw [hrq]; dsimp only [κ₁]; linarith
  have hA2 : ∑ v ∈ SΓ, aWt v ^ 2 ≤ A_sum := by
    refine sum_le_sum fun v _ => ?_
    rw [← Real.rpow_two]
    refine pe_ref_expDistWt_rpow_le (by norm_num) ?_
    have hlt2 : 2 * r / (2 - r) ≤ 2 := by
      rw [div_le_iff₀ h2mr]; linarith
    dsimp only [κ₁] at hκ₁ ⊢
    nlinarith
  have hP'l2 : ∑ v ∈ SΓ, P' g v ^ 2 ≤
      C' ^ 2 * (((d : ℝ) + 2) * Real.exp (2 * κ₁)) * A_sum := by
    have hsub_u : ∑ v ∈ SΓ, P' g v ^ 2 ≤ ∑ x : V, P' g x ^ 2 :=
      sum_le_sum_of_subset_of_nonneg (subset_univ SΓ) (fun _ _ _ => sq_nonneg _)
    have h1 := pe_ref_s11_pprime_l2 hc₂ hC₂ (hs7 T_root hT_root) g hg0
    calc ∑ v ∈ SΓ, P' g v ^ 2
        ≤ C' ^ 2 * ∑ y : V, g y ^ 2 := hsub_u.trans h1
      _ ≤ C' ^ 2 * (((d : ℝ) + 2) * Real.exp (2 * κ₁) * A_sum) :=
          mul_le_mul_of_nonneg_left (hg_l2.trans (mul_le_mul_of_nonneg_left hA2 (by positivity)))
            (sq_nonneg C')
      _ = C' ^ 2 * (((d : ℝ) + 2) * Real.exp (2 * κ₁)) * A_sum := by ring
  -- Combine Steps 2, 3, 5
  have h1q1 : 1 / q₁ = 1 - r / 2 := by dsimp only [q₁]; field_simp [h2mr.ne']
  have h1q2 : 1 / q₂ = r / 2 := by dsimp only [q₂]; field_simp [hr0.ne']
  have hprod_le :
      (∑ v ∈ SΓ, aWt v ^ (r * q₁)) ^ (1 / q₁) * (∑ v ∈ SΓ, P' g v ^ 2) ^ (1 / q₂) ≤
        C_touch * A_sum := by
    have hL1 : (∑ v ∈ SΓ, aWt v ^ (r * q₁)) ^ (1 / q₁) ≤ A_sum ^ (1 - r / 2) := by
      rw [h1q1]
      exact Real.rpow_le_rpow (sum_nonneg fun v _ => Real.rpow_nonneg (haWt0 v) _) hA1 (by linarith)
    have hL2 : (∑ v ∈ SΓ, P' g v ^ 2) ^ (1 / q₂) ≤ C_touch * A_sum ^ (r / 2) := by
      rw [h1q2]
      calc (∑ v ∈ SΓ, P' g v ^ 2) ^ (r / 2)
          ≤ (C' ^ 2 * (((d : ℝ) + 2) * Real.exp (2 * κ₁)) * A_sum) ^ (r / 2) :=
            Real.rpow_le_rpow (sum_nonneg fun v _ => sq_nonneg _) hP'l2 (by positivity)
        _ = (C' ^ 2) ^ (r / 2) * (((d : ℝ) + 2) * Real.exp (2 * κ₁)) ^ (r / 2) * A_sum ^ (r / 2) := by
            rw [Real.mul_rpow (mul_nonneg (sq_nonneg _) (by positivity)) hA0,
              Real.mul_rpow (sq_nonneg _) (by positivity)]
        _ = C_touch * A_sum ^ (r / 2) := by
            dsimp only [C_touch]
            rw [← Real.rpow_two, ← Real.rpow_mul hC'0, show (2 : ℝ) * (r / 2) = r by ring]
    calc (∑ v ∈ SΓ, aWt v ^ (r * q₁)) ^ (1 / q₁) * (∑ v ∈ SΓ, P' g v ^ 2) ^ (1 / q₂)
        ≤ A_sum ^ (1 - r / 2) * (C_touch * A_sum ^ (r / 2)) :=
          mul_le_mul hL1 hL2 (Real.rpow_nonneg (sum_nonneg fun v _ => sq_nonneg _) _)
            (Real.rpow_nonneg hA0 _)
      _ = C_touch * (A_sum ^ (1 - r / 2) * A_sum ^ (r / 2)) := by ring
      _ = C_touch * A_sum := by
          rcases hA0.eq_or_lt with h0 | hpos
          · rw [← h0, Real.zero_rpow (by linarith : (1 : ℝ) - r / 2 ≠ 0), zero_mul, mul_zero]
          · rw [← Real.rpow_add hpos, show (1 : ℝ) - r / 2 + r / 2 = 1 by ring, Real.rpow_one]
  exact hsum_k.trans (hholder.trans hprod_le)

/-! ### Chord positions along `opVerts i Γ` and structural characterization -/

private noncomputable def pe_ref_chordPos {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) (X : Finset V) (par : V → Option V) (i : V) (Γ : List (Finset V × V)) :
    List ℕ := by
  classical
  exact (List.range Γ.length).filter (fun t =>
    if ht : t < Γ.length then
      decide (s((opVerts i Γ)[t]'(by simp [opVerts]; omega),
        (opVerts i Γ)[t + 1]'(by simp [opVerts]; omega)) ∈ chords H X par)
    else false)

private lemma pe_ref_mem_chordPos {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} {X : Finset V} {par : V → Option V} {i : V} {Γ : List (Finset V × V)}
    {t : ℕ} :
    t ∈ pe_ref_chordPos H X par i Γ ↔
      ∃ ht : t < Γ.length,
        s((opVerts i Γ)[t]'(by simp [opVerts]; omega),
          (opVerts i Γ)[t + 1]'(by simp [opVerts]; omega)) ∈ chords H X par := by
  classical
  unfold pe_ref_chordPos
  simp only [List.mem_filter, List.mem_range]
  constructor
  · rintro ⟨ht, hdec⟩
    rw [dif_pos ht, decide_eq_true_iff] at hdec
    exact ⟨ht, hdec⟩
  · rintro ⟨ht, hmem⟩
    exact ⟨ht, by rw [dif_pos ht, decide_eq_true_iff]; exact hmem⟩

private lemma pe_ref_chordPos_pairwise {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) (X : Finset V) (par : V → Option V) (i : V) (Γ : List (Finset V × V)) :
    (pe_ref_chordPos H X par i Γ).Pairwise (· < ·) := by
  classical
  unfold pe_ref_chordPos
  exact List.pairwise_lt_range.filter _

private lemma pe_ref_chordPos_length {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (X : Finset V) (par : V → Option V)
    (i : V) (Γ : List (Finset V × V)) :
    (pe_ref_chordPos H X par i Γ).length = nChords H X par i Γ := by
  classical
  unfold pe_ref_chordPos nChords
  rw [List.countP_eq_length_filter]
  have hzip_len : ((opVerts i Γ).zip (Γ.map Prod.snd)).length = Γ.length := by
    simp [opVerts]
  have hzip_eq : (opVerts i Γ).zip (Γ.map Prod.snd) =
      (List.range Γ.length).map (fun t =>
        if ht : t < Γ.length then
          ((opVerts i Γ)[t]'(by simp [opVerts]; omega),
            (opVerts i Γ)[t + 1]'(by simp [opVerts]; omega))
        else (i, i)) := by
    refine List.ext_getElem (by simp [hzip_len]) fun k hk1 hk2 => ?_
    have hk : k < Γ.length := by simp at hk2; exact hk2
    simp only [List.getElem_zip, List.getElem_map, List.getElem_range, dif_pos hk]
    congr 1
    simp [opVerts]
  rw [hzip_eq, List.filter_map, List.length_map]
  congr 1
  refine List.filter_congr fun t ht => ?_
  have htl : t < Γ.length := List.mem_range.1 ht
  simp [htl]

/-- Structural description of a single-crossing path `Γ ∈ opaths ord J i j` (`i, j ∈ X`, `i ≠ j`). -/
private lemma pe_ref_single_struct {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {X : Finset V} {par : V → Option V}
    (hpar : IsBFSForest H X par) {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder H ord)
    {J : Finset V} {i j : V} {Γ : List (Finset V × V)}
    (hiX : i ∈ X) (hjX : j ∈ X) (hiJ : i ∈ J)
    (hΓ : Γ ∈ SCGen.opaths ord J i j) (h1 : nChords H X par i Γ = 1) :
    ∃ (r : ℕ) (hr : r < Γ.length),
      let L := opVerts i Γ
      let x := L[r]'(by simp [L, opVerts]; omega)
      let y := L[r + 1]'(by simp [L, opVerts]; omega)
      s(x, y) ∈ chords H X par ∧
      (∀ t (ht : t < Γ.length), t ≠ r →
        s(L[t]'(by simp [L, opVerts]; omega), L[t + 1]'(by simp [L, opVerts]; omega)) ∉ chords H X par) ∧
      r = depth H X x ∧ Γ.length = r + 1 + depth H X y ∧
      treeRoot H X par x = i ∧ treeRoot H X par y = j ∧
      (∀ t (ht : t ≤ r), L[t]'(by simp [L, opVerts]; omega) = armAt H X par x (r - t)) ∧
      (∀ t (ht : t ≤ depth H X y) (hlt : r + 1 + t < L.length),
        L[r + 1 + t]'hlt = armAt H X par y t) ∧
      armSet H X par x ⊆ J ∧ armSet H X par y ⊆ J ∧
      L.IsChain (pe_ref_augG H par x y).Adj ∧
      L.toFinset = armSet H X par x ∪ armSet H X par y := by
  obtain ⟨hnd, hch, hsub, hlast, _, _⟩ := pe_ref_opathsN_spec hord (J.card + 1) J i j Γ hiJ hΓ
  set L := opVerts i Γ
  have hL_len : L.length = Γ.length + 1 := by simp [L, opVerts]
  have hL_root : ∀ v ∈ L, Rooted H X v := by
    intro v hv
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hv
    have hdist := pe_ref_chain_edist_le hch (Nat.zero_le idx) hidx
    obtain ⟨w, _⟩ := SimpleGraph.exists_walk_of_edist_ne_top
      (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hdist)
    exact ⟨i, hiX, w.reverse.reachable⟩
  have hcp_len : (pe_ref_chordPos H X par i Γ).length = 1 := by
    rw [pe_ref_chordPos_length, h1]
  obtain ⟨r, hcp_eq⟩ := List.length_eq_one_iff.1 hcp_len
  have hr_mem : r ∈ pe_ref_chordPos H X par i Γ := by rw [hcp_eq]; exact List.mem_singleton_self r
  obtain ⟨hr, hchord⟩ := pe_ref_mem_chordPos.1 hr_mem
  have huniq : ∀ t (ht : t < Γ.length), t ≠ r →
      s(L[t]'(by omega), L[t + 1]'(by omega)) ∉ chords H X par := by
    intro t ht hne hch_t
    have htm : t ∈ pe_ref_chordPos H X par i Γ := pe_ref_mem_chordPos.2 ⟨ht, hch_t⟩
    rw [hcp_eq, List.mem_singleton] at htm
    exact hne htm
  set x := L[r]'(by omega)
  set y := L[r + 1]'(by omega)
  -- Initial segment L.take (r + 1) is a forest chain from i ∈ X to x
  have htake_ch : (L.take (r + 1)).IsChain (forestG H par).Adj := by
    rw [List.isChain_iff_getElem]
    intro t ht
    rw [List.length_take] at ht
    have htr : t < r := by omega
    simp only [List.getElem_take]
    have hadj := (List.isChain_iff_getElem.1 hch) t (by omega)
    exact pe_ref_forestAdj_of_not_chord hadj (hL_root _ (List.getElem_mem _))
      (huniq t (by omega) (by omega))
  have htake_h : (L.take (r + 1)).head? = some i := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by rw [List.length_take]; omega),
      List.getElem_take]; rfl
  have htake_l : (L.take (r + 1)).getLast? = some x := by
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by rw [List.length_take]; omega),
      List.getElem_take]
    have hidx : min (r + 1) L.length - 1 = r := by omega
    simp [x, hidx]
  obtain ⟨_, hr_dep, htr_x, harm_x⟩ :=
    pe_ref_forest_from_root_arm hpar hnd.take htake_ch hiX htake_h htake_l
  have hr_eq : r = depth H X x := by
    rw [List.length_take] at hr_dep; omega
  have harm_x' : ∀ t (ht : t ≤ r), L[t]'(by omega) = armAt H X par x (r - t) := by
    intro t ht
    have h1 := harm_x t (by rw [List.length_take]; omega)
    simp only [List.getElem_take, List.length_take] at h1
    rw [show min (r + 1) L.length - 1 = r by omega] at h1
    exact h1
  -- Final segment L.drop (r + 1) is a forest chain from y to j ∈ X
  have hdrop_ch : (L.drop (r + 1)).IsChain (forestG H par).Adj := by
    rw [List.isChain_iff_getElem]
    intro t ht
    rw [List.length_drop] at ht
    simp only [List.getElem_drop]
    have hadj := (List.isChain_iff_getElem.1 hch) (r + 1 + t) (by omega)
    have hne : r + 1 + t ≠ r := by omega
    simpa [Nat.add_assoc] using pe_ref_forestAdj_of_not_chord hadj
      (hL_root _ (List.getElem_mem _)) (huniq (r + 1 + t) (by omega) hne)
  have hdrop_h : (L.drop (r + 1)).head? = some y := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by rw [List.length_drop]; omega),
      List.getElem_drop]
  have hdrop_l : (L.drop (r + 1)).getLast? = some j := by
    rw [List.getLast?_drop, if_neg (by omega)]; exact hlast
  obtain ⟨_, hdrop_dep, htr_y, harm_y⟩ :=
    pe_ref_forest_to_root_arm hpar hnd.drop hdrop_ch hjX hdrop_h hdrop_l
  have hlen_eq : Γ.length = r + 1 + depth H X y := by
    rw [List.length_drop] at hdrop_dep; omega
  have harm_y' : ∀ t (ht : t ≤ depth H X y) (hlt : r + 1 + t < L.length),
      L[r + 1 + t]'hlt = armAt H X par y t := by
    intro t ht hlt
    have h1 := harm_y t (by rw [List.length_drop]; omega)
    simpa [List.getElem_drop] using h1
  have harmSet_x : armSet H X par x ⊆ J := by
    intro v hv
    obtain ⟨k, hk, rfl⟩ := mem_image.1 hv
    have hk' : k ≤ r := by rw [hr_eq]; exact Nat.lt_succ_iff.1 (mem_range.1 hk)
    have heq := harm_x' (r - k) (by omega)
    rw [show r - (r - k) = k by omega] at heq
    rw [← heq]; exact hsub _ (List.getElem_mem _)
  have harmSet_y : armSet H X par y ⊆ J := by
    intro v hv
    obtain ⟨k, hk, rfl⟩ := mem_image.1 hv
    have hk' : k ≤ depth H X y := Nat.lt_succ_iff.1 (mem_range.1 hk)
    rw [← harm_y' k hk' (by omega)]; exact hsub _ (List.getElem_mem _)
  have haug_ch : L.IsChain (pe_ref_augG H par x y).Adj := by
    rw [List.isChain_iff_getElem]
    intro t ht
    have hadj := (List.isChain_iff_getElem.1 hch) t ht
    by_cases htr : t = r
    · subst htr; right; exact ⟨hadj.ne, rfl⟩
    · left
      exact pe_ref_forestAdj_of_not_chord hadj (hL_root _ (List.getElem_mem _))
        (huniq t (by omega) htr)
  have htoFin : L.toFinset = armSet H X par x ∪ armSet H X par y := by
    ext v
    simp only [List.mem_toFinset, mem_union]
    constructor
    · intro hv
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hv
      by_cases hkr : k ≤ r
      · left
        rw [harm_x' k hkr]
        exact mem_image.2 ⟨r - k, mem_range.2 (by omega), rfl⟩
      · right
        have hky : k - (r + 1) ≤ depth H X y := by omega
        have heq := harm_y' (k - (r + 1)) hky (by omega)
        simp only [show r + 1 + (k - (r + 1)) = k by omega] at heq
        rw [heq]
        exact mem_image.2 ⟨k - (r + 1), mem_range.2 (by omega), rfl⟩
    · rintro (hv | hv)
      · obtain ⟨k, hk, rfl⟩ := mem_image.1 hv
        have hk' : k ≤ r := by rw [hr_eq]; exact Nat.lt_succ_iff.1 (mem_range.1 hk)
        have heq := harm_x' (r - k) (by omega)
        rw [show r - (r - k) = k by omega] at heq
        rw [← heq]; exact List.getElem_mem _
      · obtain ⟨k, hk, rfl⟩ := mem_image.1 hv
        have hk' : k ≤ depth H X y := Nat.lt_succ_iff.1 (mem_range.1 hk)
        rw [← harm_y' k hk' (by omega)]; exact List.getElem_mem _
  exact ⟨r, hr, hchord, huniq, hr_eq, hlen_eq, htr_x, htr_y, harm_x', harm_y',
    harmSet_x, harmSet_y, haug_ch, htoFin⟩

/-! ### `S₂ = ∅` for single-crossing paths -/

private lemma pe_ref_s11_single_S2_empty {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {X : Finset V} {par : V → Option V}
    {d L : ℕ} (hdeg : ∀ v, H.degree v ≤ d + 1) (hpar : IsBFSForest H X par)
    {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder H ord)
    {J : Finset V} (hJD : ∀ v ∈ J, v ∉ crowdSet H X par L)
    {i j : V} {Γ : List (Finset V × V)}
    (hiX : i ∈ X) (_hjX : j ∈ X) (hij : i ≠ j) (hiJ : i ∈ J)
    (hΓ : Γ ∈ SCGen.opaths ord J i j) (h1 : nChords H X par i Γ = 1)
    {r : ℕ} (hr : r < Γ.length)
    (hchord : s((opVerts i Γ)[r]'(by simp [opVerts]; omega),
      (opVerts i Γ)[r + 1]'(by simp [opVerts]; omega)) ∈ chords H X par)
    (htrx : treeRoot H X par ((opVerts i Γ)[r]'(by simp [opVerts]; omega)) = i)
    (htry : treeRoot H X par ((opVerts i Γ)[r + 1]'(by simp [opVerts]; omega)) = j)
    (haug : (opVerts i Γ).IsChain (pe_ref_augG H par
      ((opVerts i Γ)[r]'(by simp [opVerts]; omega))
      ((opVerts i Γ)[r + 1]'(by simp [opVerts]; omega))).Adj)
    {k : ℕ} (hk : k < Γ.length) :
    let vk := (opVerts i Γ)[k]'(by simp [opVerts]; omega)
    let R₂ := J.erase vk
    let Dk := R₂ \ Γ[k].1
    let x := (opVerts i Γ)[r]'(by simp [opVerts]; omega)
    let y := (opVerts i Γ)[r + 1]'(by simp [opVerts]; omega)
    let B := wStar H X par J \ {x, y}
    ∀ σ ∈ pe_ref_firstHitSet H d R₂ Γ[k].2 Dk,
      pe_ref_touches (d := d) H R₂ Γ[k].2 B σ := by
  intro vk R₂ Dk x y B σ hσ
  classical
  by_contra hnt
  obtain ⟨hnd, hch, hsub, _, _, _⟩ := pe_ref_opathsN_spec hord (J.card + 1) J i j Γ hiJ hΓ
  obtain ⟨hvkJ, _, _, hvk1_R2, _, _, _, hDk_spec⟩ := pe_ref_opaths_step_spec hdeg hord hiJ hΓ hk
  obtain ⟨_, ⟨p, hst, hpD⟩, _⟩ := pe_ref_mem_firstHitSet.1 hσ
  obtain ⟨hlen_tr, hhead_tr, hlast_tr, hnd_tr, hch_tr, hsub_tr⟩ :=
    pe_ref_opTrace_spec (pe_ref_isSlotOrder_canon (H := H)) σ (R₂, Γ[k].2) p hvk1_R2 hst
  set P := pe_ref_opTrace (canonOrd H) (R₂, Γ[k].2) σ
  set Lv := opVerts i Γ
  have hLv_len : Lv.length = Γ.length + 1 := by simp [Lv, opVerts]
  have hLv_root : ∀ v ∈ Lv, Rooted H X v := by
    intro v hv
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hv
    have hdist := pe_ref_chain_edist_le hch (Nat.zero_le idx) hidx
    obtain ⟨w, _⟩ := SimpleGraph.exists_walk_of_edist_ne_top
      (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hdist)
    exact ⟨i, hiX, w.reverse.reachable⟩
  have hP_root : ∀ v ∈ P, Rooted H X v := by
    intro v hv
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hv
    have hdist := pe_ref_chain_edist_le (hch_tr.imp fun _ _ h => h.1) (Nat.zero_le idx) hidx
    have h0 : P[0]'(by omega) = Γ[k].2 := by
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega), Option.some.injEq] at hhead_tr
      exact hhead_tr
    rw [h0] at hdist
    obtain ⟨w, _⟩ := SimpleGraph.exists_walk_of_edist_ne_top
      (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hdist)
    have hvk1_r : Rooted H X Γ[k].2 := hLv_root _ (by
      have : Γ[k].2 = Lv[k + 1]'(by omega) := by simp [Lv, opVerts]
      rw [this]; exact List.getElem_mem _)
    obtain ⟨i₀, hi₀, hr₀⟩ := hvk1_r
    exact ⟨i₀, hi₀, w.reverse.reachable.trans hr₀⟩
  have htr_ne : treeRoot H X par x ≠ treeRoot H X par y := by rw [htrx, htry]; exact hij
  -- Every edge of P is in augG H par x y
  have hP_aug : P.IsChain (pe_ref_augG H par x y).Adj := by
    rw [List.isChain_iff_getElem]
    intro t ht
    have h1 := (List.isChain_iff_getElem.1 hch_tr) t ht
    set a := P[t]'(by omega)
    set b := P[t + 1]'(by omega)
    by_cases hch_ab : s(a, b) ∈ chords H X par
    · have haJ : a ∈ J := (mem_erase.1 (hsub_tr a (List.getElem_mem _))).2
      have hbJ : b ∈ J := (mem_erase.1 (hsub_tr b (List.getElem_mem _))).2
      have haW : a ∈ wStar H X par J := mem_filter.2 ⟨mem_univ _, s(a, b), hch_ab,
        fun z hz => by rcases Sym2.mem_iff.1 hz with rfl | rfl <;> assumption, Sym2.mem_mk_left _ _⟩
      have hbW : b ∈ wStar H X par J := mem_filter.2 ⟨mem_univ _, s(a, b), hch_ab,
        fun z hz => by rcases Sym2.mem_iff.1 hz with rfl | rfl <;> assumption, Sym2.mem_mk_right _ _⟩
      have ha_xy : a ∈ ({x, y} : Finset V) := by
        by_contra hnot
        exact hnt ⟨a, List.getElem_mem _, mem_sdiff.2 ⟨haW, hnot⟩⟩
      have hb_xy : b ∈ ({x, y} : Finset V) := by
        by_contra hnot
        exact hnt ⟨b, List.getElem_mem _, mem_sdiff.2 ⟨hbW, hnot⟩⟩
      have hab_ne : a ≠ b := h1.1.ne
      right
      refine ⟨hab_ne, ?_⟩
      simp only [mem_insert, mem_singleton] at ha_xy hb_xy
      rcases ha_xy with ha_eq | ha_eq <;> rcases hb_xy with hb_eq | hb_eq
      · exact absurd (ha_eq.trans hb_eq.symm) hab_ne
      · rw [ha_eq, hb_eq]
      · rw [ha_eq, hb_eq, Sym2.eq_swap]
      · exact absurd (ha_eq.trans hb_eq.symm) hab_ne
    · left
      exact pe_ref_forestAdj_of_not_chord h1.1 (hP_root _ (List.getElem_mem _)) hch_ab
  have hvk_not_P : vk ∉ P := fun hm => (mem_erase.1 (hsub_tr vk hm)).1 rfl
  -- Helper: subpath of Lv from index t to k + 1 (for t < k) contains vk
  have hcontra_sub : ∀ (t : ℕ) (htk : t < k) (Q : List V),
      Q.Nodup → Q.IsChain (pe_ref_augG H par x y).Adj →
      Q.head? = some Γ[k].2 → Q.getLast? = some (Lv[t]'(by omega)) → vk ∉ Q → False := by
    intro t htk Q hQnd hQch hQh hQl hvkQ
    let S := ((Lv.drop t).take (k + 1 - t + 1)).reverse
    have hS_nd : S.Nodup := List.nodup_reverse.2 hnd.drop.take
    have hS_ch : S.IsChain (pe_ref_augG H par x y).Adj :=
      (List.isChain_reverse.2 ((haug.drop t).take _)).imp fun _ _ h => h.symm
    have hslice_len : ((Lv.drop t).take (k + 1 - t + 1)).length = k + 1 - t + 1 := by
      rw [List.length_take, List.length_drop]; omega
    have hS_h : S.head? = some Γ[k].2 := by
      rw [List.head?_reverse, List.getLast?_eq_getElem?,
        List.getElem?_eq_getElem (by omega), List.getElem_take, List.getElem_drop]
      have hidx : t + (((Lv.drop t).take (k + 1 - t + 1)).length - 1) = k + 1 := by omega
      simp only [hidx, Option.some.injEq]
      simp [Lv, opVerts]
    have hS_l : S.getLast? = some (Lv[t]'(by omega)) := by
      rw [List.getLast?_reverse, List.head?_eq_getElem?,
        List.getElem?_eq_getElem (by omega), List.getElem_take, List.getElem_drop]
      simp
    have hQS := pe_ref_augG_path_unique hpar htr_ne hQnd hS_nd hQch hS_ch
      (hQh.trans hS_h.symm) (hQl.trans hS_l.symm)
    have hvk_in_S : vk ∈ S := by
      rw [List.mem_reverse]
      have hidx : k - t < ((Lv.drop t).take (k + 1 - t + 1)).length := by omega
      have hget : ((Lv.drop t).take (k + 1 - t + 1))[k - t]'hidx = vk := by
        rw [List.getElem_take, List.getElem_drop]
        have : t + (k - t) = k := by omega
        simp [vk, Lv, this]
      rw [← hget]; exact List.getElem_mem hidx
    exact hvkQ (hQS ▸ hvk_in_S)
  -- Analyze p.2 ∈ Dk
  rcases hDk_spec p.2 hpD with ⟨t, htk, hteq⟩ | ⟨t, htk, hadj_tw, hne_t1, hne_le⟩
  · have htk_lt : t < k := by
      by_contra hge
      have hEq : t = k := by omega
      subst hEq
      have hp_vk : p.2 = vk := hteq.symm
      exact (mem_erase.1 (mem_sdiff.1 hpD).1).1 hp_vk
    exact hcontra_sub t htk_lt P hnd_tr hP_aug hhead_tr (by rw [hlast_tr, hteq]) hvk_not_P
  · -- First show (pe_ref_augG H par x y).Adj (Lv[t]) p.2
    have hp_aug : (pe_ref_augG H par x y).Adj (Lv[t]'(by omega)) p.2 := by
      by_cases hch_tw : s(Lv[t]'(by omega), p.2) ∈ chords H X par
      · exfalso
        have hpJ : p.2 ∈ J := (mem_erase.1 (mem_sdiff.1 hpD).1).2
        have hLtJ : Lv[t]'(by omega) ∈ J := hsub _ (List.getElem_mem _)
        have hpW : p.2 ∈ wStar H X par J := mem_filter.2 ⟨mem_univ _, s(Lv[t]'(by omega), p.2),
          hch_tw, fun z hz => by rcases Sym2.mem_iff.1 hz with rfl | rfl <;> assumption,
          Sym2.mem_mk_right _ _⟩
        have hp_in_P : p.2 ∈ P := List.mem_of_getLast? hlast_tr
        have hp_xy : p.2 ∈ ({x, y} : Finset V) := by
          by_contra hnot
          exact hnt ⟨p.2, hp_in_P, mem_sdiff.2 ⟨hpW, hnot⟩⟩
        have hch_eq : s(Lv[t]'(by omega), p.2) = s(x, y) := by
          simp only [mem_insert, mem_singleton] at hp_xy
          rcases hp_xy with hpx | hpy
          · exact pe_ref_chord_unique_of_not_crowd (hJD p.2 hpJ) hch_tw hchord
              (Sym2.mem_mk_right _ _) (hpx ▸ Sym2.mem_mk_left _ _)
          · exact pe_ref_chord_unique_of_not_crowd (hJD p.2 hpJ) hch_tw hchord
              (Sym2.mem_mk_right _ _) (hpy ▸ Sym2.mem_mk_right _ _)
        rw [Sym2.eq_iff] at hch_eq
        have hinjL := List.nodup_iff_injective_getElem.1 hnd
        rcases hch_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have htr_eq : t = r := Fin.mk.inj (hinjL (a₁ := ⟨t, by omega⟩) (a₂ := ⟨r, by omega⟩) h1)
          subst htr_eq; exact hne_t1 h2
        · have htr_eq : t = r + 1 :=
            Fin.mk.inj (hinjL (a₁ := ⟨t, by omega⟩) (a₂ := ⟨r + 1, by omega⟩) h1)
          exact hne_le r (by omega) h2
      · left
        exact pe_ref_forestAdj_of_not_chord hadj_tw (hLv_root _ (List.getElem_mem _)) hch_tw
    -- Now check whether Lv[t] ∈ P
    by_cases hmemP : Lv[t]'(by omega) ∈ P
    · have htk_lt : t < k := by
        by_contra hge
        have hEq : t = k := by omega
        subst hEq; exact hvk_not_P hmemP
      obtain ⟨idx, hidx, hidx_eq⟩ := List.getElem_of_mem hmemP
      let Q := P.take (idx + 1)
      have hQnd : Q.Nodup := hnd_tr.take
      have hQch : Q.IsChain (pe_ref_augG H par x y).Adj := hP_aug.take (idx + 1)
      have hQh : Q.head? = some Γ[k].2 := by
        rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by rw [List.length_take]; omega),
          List.getElem_take]
        rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hhead_tr
        exact hhead_tr
      have hQl : Q.getLast? = some (Lv[t]'(by omega)) := by
        rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by rw [List.length_take]; omega),
          List.getElem_take]
        have hm : Q.length - 1 = idx := by rw [List.length_take]; omega
        simp only [hm, hidx_eq]
      have hvkQ : vk ∉ Q := fun hm => hvk_not_P (List.mem_of_mem_take hm)
      exact hcontra_sub t htk_lt Q hQnd hQch hQh hQl hvkQ
    · let Q := P ++ [Lv[t]'(by omega)]
      have hQnd : Q.Nodup := List.nodup_append.2 ⟨hnd_tr, List.nodup_singleton _,
        fun a ha b hb hab => by
          have : b = Lv[t]'(by omega) := List.mem_singleton.1 hb
          rw [hab, this] at ha; exact hmemP ha⟩
      have hQch : Q.IsChain (pe_ref_augG H par x y).Adj := by
        refine hP_aug.append (List.isChain_singleton _) fun a ha b hb => ?_
        have ha' : p.2 = a := Option.some.inj (by simpa [hlast_tr] using ha)
        have hb' : Lv[t]'(by omega) = b := Option.some.inj (by simpa using hb)
        rw [← ha', ← hb']; exact hp_aug.symm
      have hPne : P ≠ [] := by intro h; rw [h] at hhead_tr; simp at hhead_tr
      have hQh : Q.head? = some Γ[k].2 := by rw [List.head?_append_of_ne_nil _ hPne, hhead_tr]
      have hQl : Q.getLast? = some (Lv[t]'(by omega)) := by simp [Q]
      rcases lt_or_eq_of_le htk with htk_lt | rfl
      · have hvkQ : vk ∉ Q := by
          intro hm
          rcases List.mem_append.1 hm with h1 | h2
          · exact hvk_not_P h1
          · have hEq : vk = Lv[t]'(by omega) := List.mem_singleton.1 h2
            have hinjL := List.nodup_iff_injective_getElem.1 hnd
            have hfin := hinjL (a₁ := ⟨k, by omega⟩) (a₂ := ⟨t, by omega⟩) hEq
            have := Fin.mk.inj hfin; omega
        exact hcontra_sub t htk_lt Q hQnd hQch hQh hQl hvkQ
      · -- t = k: Q goes Γ[k].2 → ... → p.2 → vk, length ≥ 3, vs [Γ[k].2, vk] of length 2!
        have hp_ne_vk1 : p.2 ≠ Γ[t].2 := by
          have : (opVerts i Γ)[t + 1]'(by simp [opVerts]; omega) = Γ[t].2 := by simp [opVerts]
          rwa [← this]
        have hP_ge2 : 2 ≤ P.length := by
          by_contra hlt
          have hPlen1 : P.length = 1 := by omega
          have h0 : P[0]'(by omega) = Γ[t].2 := by
            rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega), Option.some.injEq] at hhead_tr
            exact hhead_tr
          have h1 : P[0]'(by omega) = p.2 := by
            rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega), Option.some.injEq] at hlast_tr
            simpa [hPlen1] using hlast_tr
          exact hp_ne_vk1 (h1.symm.trans h0)
        have haug_step : (pe_ref_augG H par x y).Adj Γ[t].2 vk := by
          have h2 := (List.isChain_iff_getElem.1 haug) t
            (by simp only [opVerts, List.length_cons, List.length_map]; omega)
          have hvk1 : Lv[t + 1]'(by omega) = Γ[t].2 := by simp [Lv, opVerts]
          rw [hvk1] at h2
          exact h2.symm
        have h2_nd : ([Γ[t].2, vk] : List V).Nodup :=
          List.nodup_cons.2 ⟨fun hm => haug_step.ne (List.mem_singleton.1 hm), List.nodup_singleton _⟩
        have h2_ch : ([Γ[t].2, vk] : List V).IsChain (pe_ref_augG H par x y).Adj :=
          List.isChain_cons.2 ⟨fun b hb => by
            have : vk = b := Option.some.inj (by simpa using hb); rw [← this]; exact haug_step,
            List.isChain_singleton _⟩
        have hQ_eq := pe_ref_augG_path_unique hpar htr_ne hQnd h2_nd hQch h2_ch
          (by simpa using hQh) (by simpa [vk, Lv] using hQl)
        have := congrArg List.length hQ_eq
        simp only [Q, List.length_append, List.length_cons, List.length_nil] at this
        omega

/-! ### Full `(S11)` for single-crossing paths -/

private lemma pe_ref_s11_single {d : ℕ} (hd : 2 ≤ d) (H_s7_nb : S7Stmt d)
    {a : ℝ} (ha : 0 < a) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∃ L₀ : ℕ, ∃ C_S11 : ℝ, 0 ≤ C_S11 ∧
    ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∀ L : ℕ, L₀ ≤ L →
    ∀ (V : Type) [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
      (X : Finset V) (par : V → Option V),
      (∀ v, H.degree v ≤ d + 1) → IsBFSForest H X par →
      ∀ Y' Y : Finset V, Y' ⊆ Y → Y ⊆ X → ∀ u : V → ℝ, LabelsAdm a X Y' Y u →
      ∀ ω : Finset V, ∀ ord : Finset V → V → List V, SCGen.IsSlotOrder H ord →
      ∀ i ∈ Y', ∀ j ∈ Y', i ≠ j →
      let act := extAct d X u
      let J := jSet H act (crowdSet H X par L) ω
      ∀ Γ ∈ SCGen.opaths ord J i j, i ∈ J → nChords H X par i Γ = 1 →
        ∀ (r : ℕ) (hr : r < Γ.length),
          let x := (opVerts i Γ)[r]'(by simp [opVerts]; omega)
          let y := (opVerts i Γ)[r + 1]'(by simp [opVerts]; omega)
          s(x, y) ∈ chords H X par →
          ∑ k ∈ range Γ.length,
            (if hk : k < Γ.length then
              |Real.log (SCGen.occf H act Γ[k].1 Γ[k].2 /
                SCGen.occf H act (J.erase ((opVerts i Γ)[k]'(by simp [opVerts]; omega))) Γ[k].2)|
            else 0) ≤
            C_S11 * (alphaArm H X par δ (wStar H X par J) x y +
              alphaArm H X par δ (wStar H X par J) y x) := by
  obtain ⟨s, hs, hpsh_all⟩ := SCAng.psh_hc hd (pe_ref_pmax_nonneg hd) (pe_ref_pmax_lt_one hd)
  have hpsh := hpsh_all (2 + 2 * s) (by linarith) le_rfl
  obtain ⟨L₀, c₂, C₂, hc₂, hC₂, hs7⟩ := H_s7_nb 2 (by norm_num)
  let r_exp : ℝ := 1 - (2 + 2 * s)⁻¹
  have hr_lo : 1 / 2 < r_exp := by
    have h2s : (2 : ℝ) < 2 + 2 * s := by linarith
    have hinv : (2 + 2 * s)⁻¹ < 2⁻¹ := inv_strictAnti₀ (by norm_num) h2s
    dsimp only [r_exp]; linarith
  have hr_hi : r_exp < 1 := by
    have : 0 < (2 + 2 * s)⁻¹ := inv_pos.2 (by linarith)
    dsimp only [r_exp]; linarith
  let κ₁ := c₂ / 2
  let δ₀ := κ₁ * (2 * r_exp / (2 - r_exp))
  have hδ₀ : 0 < δ₀ := by
    have : 0 < 2 - r_exp := by linarith
    have : 0 < r_exp := by linarith
    positivity
  let C' := C₂ / (1 - Real.exp (-κ₁))
  let C_touch := C' ^ r_exp * (((d : ℝ) + 2) * Real.exp (2 * κ₁)) ^ (r_exp / 2)
  let C_S11 := (2 / pe_ref_pmin d a) * am_A0 d * C_touch
  have hC'0 : 0 ≤ C' := div_nonneg hC₂ (by linarith [Real.exp_lt_one_iff.2 (show -κ₁ < 0 by dsimp only [κ₁]; linarith)])
  have hA0_nn : 0 ≤ am_A0 d := pe_ref_am_A0_nonneg hd
  have hCS11_nn : 0 ≤ C_S11 := by
    have := pe_ref_pmin_pos hd ha
    have : 0 ≤ C_touch := mul_nonneg (Real.rpow_nonneg hC'0 _) (Real.rpow_nonneg (by positivity) _)
    positivity
  refine ⟨δ₀, hδ₀, L₀, C_S11, hCS11_nn, ?_⟩
  intro δ hδ0 hδ L hLL V _ _ H _ X par hdeg hpar Y' Y hY' hY u hu ω ord hord i hiY' j hjY' hij
    act J Γ hΓ hiJ h1 r hr x y hchord_xy
  classical
  have hiX : i ∈ X := hY (hY' hiY')
  have hjX : j ∈ X := hY (hY' hjY')
  obtain ⟨r', hr', hchord', huniq', _, _, htrx', htry', _, _, _, _, haug', htoFin'⟩ :=
    pe_ref_single_struct hpar hord hiX hjX hiJ hΓ h1
  have hrr' : r = r' := by
    by_contra hne
    exact huniq' r hr hne hchord_xy
  subst hrr'
  have hJD : ∀ v ∈ J, v ∉ crowdSet H X par L := fun v hv => (mem_filter.1 hv).2.1
  let B := wStar H X par J \ {x, y}
  have hact_mem := extAct_mem (X := X) hd ha hu
  have hS2_empty : ∀ k (hk : k < Γ.length),
      let vk := (opVerts i Γ)[k]'(by simp [opVerts]; omega)
      let R₂ := J.erase vk
      let Dk := R₂ \ Γ[k].1
      letI := Classical.decPred (pe_ref_touches (d := d) H R₂ Γ[k].2 B)
      (pe_ref_firstHitSet H d R₂ Γ[k].2 Dk).filter
        (fun σ => ¬ pe_ref_touches (d := d) H R₂ Γ[k].2 B σ) = ∅ := by
    intro k hk
    rw [filter_eq_empty_iff]
    intro σ hσ hnt
    exact hnt (pe_ref_s11_single_S2_empty hdeg hpar hord hJD hiX hjX hij hiJ hΓ h1 hr
      hchord' htrx' htry' haug' hk σ hσ)
  have hstep : ∀ k ∈ range Γ.length,
      (if hk : k < Γ.length then
        |Real.log (SCGen.occf H act Γ[k].1 Γ[k].2 /
          SCGen.occf H act (J.erase ((opVerts i Γ)[k]'(by simp [opVerts]; omega))) Γ[k].2)|
      else 0) ≤
      (2 / pe_ref_pmin d a) * am_A0 d *
        (if hk : k < Γ.length then
          let vk := (opVerts i Γ)[k]'(by simp [opVerts]; omega)
          let R₂ := J.erase vk
          let Dk := R₂ \ Γ[k].1
          letI := Classical.decPred (pe_ref_touches (d := d) H R₂ Γ[k].2 B)
          (∑ σ ∈ (pe_ref_firstHitSet H d R₂ Γ[k].2 Dk).filter
              (pe_ref_touches (d := d) H R₂ Γ[k].2 B), ((d : ℝ)⁻¹) ^ σ.length) ^ r_exp
        else 0) := by
    intro k hkR
    have hk : k < Γ.length := mem_range.1 hkR
    rw [dif_pos hk, dif_pos hk]
    set vk := (opVerts i Γ)[k]'(by simp [opVerts]; omega)
    set R₂ := J.erase vk
    set Dk := R₂ \ Γ[k].1
    obtain ⟨_, hvk1_in, hsubR2, hvk1_R2, _, _, hdeg_le, _⟩ :=
      pe_ref_opaths_step_spec hdeg hord hiJ hΓ hk
    have hR2_diff : R₂ \ Dk = Γ[k].1 := Finset.sdiff_sdiff_eq_self hsubR2
    have hlog := pe_ref_log_ratio_le_ang hd ha hdeg hu (hsubR2.trans (erase_subset _ _))
      (erase_subset _ _) hvk1_in hvk1_R2
    letI := Classical.decPred (pe_ref_touches (d := d) H R₂ Γ[k].2 B)
    have hs12 := pe_ref_s12_bound hd hdeg (fun v => (hact_mem v).1) (fun v => (hact_mem v).2)
      hvk1_R2 hdeg_le hpsh (pe_ref_touches (d := d) H R₂ Γ[k].2 B) (D := Dk)
    rw [hR2_diff, hS2_empty k hk, sum_empty, Real.zero_rpow (by linarith : r_exp ≠ 0), add_zero] at hs12
    calc |Real.log (SCGen.occf H act Γ[k].1 Γ[k].2 / SCGen.occf H act R₂ Γ[k].2)|
        ≤ (2 / pe_ref_pmin d a) *
            |am_ang (SCGen.vacf H act Γ[k].1 Γ[k].2) - am_ang (SCGen.vacf H act R₂ Γ[k].2)| := hlog
      _ ≤ (2 / pe_ref_pmin d a) * (am_A0 d *
            (∑ σ ∈ (pe_ref_firstHitSet H d R₂ Γ[k].2 Dk).filter
                (pe_ref_touches (d := d) H R₂ Γ[k].2 B), ((d : ℝ)⁻¹) ^ σ.length) ^ r_exp) :=
          mul_le_mul_of_nonneg_left hs12 (by have := pe_ref_pmin_pos hd ha; positivity)
      _ = _ := by ring
  have htouch := pe_ref_s11_touch_sum hdeg hc₂ hC₂ hr_lo hr_hi hδ0 hδ hJD
    (fun T hT l f hf => hs7 L hLL V H X par hdeg hpar T hT l f hf)
    hord hiX hiJ hΓ B (range Γ.length) Subset.rfl
  -- Bound ∑_{v ∈ SΓ} expDistWt H δ v B ≤ alphaArm x y + alphaArm y x
  have haB_le : ∑ v ∈ (opVerts i Γ).toFinset, expDistWt H δ v B ≤
      alphaArm H X par δ (wStar H X par J) x y + alphaArm H X par δ (wStar H X par J) y x := by
    rw [htoFin']
    have hpair : ({y, x} : Finset V) = {x, y} := pair_comm y x
    unfold alphaArm
    rw [hpair]
    exact pe_ref_sum_union_le (fun v => expDistWt H δ v B) (fun v => expDistWt_nonneg H δ v B)
  calc ∑ k ∈ range Γ.length,
        (if hk : k < Γ.length then
          |Real.log (SCGen.occf H act Γ[k].1 Γ[k].2 /
            SCGen.occf H act (J.erase ((opVerts i Γ)[k]'(by simp [opVerts]; omega))) Γ[k].2)|
        else 0)
      ≤ ∑ k ∈ range Γ.length, ((2 / pe_ref_pmin d a) * am_A0 d *
          (if hk : k < Γ.length then
            let vk := (opVerts i Γ)[k]'(by simp [opVerts]; omega)
            let R₂ := J.erase vk
            let Dk := R₂ \ Γ[k].1
            letI := Classical.decPred (pe_ref_touches (d := d) H R₂ Γ[k].2 B)
            (∑ σ ∈ (pe_ref_firstHitSet H d R₂ Γ[k].2 Dk).filter
                (pe_ref_touches (d := d) H R₂ Γ[k].2 B), ((d : ℝ)⁻¹) ^ σ.length) ^ r_exp
          else 0)) := sum_le_sum hstep
    _ = ((2 / pe_ref_pmin d a) * am_A0 d) * ∑ k ∈ range Γ.length,
          (if hk : k < Γ.length then
            let vk := (opVerts i Γ)[k]'(by simp [opVerts]; omega)
            let R₂ := J.erase vk
            let Dk := R₂ \ Γ[k].1
            letI := Classical.decPred (pe_ref_touches (d := d) H R₂ Γ[k].2 B)
            (∑ σ ∈ (pe_ref_firstHitSet H d R₂ Γ[k].2 Dk).filter
                (pe_ref_touches (d := d) H R₂ Γ[k].2 B), ((d : ℝ)⁻¹) ^ σ.length) ^ r_exp
          else 0) := by rw [← mul_sum]
    _ ≤ ((2 / pe_ref_pmin d a) * am_A0 d) *
          (C_touch * ∑ v ∈ (opVerts i Γ).toFinset, expDistWt H δ v B) :=
        mul_le_mul_of_nonneg_left htouch (by have := pe_ref_pmin_pos hd ha; positivity)
    _ = C_S11 * ∑ v ∈ (opVerts i Γ).toFinset, expDistWt H δ v B := by dsimp only [C_S11]; ring
    _ ≤ C_S11 * (alphaArm H X par δ (wStar H X par J) x y +
          alphaArm H X par δ (wStar H X par J) y x) :=
        mul_le_mul_of_nonneg_left haB_le hCS11_nn

/-! ### `S₂` bounds for multiple-crossing paths (`B = wStar H X par J`) -/

/-- On a forest-only segment `L[lo..hi]` of `Γ`, any `S₂`-path (avoiding `W_*`) from `L[k+1]`
(`lo ≤ k < hi`) cannot hit `L[t]` or a neighbor of `L[t]` with `lo ≤ t ≤ k`. -/
private lemma pe_ref_s11_forest_no_self_hit {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {X : Finset V} {par : V → Option V}
    {d : ℕ} (hdeg : ∀ v, H.degree v ≤ d + 1) (hpar : IsBFSForest H X par)
    {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder H ord)
    {J : Finset V} {i j : V} {Γ : List (Finset V × V)}
    (hiX : i ∈ X) (hiJ : i ∈ J) (hΓ : Γ ∈ SCGen.opaths ord J i j)
    {lo hi k : ℕ} (hlo : lo ≤ k) (hhi : k < hi) (hhi_le : hi ≤ Γ.length)
    (hseg_for : ∀ t (ht : t < Γ.length), lo ≤ t → t < hi →
      (forestG H par).Adj ((opVerts i Γ)[t]'(by simp [opVerts]; omega))
        ((opVerts i Γ)[t + 1]'(by simp [opVerts]; omega)))
    {σ : List (Fin d)}
    (hσ : σ ∈ pe_ref_firstHitSet H d (J.erase ((opVerts i Γ)[k]'(by simp [opVerts]; omega)))
      Γ[k].2 ((J.erase ((opVerts i Γ)[k]'(by simp [opVerts]; omega))) \ Γ[k].1))
    (hnt : ¬ pe_ref_touches (d := d) H (J.erase ((opVerts i Γ)[k]'(by simp [opVerts]; omega)))
      Γ[k].2 (wStar H X par J) σ) :
    let vk := (opVerts i Γ)[k]'(by simp [opVerts]; omega)
    let R₂ := J.erase vk
    let P := pe_ref_opTrace (canonOrd H) (R₂, Γ[k].2) σ
    ∃ p, SCGen.opState (canonOrd H) (R₂, Γ[k].2) σ = some p ∧
      P.IsChain (forestG H par).Adj ∧
      ∃ (t : ℕ) (ht : t < lo),
        (p.2 = (opVerts i Γ)[t]'(by simp [opVerts]; omega) ∨
          (forestG H par).Adj ((opVerts i Γ)[t]'(by simp [opVerts]; omega)) p.2) := by
  classical
  have hk : k < Γ.length := by omega
  set Lv := opVerts i Γ
  have hLv_len : Lv.length = Γ.length + 1 := by simp [Lv, opVerts]
  set vk := Lv[k]'(by omega)
  set R₂ := J.erase vk
  set Dk := R₂ \ Γ[k].1
  obtain ⟨hnd, hch, hsub, _, _, _⟩ := pe_ref_opathsN_spec hord (J.card + 1) J i j Γ hiJ hΓ
  obtain ⟨_, _, _, hvk1_R2, _, _, _, hDk_spec⟩ := pe_ref_opaths_step_spec hdeg hord hiJ hΓ hk
  obtain ⟨_, ⟨p, hst, hpD⟩, _⟩ := pe_ref_mem_firstHitSet.1 hσ
  obtain ⟨_, hhead_tr, hlast_tr, hnd_tr, hch_tr, hsub_tr⟩ :=
    pe_ref_opTrace_spec (pe_ref_isSlotOrder_canon (H := H)) σ (R₂, Γ[k].2) p hvk1_R2 hst
  set P := pe_ref_opTrace (canonOrd H) (R₂, Γ[k].2) σ
  have hLv_root : ∀ v ∈ Lv, Rooted H X v := by
    intro v hv
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hv
    have hdist := pe_ref_chain_edist_le hch (Nat.zero_le idx) hidx
    obtain ⟨w, _⟩ := SimpleGraph.exists_walk_of_edist_ne_top
      (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hdist)
    exact ⟨i, hiX, w.reverse.reachable⟩
  have hP_root : ∀ v ∈ P, Rooted H X v := by
    intro v hv
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hv
    have hdist := pe_ref_chain_edist_le (hch_tr.imp fun _ _ h => h.1) (Nat.zero_le idx) hidx
    have h0 : P[0]'(by omega) = Γ[k].2 := by
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega), Option.some.injEq] at hhead_tr
      exact hhead_tr
    rw [h0] at hdist
    obtain ⟨w, _⟩ := SimpleGraph.exists_walk_of_edist_ne_top
      (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hdist)
    have hvk1_r : Rooted H X Γ[k].2 := hLv_root _ (by
      have : Γ[k].2 = Lv[k + 1]'(by omega) := by simp [Lv, opVerts]
      rw [this]; exact List.getElem_mem _)
    obtain ⟨i₀, hi₀, hr₀⟩ := hvk1_r
    exact ⟨i₀, hi₀, w.reverse.reachable.trans hr₀⟩
  -- Every edge of P is in forestG H par (since P avoids wStar)
  have hP_for : P.IsChain (forestG H par).Adj := by
    rw [List.isChain_iff_getElem]
    intro t ht
    have h1 := (List.isChain_iff_getElem.1 hch_tr) t ht
    refine pe_ref_forestAdj_of_not_chord h1.1 (hP_root _ (List.getElem_mem _)) fun hch_ab => ?_
    have haJ : P[t]'(by omega) ∈ J := (mem_erase.1 (hsub_tr _ (List.getElem_mem _))).2
    have hbJ : P[t + 1]'(by omega) ∈ J := (mem_erase.1 (hsub_tr _ (List.getElem_mem _))).2
    exact hnt ⟨P[t]'(by omega), List.getElem_mem _, mem_filter.2 ⟨mem_univ _,
      s(P[t]'(by omega), P[t + 1]'(by omega)), hch_ab,
      fun z hz => by rcases Sym2.mem_iff.1 hz with rfl | rfl <;> assumption,
      Sym2.mem_mk_left _ _⟩⟩
  have hvk_not_P : vk ∉ P := fun hm => (mem_erase.1 (hsub_tr vk hm)).1 rfl
  -- Helper: if lo ≤ t < k, no forest chain Q from Γ[k].2 to Lv[t] avoids vk
  have hcontra_sub : ∀ (t : ℕ) (hlt : lo ≤ t) (htk : t < k) (Q : List V),
      Q.Nodup → Q.IsChain (forestG H par).Adj →
      Q.head? = some Γ[k].2 → Q.getLast? = some (Lv[t]'(by omega)) → vk ∉ Q → False := by
    intro t hlt htk Q hQnd hQch hQh hQl hvkQ
    let S := ((Lv.drop t).take (k + 1 - t + 1)).reverse
    have hS_nd : S.Nodup := List.nodup_reverse.2 hnd.drop.take
    have hS_ch : S.IsChain (forestG H par).Adj := by
      refine (List.isChain_reverse.2 ?_).imp fun _ _ (h : (forestG H par).Adj _ _) => h.symm
      rw [List.isChain_iff_getElem]
      intro u hu
      rw [List.length_take, List.length_drop] at hu
      simp only [List.getElem_take, List.getElem_drop]
      simpa [Nat.add_assoc] using hseg_for (t + u) (by omega) (by omega) (by omega)
    have hslice_len : ((Lv.drop t).take (k + 1 - t + 1)).length = k + 1 - t + 1 := by
      rw [List.length_take, List.length_drop]; omega
    have hS_h : S.head? = some Γ[k].2 := by
      rw [List.head?_reverse, List.getLast?_eq_getElem?,
        List.getElem?_eq_getElem (by omega), List.getElem_take, List.getElem_drop]
      have hidx : t + (((Lv.drop t).take (k + 1 - t + 1)).length - 1) = k + 1 := by omega
      simp only [hidx, Option.some.injEq]
      simp [Lv, opVerts]
    have hS_l : S.getLast? = some (Lv[t]'(by omega)) := by
      rw [List.getLast?_reverse, List.head?_eq_getElem?,
        List.getElem?_eq_getElem (by omega), List.getElem_take, List.getElem_drop]
      simp
    have hQS := pe_ref_forest_path_unique hpar (Q.length + S.length) Q S le_rfl
      hQnd hS_nd hQch hS_ch (hQh.trans hS_h.symm) (hQl.trans hS_l.symm)
    have hvk_in_S : vk ∈ S := by
      rw [List.mem_reverse]
      have hidx : k - t < ((Lv.drop t).take (k + 1 - t + 1)).length := by omega
      have hget : ((Lv.drop t).take (k + 1 - t + 1))[k - t]'hidx = vk := by
        rw [List.getElem_take, List.getElem_drop]
        have : t + (k - t) = k := by omega
        simp [vk, Lv, this]
      rw [← hget]; exact List.getElem_mem hidx
    exact hvkQ (hQS ▸ hvk_in_S)
  refine ⟨p, hst, hP_for, ?_⟩
  rcases hDk_spec p.2 hpD with ⟨t, htk, hteq⟩ | ⟨t, htk, hadj_tw, hne_t1, _⟩
  · by_cases htl : t < lo
    · exact ⟨t, htl, Or.inl hteq.symm⟩
    · exfalso
      have htk_lt : t < k := by
        by_contra hge
        have hEq : t = k := by omega
        subst hEq
        exact (mem_erase.1 (mem_sdiff.1 hpD).1).1 hteq.symm
      exact hcontra_sub t (by omega) htk_lt P hnd_tr hP_for hhead_tr (by rw [hlast_tr, hteq]) hvk_not_P
  · -- Edge (Lv[t], p.2) must be a forest edge since p.2 ∈ P avoids wStar!
    have hfor_tw : (forestG H par).Adj (Lv[t]'(by omega)) p.2 := by
      refine pe_ref_forestAdj_of_not_chord hadj_tw (hLv_root _ (List.getElem_mem _)) fun hch_tw => ?_
      have hpJ : p.2 ∈ J := (mem_erase.1 (mem_sdiff.1 hpD).1).2
      have hLtJ : Lv[t]'(by omega) ∈ J := hsub _ (List.getElem_mem _)
      exact hnt ⟨p.2, List.mem_of_getLast? hlast_tr, mem_filter.2 ⟨mem_univ _,
        s(Lv[t]'(by omega), p.2), hch_tw,
        fun z hz => by rcases Sym2.mem_iff.1 hz with rfl | rfl <;> assumption,
        Sym2.mem_mk_right _ _⟩⟩
    by_cases htl : t < lo
    · exact ⟨t, htl, Or.inr hfor_tw⟩
    · exfalso
      by_cases hmemP : Lv[t]'(by omega) ∈ P
      · have htk_lt : t < k := by
          by_contra hge
          have hEq : t = k := by omega
          subst hEq; exact hvk_not_P hmemP
        obtain ⟨idx, hidx, hidx_eq⟩ := List.getElem_of_mem hmemP
        let Q := P.take (idx + 1)
        have hQh : Q.head? = some Γ[k].2 := by
          rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by rw [List.length_take]; omega),
            List.getElem_take]
          rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hhead_tr
          exact hhead_tr
        have hQl : Q.getLast? = some (Lv[t]'(by omega)) := by
          rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by rw [List.length_take]; omega),
            List.getElem_take]
          have hm : Q.length - 1 = idx := by rw [List.length_take]; omega
          simp only [hm, hidx_eq]
        exact hcontra_sub t (by omega) htk_lt Q hnd_tr.take (hP_for.take _) hQh hQl
          (fun hm => hvk_not_P (List.mem_of_mem_take hm))
      · let Q := P ++ [Lv[t]'(by omega)]
        have hQnd : Q.Nodup := List.nodup_append.2 ⟨hnd_tr, List.nodup_singleton _,
          fun a ha b hb hab => by
            have : b = Lv[t]'(by omega) := List.mem_singleton.1 hb
            rw [hab, this] at ha; exact hmemP ha⟩
        have hQch : Q.IsChain (forestG H par).Adj := by
          refine hP_for.append (List.isChain_singleton _) fun a ha b hb => ?_
          have ha' : p.2 = a := Option.some.inj (by simpa [hlast_tr] using ha)
          have hb' : Lv[t]'(by omega) = b := Option.some.inj (by simpa using hb)
          rw [← ha', ← hb']; exact hfor_tw.symm
        have hPne : P ≠ [] := by intro h; rw [h] at hhead_tr; simp at hhead_tr
        have hQh : Q.head? = some Γ[k].2 := by rw [List.head?_append_of_ne_nil _ hPne, hhead_tr]
        have hQl : Q.getLast? = some (Lv[t]'(by omega)) := by simp [Q]
        rcases lt_or_eq_of_le htk with htk_lt | rfl
        · have hvkQ : vk ∉ Q := by
            intro hm
            rcases List.mem_append.1 hm with h1 | h2
            · exact hvk_not_P h1
            · have hEq : vk = Lv[t]'(by omega) := List.mem_singleton.1 h2
              have hinjL := List.nodup_iff_injective_getElem.1 hnd
              have := Fin.mk.inj (hinjL (a₁ := ⟨k, by simp only [opVerts, List.length_cons, List.length_map]; omega⟩)
                (a₂ := ⟨t, by simp only [opVerts, List.length_cons, List.length_map]; omega⟩) hEq)
              omega
          exact hcontra_sub t (by omega) htk_lt Q hQnd hQch hQh hQl hvkQ
        · have hp_ne_vk1 : p.2 ≠ Γ[t].2 := by
            have : (opVerts i Γ)[t + 1]'(by simp [opVerts]; omega) = Γ[t].2 := by simp [opVerts]
            rwa [← this]
          have hP_ge2 : 2 ≤ P.length := by
            by_contra hlt2
            have hPlen1 : P.length = 1 := by omega
            have h0 : P[0]'(by omega) = Γ[t].2 := by
              rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega), Option.some.injEq] at hhead_tr
              exact hhead_tr
            have h1 : P[0]'(by omega) = p.2 := by
              rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega), Option.some.injEq] at hlast_tr
              simpa [hPlen1] using hlast_tr
            exact hp_ne_vk1 (h1.symm.trans h0)
          have hfor_step : (forestG H par).Adj Γ[t].2 vk := by
            have h2 := hseg_for t hk hlo hhi
            have hvk1 : Lv[t + 1]'(by omega) = Γ[t].2 := by simp [Lv, opVerts]
            rw [hvk1] at h2
            exact h2.symm
          have h2_nd : ([Γ[t].2, vk] : List V).Nodup :=
            List.nodup_cons.2 ⟨fun hm => hfor_step.ne (List.mem_singleton.1 hm), List.nodup_singleton _⟩
          have h2_ch : ([Γ[t].2, vk] : List V).IsChain (forestG H par).Adj :=
            List.isChain_cons.2 ⟨fun b hb => by
              have : vk = b := Option.some.inj (by simpa using hb); rw [← this]; exact hfor_step,
              List.isChain_singleton _⟩
          have hQ_eq := pe_ref_forest_path_unique hpar (Q.length + 2) Q [Γ[t].2, vk] le_rfl
            hQnd h2_nd hQch h2_ch (by simpa using hQh) (by simpa [vk, Lv] using hQl)
          have := congrArg List.length hQ_eq
          simp only [Q, List.length_append, List.length_cons, List.length_nil] at this
          omega

/-- Sum of `S₂` terms on the final segment `Γ_{k_*}` is `≤ C_bridge * nChords`. -/
private lemma pe_ref_s11_multi_S2_final_sum {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {X : Finset V} {par : V → Option V}
    {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, H.degree v ≤ d + 1) (hpar : IsBFSForest H X par)
    {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder H ord)
    {J : Finset V} {i j : V} {Γ : List (Finset V × V)}
    (hiX : i ∈ X) (hiJ : i ∈ J) (hΓ : Γ ∈ SCGen.opaths ord J i j)
    {r_exp : ℝ} (hr_lo : 1 / 2 < r_exp) (hr_hi : r_exp < 1)
    (h2 : 2 ≤ nChords H X par i Γ) :
    let cp := pe_ref_chordPos H X par i Γ
    have hcp_pos : 0 < cp.length := by rw [pe_ref_chordPos_length]; omega
    let r_last := cp[cp.length - 1]'(by omega)
    let q_r : ℝ := ((d : ℝ)⁻¹) ^ r_exp
    let C_bridge : ℝ := (4 * ((d : ℝ) + 2)) ^ r_exp * (2 / (1 - q_r))
    ∑ k ∈ Ico (r_last + 1) Γ.length,
      (if hk : k < Γ.length then
        let vk := (opVerts i Γ)[k]'(by simp [opVerts]; omega)
        let R₂ := J.erase vk
        let Dk := R₂ \ Γ[k].1
        letI := Classical.decPred (pe_ref_touches (d := d) H R₂ Γ[k].2 (wStar H X par J))
        (∑ σ ∈ (pe_ref_firstHitSet H d R₂ Γ[k].2 Dk).filter
            (fun σ => ¬ pe_ref_touches (d := d) H R₂ Γ[k].2 (wStar H X par J) σ),
          ((d : ℝ)⁻¹) ^ σ.length) ^ r_exp
      else 0) ≤
      C_bridge * (nChords H X par i Γ : ℝ) := by
  classical
  intro cp hcp_pos r_last q_r C_bridge
  set Lv := opVerts i Γ
  have hLv_len : Lv.length = Γ.length + 1 := by simp [Lv, opVerts]
  have hcp_len : cp.length = nChords H X par i Γ := pe_ref_chordPos_length H X par i Γ
  have hcp_pw : cp.Pairwise (· < ·) := pe_ref_chordPos_pairwise H X par i Γ
  have hcp_lt : ∀ q (hq : q < cp.length), cp[q] < Γ.length := fun q hq =>
    (pe_ref_mem_chordPos.1 (List.getElem_mem hq)).1
  have hr_last_lt : r_last < Γ.length := hcp_lt (cp.length - 1) (by omega)
  obtain ⟨hnd, hch, hsub, _, _, _⟩ := pe_ref_opathsN_spec hord (J.card + 1) J i j Γ hiJ hΓ
  have hLv_root : ∀ v ∈ Lv, Rooted H X v := by
    intro v hv
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hv
    have hdist := pe_ref_chain_edist_le hch (Nat.zero_le idx) hidx
    obtain ⟨w, _⟩ := SimpleGraph.exists_walk_of_edist_ne_top
      (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hdist)
    exact ⟨i, hiX, w.reverse.reachable⟩
  -- Helper: if t ∉ cp and t < Γ.length, then edge (Lv[t], Lv[t+1]) is a forest edge
  have hfor_of_not_cp : ∀ t (ht : t < Γ.length), t ∉ cp →
      (forestG H par).Adj (Lv[t]'(by omega)) (Lv[t + 1]'(by omega)) := by
    intro t ht hnot
    have hadj := (List.isChain_iff_getElem.1 hch) t (by simp only [opVerts, List.length_cons, List.length_map]; omega)
    exact pe_ref_forestAdj_of_not_chord hadj (hLv_root _ (List.getElem_mem _))
      (fun hmem => hnot (pe_ref_mem_chordPos.2 ⟨ht, hmem⟩))
  -- Final segment Bseg := Lv.drop (r_last + 1)
  let Bseg := Lv.drop (r_last + 1)
  have hBseg_len : Bseg.length = Γ.length - r_last := by
    simp [Bseg, List.length_drop, hLv_len]
  have hBseg_nd : Bseg.Nodup := hnd.drop
  have hfinal_for : ∀ t (ht : t < Γ.length), r_last + 1 ≤ t → t < Γ.length →
      (forestG H par).Adj (Lv[t]'(by omega)) (Lv[t + 1]'(by omega)) := by
    intro t ht hge _
    refine hfor_of_not_cp t ht fun hmem => ?_
    obtain ⟨q, hq, hqeq⟩ := List.getElem_of_mem hmem
    have hqle : cp[q] ≤ r_last := by
      rcases lt_or_eq_of_le (show q ≤ cp.length - 1 by omega) with hlt | heq
      · exact ((List.pairwise_iff_getElem.1 hcp_pw) q (cp.length - 1) hq (by omega) hlt).le
      · simp [r_last, heq]
    omega
  have hBseg_ch : Bseg.IsChain (forestG H par).Adj := by
    rw [List.isChain_iff_getElem]
    intro u hu
    rw [List.length_drop] at hu
    simp only [Bseg, List.getElem_drop]
    simpa [Nat.add_assoc] using hfinal_for (r_last + 1 + u) (by omega) (by omega) (by omega)
  -- Earlier segments for q : Fin cp.length
  let lo : Fin cp.length → ℕ := fun q => if hq0 : q.1 = 0 then 0 else cp[q.1 - 1]'(by omega) + 1
  let hi : Fin cp.length → ℕ := fun q => cp[q.1]
  have hlo_le_hi : ∀ q : Fin cp.length, lo q ≤ hi q := by
    intro q
    dsimp only [lo, hi]
    split_ifs with hq0
    · exact Nat.zero_le _
    · have := (List.pairwise_iff_getElem.1 hcp_pw) (q.1 - 1) q.1 (by omega) q.2 (by omega)
      omega
  have hhi_le_last : ∀ q : Fin cp.length, hi q ≤ r_last := by
    intro q
    dsimp only [hi, r_last]
    rcases lt_or_eq_of_le (show q.1 ≤ cp.length - 1 by omega) with hlt | heq
    · exact ((List.pairwise_iff_getElem.1 hcp_pw) q.1 (cp.length - 1) q.2 (by omega) hlt).le
    · simp [heq]
  let Aseg : Fin cp.length → List V := fun q => (Lv.drop (lo q)).take (hi q + 1 - lo q)
  have hAseg_len : ∀ q : Fin cp.length, (Aseg q).length = hi q + 1 - lo q := fun q => by
    have := hhi_le_last q
    simp only [Aseg, List.length_take, List.length_drop, hLv_len]; omega
  have hAseg_nd : ∀ q : Fin cp.length, (Aseg q).Nodup := fun q => hnd.drop.take
  have hAseg_ch : ∀ q : Fin cp.length, (Aseg q).IsChain (forestG H par).Adj := by
    intro q
    rw [List.isChain_iff_getElem]
    intro u hu
    rw [hAseg_len q] at hu
    simp only [Aseg, List.getElem_take, List.getElem_drop]
    have hhiq := hhi_le_last q
    have hidx_not_cp : lo q + u ∉ cp := by
      intro hmem
      obtain ⟨q', hq', hq'eq⟩ := List.getElem_of_mem hmem
      rcases lt_trichotomy q' q.1 with hlt | rfl | hgt
      · have hq0 : q.1 ≠ 0 := by omega
        have hle : cp[q'] ≤ cp[q.1 - 1]'(by omega) := by
          rcases lt_or_eq_of_le (show q' ≤ q.1 - 1 by omega) with h1 | h2
          · exact ((List.pairwise_iff_getElem.1 hcp_pw) q' (q.1 - 1) hq' (by omega) h1).le
          · simp [h2]
        have : lo q = cp[q.1 - 1]'(by omega) + 1 := by simp [lo, hq0]
        omega
      · dsimp only [hi] at hu; omega
      · have := (List.pairwise_iff_getElem.1 hcp_pw) q.1 q' q.2 hq' hgt
        dsimp only [hi] at hu; omega
    simpa [Nat.add_assoc] using hfor_of_not_cp (lo q + u) (by omega) hidx_not_cp
  have hAseg_disj : ∀ q : Fin cp.length, ∀ x ∈ Aseg q, x ∉ Bseg := by
    intro q x hxA hxB
    obtain ⟨ia, hia, hia_eq⟩ := List.getElem_of_mem hxA
    obtain ⟨ib, hib, hib_eq⟩ := List.getElem_of_mem hxB
    rw [hAseg_len q] at hia
    rw [hBseg_len] at hib
    have hhiq := hhi_le_last q
    have hgetA : Lv[lo q + ia]'(by omega) = x := by simpa [Aseg] using hia_eq
    have hgetB : Lv[r_last + 1 + ib]'(by omega) = x := by simpa [Bseg] using hib_eq
    have hinjL := List.nodup_iff_injective_getElem.1 hnd
    have := Fin.mk.inj (hinjL
      (a₁ := ⟨lo q + ia, by simp only [opVerts, List.length_cons, List.length_map]; omega⟩)
      (a₂ := ⟨r_last + 1 + ib, by simp only [opVerts, List.length_cons, List.length_map]; omega⟩)
      (hgetA.trans hgetB.symm))
    omega
  -- Every t < r_last + 1 belongs to some segment q (lo q ≤ t ≤ hi q)
  have ht_to_q : ∀ t < r_last + 1, ∃ q : Fin cp.length, lo q ≤ t ∧ t ≤ hi q := by
    intro t ht
    have hex : ∃ m, ∃ hm : m < cp.length, t ≤ cp[m] :=
      ⟨cp.length - 1, by omega, by dsimp only [r_last] at ht; omega⟩
    let m₀ := Nat.find hex
    obtain ⟨hm₀, htm₀⟩ := Nat.find_spec hex
    refine ⟨⟨m₀, hm₀⟩, ?_, htm₀⟩
    dsimp only [lo]
    split_ifs with h0
    · exact Nat.zero_le _
    · have hmin := Nat.find_min hex (show m₀ - 1 < m₀ by omega)
      push Not at hmin
      have := hmin (by omega)
      omega
  -- For each q : Fin cp.length, get bridge indices (or default 0 if disconnected)
  have hbridge_ex : ∀ q : Fin cp.length,
      ∃ (i₀ : Fin (Aseg q).length) (j₀ : Fin Bseg.length),
        ∀ (i_a : Fin (Aseg q).length) (j_b : Fin Bseg.length) (P : List V),
          P.Nodup → P.IsChain (forestG H par).Adj →
          P.head? = some (Aseg q)[i_a.1] → P.getLast? = some Bseg[j_b.1] →
          ((i_a.1 - i₀.1) + (i₀.1 - i_a.1)) + 1 + ((j_b.1 - j₀.1) + (j₀.1 - j_b.1)) ≤ P.length - 1 := by
    intro q
    by_cases hconn : ∃ (i_a : Fin (Aseg q).length) (j_b : Fin Bseg.length) (P : List V),
        P.Nodup ∧ P.IsChain (forestG H par).Adj ∧
        P.head? = some (Aseg q)[i_a.1] ∧ P.getLast? = some Bseg[j_b.1]
    · exact pe_ref_tree_bridge hpar (hAseg_nd q) hBseg_nd (hAseg_ch q) hBseg_ch (hAseg_disj q) hconn
    · refine ⟨⟨0, by rw [hAseg_len]; have := hlo_le_hi q; omega⟩,
        ⟨0, by rw [hBseg_len]; omega⟩, fun i_a j_b P h1 h2 h3 h4 =>
          absurd ⟨i_a, j_b, P, h1, h2, h3, h4⟩ hconn⟩
  choose i₀ j₀ hbridge using hbridge_ex
  -- Numeric constants
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hdi0 : (0 : ℝ) ≤ (d : ℝ)⁻¹ := inv_nonneg.2 hd_pos.le
  have hdi_lt : (d : ℝ)⁻¹ < 1 := by
    rw [inv_lt_one_iff₀]; right; exact_mod_cast (show 1 < d by omega)
  have hdi_le : (d : ℝ)⁻¹ ≤ 1 / 2 := by
    rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast hd)
  have hr0 : 0 < r_exp := by linarith
  have hqr0 : 0 ≤ q_r := Real.rpow_nonneg hdi0 _
  have hqr1 : q_r < 1 := Real.rpow_lt_one hdi0 hdi_lt hr0
  -- For each k ∈ Ico (r_last + 1) Γ.length, decompose S₂(k) across q : Fin cp.length
  have hk_bound : ∀ k ∈ Ico (r_last + 1) Γ.length,
      (if hk : k < Γ.length then
        let vk := (opVerts i Γ)[k]'(by simp [opVerts]; omega)
        let R₂ := J.erase vk
        let Dk := R₂ \ Γ[k].1
        letI := Classical.decPred (pe_ref_touches (d := d) H R₂ Γ[k].2 (wStar H X par J))
        (∑ σ ∈ (pe_ref_firstHitSet H d R₂ Γ[k].2 Dk).filter
            (fun σ => ¬ pe_ref_touches (d := d) H R₂ Γ[k].2 (wStar H X par J) σ),
          ((d : ℝ)⁻¹) ^ σ.length) ^ r_exp
      else 0) ≤
      ∑ q : Fin cp.length, (4 * ((d : ℝ) + 2)) ^ r_exp *
        q_r ^ (((k - r_last) - (j₀ q).1) + ((j₀ q).1 - (k - r_last))) := by
    intro k hkI
    obtain ⟨hk_lo, hk_hi⟩ := mem_Ico.1 hkI
    rw [dif_pos hk_hi]
    set vk := Lv[k]'(by omega)
    set R₂ := J.erase vk
    set Dk := R₂ \ Γ[k].1
    set S₂ := (pe_ref_firstHitSet H d R₂ Γ[k].2 Dk).filter
      (fun σ => ¬ pe_ref_touches (d := d) H R₂ Γ[k].2 (wStar H X par J) σ)
    have hjb_lt : k - r_last < Bseg.length := by rw [hBseg_len]; omega
    let jb : Fin Bseg.length := ⟨k - r_last, hjb_lt⟩
    have hBseg_jb : Bseg[jb.1] = Γ[k].2 := by
      simp only [Bseg, jb, List.getElem_drop]
      have : r_last + 1 + (k - r_last) = k + 1 := by omega
      simp [Lv, opVerts, this]
    -- Each σ ∈ S₂ maps to some (q, ia, w) with w ∈ {Aseg q [ia]} ∪ N_H(Aseg q [ia]) and |σ| ≥ |ia - i₀ q| + |jb - j₀ q|
    have hσ_class : ∀ σ ∈ S₂, ∃ (q : Fin cp.length) (ia : Fin (Aseg q).length) (p : Finset V × V),
        SCGen.opState (canonOrd H) (R₂, Γ[k].2) σ = some p ∧
        (p.2 = (Aseg q)[ia.1] ∨ H.Adj (Aseg q)[ia.1] p.2) ∧
        ((ia.1 - (i₀ q).1) + ((i₀ q).1 - ia.1)) + ((jb.1 - (j₀ q).1) + ((j₀ q).1 - jb.1)) ≤
          σ.length := by
      intro σ hσ
      obtain ⟨hfh, hnt⟩ := mem_filter.1 hσ
      obtain ⟨p, hst, hP_for, t, htl, hpw⟩ :=
        pe_ref_s11_forest_no_self_hit hdeg hpar hord hiX hiJ hΓ hk_lo hk_hi le_rfl hfinal_for hfh hnt
      obtain ⟨q, hloq, hhiq⟩ := ht_to_q t htl
      have hia_lt : t - lo q < (Aseg q).length := by rw [hAseg_len q]; omega
      let ia : Fin (Aseg q).length := ⟨t - lo q, hia_lt⟩
      have hA_ia : (Aseg q)[ia.1] = Lv[t]'(by omega) := by
        simp only [Aseg, ia, List.getElem_take, List.getElem_drop]
        have : lo q + (t - lo q) = t := by omega
        simp [this]
      obtain ⟨_, _, _, hvk1_R2, _, _, _, _⟩ := pe_ref_opaths_step_spec hdeg hord hiJ hΓ hk_hi
      obtain ⟨hlen_tr, hhead_tr, hlast_tr, hnd_tr, _, _⟩ :=
        pe_ref_opTrace_spec (pe_ref_isSlotOrder_canon (H := H)) σ (R₂, Γ[k].2) p hvk1_R2 hst
      set P := pe_ref_opTrace (canonOrd H) (R₂, Γ[k].2) σ
      refine ⟨q, ia, p, hst, ?_, ?_⟩
      · rcases hpw with heq | hfor
        · left; rw [hA_ia]; exact heq
        · right; rw [hA_ia]; exact hfor.1
      · rcases hpw with heq | hfor
        · -- P.reverse connects Aseg q [ia] to Bseg[jb]
          have hb := hbridge q ia jb P.reverse (List.nodup_reverse.2 hnd_tr)
            ((List.isChain_reverse.2 hP_for).imp fun _ _ h => h.symm)
            (by rw [List.head?_reverse, hlast_tr, heq, hA_ia])
            (by rw [List.getLast?_reverse, hhead_tr, hBseg_jb])
          rw [List.length_reverse, hlen_tr, Nat.add_sub_cancel] at hb
          omega
        · -- Either Lv[t] ∈ P (take prefix) or Lv[t] ∉ P (append Lv[t])
          by_cases hmemP : Lv[t]'(by omega) ∈ P
          · obtain ⟨idx, hidx, hidx_eq⟩ := List.getElem_of_mem hmemP
            let Q := (P.take (idx + 1)).reverse
            have hb := hbridge q ia jb Q (List.nodup_reverse.2 hnd_tr.take)
              ((List.isChain_reverse.2 (hP_for.take _)).imp fun _ _ h => h.symm)
              (by
                rw [List.head?_reverse, List.getLast?_eq_getElem?,
                  List.getElem?_eq_getElem (by rw [List.length_take]; omega), List.getElem_take]
                have hm : (P.take (idx + 1)).length - 1 = idx := by rw [List.length_take]; omega
                simp only [hm, hidx_eq, hA_ia])
              (by
                rw [List.getLast?_reverse, List.head?_eq_getElem?,
                  List.getElem?_eq_getElem (by rw [List.length_take]; omega), List.getElem_take]
                rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hhead_tr
                rw [hhead_tr, hBseg_jb])
            have hQlen : Q.length ≤ σ.length + 1 := by
              rw [List.length_reverse, List.length_take, hlen_tr]; omega
            omega
          · let Q := (P ++ [Lv[t]'(by omega)]).reverse
            have hQnd : (P ++ [Lv[t]'(by omega)]).Nodup :=
              List.nodup_append.2 ⟨hnd_tr, List.nodup_singleton _, fun a ha b hb hab => by
                have : b = Lv[t]'(by omega) := List.mem_singleton.1 hb
                rw [hab, this] at ha; exact hmemP ha⟩
            have hQch : (P ++ [Lv[t]'(by omega)]).IsChain (forestG H par).Adj := by
              refine hP_for.append (List.isChain_singleton _) fun a ha b hb => ?_
              have ha' : p.2 = a := Option.some.inj (by simpa [hlast_tr] using ha)
              have hb' : Lv[t]'(by omega) = b := Option.some.inj (by simpa using hb)
              rw [← ha', ← hb']; exact hfor.symm
            have hPne : P ≠ [] := by intro h; rw [h] at hhead_tr; simp at hhead_tr
            have hb := hbridge q ia jb Q (List.nodup_reverse.2 hQnd)
              ((List.isChain_reverse.2 hQch).imp fun _ _ h => h.symm)
              (by rw [List.head?_reverse]; simp [hA_ia])
              (by rw [List.getLast?_reverse, List.head?_append_of_ne_nil _ hPne, hhead_tr, hBseg_jb])
            have hQlen : Q.length = σ.length + 2 := by
              rw [List.length_reverse, List.length_append, List.length_singleton, hlen_tr]
            omega
    -- Partition S₂ by q ∈ univ : Finset (Fin cp.length) via choose
    choose qOf iaOf pOf hpSt hpw_adj hlen_ge using hσ_class
    -- Notice: for fixed q, each (ia, w) determines at most one σ ∈ S₂ (since forest path from Γ[k].2 to w is unique and opTrace is injective!)
    have huniq_w : ∀ {σ₁ σ₂ : List (Fin d)} (h₁ : σ₁ ∈ S₂) (h₂ : σ₂ ∈ S₂),
        (pOf σ₁ h₁).2 = (pOf σ₂ h₂).2 → σ₁ = σ₂ := by
      intro σ₁ σ₂ h₁ h₂ hw
      obtain ⟨_, _, _, hvk1_R2, _, _, _, _⟩ := pe_ref_opaths_step_spec hdeg hord hiJ hΓ hk_hi
      obtain ⟨_, h1_h, h1_l, h1_nd, _, _⟩ :=
        pe_ref_opTrace_spec (pe_ref_isSlotOrder_canon (H := H)) σ₁ (R₂, Γ[k].2) (pOf σ₁ h₁) hvk1_R2 (hpSt σ₁ h₁)
      obtain ⟨_, h2_h, h2_l, h2_nd, _, _⟩ :=
        pe_ref_opTrace_spec (pe_ref_isSlotOrder_canon (H := H)) σ₂ (R₂, Γ[k].2) (pOf σ₂ h₂) hvk1_R2 (hpSt σ₂ h₂)
      have hP1_for : (pe_ref_opTrace (canonOrd H) (R₂, Γ[k].2) σ₁).IsChain (forestG H par).Adj :=
        (pe_ref_s11_forest_no_self_hit hdeg hpar hord hiX hiJ hΓ hk_lo hk_hi le_rfl hfinal_for
          (mem_filter.1 h₁).1 (mem_filter.1 h₁).2).choose_spec.2.1
      have hP2_for : (pe_ref_opTrace (canonOrd H) (R₂, Γ[k].2) σ₂).IsChain (forestG H par).Adj :=
        (pe_ref_s11_forest_no_self_hit hdeg hpar hord hiX hiJ hΓ hk_lo hk_hi le_rfl hfinal_for
          (mem_filter.1 h₂).1 (mem_filter.1 h₂).2).choose_spec.2.1
      have htr_eq := pe_ref_forest_path_unique hpar _ _ _ le_rfl h1_nd h2_nd hP1_for hP2_for
        (h1_h.trans h2_h.symm) (h1_l.trans ((congrArg some hw).trans h2_l.symm))
      exact pe_ref_opTrace_inj (pe_ref_isSlotOrder_canon (H := H)) σ₁ σ₂ (R₂, Γ[k].2)
        (pOf σ₁ h₁) (pOf σ₂ h₂) hvk1_R2 (hpSt σ₁ h₁) (hpSt σ₂ h₂) htr_eq
    -- Define S₂_q := S₂.filter (fun σ => ∃ h : σ ∈ S₂, qOf σ h = q)
    let S₂q : Fin cp.length → Finset (List (Fin d)) := fun q =>
      S₂.filter (fun σ => ∃ h : σ ∈ S₂, qOf σ h = q)
    have hsum_q : ∑ σ ∈ S₂, ((d : ℝ)⁻¹) ^ σ.length ≤
        ∑ q : Fin cp.length, ∑ σ ∈ S₂q q, ((d : ℝ)⁻¹) ^ σ.length := by
      have hsub_u : S₂ ⊆ (univ : Finset (Fin cp.length)).biUnion S₂q := by
        intro σ hσ
        exact mem_biUnion.2 ⟨qOf σ hσ, mem_univ _, mem_filter.2 ⟨hσ, hσ, rfl⟩⟩
      exact (sum_le_sum_of_subset_of_nonneg hsub_u
        (fun _ _ _ => pow_nonneg hdi0 _)).trans
        (pe_ref_sum_biUnion_le (fun σ : List (Fin d) => ((d : ℝ)⁻¹) ^ σ.length)
          (fun _ => pow_nonneg hdi0 _))
    -- Bound each S₂q q
    have hq_term : ∀ q : Fin cp.length,
        ∑ σ ∈ S₂q q, ((d : ℝ)⁻¹) ^ σ.length ≤
          4 * ((d : ℝ) + 2) * ((d : ℝ)⁻¹) ^ (((k - r_last) - (j₀ q).1) + ((j₀ q).1 - (k - r_last))) := by
      intro q
      -- Fiber over ia : Fin (Aseg q).length
      have hmaps : ∀ σ ∈ S₂q q, ∃ h : σ ∈ S₂, qOf σ h = q := fun σ hσ => (mem_filter.1 hσ).2
      let iaMap : List (Fin d) → ℕ := fun σ =>
        if h : σ ∈ S₂ then if hq : qOf σ h = q then (iaOf σ h).1 else 0 else 0
      rw [← sum_fiberwise_of_maps_to (t := range (Aseg q).length) (g := iaMap) (fun σ hσ => by
        obtain ⟨h, hq⟩ := hmaps σ hσ
        simp only [iaMap, dif_pos h, dif_pos hq]
        exact mem_range.2 (hq ▸ (iaOf σ h).2))]
      have hfib : ∀ a ∈ range (Aseg q).length,
          ∑ σ ∈ (S₂q q).filter (fun σ => iaMap σ = a), ((d : ℝ)⁻¹) ^ σ.length ≤
            ((d : ℝ) + 2) * ((d : ℝ)⁻¹) ^ (((a - (i₀ q).1) + ((i₀ q).1 - a)) +
              (((k - r_last) - (j₀ q).1) + ((j₀ q).1 - (k - r_last)))) := by
        intro a ha
        have ha' : a < (Aseg q).length := mem_range.1 ha
        have hterm_le : ∀ σ ∈ (S₂q q).filter (fun σ => iaMap σ = a),
            ((d : ℝ)⁻¹) ^ σ.length ≤
              ((d : ℝ)⁻¹) ^ (((a - (i₀ q).1) + ((i₀ q).1 - a)) +
                (((k - r_last) - (j₀ q).1) + ((j₀ q).1 - (k - r_last)))) := by
          intro σ hσf
          obtain ⟨hσq, hia_eq⟩ := mem_filter.1 hσf
          obtain ⟨h, hq⟩ := hmaps σ hσq
          have hia_val : (iaOf σ h).1 = a := by simpa [iaMap, h, hq] using hia_eq
          have hle := hlen_ge σ h
          have hq_rw : ∀ (q₁ q₂ : Fin cp.length) (hqe : q₁ = q₂) (x : Fin (Aseg q₁).length),
              ((x.1 - (i₀ q₁).1) + ((i₀ q₁).1 - x.1)) + ((jb.1 - (j₀ q₁).1) + ((j₀ q₁).1 - jb.1)) =
              ((x.1 - (i₀ q₂).1) + ((i₀ q₂).1 - x.1)) + ((jb.1 - (j₀ q₂).1) + ((j₀ q₂).1 - jb.1)) := by
            intro q₁ q₂ hqe _; subst hqe; rfl
          rw [hq_rw _ q hq, hia_val] at hle
          exact pow_le_pow_of_le_one hdi0 hdi_lt.le hle
        have hcard : ((S₂q q).filter (fun σ => iaMap σ = a)).card ≤ d + 2 := by
          let endMap : List (Fin d) → V := fun σ =>
            if h : σ ∈ S₂ then (pOf σ h).2 else i
          have hsub_nb : ((S₂q q).filter (fun σ => iaMap σ = a)).card ≤
              (insert ((Aseg q)[a]'ha') (H.neighborFinset ((Aseg q)[a]'ha'))).card := by
            refine card_le_card_of_injOn endMap (fun σ hσf => ?_) (fun σ₁ h₁ σ₂ h₂ heq => ?_)
            · obtain ⟨hσq, hia_eq⟩ := mem_filter.1 (mem_coe.1 hσf)
              obtain ⟨h, hq⟩ := hmaps σ hσq
              have hia_val : (iaOf σ h).1 = a := by simpa [iaMap, h, hq] using hia_eq
              have hadj := hpw_adj σ h
              have hcast : (Aseg (qOf σ h))[(iaOf σ h).1] = (Aseg q)[a]'ha' := by
                subst hq; simp [hia_val]
              rw [hcast] at hadj
              simp only [endMap, dif_pos h, mem_coe, mem_insert, mem_neighborFinset]
              exact hadj
            · have h1 : σ₁ ∈ S₂ := (mem_filter.1 (mem_filter.1 (mem_coe.1 h₁)).1).1
              have h2 : σ₂ ∈ S₂ := (mem_filter.1 (mem_filter.1 (mem_coe.1 h₂)).1).1
              simp only [endMap, dif_pos h1, dif_pos h2] at heq
              exact huniq_w h1 h2 heq
          have hnb_c : (insert ((Aseg q)[a]'ha') (H.neighborFinset ((Aseg q)[a]'ha'))).card ≤ d + 2 := by
            refine (card_insert_le _ _).trans ?_
            rw [card_neighborFinset_eq_degree]
            have := hdeg ((Aseg q)[a]'ha'); omega
          exact hsub_nb.trans hnb_c
        calc ∑ σ ∈ (S₂q q).filter (fun σ => iaMap σ = a), ((d : ℝ)⁻¹) ^ σ.length
            ≤ ∑ _σ ∈ (S₂q q).filter (fun σ => iaMap σ = a),
                ((d : ℝ)⁻¹) ^ (((a - (i₀ q).1) + ((i₀ q).1 - a)) +
                  (((k - r_last) - (j₀ q).1) + ((j₀ q).1 - (k - r_last)))) :=
              sum_le_sum hterm_le
          _ = (((S₂q q).filter (fun σ => iaMap σ = a)).card : ℝ) *
                ((d : ℝ)⁻¹) ^ (((a - (i₀ q).1) + ((i₀ q).1 - a)) +
                  (((k - r_last) - (j₀ q).1) + ((j₀ q).1 - (k - r_last)))) := by
              rw [sum_const, nsmul_eq_mul]
          _ ≤ ((d : ℝ) + 2) * ((d : ℝ)⁻¹) ^ (((a - (i₀ q).1) + ((i₀ q).1 - a)) +
                (((k - r_last) - (j₀ q).1) + ((j₀ q).1 - (k - r_last)))) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (pow_nonneg hdi0 _)
      calc ∑ a ∈ range (Aseg q).length,
            ∑ σ ∈ (S₂q q).filter (fun σ => iaMap σ = a), ((d : ℝ)⁻¹) ^ σ.length
          ≤ ∑ a ∈ range (Aseg q).length,
              ((d : ℝ) + 2) * ((d : ℝ)⁻¹) ^ (((a - (i₀ q).1) + ((i₀ q).1 - a)) +
                (((k - r_last) - (j₀ q).1) + ((j₀ q).1 - (k - r_last)))) :=
            sum_le_sum hfib
        _ = ((d : ℝ) + 2) * ((d : ℝ)⁻¹) ^ (((k - r_last) - (j₀ q).1) + ((j₀ q).1 - (k - r_last))) *
              ∑ a ∈ range (Aseg q).length, ((d : ℝ)⁻¹) ^ ((a - (i₀ q).1) + ((i₀ q).1 - a)) := by
            rw [mul_sum]; refine sum_congr rfl fun a _ => by rw [pow_add]; ring
        _ ≤ ((d : ℝ) + 2) * ((d : ℝ)⁻¹) ^ (((k - r_last) - (j₀ q).1) + ((j₀ q).1 - (k - r_last))) *
              (2 / (1 - (d : ℝ)⁻¹)) :=
            mul_le_mul_of_nonneg_left (pe_ref_sym_geom_sum_le hdi0 hdi_lt _ _) (by positivity)
        _ ≤ ((d : ℝ) + 2) * ((d : ℝ)⁻¹) ^ (((k - r_last) - (j₀ q).1) + ((j₀ q).1 - (k - r_last))) * 4 := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have h1d : (1 / 2 : ℝ) ≤ 1 - (d : ℝ)⁻¹ := by linarith
            rw [div_le_iff₀ (by linarith : (0 : ℝ) < 1 - (d : ℝ)⁻¹)]
            linarith
        _ = 4 * ((d : ℝ) + 2) *
              ((d : ℝ)⁻¹) ^ (((k - r_last) - (j₀ q).1) + ((j₀ q).1 - (k - r_last))) := by ring
    calc (∑ σ ∈ S₂, ((d : ℝ)⁻¹) ^ σ.length) ^ r_exp
        ≤ (∑ q : Fin cp.length, ∑ σ ∈ S₂q q, ((d : ℝ)⁻¹) ^ σ.length) ^ r_exp :=
          Real.rpow_le_rpow (sum_nonneg fun _ _ => pow_nonneg hdi0 _) hsum_q hr0.le
      _ ≤ ∑ q : Fin cp.length, (∑ σ ∈ S₂q q, ((d : ℝ)⁻¹) ^ σ.length) ^ r_exp :=
          pe_ref_rpow_sum_le univ _ (fun q _ => sum_nonneg fun _ _ => pow_nonneg hdi0 _) hr0 hr_hi.le
      _ ≤ ∑ q : Fin cp.length,
            (4 * ((d : ℝ) + 2) *
              ((d : ℝ)⁻¹) ^ (((k - r_last) - (j₀ q).1) + ((j₀ q).1 - (k - r_last)))) ^ r_exp :=
          sum_le_sum fun q _ => Real.rpow_le_rpow (sum_nonneg fun _ _ => pow_nonneg hdi0 _)
            (hq_term q) hr0.le
      _ = ∑ q : Fin cp.length, (4 * ((d : ℝ) + 2)) ^ r_exp *
            q_r ^ (((k - r_last) - (j₀ q).1) + ((j₀ q).1 - (k - r_last))) := by
          refine sum_congr rfl fun q _ => ?_
          rw [Real.mul_rpow (by positivity) (pow_nonneg hdi0 _)]
          congr 1
          rw [← Real.rpow_natCast ((d : ℝ)⁻¹), ← Real.rpow_mul hdi0, mul_comm, Real.rpow_mul hdi0,
            Real.rpow_natCast]
  -- Sum over k ∈ Ico (r_last + 1) Γ.length and swap sums
  calc ∑ k ∈ Ico (r_last + 1) Γ.length,
        (if hk : k < Γ.length then
          let vk := (opVerts i Γ)[k]'(by simp [opVerts]; omega)
          let R₂ := J.erase vk
          let Dk := R₂ \ Γ[k].1
          letI := Classical.decPred (pe_ref_touches (d := d) H R₂ Γ[k].2 (wStar H X par J))
          (∑ σ ∈ (pe_ref_firstHitSet H d R₂ Γ[k].2 Dk).filter
              (fun σ => ¬ pe_ref_touches (d := d) H R₂ Γ[k].2 (wStar H X par J) σ),
            ((d : ℝ)⁻¹) ^ σ.length) ^ r_exp
        else 0)
      ≤ ∑ k ∈ Ico (r_last + 1) Γ.length, ∑ q : Fin cp.length,
          (4 * ((d : ℝ) + 2)) ^ r_exp *
            q_r ^ (((k - r_last) - (j₀ q).1) + ((j₀ q).1 - (k - r_last))) :=
        sum_le_sum hk_bound
    _ = ∑ q : Fin cp.length, (4 * ((d : ℝ) + 2)) ^ r_exp *
          ∑ k ∈ Ico (r_last + 1) Γ.length,
            q_r ^ (((k - r_last) - (j₀ q).1) + ((j₀ q).1 - (k - r_last))) := by
        rw [sum_comm]; exact sum_congr rfl fun q _ => (mul_sum ..).symm
    _ ≤ ∑ q : Fin cp.length, (4 * ((d : ℝ) + 2)) ^ r_exp * (2 / (1 - q_r)) := by
        refine sum_le_sum fun q _ => mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by positivity) _)
        -- Map k ↦ k - r_last injectively into range (Γ.length - r_last)
        have hinj : Set.InjOn (fun k => k - r_last) (Ico (r_last + 1) Γ.length) := by
          intro a ha b hb hab
          dsimp only at hab
          have ha' := (mem_Ico.1 ha).1; have hb' := (mem_Ico.1 hb).1; omega
        rw [← sum_image (f := fun m => q_r ^ ((m - (j₀ q).1) + ((j₀ q).1 - m))) hinj]
        have hsub_r : (Ico (r_last + 1) Γ.length).image (fun k => k - r_last) ⊆
            range (Γ.length - r_last) := by
          intro m hm
          obtain ⟨k, hk, rfl⟩ := mem_image.1 hm
          have := (mem_Ico.1 hk).2
          exact mem_range.2 (by omega)
        exact (sum_le_sum_of_subset_of_nonneg hsub_r
          (fun _ _ _ => pow_nonneg hqr0 _)).trans (pe_ref_sym_geom_sum_le hqr0 hqr1 _ _)
    _ = C_bridge * (nChords H X par i Γ : ℝ) := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hcp_len, mul_comm]

/-! ### Full `(S11)` for multiple-crossing paths -/

private lemma pe_ref_s11_multi {d : ℕ} (hd : 2 ≤ d) (H_s7_nb : S7Stmt d)
    {a : ℝ} (ha : 0 < a) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∃ L₀ : ℕ, ∃ C_S11 : ℝ, 0 ≤ C_S11 ∧
    ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∀ L : ℕ, L₀ ≤ L →
    ∀ (V : Type) [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
      (X : Finset V) (par : V → Option V),
      (∀ v, H.degree v ≤ d + 1) → IsBFSForest H X par →
      ∀ Y' Y : Finset V, Y' ⊆ Y → Y ⊆ X → ∀ u : V → ℝ, LabelsAdm a X Y' Y u →
      ∀ ω : Finset V, ∀ ord : Finset V → V → List V, SCGen.IsSlotOrder H ord →
      ∀ i ∈ Y', ∀ j ∈ Y',
      let act := extAct d X u
      let J := jSet H act (crowdSet H X par L) ω
      ∀ Γ ∈ SCGen.opaths ord J i j, i ∈ J → (h2 : 2 ≤ nChords H X par i Γ) →
        let cp := pe_ref_chordPos H X par i Γ
        have hcp_pos : 0 < cp.length := by rw [pe_ref_chordPos_length]; omega
        let r_first := cp[0]'hcp_pos
        let r_last := cp[cp.length - 1]'(by omega)
        ∑ k ∈ range r_first ∪ Ico (r_last + 1) Γ.length,
          (if hk : k < Γ.length then
            |Real.log (SCGen.occf H act Γ[k].1 Γ[k].2 /
              SCGen.occf H act (J.erase ((opVerts i Γ)[k]'(by simp [opVerts]; omega))) Γ[k].2)|
          else 0) ≤
          C_S11 * ((nChords H X par i Γ : ℝ) +
            ∑ v ∈ (opVerts i Γ).toFinset, expDistWt H δ v (wStar H X par J)) := by
  obtain ⟨s, hs, hpsh_all⟩ := SCAng.psh_hc hd (pe_ref_pmax_nonneg hd) (pe_ref_pmax_lt_one hd)
  have hpsh := hpsh_all (2 + 2 * s) (by linarith) le_rfl
  obtain ⟨L₀, c₂, C₂, hc₂, hC₂, hs7⟩ := H_s7_nb 2 (by norm_num)
  let r_exp : ℝ := 1 - (2 + 2 * s)⁻¹
  have hr_lo : 1 / 2 < r_exp := by
    have hinv : (2 + 2 * s)⁻¹ < 2⁻¹ := inv_strictAnti₀ (by norm_num) (by linarith)
    dsimp only [r_exp]; linarith
  have hr_hi : r_exp < 1 := by
    have : 0 < (2 + 2 * s)⁻¹ := inv_pos.2 (by linarith)
    dsimp only [r_exp]; linarith
  let κ₁ := c₂ / 2
  let δ₀ := κ₁ * (2 * r_exp / (2 - r_exp))
  have hδ₀ : 0 < δ₀ := by
    have : 0 < 2 - r_exp := by linarith
    have : 0 < r_exp := by linarith
    positivity
  let C' := C₂ / (1 - Real.exp (-κ₁))
  let C_touch := C' ^ r_exp * (((d : ℝ) + 2) * Real.exp (2 * κ₁)) ^ (r_exp / 2)
  let q_r : ℝ := ((d : ℝ)⁻¹) ^ r_exp
  let C_bridge : ℝ := (4 * ((d : ℝ) + 2)) ^ r_exp * (2 / (1 - q_r))
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hdi0 : (0 : ℝ) ≤ (d : ℝ)⁻¹ := inv_nonneg.2 hd_pos.le
  have hdi_lt : (d : ℝ)⁻¹ < 1 := by
    rw [inv_lt_one_iff₀]; right; exact_mod_cast (show 1 < d by omega)
  have hqr1 : q_r < 1 := Real.rpow_lt_one hdi0 hdi_lt (by linarith)
  have hC'0 : 0 ≤ C' := div_nonneg hC₂ (by linarith [Real.exp_lt_one_iff.2 (show -κ₁ < 0 by dsimp only [κ₁]; linarith)])
  have hCtouch_nn : 0 ≤ C_touch :=
    mul_nonneg (Real.rpow_nonneg hC'0 _) (Real.rpow_nonneg (by positivity) _)
  have hCbridge_nn : 0 ≤ C_bridge :=
    mul_nonneg (Real.rpow_nonneg (by positivity) _) (div_nonneg (by norm_num) (by linarith))
  have hA0_nn : 0 ≤ am_A0 d := pe_ref_am_A0_nonneg hd
  let C_S11 := (2 / pe_ref_pmin d a) * am_A0 d * max C_touch C_bridge
  have hCS11_nn : 0 ≤ C_S11 := by
    have := pe_ref_pmin_pos hd ha
    exact mul_nonneg (mul_nonneg (by positivity) hA0_nn) (le_trans hCtouch_nn (le_max_left _ _))
  refine ⟨δ₀, hδ₀, L₀, C_S11, hCS11_nn, ?_⟩
  intro δ hδ0 hδ L hLL V _ _ H _ X par hdeg hpar Y' Y hY' hY u hu ω ord hord i hiY' j _
    act J Γ hΓ hiJ h2 cp hcp_pos r_first r_last
  classical
  have hiX : i ∈ X := hY (hY' hiY')
  have hJD : ∀ v ∈ J, v ∉ crowdSet H X par L := fun v hv => (mem_filter.1 hv).2.1
  have hact_mem := extAct_mem (X := X) hd ha hu
  have hcp_pw : cp.Pairwise (· < ·) := pe_ref_chordPos_pairwise H X par i Γ
  have hr_first_lt : r_first < Γ.length := (pe_ref_mem_chordPos.1 (List.getElem_mem hcp_pos)).1
  have hr_last_lt : r_last < Γ.length := (pe_ref_mem_chordPos.1 (List.getElem_mem (show cp.length - 1 < cp.length by omega))).1
  have hKsub : range r_first ∪ Ico (r_last + 1) Γ.length ⊆ range Γ.length := by
    intro k hk
    rcases mem_union.1 hk with h1 | h2
    · exact mem_range.2 ((mem_range.1 h1).trans hr_first_lt)
    · exact mem_range.2 (mem_Ico.1 h2).2
  obtain ⟨_, hch, _, _, _, _⟩ := pe_ref_opathsN_spec hord (J.card + 1) J i j Γ hiJ hΓ
  have hLv_root : ∀ v ∈ opVerts i Γ, Rooted H X v := by
    intro v hv
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hv
    have hdist := pe_ref_chain_edist_le hch (Nat.zero_le idx) hidx
    obtain ⟨w, _⟩ := SimpleGraph.exists_walk_of_edist_ne_top
      (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hdist)
    exact ⟨i, hiX, w.reverse.reachable⟩
  have hinit_for : ∀ t (ht : t < Γ.length), 0 ≤ t → t < r_first →
      (forestG H par).Adj ((opVerts i Γ)[t]'(by simp [opVerts]; omega))
        ((opVerts i Γ)[t + 1]'(by simp [opVerts]; omega)) := by
    intro t ht _ hlt
    have hadj := (List.isChain_iff_getElem.1 hch) t (by simp [opVerts]; omega)
    refine pe_ref_forestAdj_of_not_chord hadj (hLv_root _ (List.getElem_mem _)) fun hmem => ?_
    have htm : t ∈ cp := pe_ref_mem_chordPos.2 ⟨ht, hmem⟩
    obtain ⟨q, hq, hqeq⟩ := List.getElem_of_mem htm
    have hle : r_first ≤ cp[q] := by
      rcases eq_or_lt_of_le (Nat.zero_le q) with rfl | hpos
      · exact le_rfl
      · exact ((List.pairwise_iff_getElem.1 hcp_pw) 0 q hcp_pos hq hpos).le
    omega
  -- On range r_first, S₂ is empty (since t < 0 is impossible!)
  have hS2_init_empty : ∀ k ∈ range r_first, (hk : k < Γ.length) →
      let vk := (opVerts i Γ)[k]'(by simp [opVerts]; omega)
      let R₂ := J.erase vk
      let Dk := R₂ \ Γ[k].1
      letI := Classical.decPred (pe_ref_touches (d := d) H R₂ Γ[k].2 (wStar H X par J))
      (pe_ref_firstHitSet H d R₂ Γ[k].2 Dk).filter
        (fun σ => ¬ pe_ref_touches (d := d) H R₂ Γ[k].2 (wStar H X par J) σ) = ∅ := by
    intro k hkR hk
    rw [filter_eq_empty_iff]
    intro σ hσ hnt
    obtain ⟨_, _, _, t, ht0, _⟩ :=
      pe_ref_s11_forest_no_self_hit hdeg hpar hord hiX hiJ hΓ (Nat.zero_le k) (mem_range.1 hkR)
        hr_first_lt.le hinit_for hσ hnt
    omega
  -- Per-step bound via s12
  let Kidx := range r_first ∪ Ico (r_last + 1) Γ.length
  let T1 : ℕ → ℝ := fun k =>
    if hk : k < Γ.length then
      let vk := (opVerts i Γ)[k]'(by simp [opVerts]; omega)
      let R₂ := J.erase vk
      let Dk := R₂ \ Γ[k].1
      letI := Classical.decPred (pe_ref_touches (d := d) H R₂ Γ[k].2 (wStar H X par J))
      (∑ σ ∈ (pe_ref_firstHitSet H d R₂ Γ[k].2 Dk).filter
          (pe_ref_touches (d := d) H R₂ Γ[k].2 (wStar H X par J)), ((d : ℝ)⁻¹) ^ σ.length) ^ r_exp
    else 0
  let T2 : ℕ → ℝ := fun k =>
    if hk : k < Γ.length then
      let vk := (opVerts i Γ)[k]'(by simp [opVerts]; omega)
      let R₂ := J.erase vk
      let Dk := R₂ \ Γ[k].1
      letI := Classical.decPred (pe_ref_touches (d := d) H R₂ Γ[k].2 (wStar H X par J))
      (∑ σ ∈ (pe_ref_firstHitSet H d R₂ Γ[k].2 Dk).filter
          (fun σ => ¬ pe_ref_touches (d := d) H R₂ Γ[k].2 (wStar H X par J) σ),
        ((d : ℝ)⁻¹) ^ σ.length) ^ r_exp
    else 0
  have hstep : ∀ k ∈ Kidx,
      (if hk : k < Γ.length then
        |Real.log (SCGen.occf H act Γ[k].1 Γ[k].2 /
          SCGen.occf H act (J.erase ((opVerts i Γ)[k]'(by simp [opVerts]; omega))) Γ[k].2)|
      else 0) ≤ ((2 / pe_ref_pmin d a) * am_A0 d) * (T1 k + T2 k) := by
    intro k hkK
    have hk : k < Γ.length := mem_range.1 (hKsub hkK)
    rw [dif_pos hk]
    dsimp only [T1, T2]
    rw [dif_pos hk, dif_pos hk]
    set vk := (opVerts i Γ)[k]'(by simp [opVerts]; omega)
    set R₂ := J.erase vk
    set Dk := R₂ \ Γ[k].1
    obtain ⟨_, hvk1_in, hsubR2, hvk1_R2, _, _, hdeg_le, _⟩ :=
      pe_ref_opaths_step_spec hdeg hord hiJ hΓ hk
    have hR2_diff : R₂ \ Dk = Γ[k].1 := Finset.sdiff_sdiff_eq_self hsubR2
    have hlog := pe_ref_log_ratio_le_ang hd ha hdeg hu (hsubR2.trans (erase_subset _ _))
      (erase_subset _ _) hvk1_in hvk1_R2
    letI := Classical.decPred (pe_ref_touches (d := d) H R₂ Γ[k].2 (wStar H X par J))
    have hs12 := pe_ref_s12_bound hd hdeg (fun v => (hact_mem v).1) (fun v => (hact_mem v).2)
      hvk1_R2 hdeg_le hpsh (pe_ref_touches (d := d) H R₂ Γ[k].2 (wStar H X par J)) (D := Dk)
    rw [hR2_diff] at hs12
    calc |Real.log (SCGen.occf H act Γ[k].1 Γ[k].2 / SCGen.occf H act R₂ Γ[k].2)|
        ≤ (2 / pe_ref_pmin d a) *
            |am_ang (SCGen.vacf H act Γ[k].1 Γ[k].2) - am_ang (SCGen.vacf H act R₂ Γ[k].2)| := hlog
      _ ≤ (2 / pe_ref_pmin d a) * (am_A0 d *
            ((∑ σ ∈ (pe_ref_firstHitSet H d R₂ Γ[k].2 Dk).filter
                (pe_ref_touches (d := d) H R₂ Γ[k].2 (wStar H X par J)), ((d : ℝ)⁻¹) ^ σ.length) ^ r_exp +
             (∑ σ ∈ (pe_ref_firstHitSet H d R₂ Γ[k].2 Dk).filter
                (fun σ => ¬ pe_ref_touches (d := d) H R₂ Γ[k].2 (wStar H X par J) σ),
              ((d : ℝ)⁻¹) ^ σ.length) ^ r_exp)) :=
          mul_le_mul_of_nonneg_left hs12 (by have := pe_ref_pmin_pos hd ha; positivity)
      _ = _ := by ring
  have hT1 := pe_ref_s11_touch_sum hdeg hc₂ hC₂ hr_lo hr_hi hδ0 hδ hJD
    (fun T hT l f hf => hs7 L hLL V H X par hdeg hpar T hT l f hf)
    hord hiX hiJ hΓ (wStar H X par J) Kidx hKsub
  have hT2_sum : ∑ k ∈ Kidx, T2 k ≤ C_bridge * (nChords H X par i Γ : ℝ) := by
    have hdisj : Disjoint (range r_first) (Ico (r_last + 1) Γ.length) := by
      rw [Finset.disjoint_left]
      intro k h1 h2
      have hfl : r_first < r_last :=
        (List.pairwise_iff_getElem.1 hcp_pw) 0 (cp.length - 1) hcp_pos (by omega)
          (by rw [pe_ref_chordPos_length]; omega)
      have := mem_range.1 h1; have := (mem_Ico.1 h2).1; omega
    rw [sum_union hdisj]
    have hzero : ∑ k ∈ range r_first, T2 k = 0 := by
      refine sum_eq_zero fun k hkR => ?_
      have hk : k < Γ.length := (mem_range.1 hkR).trans hr_first_lt
      dsimp only [T2]; rw [dif_pos hk, hS2_init_empty k hkR hk, sum_empty,
        Real.zero_rpow (by linarith : r_exp ≠ 0)]
    rw [hzero, zero_add]
    exact pe_ref_s11_multi_S2_final_sum hd hdeg hpar hord hiX hiJ hΓ hr_lo hr_hi h2
  calc ∑ k ∈ Kidx,
        (if hk : k < Γ.length then
          |Real.log (SCGen.occf H act Γ[k].1 Γ[k].2 /
            SCGen.occf H act (J.erase ((opVerts i Γ)[k]'(by simp [opVerts]; omega))) Γ[k].2)|
        else 0)
      ≤ ∑ k ∈ Kidx, ((2 / pe_ref_pmin d a) * am_A0 d) * (T1 k + T2 k) := sum_le_sum hstep
    _ = ((2 / pe_ref_pmin d a) * am_A0 d) * (∑ k ∈ Kidx, T1 k + ∑ k ∈ Kidx, T2 k) := by
        rw [← mul_sum, sum_add_distrib]
    _ ≤ ((2 / pe_ref_pmin d a) * am_A0 d) *
          (C_touch * ∑ v ∈ (opVerts i Γ).toFinset, expDistWt H δ v (wStar H X par J) +
            C_bridge * (nChords H X par i Γ : ℝ)) :=
        mul_le_mul_of_nonneg_left (add_le_add hT1 hT2_sum)
          (mul_nonneg (by have := pe_ref_pmin_pos hd ha; positivity) hA0_nn)
    _ ≤ C_S11 * ((nChords H X par i Γ : ℝ) +
          ∑ v ∈ (opVerts i Γ).toFinset, expDistWt H δ v (wStar H X par J)) := by
        dsimp only [C_S11]
        have hnn1 : 0 ≤ ∑ v ∈ (opVerts i Γ).toFinset, expDistWt H δ v (wStar H X par J) :=
          sum_nonneg fun v _ => expDistWt_nonneg H δ v _
        have hnn2 : (0 : ℝ) ≤ (nChords H X par i Γ : ℝ) := Nat.cast_nonneg _
        have hfac : 0 ≤ (2 / pe_ref_pmin d a) * am_A0 d :=
          mul_nonneg (by have := pe_ref_pmin_pos hd ha; positivity) hA0_nn
        have hm1 : C_touch * ∑ v ∈ (opVerts i Γ).toFinset, expDistWt H δ v (wStar H X par J) ≤
            max C_touch C_bridge * ∑ v ∈ (opVerts i Γ).toFinset, expDistWt H δ v (wStar H X par J) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hnn1
        have hm2 : C_bridge * (nChords H X par i Γ : ℝ) ≤
            max C_touch C_bridge * (nChords H X par i Γ : ℝ) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hnn2
        have hadd := add_le_add hm1 hm2
        have hmul := mul_le_mul_of_nonneg_left hadd hfac
        linarith

end s11

/-! ## Section 5: Single-crossing reference error (`PESingleStmt d`) -/

section single

private lemma pe_ref_mem_kids_of_mem {V : Type*} [DecidableEq V] (R : Finset V) (l : List V)
    {u : V} (hu : u ∈ l) : ∃ T' : Finset V, (T', u) ∈ SCGen.kids R l := by
  induction l generalizing R with
  | nil => simp at hu
  | cons a l ih =>
    rcases List.mem_cons.1 hu with rfl | hu
    · exact ⟨R, List.mem_cons_self⟩
    · obtain ⟨T', hT'⟩ := ih (R.erase a) hu
      exact ⟨T', List.mem_cons_of_mem _ hT'⟩

private lemma pe_ref_kids_sdiff {V : Type*} [DecidableEq V] {R : Finset V} {l : List V}
    (hnd : l.Nodup) {T' : Finset V} {u : V} (hmem : (T', u) ∈ SCGen.kids R l)
    {w : V} (hw : w ∈ R \ T') : w ∈ l := by
  induction l generalizing R with
  | nil => simp [SCGen.kids] at hmem
  | cons a l ih =>
    simp only [SCGen.kids, List.mem_cons] at hmem
    rcases hmem with hEq | hmem
    · have hR : T' = R := (Prod.mk.inj hEq).1
      subst hR; simp at hw
    · by_cases hwa : w = a
      · exact hwa ▸ List.mem_cons_self
      · rw [mem_sdiff] at hw
        exact List.mem_cons_of_mem a (ih (List.nodup_cons.1 hnd).2 hmem
          (mem_sdiff.2 ⟨mem_erase.2 ⟨hwa, hw.1⟩, hw.2⟩))

/-- Greedy walk induction along a candidate vertex list `v :: rest`: either it appears in `opathsN`,
some vertex is already missing from `T`, or there is a chord/shortcut `H.Adj L[t] L[k]` (`k ≥ t + 2`). -/
private lemma pe_ref_killed_candidate_aux {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {ord : Finset V → V → List V}
    (hord : SCGen.IsSlotOrder H ord) :
    ∀ (rest : List V) (T : Finset V) (v j : V),
      v ∈ T → (v :: rest).Nodup → (v :: rest).IsChain H.Adj → (v :: rest).getLast? = some j →
      (∀ n, T.card + 1 ≤ n → ∃ Γ ∈ SCGen.opathsN ord n T v j, opVerts v Γ = v :: rest) ∨
      (∃ w ∈ rest, w ∉ T) ∨
      (∃ (t k : ℕ) (ht : t + 2 ≤ k) (hk : k < (v :: rest).length),
        H.Adj ((v :: rest)[t]'(by omega)) ((v :: rest)[k]'hk)) := by
  intro rest
  induction rest with
  | nil =>
    intro T v j _ _ _ hlast
    have hvj : v = j := Option.some.inj (by simpa using hlast)
    subst hvj
    left
    intro n hn
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    exact ⟨[], by simp [SCGen.opathsN], rfl⟩
  | cons u rest' ih =>
    intro T v j hvT hnd hch hlast
    have hv_not_rest : v ∉ u :: rest' := (List.nodup_cons.1 hnd).1
    have hj_in_rest : j ∈ u :: rest' := by
      have : (u :: rest').getLast? = some j := by
        rwa [pe_ref_getLast?_cons_of_ne_nil v (List.cons_ne_nil u rest')] at hlast
      exact List.mem_of_getLast? this
    have hvj : v ≠ j := fun h => hv_not_rest (h ▸ hj_in_rest)
    have hvu_adj : H.Adj v u := (List.isChain_cons.1 hch).1 u (by simp)
    have huv_ne : u ≠ v := hvu_adj.ne.symm
    by_cases huT : u ∈ T
    · have hu_ord : u ∈ ord T v := ((hord T v).2 u).2 ⟨huT, huv_ne, hvu_adj⟩
      obtain ⟨T', hT'mem⟩ := pe_ref_mem_kids_of_mem (T.erase v) (ord T v) hu_ord
      have huT' : u ∈ T' := SCGen.kids_root_mem (fun x hx => by
        have := ((hord T v).2 x).1 hx; exact mem_erase.2 ⟨this.2.1, this.1⟩) (hord T v).1 hT'mem
      have hT'sub : T' ⊆ T.erase v := (SCGen.mem_kids hT'mem).1
      have hT'card : T'.card + 1 ≤ T.card := by
        have h1 := card_le_card hT'sub
        have hpos := card_pos.2 ⟨v, hvT⟩
        rw [card_erase_of_mem hvT] at h1
        omega
      have hlast' : (u :: rest').getLast? = some j := by
        rwa [pe_ref_getLast?_cons_of_ne_nil v (List.cons_ne_nil u rest')] at hlast
      rcases ih T' u j huT' (List.nodup_cons.1 hnd).2 (List.isChain_cons.1 hch).2 hlast' with
        h1 | ⟨w, hw_mem, hw_notT'⟩ | ⟨t, k, htk, hk, hadj⟩
      · left
        intro n hn
        obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
        obtain ⟨γ, hγ_op, hγ_verts⟩ := h1 n' (by omega)
        refine ⟨(T', u) :: γ, ?_, ?_⟩
        · unfold SCGen.opathsN
          rw [if_neg hvj, List.mem_flatMap]
          exact ⟨(T', u), hT'mem, List.mem_map.2 ⟨γ, hγ_op, rfl⟩⟩
        · simpa [opVerts] using hγ_verts
      · by_cases hwT : w ∈ T
        · right; right
          have hwv : w ≠ v := fun h => hv_not_rest (List.mem_cons_of_mem u (h ▸ hw_mem))
          have hw_ord : w ∈ ord T v :=
            pe_ref_kids_sdiff (hord T v).1 hT'mem (mem_sdiff.2 ⟨mem_erase.2 ⟨hwv, hwT⟩, hw_notT'⟩)
          have hvw_adj : H.Adj v w := (((hord T v).2 w).1 hw_ord).2.2
          obtain ⟨idx, hidx, hidx_eq⟩ := List.getElem_of_mem hw_mem
          refine ⟨0, idx + 2, by omega, by simp; omega, ?_⟩
          simpa [hidx_eq] using hvw_adj
        · right; left; exact ⟨w, List.mem_cons_of_mem u hw_mem, hwT⟩
      · right; right
        refine ⟨t + 1, k + 1, by omega, by simp at hk ⊢; omega, ?_⟩
        simpa using hadj
    · right; left; exact ⟨u, List.mem_cons_self, huT⟩

/-- If a usable single-crossing candidate for `(x, y)` is killed by an earlier sibling deletion,
then `1 ≤ α_x + α_y` (`proof/sparse.md:211–214`). -/
private lemma pe_ref_killed_candidate {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {X : Finset V} {par : V → Option V}
    {L : ℕ} (hpar : IsBFSForest H X par)
    {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder H ord)
    {J Y' : Finset V} (hJD : ∀ v ∈ J, v ∉ crowdSet H X par L)
    {x y i j : V} (hxy_ch : (x, y) ∈ chordPairs H X par)
    (htrx : treeRoot H X par x = i) (htry : treeRoot H X par y = j) (hij : i ≠ j)
    (hux : Usable H X par J Y' (x, y)) (huy : Usable H X par J Y' (y, x))
    (hkilled : ∀ Γ ∈ SCGen.opaths ord J i j, nChords H X par i Γ = 1 →
      ∀ (r : ℕ) (hr : r < Γ.length),
        ¬ ((opVerts i Γ)[r]'(by simp [opVerts]; omega) = x ∧
           (opVerts i Γ)[r + 1]'(by simp [opVerts]; omega) = y))
    (δ : ℝ) :
    1 ≤ alphaArm H X par δ (wStar H X par J) x y + alphaArm H X par δ (wStar H X par J) y x := by
  classical
  obtain ⟨hxy_adj, hx_root, hy_root⟩ := a7_unus_chordPair hxy_ch
  dsimp only at hxy_adj hx_root hy_root hux huy
  have hchord : s(x, y) ∈ chords H X par := (mem_filter.1 hxy_ch).2
  let rx := depth H X x
  let ry := depth H X y
  let A : List V := (List.range (rx + 1)).map (fun k => armAt H X par x (rx - k))
  let B : List V := (List.range (ry + 1)).map (fun k => armAt H X par y k)
  let cand : List V := A ++ B
  have hA_len : A.length = rx + 1 := by simp [A]
  have hB_len : B.length = ry + 1 := by simp [B]
  have hcand_len : cand.length = rx + ry + 2 := by simp [cand, hA_len, hB_len]; omega
  -- Helper: every vertex on armAt x k has treeRoot = treeRoot x
  have harm_tr : ∀ (z : V), Rooted H X z → ∀ k ≤ depth H X z,
      treeRoot H X par (armAt H X par z k) = treeRoot H X par z := by
    intro z hz k hk
    obtain ⟨heq, _, hdep⟩ := geo_space_arm_spec hpar hz k hk
    unfold treeRoot
    rw [heq, ← Function.iterate_add_apply]
    exact congrArg (fun n => (fun y => (par y).getD y)^[n] z) (by simpa [heq] using hdep)
  have hA_nd : A.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro a₁ a₂ heq
    have ha₁ : a₁.1 ≤ rx := by have := a₁.2; omega
    have ha₂ : a₂.1 ≤ rx := by have := a₂.2; omega
    have hget : armAt H X par x (rx - a₁.1) = armAt H X par x (rx - a₂.1) := by
      simpa [A] using heq
    have hd1 := (geo_space_arm_spec hpar hx_root (rx - a₁.1) (by omega)).2.2
    have hd2 := (geo_space_arm_spec hpar hx_root (rx - a₂.1) (by omega)).2.2
    rw [hget] at hd1
    exact Fin.ext (by omega)
  have hB_nd : B.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro b₁ b₂ heq
    have hb₁ : b₁.1 ≤ ry := by have := b₁.2; omega
    have hb₂ : b₂.1 ≤ ry := by have := b₂.2; omega
    have hget : armAt H X par y b₁.1 = armAt H X par y b₂.1 := by simpa [B] using heq
    have hd1 := (geo_space_arm_spec hpar hy_root b₁.1 hb₁).2.2
    have hd2 := (geo_space_arm_spec hpar hy_root b₂.1 hb₂).2.2
    rw [hget] at hd1
    exact Fin.ext (by omega)
  have hcand_nd : cand.Nodup := by
    refine List.nodup_append.2 ⟨hA_nd, hB_nd, fun u hu v hv huv => ?_⟩
    subst huv
    obtain ⟨k₁, hk₁, rfl⟩ := List.mem_map.1 hu
    obtain ⟨k₂, hk₂, hv_eq⟩ := List.mem_map.1 hv
    have h1 := harm_tr x hx_root (rx - k₁) (by rw [List.mem_range] at hk₁; omega)
    have h2 := harm_tr y hy_root k₂ (by rw [List.mem_range] at hk₂; omega)
    rw [← hv_eq, htrx] at h1
    rw [htry] at h2
    exact hij (h1.symm.trans h2)
  have hA_for : A.IsChain (forestG H par).Adj := by
    rw [List.isChain_iff_getElem]
    intro t ht
    rw [hA_len] at ht
    simp only [A, List.getElem_map, List.getElem_range]
    have hstep_adj : H.Adj (armAt H X par x (rx - (t + 1))) (armAt H X par x (rx - t)) := by
      have : rx - t = (rx - (t + 1)) + 1 := by omega
      rw [this]
      exact geo_space_arm_adj hpar hx_root (by omega)
    refine ⟨hstep_adj.symm, Or.inr ?_⟩
    obtain ⟨heq1, hr1, hd1⟩ := geo_space_arm_spec hpar hx_root (rx - (t + 1)) (by omega)
    obtain ⟨heq2, _, _⟩ := geo_space_arm_spec hpar hx_root (rx - t) (by omega)
    have hnotX : armAt H X par x (rx - (t + 1)) ∉ X := fun hX => by
      rw [geo_space_depth_mem (H := H) hX] at hd1; omega
    obtain ⟨p, hp, _, _⟩ := (hpar _).1 ⟨hr1, hnotX⟩
    have hpar_eq : armAt H X par x (rx - t) = p := by
      rw [heq2, show rx - t = (rx - (t + 1)) + 1 by omega, Function.iterate_succ_apply', ← heq1, hp]
      rfl
    rw [hpar_eq]; exact hp
  have hB_for : B.IsChain (forestG H par).Adj := by
    rw [List.isChain_iff_getElem]
    intro t ht
    rw [hB_len] at ht
    simp only [B, List.getElem_map, List.getElem_range]
    have hstep_adj : H.Adj (armAt H X par y t) (armAt H X par y (t + 1)) :=
      geo_space_arm_adj hpar hy_root (by omega)
    refine ⟨hstep_adj, Or.inl ?_⟩
    obtain ⟨heq1, hr1, hd1⟩ := geo_space_arm_spec hpar hy_root t (by omega)
    obtain ⟨heq2, _, _⟩ := geo_space_arm_spec hpar hy_root (t + 1) (by omega)
    have hnotX : armAt H X par y t ∉ X := fun hX => by
      rw [geo_space_depth_mem (H := H) hX] at hd1; omega
    obtain ⟨p, hp, _, _⟩ := (hpar _).1 ⟨hr1, hnotX⟩
    have hpar_eq : armAt H X par y (t + 1) = p := by
      rw [heq2, Function.iterate_succ_apply', ← heq1, hp]; rfl
    rw [hpar_eq]; exact hp
  have hA_last : A.getLast? = some x := by
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
    simp [A, hA_len, armAt]
  have hB_head : B.head? = some y := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
    simp [B, armAt]
  have hcand_aug : cand.IsChain (pe_ref_augG H par x y).Adj := by
    refine (hA_for.imp fun _ _ h => Or.inl h).append (hB_for.imp fun _ _ h => Or.inl h) ?_
    intro a ha b hb
    have ha' : x = a := Option.some.inj (by simpa [hA_last] using ha)
    have hb' : y = b := Option.some.inj (by simpa [hB_head] using hb)
    rw [← ha', ← hb']; right; exact ⟨hxy_adj.ne, rfl⟩
  have hcand_H : cand.IsChain H.Adj :=
    hcand_aug.imp fun _ _ h => by
      rcases h with h1 | ⟨_, h2⟩
      · exact h1.1
      · rcases Sym2.eq_iff.1 h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hxy_adj
        · exact hxy_adj.symm
  have hcand_subJ : ∀ v ∈ cand, v ∈ J := by
    intro v hv
    rcases List.mem_append.1 hv with hA | hB
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hA
      exact hux.2.2.1 (mem_image.2 ⟨rx - k, mem_range.2 (by
        rw [List.mem_range] at hk; change rx - k < rx + 1; omega), rfl⟩)
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hB
      exact huy.2.2.1 (mem_image.2 ⟨k, mem_range.2 (by
        rw [List.mem_range] at hk; change k < ry + 1; exact hk), rfl⟩)
  have hcand_head : cand.head? = some i := by
    have hAne : A ≠ [] := by intro h; rw [h] at hA_len; simp at hA_len
    rw [List.head?_append_of_ne_nil _ hAne, List.head?_eq_getElem?,
      List.getElem?_eq_getElem (by omega)]
    simp only [A, List.getElem_map, List.getElem_range, Nat.sub_zero, armAt, min_self,
      ← htrx, treeRoot, rx]
  have hcand_last : cand.getLast? = some j := by
    have hBne : B ≠ [] := by intro h; rw [h] at hB_len; simp at hB_len
    rw [List.getLast?_append_of_ne_nil _ hBne, List.getLast?_eq_getElem?,
      List.getElem?_eq_getElem (by omega)]
    have hidx : B.length - 1 = ry := by rw [hB_len]; omega
    simp only [hidx]
    simp only [B, List.getElem_map, List.getElem_range, armAt, min_self, ← htry, treeRoot, ry]
  have hcand_cons : ∃ rest, cand = i :: rest := by
    cases h : cand with
    | nil => rw [h] at hcand_head; simp at hcand_head
    | cons a rest =>
      rw [h] at hcand_head
      have : a = i := Option.some.inj (by simpa using hcand_head)
      exact ⟨rest, by rw [this]⟩
  obtain ⟨rest, hcand_eq⟩ := hcand_cons
  have hiJ : i ∈ J := hcand_subJ i (by rw [hcand_eq]; exact List.mem_cons_self)
  rcases pe_ref_killed_candidate_aux hord rest J i j hiJ (hcand_eq ▸ hcand_nd)
      (hcand_eq ▸ hcand_H) (hcand_eq ▸ hcand_last) with
    hfound | ⟨w, hw_mem, hw_notJ⟩ | ⟨t, k, htk, hk0, hadj0⟩
  · -- Branch 1: cand is realized by some Γ ∈ opaths ord J i j, contradicting hkilled!
    exfalso
    obtain ⟨Γ, hΓ_op, hΓ_verts⟩ := hfound (J.card + 1) le_rfl
    rw [← hcand_eq] at hΓ_verts
    have hΓ_len : Γ.length = rx + ry + 1 := by
      have := congrArg List.length hΓ_verts
      simp only [opVerts, List.length_cons, List.length_map, hcand_len] at this; omega
    have hget_rx : cand[rx]'(by omega) = x := by
      rw [List.getElem_append_left (by omega)]; simp [A, armAt]
    have hget_rx1 : cand[rx + 1]'(by omega) = y := by
      rw [List.getElem_append_right (by omega)]; simp [B, hA_len, armAt]
    have hcp_eq : pe_ref_chordPos H X par i Γ = [rx] := by
      have hmem_rx : rx ∈ pe_ref_chordPos H X par i Γ := by
        refine pe_ref_mem_chordPos.2 ⟨by omega, ?_⟩
        simp only [hΓ_verts, hget_rx, hget_rx1]; exact hchord
      have hsub_s : ∀ q ∈ pe_ref_chordPos H X par i Γ, q = rx := by
        intro q hq
        obtain ⟨hq_lt, hq_ch⟩ := pe_ref_mem_chordPos.1 hq
        by_contra hne
        have hq_for : (forestG H par).Adj (cand[q]'(by omega)) (cand[q + 1]'(by omega)) := by
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have h1 := (List.isChain_iff_getElem.1 hA_for) q (by omega)
            rwa [List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
          · have h1 := (List.isChain_iff_getElem.1 hB_for) (q - (rx + 1)) (by omega)
            rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
            have he1 : q - A.length = q - (rx + 1) := by rw [hA_len]
            have he2 : q + 1 - A.length = q - (rx + 1) + 1 := by rw [hA_len]; omega
            simpa [he1, he2] using h1
        have hnot_for := (mem_filter.1 hq_ch).2.2.2
        apply hnot_for
        rcases hq_for.2 with hp | hp
        · exact ⟨_, _, by simp only [hΓ_verts], hp⟩
        · exact ⟨_, _, by rw [Sym2.eq_swap]; simp only [hΓ_verts], hp⟩
      have hpw := pe_ref_chordPos_pairwise H X par i Γ
      cases hcp : pe_ref_chordPos H X par i Γ with
      | nil => rw [hcp] at hmem_rx; simp at hmem_rx
      | cons a l =>
        have ha : a = rx := hsub_s a (by rw [hcp]; exact List.mem_cons_self)
        cases l with
        | nil => rw [ha]
        | cons b l' =>
          have hb : b = rx := hsub_s b (by rw [hcp]; exact List.mem_cons_of_mem _ List.mem_cons_self)
          rw [hcp, List.pairwise_cons] at hpw
          have := hpw.1 b List.mem_cons_self
          omega
    have h1ch : nChords H X par i Γ = 1 := by
      rw [← pe_ref_chordPos_length, hcp_eq]; rfl
    exact hkilled Γ hΓ_op h1ch rx (by omega)
      ⟨by simp only [hΓ_verts]; exact hget_rx, by simp only [hΓ_verts]; exact hget_rx1⟩
  · -- Branch 2: impossible since cand ⊆ J
    exact absurd (hcand_subJ w (by rw [hcand_eq]; exact List.mem_cons_of_mem _ hw_mem)) hw_notJ
  · -- Branch 3: shortcut H.Adj cand[t] cand[k] with t + 2 ≤ k gives a surviving chord f ≠ s(x, y)!
    have hk : k < cand.length := by rw [hcand_eq]; exact hk0
    have hadj : H.Adj (cand[t]'(by omega)) (cand[k]'hk) := by simp only [hcand_eq]; exact hadj0
    have htr_ne : treeRoot H X par x ≠ treeRoot H X par y := by rw [htrx, htry]; exact hij
    have hnot_aug : ¬ (pe_ref_augG H par x y).Adj (cand[t]'(by omega)) (cand[k]'hk) := by
      intro haug_tk
      let S := (cand.drop t).take (k - t + 1)
      have hS_len : S.length = k - t + 1 := by
        simp [S, List.length_take, List.length_drop]; omega
      have hS_h : S.head? = some (cand[t]'(by omega)) := by
        rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
        simp [S]
      have hS_l : S.getLast? = some (cand[k]'hk) := by
        rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
        simp only [S, List.getElem_take, List.getElem_drop, hS_len]
        have : t + (k - t) = k := by omega
        simp [this]
      have h2_nd : ([cand[t]'(by omega), cand[k]'hk] : List V).Nodup :=
        List.nodup_cons.2 ⟨fun hm => hadj.ne (List.mem_singleton.1 hm), List.nodup_singleton _⟩
      have h2_ch : ([cand[t]'(by omega), cand[k]'hk] : List V).IsChain (pe_ref_augG H par x y).Adj :=
        List.isChain_cons.2 ⟨fun b hb => by
          have : cand[k]'hk = b := Option.some.inj (by simpa using hb); rw [← this]; exact haug_tk,
          List.isChain_singleton _⟩
      have hSeq := pe_ref_augG_path_unique hpar htr_ne hcand_nd.drop.take h2_nd
        ((hcand_aug.drop t).take _) h2_ch (by simpa using hS_h) (by simpa using hS_l)
      have := congrArg List.length hSeq
      simp only [List.length_take, List.length_drop, List.length_cons, List.length_nil] at this
      omega
    have ht_root : Rooted H X (cand[t]'(by omega)) := by
      have hmem := List.getElem_mem (l := cand) (n := t) (by omega)
      rcases List.mem_append.1 hmem with hA | hB
      · obtain ⟨m, hm, hm_eq⟩ := List.mem_map.1 hA
        rw [← hm_eq]; exact (geo_space_arm_spec hpar hx_root (rx - m) (by rw [List.mem_range] at hm; omega)).2.1
      · obtain ⟨m, hm, hm_eq⟩ := List.mem_map.1 hB
        rw [← hm_eq]; exact (geo_space_arm_spec hpar hy_root m (by rw [List.mem_range] at hm; omega)).2.1
    have hf_ch : s(cand[t]'(by omega), cand[k]'hk) ∈ chords H X par := by
      by_contra hnc
      exact hnot_aug (Or.inl (pe_ref_forestAdj_of_not_chord hadj ht_root hnc))
    have hf_ne : s(cand[t]'(by omega), cand[k]'hk) ≠ s(x, y) := fun heq =>
      hnot_aug (Or.inr ⟨hadj.ne, heq⟩)
    have ht_J : cand[t]'(by omega) ∈ J := hcand_subJ _ (List.getElem_mem _)
    have hk_J : cand[k]'hk ∈ J := hcand_subJ _ (List.getElem_mem _)
    have ht_W : cand[t]'(by omega) ∈ wStar H X par J :=
      mem_filter.2 ⟨mem_univ _, s(cand[t]'(by omega), cand[k]'hk), hf_ch,
        fun z hz => by rcases Sym2.mem_iff.1 hz with rfl | rfl <;> assumption, Sym2.mem_mk_left _ _⟩
    have ht_not_xy : cand[t]'(by omega) ∉ ({x, y} : Finset V) := by
      intro hm
      simp only [mem_insert, mem_singleton] at hm
      rcases hm with hx_eq | hy_eq
      · exact hf_ne (pe_ref_chord_unique_of_not_crowd (hJD _ ht_J) hf_ch hchord
          (Sym2.mem_mk_left _ _) (by rw [hx_eq]; exact Sym2.mem_mk_left _ _))
      · exact hf_ne (pe_ref_chord_unique_of_not_crowd (hJD _ ht_J) hf_ch hchord
          (Sym2.mem_mk_left _ _) (by rw [hy_eq]; exact Sym2.mem_mk_right _ _))
    have ht_B : cand[t]'(by omega) ∈ wStar H X par J \ {x, y} := mem_sdiff.2 ⟨ht_W, ht_not_xy⟩
    have hwt1 : expDistWt H δ (cand[t]'(by omega)) (wStar H X par J \ {x, y}) = 1 := by
      have hd0 : setEDist H (cand[t]'(by omega)) (wStar H X par J \ {x, y}) = 0 := by
        apply le_antisymm _ bot_le
        calc setEDist H (cand[t]'(by omega)) (wStar H X par J \ {x, y})
            ≤ H.edist (cand[t]'(by omega)) (cand[t]'(by omega)) := a7_unus_setEDist_le ht_B
          _ = 0 := SimpleGraph.edist_self
      unfold expDistWt
      rw [hd0]; simp
    have hmem_union : cand[t]'(by omega) ∈ armSet H X par x ∨ cand[t]'(by omega) ∈ armSet H X par y := by
      rcases List.mem_append.1 (List.getElem_mem (l := cand) (n := t) (by omega)) with hA | hB
      · left; obtain ⟨m, hm, hm_eq⟩ := List.mem_map.1 hA
        rw [← hm_eq]; exact mem_image.2 ⟨rx - m, mem_range.2 (by rw [List.mem_range] at hm; omega), rfl⟩
      · right; obtain ⟨m, hm, hm_eq⟩ := List.mem_map.1 hB
        rw [← hm_eq]; exact mem_image.2 ⟨m, mem_range.2 (List.mem_range.1 hm), rfl⟩
    have hnn_x : 0 ≤ alphaArm H X par δ (wStar H X par J) x y := alphaArm_nonneg ..
    have hnn_y : 0 ≤ alphaArm H X par δ (wStar H X par J) y x := alphaArm_nonneg ..
    rcases hmem_union with hx_m | hy_m
    · have hle := single_le_sum (f := fun v => expDistWt H δ v (wStar H X par J \ {x, y}))
        (fun v _ => expDistWt_nonneg H δ v _) hx_m
      rw [hwt1] at hle
      unfold alphaArm at hnn_y ⊢; linarith
    · have hpair : ({y, x} : Finset V) = {x, y} := pair_comm y x
      have hwt1' : expDistWt H δ (cand[t]'(by omega)) (wStar H X par J \ {y, x}) = 1 := by
        rw [hpair]; exact hwt1
      have hle := single_le_sum (f := fun v => expDistWt H δ v (wStar H X par J \ {y, x}))
        (fun v _ => expDistWt_nonneg H δ v _) hy_m
      rw [hwt1'] at hle
      unfold alphaArm at hnn_x ⊢; linarith

/-- Exact algebraic identity identifying the nominal single-crossing product with `NMat`'s summand
(`proof/sparse.md:208–212`). -/
private lemma pe_ref_termNom_eq {d : ℕ} (hd : 2 ≤ d) {ui uj : ℝ}
    (hui0 : 0 ≤ ui) (hui1 : ui < 1) (huj0 : 0 ≤ uj) (huj1 : uj < 1) (r₁ r₂ : ℕ) :
    pe_ref_kappaR d ui * pe_ref_kappaR d uj * (-1 : ℝ) ^ (r₁ + r₂ + 1) *
        Real.sqrt (varB (bRef d ui) * varB (bRef d uj)) *
        (cRef d ui * ((d : ℝ)⁻¹) ^ r₁) * (1 / (d : ℝ)) * (cRef d uj * ((d : ℝ)⁻¹) ^ r₂) =
      (((d : ℝ) ^ 2 * (1 / ((d : ℝ) + 1)) * (1 - 1 / ((d : ℝ) + 1)))⁻¹) *
        (-(d : ℝ)⁻¹) ^ (r₁ + r₂ + 1) := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hVp0 := pe_ref_varB_pZero_pos hd
  have hVi : 0 < varB (bRef d ui) := by
    unfold varB bRef
    have h1 : 0 < (1 - ui) / d := div_pos (by linarith) hd0
    have h2 : (1 - ui) / d < 1 := by rw [div_lt_one hd0]; linarith
    exact mul_pos h1 (by linarith)
  have hVj : 0 < varB (bRef d uj) := by
    unfold varB bRef
    have h1 : 0 < (1 - uj) / d := div_pos (by linarith) hd0
    have h2 : (1 - uj) / d < 1 := by rw [div_lt_one hd0]; linarith
    exact mul_pos h1 (by linarith)
  have hsq : Real.sqrt (varB (bRef d ui) * varB (bRef d uj)) * cRef d ui * cRef d uj =
      varB (bRef d ui) * varB (bRef d uj) / varB (pZero d) := by
    unfold cRef
    rw [Real.sqrt_mul hVi.le, Real.sqrt_div hVi.le, Real.sqrt_div hVj.le]
    have h1 : Real.sqrt (varB (bRef d ui)) * Real.sqrt (varB (bRef d ui)) = varB (bRef d ui) :=
      Real.mul_self_sqrt hVi.le
    have h2 : Real.sqrt (varB (bRef d uj)) * Real.sqrt (varB (bRef d uj)) = varB (bRef d uj) :=
      Real.mul_self_sqrt hVj.le
    have h3 : Real.sqrt (varB (pZero d)) * Real.sqrt (varB (pZero d)) = varB (pZero d) :=
      Real.mul_self_sqrt hVp0.le
    have hne : Real.sqrt (varB (pZero d)) ≠ 0 := (Real.sqrt_pos.2 hVp0).ne'
    calc Real.sqrt (varB (bRef d ui)) * Real.sqrt (varB (bRef d uj)) *
          (Real.sqrt (varB (bRef d ui)) / Real.sqrt (varB (pZero d))) *
          (Real.sqrt (varB (bRef d uj)) / Real.sqrt (varB (pZero d)))
        = (Real.sqrt (varB (bRef d ui)) * Real.sqrt (varB (bRef d ui))) *
          (Real.sqrt (varB (bRef d uj)) * Real.sqrt (varB (bRef d uj))) /
          (Real.sqrt (varB (pZero d)) * Real.sqrt (varB (pZero d))) := by ring
      _ = varB (bRef d ui) * varB (bRef d uj) / varB (pZero d) := by rw [h1, h2, h3]
  have hki := pe_ref_kappaR_mul_varB_bRef hd hui0 hui1
  have hkj := pe_ref_kappaR_mul_varB_bRef hd huj0 huj1
  have hpow : (-1 : ℝ) ^ (r₁ + r₂ + 1) * ((d : ℝ)⁻¹) ^ r₁ * (1 / (d : ℝ)) * ((d : ℝ)⁻¹) ^ r₂ =
      (-(d : ℝ)⁻¹) ^ (r₁ + r₂ + 1) := by
    rw [show (-(d : ℝ)⁻¹) = (-1 : ℝ) * (d : ℝ)⁻¹ by ring, mul_pow, pow_add, pow_add, pow_one, one_div]
    ring
  have hVp_eq : varB (pZero d) = (1 / ((d : ℝ) + 1)) * (1 - 1 / ((d : ℝ) + 1)) := rfl
  calc pe_ref_kappaR d ui * pe_ref_kappaR d uj * (-1 : ℝ) ^ (r₁ + r₂ + 1) *
        Real.sqrt (varB (bRef d ui) * varB (bRef d uj)) *
        (cRef d ui * ((d : ℝ)⁻¹) ^ r₁) * (1 / (d : ℝ)) * (cRef d uj * ((d : ℝ)⁻¹) ^ r₂)
      = (pe_ref_kappaR d ui * pe_ref_kappaR d uj) *
        (Real.sqrt (varB (bRef d ui) * varB (bRef d uj)) * cRef d ui * cRef d uj) *
        ((-1 : ℝ) ^ (r₁ + r₂ + 1) * ((d : ℝ)⁻¹) ^ r₁ * (1 / (d : ℝ)) * ((d : ℝ)⁻¹) ^ r₂) := by ring
    _ = ((pe_ref_kappaR d ui * varB (bRef d ui)) * (pe_ref_kappaR d uj * varB (bRef d uj)) /
          varB (pZero d)) * (-(d : ℝ)⁻¹) ^ (r₁ + r₂ + 1) := by rw [hsq, hpow]; ring
    _ = ((-(1 / (d : ℝ))) * (-(1 / (d : ℝ))) / varB (pZero d)) * (-(d : ℝ)⁻¹) ^ (r₁ + r₂ + 1) := by
        rw [hki, hkj]
    _ = (((d : ℝ) ^ 2 * (1 / ((d : ℝ) + 1)) * (1 - 1 / ((d : ℝ) + 1)))⁻¹) *
          (-(d : ℝ)⁻¹) ^ (r₁ + r₂ + 1) := by
        rw [hVp_eq]; congr 1
        have h1 : (1 / ((d : ℝ) + 1)) * (1 - 1 / ((d : ℝ) + 1)) ≠ 0 := hVp0.ne'
        field_simp [hd0.ne', h1]

/-- Four-factor product telescoping bound (standalone to avoid `let`-unfolding in `whnf`). -/
private lemma pe_ref_four_factor_diff {A₁ B₁ C₁ D₁ A₂ B₂ C₂ B_odds Lv Lo dA dB dC dD : ℝ}
    (hB1 : 0 ≤ B₁) (hC1 : 0 ≤ C₁) (hD1 : 0 ≤ D₁)
    (hA2 : 0 ≤ A₂) (hB2 : 0 ≤ B₂) (hC2 : 0 ≤ C₂)
    (hBo : 0 ≤ B_odds) (hLv : 0 ≤ Lv) (hLo : 0 ≤ Lo)
    (hdA : 0 ≤ dA) (hdB : 0 ≤ dB) (hdC : 0 ≤ dC) (hdD : 0 ≤ dD)
    (hb1 : B₁ ≤ 1) (ha2 : A₂ ≤ 1) (hb2 : B₂ ≤ 1)
    (hc1 : C₁ ≤ B_odds) (hd1 : D₁ ≤ B_odds) (hc2 : C₂ ≤ B_odds)
    (hlipA : |A₁ - A₂| ≤ Lv * dA) (hlipB : |B₁ - B₂| ≤ Lv * dB)
    (hlipC : |C₁ - C₂| ≤ Lo * dC) (hlipD : |D₁ - C₂| ≤ Lo * dD) :
    |A₁ * B₁ * C₁ * D₁ - A₂ * B₂ * C₂ * C₂| ≤
      (Lv * B_odds ^ 2 + Lo * B_odds) * ((dC + dA) + (dD + dB)) := by
  have htel : A₁ * B₁ * C₁ * D₁ - A₂ * B₂ * C₂ * C₂ =
      (A₁ - A₂) * (B₁ * C₁ * D₁) + (B₁ - B₂) * (A₂ * C₁ * D₁) +
      (C₁ - C₂) * (A₂ * B₂ * D₁) + (D₁ - C₂) * (A₂ * B₂ * C₂) := by ring
  have hCD_le : C₁ * D₁ ≤ B_odds ^ 2 := by
    rw [sq]; exact mul_le_mul hc1 hd1 hD1 hBo
  have hAB2_le : A₂ * B₂ ≤ 1 := by
    calc A₂ * B₂ ≤ 1 * 1 := mul_le_mul ha2 hb2 hB2 zero_le_one
      _ = 1 := one_mul 1
  have h1 : |(A₁ - A₂) * (B₁ * C₁ * D₁)| ≤ Lv * B_odds ^ 2 * dA := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg (mul_nonneg hB1 hC1) hD1)]
    have hBCD : B₁ * C₁ * D₁ ≤ B_odds ^ 2 := by
      calc B₁ * C₁ * D₁ = B₁ * (C₁ * D₁) := by ring
        _ ≤ 1 * B_odds ^ 2 := mul_le_mul hb1 hCD_le (mul_nonneg hC1 hD1) zero_le_one
        _ = B_odds ^ 2 := one_mul _
    calc |A₁ - A₂| * (B₁ * C₁ * D₁) ≤ (Lv * dA) * B_odds ^ 2 :=
          mul_le_mul hlipA hBCD (mul_nonneg (mul_nonneg hB1 hC1) hD1) (mul_nonneg hLv hdA)
      _ = Lv * B_odds ^ 2 * dA := by ring
  have h2 : |(B₁ - B₂) * (A₂ * C₁ * D₁)| ≤ Lv * B_odds ^ 2 * dB := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg (mul_nonneg hA2 hC1) hD1)]
    have hACD : A₂ * C₁ * D₁ ≤ B_odds ^ 2 := by
      calc A₂ * C₁ * D₁ = A₂ * (C₁ * D₁) := by ring
        _ ≤ 1 * B_odds ^ 2 := mul_le_mul ha2 hCD_le (mul_nonneg hC1 hD1) zero_le_one
        _ = B_odds ^ 2 := one_mul _
    calc |B₁ - B₂| * (A₂ * C₁ * D₁) ≤ (Lv * dB) * B_odds ^ 2 :=
          mul_le_mul hlipB hACD (mul_nonneg (mul_nonneg hA2 hC1) hD1) (mul_nonneg hLv hdB)
      _ = Lv * B_odds ^ 2 * dB := by ring
  have h3 : |(C₁ - C₂) * (A₂ * B₂ * D₁)| ≤ Lo * B_odds * dC := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg (mul_nonneg hA2 hB2) hD1)]
    have hABD : A₂ * B₂ * D₁ ≤ B_odds := by
      calc A₂ * B₂ * D₁ = (A₂ * B₂) * D₁ := rfl
        _ ≤ 1 * B_odds := mul_le_mul hAB2_le hd1 hD1 zero_le_one
        _ = B_odds := one_mul _
    calc |C₁ - C₂| * (A₂ * B₂ * D₁) ≤ (Lo * dC) * B_odds :=
          mul_le_mul hlipC hABD (mul_nonneg (mul_nonneg hA2 hB2) hD1) (mul_nonneg hLo hdC)
      _ = Lo * B_odds * dC := by ring
  have h4 : |(D₁ - C₂) * (A₂ * B₂ * C₂)| ≤ Lo * B_odds * dD := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg (mul_nonneg hA2 hB2) hC2)]
    have hABC : A₂ * B₂ * C₂ ≤ B_odds := by
      calc A₂ * B₂ * C₂ = (A₂ * B₂) * C₂ := rfl
        _ ≤ 1 * B_odds := mul_le_mul hAB2_le hc2 hC2 zero_le_one
        _ = B_odds := one_mul _
    calc |D₁ - C₂| * (A₂ * B₂ * C₂) ≤ (Lo * dD) * B_odds :=
          mul_le_mul hlipD hABC (mul_nonneg (mul_nonneg hA2 hB2) hC2) (mul_nonneg hLo hdD)
      _ = Lo * B_odds * dD := by ring
  have htri : |A₁ * B₁ * C₁ * D₁ - A₂ * B₂ * C₂ * C₂| ≤
      |(A₁ - A₂) * (B₁ * C₁ * D₁)| + |(B₁ - B₂) * (A₂ * C₁ * D₁)| +
      |(C₁ - C₂) * (A₂ * B₂ * D₁)| + |(D₁ - C₂) * (A₂ * B₂ * C₂)| := by
    rw [htel]
    linarith [abs_add_le ((A₁ - A₂) * (B₁ * C₁ * D₁) + (B₁ - B₂) * (A₂ * C₁ * D₁) +
      (C₁ - C₂) * (A₂ * B₂ * D₁)) ((D₁ - C₂) * (A₂ * B₂ * C₂)),
      abs_add_le ((A₁ - A₂) * (B₁ * C₁ * D₁) + (B₁ - B₂) * (A₂ * C₁ * D₁))
      ((C₁ - C₂) * (A₂ * B₂ * D₁)),
      abs_add_le ((A₁ - A₂) * (B₁ * C₁ * D₁)) ((B₁ - B₂) * (A₂ * C₁ * D₁))]
  have hLvB : 0 ≤ Lv * B_odds ^ 2 := mul_nonneg hLv (sq_nonneg _)
  have hLoB : 0 ≤ Lo * B_odds := mul_nonneg hLo hBo
  have hrem : 0 ≤ Lv * B_odds ^ 2 * dC + Lv * B_odds ^ 2 * dD +
      Lo * B_odds * dA + Lo * B_odds * dB :=
    add_nonneg (add_nonneg (add_nonneg (mul_nonneg hLvB hdC) (mul_nonneg hLvB hdD))
      (mul_nonneg hLoB hdA)) (mul_nonneg hLoB hdB)
  linarith

/-- Part (2) of `pe_ref_usable_pair_err`: nominal product comparison `|termS10 - termNom|`. -/
private lemma pe_ref_usable_pair_err_nom {d : ℕ} (hd : 2 ≤ d) {a : ℝ} (ha : 0 < a) :
    ∃ C_nom : ℝ, 0 ≤ C_nom ∧
    ∀ {A δ : ℝ}, 0 ≤ A → 0 < δ →
    ∀ {V : Type} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]
      {X : Finset V} {par : V → Option V},
      (∀ v, H.degree v ≤ d + 1) → IsBFSForest H X par →
      ∀ {Y' Y D ω : Finset V} {u : V → ℝ}, Y' ⊆ Y → Y ⊆ X → LabelsAdm a X Y' Y u →
      let act := extAct d X u
      let J := jSet H act D ω
      let p := hcOcc H act J
      let Wstar := wStar H X par J
      ∀ {x y : V}, (x, y) ∈ chordPairs H X par →
        Usable H X par J Y' (x, y) → Usable H X par J Y' (y, x) →
        let i := treeRoot H X par x
        let j := treeRoot H X par y
        let m := depth H X x + depth H X y + 1
        let termS10 := pe_ref_kappaR d (u i) * pe_ref_kappaR d (u j) * (-1 : ℝ) ^ m *
          Real.sqrt (varB (p i) * varB (p j)) * gArm H X par p x * kEdge p x y * gArm H X par p y
        let termNom := (((d : ℝ) ^ 2 * (1 / ((d : ℝ) + 1)) * (1 - 1 / ((d : ℝ) + 1)))⁻¹) *
          (-(d : ℝ)⁻¹) ^ m
        |termS10 - termNom| ≤
          C_nom * (s9Term H X d par u p Wstar A δ (x, y) + s9Term H X d par u p Wstar A δ (y, x)) := by
  obtain ⟨cmin, cmax, hcmin, hcmle, hcRef⟩ := pe_ref_cRef_bounds hd ha
  have hcmax : 0 < cmax := lt_of_lt_of_le hcmin hcmle
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  let M : ℝ := (cmax / cmin) * d
  have hM0 : 0 ≤ M := mul_nonneg (div_nonneg hcmax.le hcmin.le) hd0.le
  let lo : ℝ := min (pe_ref_pmin d a) (min (a / d) (pZero d))
  let hi : ℝ := max (pe_ref_pmax d) (max (1 / d) (pZero d))
  have hlo_pos : 0 < lo := by
    have h1 := pe_ref_pmin_pos hd ha
    have h2 : 0 < a / (d : ℝ) := div_pos ha hd0
    have h3 : 0 < pZero d := by unfold pZero; positivity
    exact lt_min h1 (lt_min h2 h3)
  have hhi_lt1 : hi < 1 := by
    have h1 := pe_ref_pmax_lt_one hd
    have h2 : 1 / (d : ℝ) < 1 := by rw [div_lt_one hd0]; linarith
    have h3 : pZero d < 1 := by unfold pZero; rw [div_lt_one (by linarith)]; linarith
    exact max_lt h1 (max_lt h2 h3)
  have h1hi_pos : 0 < 1 - hi := sub_pos.2 hhi_lt1
  let Kcap : ℝ := (1 / a + 1) ^ 2
  let Lv : ℝ := 1 / (2 * Real.sqrt (lo * (1 - hi)))
  let Lo : ℝ := 1 / (2 * Real.sqrt lo * (1 - hi) ^ 2)
  let B_odds : ℝ := Real.sqrt (hi / (1 - hi))
  have hBo_nn : 0 ≤ B_odds := Real.sqrt_nonneg _
  have hLv_nn : 0 ≤ Lv := div_nonneg zero_le_one (mul_nonneg zero_le_two (Real.sqrt_nonneg _))
  have hLo_nn : 0 ≤ Lo := div_nonneg zero_le_one
    (mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _)) (sq_nonneg _))
  have hKcap_nn : 0 ≤ Kcap := sq_nonneg _
  let C_pre : ℝ := Kcap * B_odds ^ 2
  let C_lip : ℝ := Kcap * (cmax ^ 2 * d) * (Lv * B_odds ^ 2 + Lo * B_odds)
  have hCpre_nn : 0 ≤ C_pre := mul_nonneg hKcap_nn (sq_nonneg _)
  have hClip_nn : 0 ≤ C_lip := mul_nonneg (mul_nonneg hKcap_nn (mul_nonneg (sq_nonneg _) hd0.le))
    (add_nonneg (mul_nonneg hLv_nn (sq_nonneg _)) (mul_nonneg hLo_nn hBo_nn))
  refine ⟨C_pre * M + C_lip, add_nonneg (mul_nonneg hCpre_nn hM0) hClip_nn, ?_⟩
  intro A δ hA0 _ V _ _ H _ X par hdeg hpar Y' Y D ω u _ _ hu act J p Wstar x y hxy_ch hux huy
    i j m termS10 termNom
  obtain ⟨hxy_adj, hx_root, hy_root⟩ := a7_unus_chordPair hxy_ch
  dsimp only at hxy_adj hx_root hy_root hux huy
  have hiY' : i ∈ Y' := hux.2.2.2
  have hjY' : j ∈ Y' := huy.2.2.2
  have hui : 0 ≤ u i ∧ u i ≤ 1 - a := hu.1 i hiY'
  have huj : 0 ≤ u j ∧ u j ≤ 1 - a := hu.1 j hjY'
  have hci := hcRef (u i) hui.1 hui.2
  have hcj := hcRef (u j) huj.1 huj.2
  have hgx0 : 0 ≤ gArm H X par p x := prod_nonneg fun _ _ => Real.sqrt_nonneg _
  have hgy0 : 0 ≤ gArm H X par p y := prod_nonneg fun _ _ => Real.sqrt_nonneg _
  have hαx0 : 0 ≤ alphaArm H X par δ Wstar x y := alphaArm_nonneg ..
  have hαy0 : 0 ≤ alphaArm H X par δ Wstar y x := alphaArm_nonneg ..
  have hdep_le := pe_ref_depth_adj_le hxy_adj hx_root
  let ax : ℝ := cRef d (u i) * ((d : ℝ)⁻¹) ^ depth H X x
  let ay : ℝ := cRef d (u j) * ((d : ℝ)⁻¹) ^ depth H X y
  have hax_pos : 0 < ax := mul_pos (lt_of_lt_of_le hcmin hci.1) (pow_pos (inv_pos.2 hd0) _)
  have hay_pos : 0 < ay := mul_pos (lt_of_lt_of_le hcmin hcj.1) (pow_pos (inv_pos.2 hd0) _)
  have hpow_ratio : ∀ r₁ r₂ : ℕ, r₂ ≤ r₁ + 1 → ((d : ℝ)⁻¹) ^ r₁ / ((d : ℝ)⁻¹) ^ r₂ ≤ d := by
    intro r₁ r₂ hle
    have hdi_pos : 0 < (d : ℝ)⁻¹ := inv_pos.2 hd0
    rw [div_le_iff₀ (pow_pos hdi_pos _)]
    rcases le_or_gt r₂ r₁ with h1 | h1
    · have h2 : ((d : ℝ)⁻¹) ^ r₁ ≤ ((d : ℝ)⁻¹) ^ r₂ :=
        pow_le_pow_of_le_one hdi_pos.le (by rw [inv_le_one_iff₀]; right; linarith) h1
      exact h2.trans (le_mul_of_one_le_left (pow_nonneg hdi_pos.le _) (by linarith [hd2]))
    · have hEq : r₂ = r₁ + 1 := by omega
      subst hEq
      exact le_of_eq (by rw [pow_succ, mul_left_comm, mul_inv_cancel₀ hd0.ne', mul_one])
  have hax_ay : ax / ay ≤ M := by
    calc ax / ay = (cRef d (u i) / cRef d (u j)) *
            (((d : ℝ)⁻¹) ^ depth H X x / ((d : ℝ)⁻¹) ^ depth H X y) := by dsimp only [ax, ay]; ring
      _ ≤ (cmax / cmin) * d :=
          mul_le_mul (div_le_div₀ hcmax.le hci.2 hcmin hcj.1)
            (hpow_ratio _ _ hdep_le.1) (div_nonneg (pow_nonneg (inv_nonneg.2 hd0.le) _)
              (pow_nonneg (inv_nonneg.2 hd0.le) _)) (div_nonneg hcmax.le hcmin.le)
  have hay_ax : ay / ax ≤ M := by
    calc ay / ax = (cRef d (u j) / cRef d (u i)) *
            (((d : ℝ)⁻¹) ^ depth H X y / ((d : ℝ)⁻¹) ^ depth H X x) := by dsimp only [ax, ay]; ring
      _ ≤ (cmax / cmin) * d :=
          mul_le_mul (div_le_div₀ hcmax.le hcj.2 hcmin hci.1)
            (hpow_ratio _ _ hdep_le.2) (div_nonneg (pow_nonneg (inv_nonneg.2 hd0.le) _)
              (pow_nonneg (inv_nonneg.2 hd0.le) _)) (div_nonneg hcmax.le hcmin.le)
  have hs9x_1 : |gArm H X par p x ^ 2 - ax ^ 2| ≤ s9Term H X d par u p Wstar A δ (x, y) := by
    have hax2 : ax ^ 2 = cRef d (u i) ^ 2 * ((d : ℝ)⁻¹) ^ (2 * depth H X x) := by
      dsimp only [ax]; rw [mul_pow, ← pow_mul, mul_comm (depth H X x) 2]
    rw [hax2]; unfold s9Term
    have h2 : 0 ≤ gArm H X par p x ^ 2 * (Real.exp (A * alphaArm H X par δ Wstar x y) - 1) :=
      mul_nonneg (sq_nonneg _) (sub_nonneg.2 (Real.one_le_exp (mul_nonneg hA0 hαx0)))
    have h3 : 0 ≤ ((d : ℝ)⁻¹) ^ (2 * depth H X x) * (|p x - pZero d| + |p i - bRef d (u i)|) :=
      mul_nonneg (pow_nonneg (inv_nonneg.2 hd0.le) _) (add_nonneg (abs_nonneg _) (abs_nonneg _))
    linarith only [h2, h3]
  have hs9y_1 : |gArm H X par p y ^ 2 - ay ^ 2| ≤ s9Term H X d par u p Wstar A δ (y, x) := by
    have hay2 : ay ^ 2 = cRef d (u j) ^ 2 * ((d : ℝ)⁻¹) ^ (2 * depth H X y) := by
      dsimp only [ay]; rw [mul_pow, ← pow_mul, mul_comm (depth H X y) 2]
    rw [hay2]; unfold s9Term
    have h2 : 0 ≤ gArm H X par p y ^ 2 * (Real.exp (A * alphaArm H X par δ Wstar y x) - 1) :=
      mul_nonneg (sq_nonneg _) (sub_nonneg.2 (Real.one_le_exp (mul_nonneg hA0 hαy0)))
    have h3 : 0 ≤ ((d : ℝ)⁻¹) ^ (2 * depth H X y) * (|p y - pZero d| + |p j - bRef d (u j)|) :=
      mul_nonneg (pow_nonneg (inv_nonneg.2 hd0.le) _) (add_nonneg (abs_nonneg _) (abs_nonneg _))
    linarith only [h2, h3]
  have hs9x_3 : ((d : ℝ)⁻¹) ^ (2 * depth H X x) * (|p x - pZero d| + |p i - bRef d (u i)|) ≤
      s9Term H X d par u p Wstar A δ (x, y) := by
    unfold s9Term
    have h1 := abs_nonneg (gArm H X par p x ^ 2 - cRef d (u i) ^ 2 * ((d : ℝ)⁻¹) ^ (2 * depth H X x))
    have h2 : 0 ≤ gArm H X par p x ^ 2 * (Real.exp (A * alphaArm H X par δ Wstar x y) - 1) :=
      mul_nonneg (sq_nonneg _) (sub_nonneg.2 (Real.one_le_exp (mul_nonneg hA0 hαx0)))
    linarith only [h1, h2]
  have hs9y_3 : ((d : ℝ)⁻¹) ^ (2 * depth H X y) * (|p y - pZero d| + |p j - bRef d (u j)|) ≤
      s9Term H X d par u p Wstar A δ (y, x) := by
    unfold s9Term
    have h1 := abs_nonneg (gArm H X par p y ^ 2 - cRef d (u j) ^ 2 * ((d : ℝ)⁻¹) ^ (2 * depth H X y))
    have h2 : 0 ≤ gArm H X par p y ^ 2 * (Real.exp (A * alphaArm H X par δ Wstar y x) - 1) :=
      mul_nonneg (sq_nonneg _) (sub_nonneg.2 (Real.one_le_exp (mul_nonneg hA0 hαy0)))
    linarith only [h1, h2]
  have hpxJ : x ∈ J := hux.1
  have hpyJ : y ∈ J := hux.2.1
  have hpiJ : i ∈ J := hux.2.2.1 (mem_image.2 ⟨depth H X x, mem_range.2 (Nat.lt_succ_self _),
    a7_unus_armAt_depth x⟩)
  have hpjJ : j ∈ J := huy.2.2.1 (mem_image.2 ⟨depth H X y, mem_range.2 (Nat.lt_succ_self _),
    a7_unus_armAt_depth y⟩)
  have hp_occ : ∀ v, p v = SCGen.occf H act J v := fun v => (SCGen.occf_eq_hcOcc act J v).symm
  have hp_rng : ∀ v ∈ J, lo ≤ p v ∧ p v ≤ hi := fun v hv => by
    rw [hp_occ v]
    obtain ⟨h1, h2⟩ := pe_ref_occf_bounds hd ha hdeg hu Subset.rfl hv
    exact ⟨(min_le_left _ _).trans h1, h2.trans (le_max_left _ _)⟩
  have hbi_rng : lo ≤ bRef d (u i) ∧ bRef d (u i) ≤ hi := by
    obtain ⟨h1, h2⟩ := pe_ref_bRef_bounds hd hui.1 hui.2
    exact ⟨(min_le_right _ _).trans ((min_le_left _ _).trans h1),
      h2.trans ((le_max_left _ _).trans (le_max_right _ _))⟩
  have hbj_rng : lo ≤ bRef d (u j) ∧ bRef d (u j) ≤ hi := by
    obtain ⟨h1, h2⟩ := pe_ref_bRef_bounds hd huj.1 huj.2
    exact ⟨(min_le_right _ _).trans ((min_le_left _ _).trans h1),
      h2.trans ((le_max_left _ _).trans (le_max_right _ _))⟩
  have hp0_rng : lo ≤ pZero d ∧ pZero d ≤ hi :=
    ⟨(min_le_right _ _).trans (min_le_right _ _), (le_max_right _ _).trans (le_max_right _ _)⟩
  have hκ_bd : |pe_ref_kappaR d (u i) * pe_ref_kappaR d (u j)| ≤ Kcap := by
    dsimp only [Kcap]; rw [abs_mul, sq]
    exact mul_le_mul (pe_ref_abs_kappaR_le hd ha hui.1 hui.2)
      (pe_ref_abs_kappaR_le hd ha huj.1 huj.2) (abs_nonneg _)
      (add_nonneg (div_nonneg zero_le_one ha.le) zero_le_one)
  have hV_le1 : ∀ q, lo ≤ q → q ≤ hi → Real.sqrt (varB q) ≤ 1 := fun q hq0 hq1 => by
    have hq_nn : 0 ≤ q := le_trans hlo_pos.le hq0
    have hq_lt1 : q < 1 := lt_of_le_of_lt hq1 hhi_lt1
    have hqV : varB q ≤ 1 := by
      unfold varB
      calc q * (1 - q) ≤ 1 * 1 := mul_le_mul hq_lt1.le (sub_le_self 1 hq_nn) (sub_nonneg.2 hq_lt1.le) zero_le_one
        _ = 1 := one_mul 1
    exact (Real.sqrt_le_sqrt hqV).trans (by rw [Real.sqrt_one])
  have hO_le : ∀ q, lo ≤ q → q ≤ hi → Real.sqrt (q / (1 - q)) ≤ B_odds := fun q hq0 hq1 =>
    Real.sqrt_le_sqrt (div_le_div₀ (le_trans hlo_pos.le (le_trans hq0 hq1)) hq1 h1hi_pos
      (sub_le_sub_left hq1 1))
  have hk_fac : ∀ q₁ q₂, lo ≤ q₁ → q₁ ≤ hi → lo ≤ q₂ → q₂ ≤ hi →
      Real.sqrt (q₁ * q₂ / ((1 - q₁) * (1 - q₂))) =
        Real.sqrt (q₁ / (1 - q₁)) * Real.sqrt (q₂ / (1 - q₂)) := fun q₁ q₂ h10 h11 _ _ => by
    rw [← div_mul_div_comm,
      Real.sqrt_mul (div_nonneg (le_trans hlo_pos.le h10) (sub_nonneg.2 (lt_of_le_of_lt h11 hhi_lt1).le))]
  have ho_p0 : Real.sqrt (pZero d / (1 - pZero d)) * Real.sqrt (pZero d / (1 - pZero d)) =
      1 / (d : ℝ) := by
    have hval : pZero d / (1 - pZero d) = 1 / (d : ℝ) := by
      unfold pZero; field_simp [hd0.ne']; ring
    rw [Real.mul_self_sqrt (by rw [hval]; positivity), hval]
  let A₁ := Real.sqrt (varB (p i))
  let B₁ := Real.sqrt (varB (p j))
  let C₁ := Real.sqrt (p x / (1 - p x))
  let D₁ := Real.sqrt (p y / (1 - p y))
  let A₂ := Real.sqrt (varB (bRef d (u i)))
  let B₂ := Real.sqrt (varB (bRef d (u j)))
  let C₂ := Real.sqrt (pZero d / (1 - pZero d))
  have hF1 : Real.sqrt (varB (p i) * varB (p j)) * kEdge p x y = A₁ * B₁ * C₁ * D₁ := by
    unfold kEdge
    have hVi_nn : 0 ≤ varB (p i) := by
      unfold varB; have h := hp_rng i hpiJ
      exact mul_nonneg (le_trans hlo_pos.le h.1) (sub_nonneg.2 (lt_of_le_of_lt h.2 hhi_lt1).le)
    rw [Real.sqrt_mul hVi_nn, hk_fac (p x) (p y) (hp_rng x hpxJ).1 (hp_rng x hpxJ).2
      (hp_rng y hpyJ).1 (hp_rng y hpyJ).2]
    ring
  have hF2 : Real.sqrt (varB (bRef d (u i)) * varB (bRef d (u j))) * (1 / (d : ℝ)) =
      A₂ * B₂ * C₂ * C₂ := by
    have hVi_nn : 0 ≤ varB (bRef d (u i)) := by
      unfold varB
      exact mul_nonneg (le_trans hlo_pos.le hbi_rng.1) (sub_nonneg.2 (lt_of_le_of_lt hbi_rng.2 hhi_lt1).le)
    rw [Real.sqrt_mul hVi_nn, ← ho_p0]; ring
  have hF1_bd : |A₁ * B₁ * C₁ * D₁| ≤ B_odds ^ 2 := by
    have hA1n : 0 ≤ A₁ := Real.sqrt_nonneg _
    have hB1n : 0 ≤ B₁ := Real.sqrt_nonneg _
    have hC1n : 0 ≤ C₁ := Real.sqrt_nonneg _
    have hD1n : 0 ≤ D₁ := Real.sqrt_nonneg _
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hA1n hB1n) hC1n) hD1n)]
    have ha1 := hV_le1 _ (hp_rng i hpiJ).1 (hp_rng i hpiJ).2
    have hb1 := hV_le1 _ (hp_rng j hpjJ).1 (hp_rng j hpjJ).2
    have hc1 := hO_le _ (hp_rng x hpxJ).1 (hp_rng x hpxJ).2
    have hd1 := hO_le _ (hp_rng y hpyJ).1 (hp_rng y hpyJ).2
    have hab : A₁ * B₁ ≤ 1 := by
      calc A₁ * B₁ ≤ 1 * 1 := mul_le_mul ha1 hb1 hB1n zero_le_one
        _ = 1 := one_mul 1
    have hcd : C₁ * D₁ ≤ B_odds ^ 2 := by rw [sq]; exact mul_le_mul hc1 hd1 hD1n hBo_nn
    calc A₁ * B₁ * C₁ * D₁ = (A₁ * B₁) * (C₁ * D₁) := by ring
      _ ≤ 1 * B_odds ^ 2 := mul_le_mul hab hcd (mul_nonneg hC1n hD1n) zero_le_one
      _ = B_odds ^ 2 := one_mul _
  have hF_diff : |A₁ * B₁ * C₁ * D₁ - A₂ * B₂ * C₂ * C₂| ≤
      (Lv * B_odds ^ 2 + Lo * B_odds) *
        ((|p x - pZero d| + |p i - bRef d (u i)|) + (|p y - pZero d| + |p j - bRef d (u j)|)) :=
    pe_ref_four_factor_diff (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      hBo_nn hLv_nn hLo_nn (abs_nonneg _) (abs_nonneg _) (abs_nonneg _) (abs_nonneg _)
      (hV_le1 _ (hp_rng j hpjJ).1 (hp_rng j hpjJ).2)
      (hV_le1 _ hbi_rng.1 hbi_rng.2) (hV_le1 _ hbj_rng.1 hbj_rng.2)
      (hO_le _ (hp_rng x hpxJ).1 (hp_rng x hpxJ).2)
      (hO_le _ (hp_rng y hpyJ).1 (hp_rng y hpyJ).2) (hO_le _ hp0_rng.1 hp0_rng.2)
      (pe_ref_sqrt_varB_lip hlo_pos hhi_lt1 (hp_rng i hpiJ).1 (hp_rng i hpiJ).2 hbi_rng.1 hbi_rng.2)
      (pe_ref_sqrt_varB_lip hlo_pos hhi_lt1 (hp_rng j hpjJ).1 (hp_rng j hpjJ).2 hbj_rng.1 hbj_rng.2)
      (pe_ref_sqrt_odds_lip hlo_pos hhi_lt1 (hp_rng x hpxJ).1 (hp_rng x hpxJ).2 hp0_rng.1 hp0_rng.2)
      (pe_ref_sqrt_odds_lip hlo_pos hhi_lt1 (hp_rng y hpyJ).1 (hp_rng y hpyJ).2 hp0_rng.1 hp0_rng.2)
  have hS10_eq : termS10 = pe_ref_kappaR d (u i) * pe_ref_kappaR d (u j) * (-1 : ℝ) ^ m *
      (A₁ * B₁ * C₁ * D₁) * (gArm H X par p x * gArm H X par p y) := by
    dsimp only [termS10]; rw [← hF1]; ring
  have hNom_eq : termNom = pe_ref_kappaR d (u i) * pe_ref_kappaR d (u j) * (-1 : ℝ) ^ m *
      (A₂ * B₂ * C₂ * C₂) * (ax * ay) := by
    have hN := pe_ref_termNom_eq hd hui.1 (by linarith) huj.1 (by linarith) (depth H X x) (depth H X y)
    dsimp only [termNom, m]
    rw [← hN, show pe_ref_kappaR d (u i) * pe_ref_kappaR d (u j) * (-1 : ℝ) ^ (depth H X x + depth H X y + 1) *
        Real.sqrt (varB (bRef d (u i)) * varB (bRef d (u j))) *
        (cRef d (u i) * (d : ℝ)⁻¹ ^ depth H X x) * (1 / (d : ℝ)) *
        (cRef d (u j) * (d : ℝ)⁻¹ ^ depth H X y) =
        pe_ref_kappaR d (u i) * pe_ref_kappaR d (u j) * (-1 : ℝ) ^ (depth H X x + depth H X y + 1) *
        (Real.sqrt (varB (bRef d (u i)) * varB (bRef d (u j))) * (1 / (d : ℝ))) * (ax * ay) by
      dsimp only [ax, ay]; ring, hF2]
  have haxay_x : ax * ay ≤ cmax ^ 2 * d * ((d : ℝ)⁻¹) ^ (2 * depth H X x) := by
    have hcc : cRef d (u i) * cRef d (u j) ≤ cmax ^ 2 := by
      rw [sq]; exact mul_le_mul hci.2 hcj.2 (le_trans hcmin.le hcj.1) hcmax.le
    have hpp : ((d : ℝ)⁻¹) ^ depth H X x * ((d : ℝ)⁻¹) ^ depth H X y ≤
        d * ((d : ℝ)⁻¹) ^ (2 * depth H X x) := by
      rw [← pow_add, show 2 * depth H X x = depth H X x + depth H X x by omega]
      have hle : depth H X x + depth H X x ≤ depth H X x + depth H X y + 1 := by omega
      have h1 : ((d : ℝ)⁻¹) ^ (depth H X x + depth H X y + 1) ≤
          ((d : ℝ)⁻¹) ^ (depth H X x + depth H X x) :=
        pow_le_pow_of_le_one (inv_nonneg.2 hd0.le) (by rw [inv_le_one_iff₀]; right; linarith) hle
      rw [pow_succ] at h1
      have := mul_le_mul_of_nonneg_left h1 hd0.le
      calc ((d : ℝ)⁻¹) ^ (depth H X x + depth H X y)
          = d * (((d : ℝ)⁻¹) ^ (depth H X x + depth H X y) * (d : ℝ)⁻¹) := by field_simp [hd0.ne']
        _ ≤ d * ((d : ℝ)⁻¹) ^ (depth H X x + depth H X x) := this
    calc ax * ay = (cRef d (u i) * cRef d (u j)) *
            (((d : ℝ)⁻¹) ^ depth H X x * ((d : ℝ)⁻¹) ^ depth H X y) := by dsimp only [ax, ay]; ring
      _ ≤ cmax ^ 2 * (d * ((d : ℝ)⁻¹) ^ (2 * depth H X x)) :=
          mul_le_mul hcc hpp (mul_nonneg (pow_nonneg (inv_nonneg.2 hd0.le) _)
            (pow_nonneg (inv_nonneg.2 hd0.le) _)) (sq_nonneg _)
      _ = cmax ^ 2 * d * ((d : ℝ)⁻¹) ^ (2 * depth H X x) := by ring
  have haxay_y : ax * ay ≤ cmax ^ 2 * d * ((d : ℝ)⁻¹) ^ (2 * depth H X y) := by
    have hcc : cRef d (u i) * cRef d (u j) ≤ cmax ^ 2 := by
      rw [sq]; exact mul_le_mul hci.2 hcj.2 (le_trans hcmin.le hcj.1) hcmax.le
    have hpp : ((d : ℝ)⁻¹) ^ depth H X x * ((d : ℝ)⁻¹) ^ depth H X y ≤
        d * ((d : ℝ)⁻¹) ^ (2 * depth H X y) := by
      rw [← pow_add, show 2 * depth H X y = depth H X y + depth H X y by omega]
      have hle : depth H X y + depth H X y ≤ depth H X x + depth H X y + 1 := by omega
      have h1 : ((d : ℝ)⁻¹) ^ (depth H X x + depth H X y + 1) ≤
          ((d : ℝ)⁻¹) ^ (depth H X y + depth H X y) :=
        pow_le_pow_of_le_one (inv_nonneg.2 hd0.le) (by rw [inv_le_one_iff₀]; right; linarith) hle
      rw [pow_succ] at h1
      have := mul_le_mul_of_nonneg_left h1 hd0.le
      calc ((d : ℝ)⁻¹) ^ (depth H X x + depth H X y)
          = d * (((d : ℝ)⁻¹) ^ (depth H X x + depth H X y) * (d : ℝ)⁻¹) := by field_simp [hd0.ne']
        _ ≤ d * ((d : ℝ)⁻¹) ^ (depth H X y + depth H X y) := this
    calc ax * ay = (cRef d (u i) * cRef d (u j)) *
            (((d : ℝ)⁻¹) ^ depth H X x * ((d : ℝ)⁻¹) ^ depth H X y) := by dsimp only [ax, ay]; ring
      _ ≤ cmax ^ 2 * (d * ((d : ℝ)⁻¹) ^ (2 * depth H X y)) :=
          mul_le_mul hcc hpp (mul_nonneg (pow_nonneg (inv_nonneg.2 hd0.le) _)
            (pow_nonneg (inv_nonneg.2 hd0.le) _)) (sq_nonneg _)
      _ = cmax ^ 2 * d * ((d : ℝ)⁻¹) ^ (2 * depth H X y) := by ring
  have h2sq := pe_ref_two_sq_ineq hgx0 hgy0 hax_pos hay_pos hax_ay hay_ax
  have hsplit : termS10 - termNom =
      pe_ref_kappaR d (u i) * pe_ref_kappaR d (u j) * (-1 : ℝ) ^ m *
        ((A₁ * B₁ * C₁ * D₁) * (gArm H X par p x * gArm H X par p y - ax * ay) +
         (A₁ * B₁ * C₁ * D₁ - A₂ * B₂ * C₂ * C₂) * (ax * ay)) := by
    rw [hS10_eq, hNom_eq]; ring
  rw [hsplit, abs_mul, abs_mul, show |(-1 : ℝ) ^ m| = 1 by rw [abs_pow, abs_neg, abs_one, one_pow],
    mul_one]
  have hinner : |(A₁ * B₁ * C₁ * D₁) * (gArm H X par p x * gArm H X par p y - ax * ay) +
      (A₁ * B₁ * C₁ * D₁ - A₂ * B₂ * C₂ * C₂) * (ax * ay)| ≤
      B_odds ^ 2 * M * (s9Term H X d par u p Wstar A δ (x, y) +
        s9Term H X d par u p Wstar A δ (y, x)) +
      (cmax ^ 2 * d) * (Lv * B_odds ^ 2 + Lo * B_odds) *
        (s9Term H X d par u p Wstar A δ (x, y) + s9Term H X d par u p Wstar A δ (y, x)) := by
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      calc |A₁ * B₁ * C₁ * D₁| * |gArm H X par p x * gArm H X par p y - ax * ay|
          ≤ B_odds ^ 2 * (M * (|gArm H X par p x ^ 2 - ax ^ 2| +
              |gArm H X par p y ^ 2 - ay ^ 2|)) :=
            mul_le_mul hF1_bd h2sq (abs_nonneg _) (sq_nonneg _)
        _ = B_odds ^ 2 * M * (|gArm H X par p x ^ 2 - ax ^ 2| + |gArm H X par p y ^ 2 - ay ^ 2|) := by ring
        _ ≤ B_odds ^ 2 * M * (s9Term H X d par u p Wstar A δ (x, y) +
              s9Term H X d par u p Wstar A δ (y, x)) :=
            mul_le_mul_of_nonneg_left (add_le_add hs9x_1 hs9y_1) (mul_nonneg (sq_nonneg _) hM0)
    · rw [abs_mul, abs_of_pos (mul_pos hax_pos hay_pos)]
      have hstep1 : |A₁ * B₁ * C₁ * D₁ - A₂ * B₂ * C₂ * C₂| * (ax * ay) ≤
          (Lv * B_odds ^ 2 + Lo * B_odds) *
            ((ax * ay) * (|p x - pZero d| + |p i - bRef d (u i)|) +
             (ax * ay) * (|p y - pZero d| + |p j - bRef d (u j)|)) := by
        have h1 := mul_le_mul_of_nonneg_right hF_diff (mul_pos hax_pos hay_pos).le
        linarith only [h1]
      have hx_t : (ax * ay) * (|p x - pZero d| + |p i - bRef d (u i)|) ≤
          cmax ^ 2 * d * s9Term H X d par u p Wstar A δ (x, y) := by
        calc (ax * ay) * (|p x - pZero d| + |p i - bRef d (u i)|)
            ≤ (cmax ^ 2 * d * ((d : ℝ)⁻¹) ^ (2 * depth H X x)) *
                (|p x - pZero d| + |p i - bRef d (u i)|) :=
              mul_le_mul_of_nonneg_right haxay_x (add_nonneg (abs_nonneg _) (abs_nonneg _))
          _ = cmax ^ 2 * d * (((d : ℝ)⁻¹) ^ (2 * depth H X x) *
                (|p x - pZero d| + |p i - bRef d (u i)|)) := by ring
          _ ≤ cmax ^ 2 * d * s9Term H X d par u p Wstar A δ (x, y) :=
              mul_le_mul_of_nonneg_left hs9x_3 (mul_nonneg (sq_nonneg _) hd0.le)
      have hy_t : (ax * ay) * (|p y - pZero d| + |p j - bRef d (u j)|) ≤
          cmax ^ 2 * d * s9Term H X d par u p Wstar A δ (y, x) := by
        calc (ax * ay) * (|p y - pZero d| + |p j - bRef d (u j)|)
            ≤ (cmax ^ 2 * d * ((d : ℝ)⁻¹) ^ (2 * depth H X y)) *
                (|p y - pZero d| + |p j - bRef d (u j)|) :=
              mul_le_mul_of_nonneg_right haxay_y (add_nonneg (abs_nonneg _) (abs_nonneg _))
          _ = cmax ^ 2 * d * (((d : ℝ)⁻¹) ^ (2 * depth H X y) *
                (|p y - pZero d| + |p j - bRef d (u j)|)) := by ring
          _ ≤ cmax ^ 2 * d * s9Term H X d par u p Wstar A δ (y, x) :=
              mul_le_mul_of_nonneg_left hs9y_3 (mul_nonneg (sq_nonneg _) hd0.le)
      calc |A₁ * B₁ * C₁ * D₁ - A₂ * B₂ * C₂ * C₂| * (ax * ay)
          ≤ (Lv * B_odds ^ 2 + Lo * B_odds) *
              ((ax * ay) * (|p x - pZero d| + |p i - bRef d (u i)|) +
               (ax * ay) * (|p y - pZero d| + |p j - bRef d (u j)|)) := hstep1
        _ ≤ (Lv * B_odds ^ 2 + Lo * B_odds) *
              (cmax ^ 2 * d * s9Term H X d par u p Wstar A δ (x, y) +
               cmax ^ 2 * d * s9Term H X d par u p Wstar A δ (y, x)) :=
            mul_le_mul_of_nonneg_left (add_le_add hx_t hy_t)
              (add_nonneg (mul_nonneg hLv_nn (sq_nonneg B_odds)) (mul_nonneg hLo_nn hBo_nn))
        _ = (cmax ^ 2 * d) * (Lv * B_odds ^ 2 + Lo * B_odds) *
              (s9Term H X d par u p Wstar A δ (x, y) + s9Term H X d par u p Wstar A δ (y, x)) := by ring
  have hmul_κ := mul_le_mul hκ_bd hinner (abs_nonneg _) hKcap_nn
  exact hmul_κ.trans_eq (by dsimp only [C_pre, C_lip]; ring)

/-- Pointwise comparison on a usable chord pair `(x, y)` against `s9Term (x, y) + s9Term (y, x)`. -/
private lemma pe_ref_usable_pair_err {d : ℕ} (hd : 2 ≤ d) {a C' : ℝ} (ha : 0 < a) (hC' : 0 ≤ C') :
    ∃ C_exp C_nom : ℝ, 0 ≤ C_exp ∧ 0 ≤ C_nom ∧
    ∀ {A δ : ℝ}, 2 * C' ≤ A → 0 < δ →
    ∀ {V : Type} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]
      {X : Finset V} {par : V → Option V},
      (∀ v, H.degree v ≤ d + 1) → IsBFSForest H X par →
      ∀ {Y' Y D ω : Finset V} {u : V → ℝ}, Y' ⊆ Y → Y ⊆ X → LabelsAdm a X Y' Y u →
      let act := extAct d X u
      let J := jSet H act D ω
      let p := hcOcc H act J
      let Wstar := wStar H X par J
      ∀ {x y : V}, (x, y) ∈ chordPairs H X par →
        Usable H X par J Y' (x, y) → Usable H X par J Y' (y, x) →
        let i := treeRoot H X par x
        let j := treeRoot H X par y
        let m := depth H X x + depth H X y + 1
        let termS10 := pe_ref_kappaR d (u i) * pe_ref_kappaR d (u j) * (-1 : ℝ) ^ m *
          Real.sqrt (varB (p i) * varB (p j)) * gArm H X par p x * kEdge p x y * gArm H X par p y
        let termNom := (((d : ℝ) ^ 2 * (1 / ((d : ℝ) + 1)) * (1 - 1 / ((d : ℝ) + 1)))⁻¹) *
          (-(d : ℝ)⁻¹) ^ m
        gArm H X par p x * gArm H X par p y *
            (Real.exp (C' * (alphaArm H X par δ Wstar x y + alphaArm H X par δ Wstar y x)) - 1) ≤
          C_exp * (s9Term H X d par u p Wstar A δ (x, y) + s9Term H X d par u p Wstar A δ (y, x)) ∧
        |termS10 - termNom| ≤
          C_nom * (s9Term H X d par u p Wstar A δ (x, y) + s9Term H X d par u p Wstar A δ (y, x)) := by
  obtain ⟨cmin, cmax, hcmin, hcmle, hcRef⟩ := pe_ref_cRef_bounds hd ha
  obtain ⟨C_nom, hCnom_nn, hnom⟩ := pe_ref_usable_pair_err_nom hd ha
  have hcmax : 0 < cmax := lt_of_lt_of_le hcmin hcmle
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  let M : ℝ := (cmax / cmin) * d
  have hM0 : 0 ≤ M := mul_nonneg (div_nonneg hcmax.le hcmin.le) hd0.le
  refine ⟨2 * M, C_nom, mul_nonneg zero_le_two hM0, hCnom_nn, ?_⟩
  intro A δ hA hδ0 V _ _ H _ X par hdeg hpar Y' Y D ω u hY'Y hYX hu act J p Wstar x y hxy_ch hux huy
    i j m termS10 termNom
  have hA0 : 0 ≤ A := by linarith
  refine ⟨?_, hnom hA0 hδ0 hdeg hpar hY'Y hYX hu hxy_ch hux huy⟩
  obtain ⟨hxy_adj, hx_root, hy_root⟩ := a7_unus_chordPair hxy_ch
  dsimp only at hxy_adj hx_root hy_root hux huy
  have hiY' : i ∈ Y' := hux.2.2.2
  have hjY' : j ∈ Y' := huy.2.2.2
  have hui : 0 ≤ u i ∧ u i ≤ 1 - a := hu.1 i hiY'
  have huj : 0 ≤ u j ∧ u j ≤ 1 - a := hu.1 j hjY'
  have hci := hcRef (u i) hui.1 hui.2
  have hcj := hcRef (u j) huj.1 huj.2
  have hgx0 : 0 ≤ gArm H X par p x := prod_nonneg fun _ _ => Real.sqrt_nonneg _
  have hgy0 : 0 ≤ gArm H X par p y := prod_nonneg fun _ _ => Real.sqrt_nonneg _
  have hαx0 : 0 ≤ alphaArm H X par δ Wstar x y := alphaArm_nonneg ..
  have hαy0 : 0 ≤ alphaArm H X par δ Wstar y x := alphaArm_nonneg ..
  have hdep_le := pe_ref_depth_adj_le hxy_adj hx_root
  let ax : ℝ := cRef d (u i) * ((d : ℝ)⁻¹) ^ depth H X x
  let ay : ℝ := cRef d (u j) * ((d : ℝ)⁻¹) ^ depth H X y
  have hax_pos : 0 < ax := mul_pos (lt_of_lt_of_le hcmin hci.1) (pow_pos (inv_pos.2 hd0) _)
  have hay_pos : 0 < ay := mul_pos (lt_of_lt_of_le hcmin hcj.1) (pow_pos (inv_pos.2 hd0) _)
  have hpow_ratio : ∀ r₁ r₂ : ℕ, r₂ ≤ r₁ + 1 → ((d : ℝ)⁻¹) ^ r₁ / ((d : ℝ)⁻¹) ^ r₂ ≤ d := by
    intro r₁ r₂ hle
    have hdi_pos : 0 < (d : ℝ)⁻¹ := inv_pos.2 hd0
    rw [div_le_iff₀ (pow_pos hdi_pos _)]
    rcases le_or_gt r₂ r₁ with h1 | h1
    · have h2 : ((d : ℝ)⁻¹) ^ r₁ ≤ ((d : ℝ)⁻¹) ^ r₂ :=
        pow_le_pow_of_le_one hdi_pos.le (by rw [inv_le_one_iff₀]; right; linarith) h1
      exact h2.trans (le_mul_of_one_le_left (pow_nonneg hdi_pos.le _) (by linarith [hd2]))
    · have hEq : r₂ = r₁ + 1 := by omega
      subst hEq
      exact le_of_eq (by rw [pow_succ, mul_left_comm, mul_inv_cancel₀ hd0.ne', mul_one])
  have hax_ay : ax / ay ≤ M := by
    calc ax / ay = (cRef d (u i) / cRef d (u j)) *
            (((d : ℝ)⁻¹) ^ depth H X x / ((d : ℝ)⁻¹) ^ depth H X y) := by dsimp only [ax, ay]; ring
      _ ≤ (cmax / cmin) * d :=
          mul_le_mul (div_le_div₀ hcmax.le hci.2 hcmin hcj.1)
            (hpow_ratio _ _ hdep_le.1) (div_nonneg (pow_nonneg (inv_nonneg.2 hd0.le) _)
              (pow_nonneg (inv_nonneg.2 hd0.le) _)) (div_nonneg hcmax.le hcmin.le)
  have hay_ax : ay / ax ≤ M := by
    calc ay / ax = (cRef d (u j) / cRef d (u i)) *
            (((d : ℝ)⁻¹) ^ depth H X y / ((d : ℝ)⁻¹) ^ depth H X x) := by dsimp only [ax, ay]; ring
      _ ≤ (cmax / cmin) * d :=
          mul_le_mul (div_le_div₀ hcmax.le hcj.2 hcmin hci.1)
            (hpow_ratio _ _ hdep_le.2) (div_nonneg (pow_nonneg (inv_nonneg.2 hd0.le) _)
              (pow_nonneg (inv_nonneg.2 hd0.le) _)) (div_nonneg hcmax.le hcmin.le)
  have hs9x_1 : |gArm H X par p x ^ 2 - ax ^ 2| ≤ s9Term H X d par u p Wstar A δ (x, y) := by
    have hax2 : ax ^ 2 = cRef d (u i) ^ 2 * ((d : ℝ)⁻¹) ^ (2 * depth H X x) := by
      dsimp only [ax]; rw [mul_pow, ← pow_mul, mul_comm (depth H X x) 2]
    rw [hax2]; unfold s9Term
    have h2 : 0 ≤ gArm H X par p x ^ 2 * (Real.exp (A * alphaArm H X par δ Wstar x y) - 1) :=
      mul_nonneg (sq_nonneg _) (sub_nonneg.2 (Real.one_le_exp (mul_nonneg hA0 hαx0)))
    have h3 : 0 ≤ ((d : ℝ)⁻¹) ^ (2 * depth H X x) * (|p x - pZero d| + |p i - bRef d (u i)|) :=
      mul_nonneg (pow_nonneg (inv_nonneg.2 hd0.le) _) (add_nonneg (abs_nonneg _) (abs_nonneg _))
    linarith only [h2, h3]
  have hs9y_1 : |gArm H X par p y ^ 2 - ay ^ 2| ≤ s9Term H X d par u p Wstar A δ (y, x) := by
    have hay2 : ay ^ 2 = cRef d (u j) ^ 2 * ((d : ℝ)⁻¹) ^ (2 * depth H X y) := by
      dsimp only [ay]; rw [mul_pow, ← pow_mul, mul_comm (depth H X y) 2]
    rw [hay2]; unfold s9Term
    have h2 : 0 ≤ gArm H X par p y ^ 2 * (Real.exp (A * alphaArm H X par δ Wstar y x) - 1) :=
      mul_nonneg (sq_nonneg _) (sub_nonneg.2 (Real.one_le_exp (mul_nonneg hA0 hαy0)))
    have h3 : 0 ≤ ((d : ℝ)⁻¹) ^ (2 * depth H X y) * (|p y - pZero d| + |p j - bRef d (u j)|) :=
      mul_nonneg (pow_nonneg (inv_nonneg.2 hd0.le) _) (add_nonneg (abs_nonneg _) (abs_nonneg _))
    linarith only [h2, h3]
  have hs9x_12 : |gArm H X par p x ^ 2 - ax ^ 2| +
      gArm H X par p x ^ 2 * (Real.exp (2 * C' * alphaArm H X par δ Wstar x y) - 1) ≤
      s9Term H X d par u p Wstar A δ (x, y) := by
    have hax2 : ax ^ 2 = cRef d (u i) ^ 2 * ((d : ℝ)⁻¹) ^ (2 * depth H X x) := by
      dsimp only [ax]; rw [mul_pow, ← pow_mul, mul_comm (depth H X x) 2]
    have hexp : Real.exp (2 * C' * alphaArm H X par δ Wstar x y) ≤
        Real.exp (A * alphaArm H X par δ Wstar x y) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hA hαx0)
    have hle1 : gArm H X par p x ^ 2 * (Real.exp (2 * C' * alphaArm H X par δ Wstar x y) - 1) ≤
        gArm H X par p x ^ 2 * (Real.exp (A * alphaArm H X par δ Wstar x y) - 1) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_right hexp 1) (sq_nonneg _)
    rw [hax2]; unfold s9Term
    have h3 : 0 ≤ ((d : ℝ)⁻¹) ^ (2 * depth H X x) * (|p x - pZero d| + |p i - bRef d (u i)|) :=
      mul_nonneg (pow_nonneg (inv_nonneg.2 hd0.le) _) (add_nonneg (abs_nonneg _) (abs_nonneg _))
    linarith only [hle1, h3]
  have hs9y_12 : |gArm H X par p y ^ 2 - ay ^ 2| +
      gArm H X par p y ^ 2 * (Real.exp (2 * C' * alphaArm H X par δ Wstar y x) - 1) ≤
      s9Term H X d par u p Wstar A δ (y, x) := by
    have hay2 : ay ^ 2 = cRef d (u j) ^ 2 * ((d : ℝ)⁻¹) ^ (2 * depth H X y) := by
      dsimp only [ay]; rw [mul_pow, ← pow_mul, mul_comm (depth H X y) 2]
    have hexp : Real.exp (2 * C' * alphaArm H X par δ Wstar y x) ≤
        Real.exp (A * alphaArm H X par δ Wstar y x) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hA hαy0)
    have hle1 : gArm H X par p y ^ 2 * (Real.exp (2 * C' * alphaArm H X par δ Wstar y x) - 1) ≤
        gArm H X par p y ^ 2 * (Real.exp (A * alphaArm H X par δ Wstar y x) - 1) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_right hexp 1) (sq_nonneg _)
    rw [hay2]; unfold s9Term
    have h3 : 0 ≤ ((d : ℝ)⁻¹) ^ (2 * depth H X y) * (|p y - pZero d| + |p j - bRef d (u j)|) :=
      mul_nonneg (pow_nonneg (inv_nonneg.2 hd0.le) _) (add_nonneg (abs_nonneg _) (abs_nonneg _))
    linarith only [hle1, h3]
  let Ex := Real.exp (C' * alphaArm H X par δ Wstar x y)
  let Ey := Real.exp (C' * alphaArm H X par δ Wstar y x)
  have hEx2 : Ex ^ 2 = Real.exp (2 * C' * alphaArm H X par δ Wstar x y) := by
    dsimp only [Ex]; rw [sq, ← Real.exp_add]; congr 1; ring
  have hEy2 : Ey ^ 2 = Real.exp (2 * C' * alphaArm H X par δ Wstar y x) := by
    dsimp only [Ey]; rw [sq, ← Real.exp_add]; congr 1; ring
  have hprod_eq : gArm H X par p x * gArm H X par p y *
      (Real.exp (C' * (alphaArm H X par δ Wstar x y + alphaArm H X par δ Wstar y x)) - 1) =
      ((gArm H X par p x * Ex) * (gArm H X par p y * Ey) - ax * ay) -
      (gArm H X par p x * gArm H X par p y - ax * ay) := by
    have : Real.exp (C' * (alphaArm H X par δ Wstar x y + alphaArm H X par δ Wstar y x)) = Ex * Ey := by
      dsimp only [Ex, Ey]; rw [← Real.exp_add]; congr 1; ring
    rw [this]; ring
  have h1 := pe_ref_two_sq_ineq (mul_nonneg hgx0 (Real.exp_pos _ : 0 < Ex).le)
    (mul_nonneg hgy0 (Real.exp_pos _ : 0 < Ey).le) hax_pos hay_pos hax_ay hay_ax
  have h2 := pe_ref_two_sq_ineq hgx0 hgy0 hax_pos hay_pos hax_ay hay_ax
  have hEx_ge1 : 1 ≤ Ex ^ 2 := by rw [hEx2]; exact Real.one_le_exp (mul_nonneg (mul_nonneg zero_le_two hC') hαx0)
  have hEy_ge1 : 1 ≤ Ey ^ 2 := by rw [hEy2]; exact Real.one_le_exp (mul_nonneg (mul_nonneg zero_le_two hC') hαy0)
  have hdx : |(gArm H X par p x * Ex) ^ 2 - ax ^ 2| ≤
      gArm H X par p x ^ 2 * (Real.exp (2 * C' * alphaArm H X par δ Wstar x y) - 1) +
      |gArm H X par p x ^ 2 - ax ^ 2| := by
    have : (gArm H X par p x * Ex) ^ 2 - ax ^ 2 =
        gArm H X par p x ^ 2 * (Ex ^ 2 - 1) + (gArm H X par p x ^ 2 - ax ^ 2) := by ring
    rw [this]
    refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
    rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.2 hEx_ge1)), hEx2]
  have hdy : |(gArm H X par p y * Ey) ^ 2 - ay ^ 2| ≤
      gArm H X par p y ^ 2 * (Real.exp (2 * C' * alphaArm H X par δ Wstar y x) - 1) +
      |gArm H X par p y ^ 2 - ay ^ 2| := by
    have : (gArm H X par p y * Ey) ^ 2 - ay ^ 2 =
        gArm H X par p y ^ 2 * (Ey ^ 2 - 1) + (gArm H X par p y ^ 2 - ay ^ 2) := by ring
    rw [this]
    refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
    rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.2 hEy_ge1)), hEy2]
  calc gArm H X par p x * gArm H X par p y *
        (Real.exp (C' * (alphaArm H X par δ Wstar x y + alphaArm H X par δ Wstar y x)) - 1)
      ≤ |(gArm H X par p x * Ex) * (gArm H X par p y * Ey) - ax * ay| +
          |gArm H X par p x * gArm H X par p y - ax * ay| := by
        rw [hprod_eq]
        linarith only [le_abs_self ((gArm H X par p x * Ex) * (gArm H X par p y * Ey) - ax * ay),
          neg_le_abs (gArm H X par p x * gArm H X par p y - ax * ay)]
    _ ≤ M * (|(gArm H X par p x * Ex) ^ 2 - ax ^ 2| + |(gArm H X par p y * Ey) ^ 2 - ay ^ 2|) +
          M * (|gArm H X par p x ^ 2 - ax ^ 2| + |gArm H X par p y ^ 2 - ay ^ 2|) :=
        add_le_add h1 h2
    _ ≤ 2 * M * (s9Term H X d par u p Wstar A δ (x, y) +
          s9Term H X d par u p Wstar A δ (y, x)) := by
        have hsum : |(gArm H X par p x * Ex) ^ 2 - ax ^ 2| + |(gArm H X par p y * Ey) ^ 2 - ay ^ 2| +
            (|gArm H X par p x ^ 2 - ax ^ 2| + |gArm H X par p y ^ 2 - ay ^ 2|) ≤
            2 * (s9Term H X d par u p Wstar A δ (x, y) + s9Term H X d par u p Wstar A δ (y, x)) := by
          linarith only [hdx, hdy, hs9x_1, hs9y_1, hs9x_12, hs9y_12]
        have hmul := mul_le_mul_of_nonneg_left hsum hM0
        linarith only [hmul]

/-- **[PE-SINGLE]** (`PESingleStmt d`, `SCSparseDefsPlan.lean:105`; `proof/sparse.md:208–226`). -/
private theorem pe_ref_single {d : ℕ} (hd : 2 ≤ d) (H_s7_nb : S7Stmt d) : PESingleStmt d := by
  intro a ha
  obtain ⟨δ₀, hδ₀, L₀, C_S11, hCS11_nn, hS11⟩ := pe_ref_s11_single hd H_s7_nb ha
  let C_S11' : ℝ := max 1 C_S11
  have hCS11'_ge1 : 1 ≤ C_S11' := le_max_left _ _
  have hCS11'_ge : C_S11 ≤ C_S11' := le_max_right _ _
  have hCS11'_nn : 0 ≤ C_S11' := by linarith
  obtain ⟨C_exp, C_nom, hCexp_nn, hCnom_nn, hUsableErr⟩ := pe_ref_usable_pair_err hd ha hCS11'_nn
  let A₀ : ℝ := max 1 (2 * C_S11')
  have hA₀ : 0 < A₀ := lt_of_lt_of_le one_pos (le_max_left _ _)
  refine ⟨A₀, δ₀, hA₀, hδ₀, ?_⟩
  intro A δ hA hδ0 hδ
  have hA_ge : 2 * C_S11' ≤ A := (le_max_right _ _).trans hA
  have hA_nn : 0 ≤ A := by linarith
  -- Constants for Subcase B1 and prefactor of B2/B3
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hVp0 := pe_ref_varB_pZero_pos hd
  let C_nom_fac : ℝ := ((d : ℝ) ^ 2 * (1 / ((d : ℝ) + 1)) * (1 - 1 / ((d : ℝ) + 1)))⁻¹
  have hCnom_fac_nn : 0 ≤ C_nom_fac := by
    dsimp only [C_nom_fac]; rw [inv_nonneg]
    have : 0 < (1 / ((d : ℝ) + 1)) * (1 - 1 / ((d : ℝ) + 1)) := hVp0
    nlinarith [sq_pos_of_pos hd0]
  let C_0 : ℝ := (1 / a + 1) ^ 2 * (pe_ref_pmax d / (1 - pe_ref_pmax d))
  have hC0_nn : 0 ≤ C_0 := by
    have := pe_ref_pmax_nonneg hd; have := pe_ref_pmax_lt_one hd
    dsimp only [C_0]; exact mul_nonneg (sq_nonneg _) (div_nonneg (by linarith) (by linarith))
  let C_pair : ℝ := C_0 * C_exp + C_nom
  let C_tot : ℝ := 2 * max C_nom_fac C_pair
  refine ⟨1, one_pos, L₀, fun L hLL => ⟨C_tot, by positivity, ?_⟩⟩
  intro V _ _ H _ X par hdeg hpar Y' Y hY' hY hFar u hu ω ord hord
  classical
  set D := crowdSet H X par L
  set act := extAct d X u
  set J := jSet H act D ω
  set p := hcOcc H act J
  set Wstar := wStar H X par J
  have hJD : ∀ v ∈ J, v ∉ D := fun v hv => (mem_filter.1 hv).2.1
  have hact_mem := extAct_mem (X := X) hd ha hu
  have hact0 : ∀ v, 0 ≤ act v := fun v => (hact_mem v).1
  have hp_eq : ∀ v, p v = SCGen.occf H act J v := fun v => (SCGen.occf_eq_hcOcc act J v).symm
  have hY'_in_J : ∀ i ∈ Y', i ∈ J := by
    intro i hi
    refine mem_filter.2 ⟨mem_univ _, fun hD => (hFar i hi i hD).1 rfl, ?_,
      fun z hz _ hadj => (hFar i hi z hz).2 hadj⟩
    exact a7_unus_act_ne_zero hd ha (hY (hY' hi)) (hu.1 i hi).1 (hu.1 i hi).2
  -- Real version of single-crossing covariance contribution for each (i, j)
  let termNom : V × V → ℝ := fun xy =>
    C_nom_fac * (-(d : ℝ)⁻¹) ^ (depth H X xy.1 + depth H X xy.2 + 1)
  let CPij : V → V → Finset (V × V) := fun i j =>
    (chordPairs H X par).filter (fun xy => treeRoot H X par xy.1 = i ∧ treeRoot H X par xy.2 = j)
  -- For fixed i ∈ Y', j ∈ Y'.erase i, bound ‖covSingle - NMat‖ by ∑ xy ∈ CPij i j, err(xy)
  let pairBound : V × V → ℝ := fun xy =>
    if Usable H X par J Y' xy ∧ Usable H X par J Y' (xy.2, xy.1) then
      C_pair * (s9Term H X d par u p Wstar A δ xy + s9Term H X d par u p Wstar A δ (xy.2, xy.1))
    else
      C_nom_fac * ((if ¬ Usable H X par J Y' xy then ((d : ℝ)⁻¹) ^ (2 * depth H X xy.1) else 0) +
        (if ¬ Usable H X par J Y' (xy.2, xy.1) then ((d : ℝ)⁻¹) ^ (2 * depth H X xy.2) else 0))
  have hpair_nn : ∀ xy, 0 ≤ pairBound xy := fun xy => by
    dsimp only [pairBound]
    by_cases hU : Usable H X par J Y' xy ∧ Usable H X par J Y' (xy.2, xy.1)
    · rw [if_pos hU]
      exact mul_nonneg (by positivity)
        (add_nonneg (s9Term_nonneg _ _ _ _ _ _ _ hA_nn _ _) (s9Term_nonneg _ _ _ _ _ _ _ hA_nn _ _))
    · rw [if_neg hU]
      refine mul_nonneg hCnom_fac_nn (add_nonneg ?_ ?_) <;> split_ifs <;> positivity
  have hij_bound : ∀ i ∈ Y', ∀ j ∈ Y'.erase i,
      ‖covSingle H X d par (actLab X d u Y' (cl u)) ord J (cl u) i j -
          (NMat H X d par i j : ℂ)‖ ≤
        ∑ xy ∈ CPij i j, pairBound xy := by
    intro i hiY' j hjY'e
    have hij : i ≠ j := (mem_erase.1 hjY'e).1.symm
    have hjY' : j ∈ Y' := (mem_erase.1 hjY'e).2
    have hiX : i ∈ X := hY (hY' hiY')
    have hjX : j ∈ X := hY (hY' hjY')
    have hiJ : i ∈ J := hY'_in_J i hiY'
    have hjJ : j ∈ J := hY'_in_J j hjY'
    -- Convert ‖...‖ to real |covSingleR - NMat|
    have hcov_real : covSingle H X d par (actLab X d u Y' (cl u)) ord J (cl u) i j =
        ((pe_ref_kappaR d (u i) * pe_ref_kappaR d (u j) * SCGen.varf (K := ℝ) H act J i *
          (((SCGen.opaths ord J i j).filter (fun Γ => nChords H X par i Γ = 1)).map
            (SCGen.opathW (K := ℝ) H act)).sum : ℝ) : ℂ) := by
      unfold covSingle
      rw [pe_ref_actLab_cl_u (hY'.trans hY) u]
      simp only [cl, pe_ref_kappaC_ofReal, pe_ref_varf_ofReal]
      have hmap : (((SCGen.opaths ord J i j).filter (fun Γ => nChords H X par i Γ = 1)).map
          (SCGen.opathW H fun v => (act v : ℂ))) =
          ((((SCGen.opaths ord J i j).filter (fun Γ => nChords H X par i Γ = 1)).map
            (SCGen.opathW (K := ℝ) H act)).map (fun r : ℝ => (r : ℂ))) := by
        rw [List.map_map]; refine List.map_congr_left fun Γ _ => pe_ref_opathW_ofReal H act Γ
      rw [hmap, pe_ref_list_sum_ofReal]
      push_cast; rfl
    rw [hcov_real, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    -- Rewrite NMat as ∑ xy ∈ CPij i j, termNom xy
    have hNMat_eq : NMat H X d par i j = ∑ xy ∈ CPij i j, termNom xy := by
      unfold NMat
      rw [if_neg hij, mul_sum]
      refine sum_congr ?_ fun xy _ => rfl
      ext xy; simp [CPij, chordPairs, and_assoc]
    -- Map single-crossing paths injectively to CPij i j
    let spList := (SCGen.opaths ord J i j).filter (fun Γ => nChords H X par i Γ = 1)
    have hsp_nd : spList.Nodup := (pe_ref_opaths_nodup hord J i j).filter _
    let chordOf : List (Finset V × V) → V × V := fun Γ =>
      match pe_ref_chordPos H X par i Γ with
      | [r] =>
        if hr : r < Γ.length then
          ((opVerts i Γ)[r]'(by simp [opVerts]; omega),
           (opVerts i Γ)[r + 1]'(by simp [opVerts]; omega))
        else (i, j)
      | _ => (i, j)
    have hsp_struct : ∀ Γ ∈ spList,
        let xy := chordOf Γ
        xy ∈ CPij i j ∧ Usable H X par J Y' xy ∧ Usable H X par J Y' (xy.2, xy.1) ∧
        Γ.length = depth H X xy.1 + depth H X xy.2 + 1 ∧
        ∃ (r : ℕ) (hr : r < Γ.length),
          (opVerts i Γ)[r]'(by simp [opVerts]; omega) = xy.1 ∧
          (opVerts i Γ)[r + 1]'(by simp [opVerts]; omega) = xy.2 ∧
          s(xy.1, xy.2) ∈ chords H X par ∧
          (∀ t (ht : t ≤ r), (opVerts i Γ)[t]'(by simp [opVerts]; omega) =
            armAt H X par xy.1 (r - t)) ∧
          (∀ t (ht : t ≤ depth H X xy.2) (hlt : r + 1 + t < (opVerts i Γ).length),
            (opVerts i Γ)[r + 1 + t]'hlt = armAt H X par xy.2 t) ∧
          r = depth H X xy.1 := by
      intro Γ hΓ
      obtain ⟨hΓ_op, h1⟩ := List.mem_filter.1 hΓ
      have h1' : nChords H X par i Γ = 1 := of_decide_eq_true h1
      obtain ⟨r, hr, hch_r, huniq_r, hr_dep, hlen_r, htrx, htry, harmx, harmy, haxJ, hayJ, _, _⟩ :=
        pe_ref_single_struct hpar hord hiX hjX hiJ hΓ_op h1'
      have hcp_eq : pe_ref_chordPos H X par i Γ = [r] := by
        obtain ⟨r₀, hr₀⟩ := List.length_eq_one_iff.1 (by rw [pe_ref_chordPos_length H X par i Γ, h1'])
        have hmem_r : r ∈ pe_ref_chordPos H X par i Γ := by
          rw [pe_ref_mem_chordPos]; exact ⟨hr, hch_r⟩
        rw [hr₀, List.mem_singleton] at hmem_r
        rw [hr₀, hmem_r]
      have hchOf : chordOf Γ = ((opVerts i Γ)[r]'(by simp [opVerts]; omega),
          (opVerts i Γ)[r + 1]'(by simp [opVerts]; omega)) := by
        simp [chordOf, hcp_eq, hr]
      rw [hchOf]; dsimp only
      have hxJ : (opVerts i Γ)[r]'(by simp [opVerts]; omega) ∈ J :=
        haxJ (a7_unus_mem_armSet_self (H := H) _)
      have hyJ : (opVerts i Γ)[r + 1]'(by simp [opVerts]; omega) ∈ J :=
        hayJ (a7_unus_mem_armSet_self (H := H) _)
      refine ⟨mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, hch_r⟩, htrx, htry⟩,
        ⟨hxJ, hyJ, haxJ, by dsimp only; rw [htrx]; exact hiY'⟩,
        ⟨hyJ, hxJ, hayJ, by dsimp only; rw [htry]; exact hjY'⟩,
        by omega, r, hr, rfl, rfl, hch_r, harmx, harmy, hr_dep⟩
    have hchOf_inj : Set.InjOn chordOf spList.toFinset := by
      intro Γ₁ h₁ Γ₂ h₂ heq
      have h₁' := List.mem_toFinset.1 h₁
      have h₂' := List.mem_toFinset.1 h₂
      obtain ⟨_, _, _, hlen1, r₁, hr₁, hx₁, hy₁, _, harmx₁, harmy₁, hdep₁⟩ := hsp_struct Γ₁ h₁'
      obtain ⟨_, _, _, hlen2, r₂, hr₂, hx₂, hy₂, _, harmx₂, harmy₂, hdep₂⟩ := hsp_struct Γ₂ h₂'
      have hΓ₁_op : Γ₁ ∈ SCGen.opaths ord J i j := (List.mem_filter.1 h₁').1
      have hΓ₂_op : Γ₂ ∈ SCGen.opaths ord J i j := (List.mem_filter.1 h₂').1
      have hlen_eq : Γ₁.length = Γ₂.length := by rw [hlen1, hlen2, heq]
      have hr_eq : r₁ = r₂ := by rw [hdep₁, hdep₂, heq]
      have hverts : opVerts i Γ₁ = opVerts i Γ₂ := by
        refine List.ext_getElem (by simp [opVerts, hlen_eq]) fun t ht1 ht2 => ?_
        by_cases htr : t ≤ r₁
        · rw [harmx₁ t htr, harmx₂ t (by omega), heq, hr_eq]
        · have h1_t := harmy₁ (t - (r₁ + 1)) (by simp [opVerts] at ht1; omega)
            (by simp [opVerts] at ht1 ⊢; omega)
          have h2_t := harmy₂ (t - (r₁ + 1)) (by rw [← heq]; simp [opVerts] at ht1; omega)
            (by simp [opVerts] at ht2 ⊢; omega)
          have hidx1 : r₁ + 1 + (t - (r₁ + 1)) = t := by omega
          have hidx2 : r₂ + 1 + (t - (r₁ + 1)) = t := by omega
          simp only [hidx1] at h1_t
          simp only [hidx2] at h2_t
          rw [h1_t, h2_t, heq]
      have hmap_eq : Γ₁.map Prod.snd = Γ₂.map Prod.snd := (List.cons.inj hverts).2
      exact pe_ref_opaths_eq_of_verts hord hΓ₁_op hΓ₂_op hmap_eq
    -- Rewrite the list sum as a Finset sum over CPij i j
    let termOrd : V × V → ℝ := fun xy =>
      if h : ∃ Γ ∈ spList.toFinset, chordOf Γ = xy then
        pe_ref_kappaR d (u i) * pe_ref_kappaR d (u j) * SCGen.varf (K := ℝ) H act J i *
          SCGen.opathW (K := ℝ) H act h.choose
      else 0
    have hcov_sum : pe_ref_kappaR d (u i) * pe_ref_kappaR d (u j) * SCGen.varf (K := ℝ) H act J i *
        (spList.map (SCGen.opathW (K := ℝ) H act)).sum = ∑ xy ∈ CPij i j, termOrd xy := by
      have hlist_fin : (spList.map (SCGen.opathW (K := ℝ) H act)).sum =
          ∑ Γ ∈ spList.toFinset, SCGen.opathW (K := ℝ) H act Γ := by
        rw [← List.sum_toFinset _ hsp_nd]
      rw [hlist_fin, mul_sum]
      have hsub_im : spList.toFinset.image chordOf ⊆ CPij i j := by
        intro xy hxy
        obtain ⟨Γ, hΓ, rfl⟩ := mem_image.1 hxy
        exact (hsp_struct Γ (List.mem_toFinset.1 hΓ)).1
      symm
      rw [← sum_subset hsub_im]
      · rw [sum_image hchOf_inj]
        refine sum_congr rfl fun Γ hΓ => ?_
        have hex : ∃ Γ' ∈ spList.toFinset, chordOf Γ' = chordOf Γ := ⟨Γ, hΓ, rfl⟩
        simp only [termOrd, dif_pos hex]
        have hEq : hex.choose = Γ := hchOf_inj hex.choose_spec.1 hΓ hex.choose_spec.2
        rw [hEq]
      · intro xy _ hnot
        have hnex : ¬ ∃ Γ ∈ spList.toFinset, chordOf Γ = xy := fun ⟨Γ, hΓ, hEq⟩ =>
          hnot (mem_image.2 ⟨Γ, hΓ, hEq⟩)
        dsimp only [termOrd]; rw [dif_neg hnex]
    rw [hcov_sum, hNMat_eq, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun xy hxy => ?_)
    have hxy_ch : xy ∈ chordPairs H X par := (mem_filter.1 hxy).1
    have htrx : treeRoot H X par xy.1 = i := (mem_filter.1 hxy).2.1
    have htry : treeRoot H X par xy.2 = j := (mem_filter.1 hxy).2.2
    obtain ⟨hxy_adj, hx_root, _⟩ := a7_unus_chordPair hxy_ch
    by_cases hU : Usable H X par J Y' xy ∧ Usable H X par J Y' (xy.2, xy.1)
    · -- Usable pair: Subcase B2 (killed) or Subcase B3 (surviving)
      simp only [pairBound, if_pos hU]
      obtain ⟨hExpErr, hNomErr⟩ := hUsableErr hA_ge hδ0 hdeg hpar hY' hY hu hxy_ch hU.1 hU.2
      simp only [htrx, htry] at hExpErr hNomErr
      let m := depth H X xy.1 + depth H X xy.2 + 1
      let termS10 := pe_ref_kappaR d (u i) * pe_ref_kappaR d (u j) * (-1 : ℝ) ^ m *
        Real.sqrt (varB (p i) * varB (p j)) * gArm H X par p xy.1 *
        kEdge p xy.1 xy.2 * gArm H X par p xy.2
      have hS10_bd : |termS10| ≤ C_0 * (gArm H X par p xy.1 * gArm H X par p xy.2) := by
        have hgx0 : 0 ≤ gArm H X par p xy.1 := prod_nonneg fun _ _ => Real.sqrt_nonneg _
        have hgy0 : 0 ≤ gArm H X par p xy.2 := prod_nonneg fun _ _ => Real.sqrt_nonneg _
        have hpx := pe_ref_occf_bounds hd ha hdeg hu Subset.rfl hU.1.1
        have hpy := pe_ref_occf_bounds hd ha hdeg hu Subset.rfl hU.1.2.1
        have hpi := pe_ref_occf_bounds hd ha hdeg hu Subset.rfl hiJ
        have hpj := pe_ref_occf_bounds hd ha hdeg hu Subset.rfl hjJ
        have hpm_lt := pe_ref_pmax_lt_one hd
        have hV_le1 : Real.sqrt (varB (p i) * varB (p j)) ≤ 1 := by
          refine (Real.sqrt_le_sqrt ?_).trans (by rw [Real.sqrt_one])
          rw [hp_eq i, hp_eq j]
          have hpm_pos := pe_ref_pmin_pos hd ha
          have h1n : 0 ≤ varB (SCGen.occf H act J i) :=
            mul_nonneg (hpm_pos.le.trans hpi.1) (by linarith only [hpi.2, hpm_lt])
          have h2n : 0 ≤ varB (SCGen.occf H act J j) :=
            mul_nonneg (hpm_pos.le.trans hpj.1) (by linarith only [hpj.2, hpm_lt])
          have h1 : varB (SCGen.occf H act J i) ≤ 1 := by
            have := mul_le_mul (hpi.2.trans hpm_lt.le)
              (show 1 - SCGen.occf H act J i ≤ 1 by linarith only [hpi.1, hpm_pos])
              (by linarith only [hpi.2, hpm_lt]) zero_le_one
            simpa [varB] using this
          have h2 : varB (SCGen.occf H act J j) ≤ 1 := by
            have := mul_le_mul (hpj.2.trans hpm_lt.le)
              (show 1 - SCGen.occf H act J j ≤ 1 by linarith only [hpj.1, hpm_pos])
              (by linarith only [hpj.2, hpm_lt]) zero_le_one
            simpa [varB] using this
          simpa using mul_le_mul h1 h2 h2n zero_le_one
        have hk_le : kEdge p xy.1 xy.2 ≤ pe_ref_pmax d / (1 - pe_ref_pmax d) := by
          unfold kEdge
          rw [hp_eq xy.1, hp_eq xy.2]
          have hpm0 := pe_ref_pmax_nonneg hd
          have hle_sq : SCGen.occf H act J xy.1 * SCGen.occf H act J xy.2 /
              ((1 - SCGen.occf H act J xy.1) * (1 - SCGen.occf H act J xy.2)) ≤
              (pe_ref_pmax d / (1 - pe_ref_pmax d)) ^ 2 := by
            rw [div_pow, sq, sq]
            refine div_le_div₀ (by positivity)
              (mul_le_mul hpx.2 hpy.2 (le_trans (pe_ref_pmin_pos hd ha).le hpy.1) hpm0)
              (mul_pos (by linarith) (by linarith))
              (mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith))
          exact (Real.sqrt_le_sqrt hle_sq).trans
            (by rw [Real.sqrt_sq (div_nonneg hpm0 (by linarith))])
        have hκ_le : |pe_ref_kappaR d (u i) * pe_ref_kappaR d (u j)| ≤ (1 / a + 1) ^ 2 := by
          rw [abs_mul, sq]
          exact mul_le_mul (pe_ref_abs_kappaR_le hd ha (hu.1 i hiY').1 (hu.1 i hiY').2)
            (pe_ref_abs_kappaR_le hd ha (hu.1 j hjY').1 (hu.1 j hjY').2) (abs_nonneg _) (by positivity)
        have hk_nn : 0 ≤ kEdge p xy.1 xy.2 := Real.sqrt_nonneg _
        have h_eq : |termS10| = |pe_ref_kappaR d (u i) * pe_ref_kappaR d (u j)| *
            (Real.sqrt (varB (p i) * varB (p j)) * kEdge p xy.1 xy.2) *
            (gArm H X par p xy.1 * gArm H X par p xy.2) := by
          dsimp only [termS10]
          rw [show pe_ref_kappaR d (u i) * pe_ref_kappaR d (u j) * (-1 : ℝ) ^ m *
              Real.sqrt (varB (p i) * varB (p j)) * gArm H X par p xy.1 *
              kEdge p xy.1 xy.2 * gArm H X par p xy.2 =
              (pe_ref_kappaR d (u i) * pe_ref_kappaR d (u j)) * (-1 : ℝ) ^ m *
              (Real.sqrt (varB (p i) * varB (p j)) * kEdge p xy.1 xy.2) *
              (gArm H X par p xy.1 * gArm H X par p xy.2) by ring,
            abs_mul, abs_mul, abs_mul,
            show |(-1 : ℝ) ^ m| = 1 by rw [abs_pow, abs_neg, abs_one, one_pow], mul_one,
            abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) hk_nn),
            abs_of_nonneg (mul_nonneg hgx0 hgy0)]
        rw [h_eq]
        have hmid : Real.sqrt (varB (p i) * varB (p j)) * kEdge p xy.1 xy.2 ≤
            pe_ref_pmax d / (1 - pe_ref_pmax d) := by
          calc Real.sqrt (varB (p i) * varB (p j)) * kEdge p xy.1 xy.2
              ≤ 1 * (pe_ref_pmax d / (1 - pe_ref_pmax d)) :=
                mul_le_mul hV_le1 hk_le hk_nn zero_le_one
            _ = pe_ref_pmax d / (1 - pe_ref_pmax d) := one_mul _
        have hfac : |pe_ref_kappaR d (u i) * pe_ref_kappaR d (u j)| *
            (Real.sqrt (varB (p i) * varB (p j)) * kEdge p xy.1 xy.2) ≤ C_0 :=
          mul_le_mul hκ_le hmid (mul_nonneg (Real.sqrt_nonneg _) hk_nn) (sq_nonneg _)
        exact mul_le_mul_of_nonneg_right hfac (mul_nonneg hgx0 hgy0)
      by_cases hex : ∃ Γ ∈ spList.toFinset, chordOf Γ = xy
      · -- Subcase B3 (surviving path Γ): apply (S10) + (S11)
        set Γ := hex.choose
        have hΓ_sp : Γ ∈ spList := List.mem_toFinset.1 hex.choose_spec.1
        have hΓ_op : Γ ∈ SCGen.opaths ord J i j := (List.mem_filter.1 hΓ_sp).1
        have hΓ_1 : nChords H X par i Γ = 1 := of_decide_eq_true (List.mem_filter.1 hΓ_sp).2
        have hΓ_ch : chordOf Γ = xy := hex.choose_spec.2
        obtain ⟨_, _, _, hlenΓ, r, hr, hxr, hyr, hch_r, harmx, harmy, hdep_r⟩ := hsp_struct Γ hΓ_sp
        rw [hΓ_ch] at hlenΓ hxr hyr hch_r harmx harmy hdep_r
        have hord_eq : termOrd xy = pe_ref_kappaR d (u i) * pe_ref_kappaR d (u j) *
            SCGen.varf (K := ℝ) H act J i * SCGen.opathW (K := ℝ) H act Γ := by
          dsimp only [termOrd]; rw [dif_pos hex]
        -- Express SCGen.varf * opathW in terms of termS10 * exp(∑ log ratios)
        let Lv := opVerts i Γ
        let pSeq : ℕ → ℝ := fun k => if hk : k ≤ Γ.length then p (Lv[k]'(by simp [Lv, opVerts]; omega)) else 1 / 2
        have hpSeq_rng : ∀ k ≤ Γ.length, 0 < pSeq k ∧ pSeq k < 1 := by
          intro k hk
          simp only [pSeq, dif_pos hk, hp_eq]
          have hmemJ : Lv[k]'(by simp [Lv, opVerts]; omega) ∈ J :=
            (pe_ref_opathsN_spec hord (J.card + 1) J i j Γ hiJ hΓ_op).2.2.1 _ (List.getElem_mem _)
          obtain ⟨h1, h2⟩ := pe_ref_occf_bounds hd ha hdeg hu Subset.rfl hmemJ
          exact ⟨lt_of_lt_of_le (pe_ref_pmin_pos hd ha) h1, lt_of_le_of_lt h2 (pe_ref_pmax_lt_one hd)⟩
        have hs10_eq := pe_ref_s10 Γ.length pSeq hpSeq_rng
        -- Identify ∏_{k < Γ.length} kFac (pSeq k) (pSeq (k + 1)) = gArm x * kEdge x y * gArm y
        have hprod_k : ∏ k ∈ range Γ.length, kFac (pSeq k) (pSeq (k + 1)) =
            gArm H X par p xy.1 * kEdge p xy.1 xy.2 * gArm H X par p xy.2 := by
          have hr_lt : r < Γ.length := hr
          have hsplit1 : range Γ.length = range r ∪ ({r} ∪ Ico (r + 1) Γ.length) := by
            ext t; simp only [mem_range, mem_union, mem_singleton, mem_Ico]; omega
          rw [hsplit1, prod_union (by rw [Finset.disjoint_left]; intro t ht h2; simp at ht h2; omega),
            prod_union (by rw [Finset.disjoint_left]; intro t ht h2; simp at ht h2; omega), prod_singleton]
          -- Middle factor k = r is kEdge p xy.1 xy.2
          have hmid : kFac (pSeq r) (pSeq (r + 1)) = kEdge p xy.1 xy.2 := by
            simp only [pSeq, dif_pos hr.le, dif_pos (show r + 1 ≤ Γ.length by omega)]
            change kFac (p (Lv[r]'(by simp [Lv, opVerts]; omega)))
              (p (Lv[r + 1]'(by simp [Lv, opVerts]; omega))) = kEdge p xy.1 xy.2
            rw [hxr, hyr]; rfl
          -- Left factor range r = gArm x (reversed index k ↦ r - 1 - k)
          have hleft : ∏ k ∈ range r, kFac (pSeq k) (pSeq (k + 1)) = gArm H X par p xy.1 := by
            unfold gArm
            rw [← hdep_r]
            refine prod_bij (fun k _ => r - 1 - k) (fun k hk => mem_range.2 (by rw [mem_range] at hk; omega))
              (fun k₁ hk₁ k₂ hk₂ heq => by rw [mem_range] at hk₁ hk₂; omega)
              (fun k hk => ⟨r - 1 - k, mem_range.2 (by rw [mem_range] at hk; omega), by rw [mem_range] at hk; omega⟩)
              (fun k hk => ?_)
            have hkr : k < r := mem_range.1 hk
            simp only [pSeq, dif_pos (show k ≤ Γ.length by omega), dif_pos (show k + 1 ≤ Γ.length by omega)]
            change kFac (p (Lv[k]'(by simp [Lv, opVerts]; omega)))
              (p (Lv[k + 1]'(by simp [Lv, opVerts]; omega))) =
              kEdge p (armAt H X par xy.1 (r - 1 - k)) (armAt H X par xy.1 (r - 1 - k + 1))
            rw [harmx k (by omega), harmx (k + 1) (by omega),
              show r - (k + 1) = r - 1 - k by omega, show r - k = r - 1 - k + 1 by omega]
            unfold kFac kEdge; congr 1; ring
          -- Right factor Ico (r + 1) Γ.length = gArm y (shifted index k ↦ k - (r + 1))
          have hright : ∏ k ∈ Ico (r + 1) Γ.length, kFac (pSeq k) (pSeq (k + 1)) = gArm H X par p xy.2 := by
            unfold gArm
            refine prod_bij (fun k _ => k - (r + 1))
              (fun k hk => mem_range.2 (by obtain ⟨h1, h2⟩ := mem_Ico.1 hk; omega))
              (fun k₁ hk₁ k₂ hk₂ heq => by obtain ⟨h1, _⟩ := mem_Ico.1 hk₁; obtain ⟨h2, _⟩ := mem_Ico.1 hk₂; omega)
              (fun k hk => ⟨r + 1 + k, mem_Ico.2 ⟨by omega, by rw [mem_range] at hk; omega⟩, by omega⟩)
              (fun k hk => ?_)
            obtain ⟨h1, h2⟩ := mem_Ico.1 hk
            simp only [pSeq, dif_pos (show k ≤ Γ.length by omega), dif_pos (show k + 1 ≤ Γ.length by omega)]
            change kFac (p (Lv[k]'(by simp [Lv, opVerts]; omega)))
              (p (Lv[k + 1]'(by simp [Lv, opVerts]; omega))) =
              kEdge p (armAt H X par xy.2 (k - (r + 1))) (armAt H X par xy.2 (k - (r + 1) + 1))
            have h1_a := harmy (k - (r + 1)) (by omega) (by simp [opVerts]; omega)
            have h2_a := harmy (k - (r + 1) + 1) (by omega) (by simp [opVerts]; omega)
            have he1 : r + 1 + (k - (r + 1)) = k := by omega
            have he2 : r + 1 + (k - (r + 1) + 1) = k + 1 := by omega
            simp only [he1] at h1_a; simp only [he2] at h2_a
            rw [h1_a, h2_a]; rfl
          rw [hleft, hmid, hright, ← mul_assoc]
        -- Identify opathW H act Γ = (-1)^m * ∏ k < m, occf Γ[k].1 Γ[k].2
        have hopathW_eq : SCGen.opathW (K := ℝ) H act Γ = (-1 : ℝ) ^ Γ.length *
            ∏ k ∈ range Γ.length,
              (if hk : k < Γ.length then SCGen.occf H act Γ[k].1 Γ[k].2 else 1) := by
          have hgen : ∀ L : List (Finset V × V),
              SCGen.opathW (K := ℝ) H act L = (-1 : ℝ) ^ L.length *
                ∏ k ∈ range L.length, (if hk : k < L.length then SCGen.occf H act L[k].1 L[k].2 else 1) := by
            intro L
            induction L with
            | nil => simp [SCGen.opathW]
            | cons q L ih =>
              unfold SCGen.opathW at ih ⊢
              rw [List.map_cons, List.prod_cons, ih]
              have hprod : ∏ k ∈ range (q :: L).length,
                  (if hk : k < (q :: L).length then SCGen.occf H act (q :: L)[k].1 (q :: L)[k].2 else 1) =
                  SCGen.occf H act q.1 q.2 * ∏ k ∈ range L.length,
                    (if hk : k < L.length then SCGen.occf H act L[k].1 L[k].2 else 1) := by
                conv_lhs => arg 1; rw [List.length_cons]
                rw [prod_range_succ', mul_comm]
                simp only [List.length_cons, Nat.zero_lt_succ, ↓reduceDIte, List.getElem_cons_zero,
                  Nat.succ_lt_succ_iff, List.getElem_cons_succ]
              rw [hprod, List.length_cons, pow_succ]
              ring
          exact hgen Γ
        -- Express each ratio occf Γ[k].1 Γ[k].2 / p_k^* = exp(log(...))
        let logSum : ℝ := ∑ k ∈ range Γ.length,
          if hk : k < Γ.length then
            Real.log (SCGen.occf H act Γ[k].1 Γ[k].2 /
              SCGen.occf H act (J.erase (Lv[k]'(by simp [Lv, opVerts]; omega))) Γ[k].2)
          else 0
        have hratio_prod : ∏ k ∈ range Γ.length,
            (if hk : k < Γ.length then SCGen.occf H act Γ[k].1 Γ[k].2 else 1) =
            (∏ k ∈ range Γ.length, (pSeq (k + 1) / (1 - pSeq k))) * Real.exp logSum := by
          rw [Real.exp_sum, ← prod_mul_distrib]
          refine prod_congr rfl fun k hk => ?_
          have hk' : k < Γ.length := mem_range.1 hk
          rw [dif_pos hk', dif_pos hk']
          obtain ⟨hvkJ, hvk1_in, hsubR2, hvk1_R2, _, hadj_k, _, _⟩ :=
            pe_ref_opaths_step_spec hdeg hord hiJ hΓ_op hk'
          have hp_lt1 : SCGen.occf H act J (Lv[k]'(by simp [Lv, opVerts]; omega)) < 1 :=
            lt_of_le_of_lt (pe_ref_occf_bounds hd ha hdeg hu Subset.rfl hvkJ).2 (pe_ref_pmax_lt_one hd)
          have herase := pe_ref_occf_erase_adj act hact0 hvkJ hadj_k hp_lt1
          have hvk1_eq : Γ[k].2 = Lv[k + 1]'(by simp [Lv, opVerts]; omega) := by simp [Lv, opVerts]
          have hpstar_eq : pSeq (k + 1) / (1 - pSeq k) =
              SCGen.occf H act (J.erase (Lv[k]'(by simp [Lv, opVerts]; omega))) Γ[k].2 := by
            simp only [pSeq, dif_pos (show k + 1 ≤ Γ.length by omega),
              dif_pos (show k ≤ Γ.length by omega), hp_eq]
            rw [← hvk1_eq, herase]
          have hp1_pos : 0 < SCGen.occf H act Γ[k].1 Γ[k].2 :=
            lt_of_lt_of_le (pe_ref_pmin_pos hd ha)
              (pe_ref_occf_bounds hd ha hdeg hu (hsubR2.trans (erase_subset _ _)) hvk1_in).1
          have hp2_pos : 0 < SCGen.occf H act (J.erase (Lv[k]'(by simp [Lv, opVerts]; omega))) Γ[k].2 :=
            lt_of_lt_of_le (pe_ref_pmin_pos hd ha)
              (pe_ref_occf_bounds hd ha hdeg hu (erase_subset _ _) hvk1_R2).1
          rw [hpstar_eq, Real.exp_log (div_pos hp1_pos hp2_pos), mul_div_cancel₀ _ hp2_pos.ne']
        have hvar_eq : SCGen.varf (K := ℝ) H act J i = varB (pSeq 0) := by
          unfold SCGen.varf varB
          simp [pSeq, hp_eq, Lv, opVerts]
        have hpSeq_0 : pSeq 0 = p i := by simp [pSeq, Lv, opVerts]
        have hpSeq_m : pSeq Γ.length = p j := by
          have hlast := (pe_ref_opathsN_spec hord (J.card + 1) J i j Γ hiJ hΓ_op).2.2.2.1
          have hgetL : Lv[Γ.length]'(by simp [Lv, opVerts]) = j := by
            rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by simp [opVerts]),
              Option.some.injEq] at hlast
            simpa [Lv, opVerts] using hlast
          simp [pSeq, hgetL]
        have htermOrd_eq : termOrd xy = termS10 * Real.exp logSum := by
          rw [hord_eq, hopathW_eq, hratio_prod, hvar_eq]
          have h1 : varB (pSeq 0) * ∏ k ∈ range Γ.length, (pSeq (k + 1) / (1 - pSeq k)) =
              Real.sqrt (varB (p i) * varB (p j)) *
                (gArm H X par p xy.1 * kEdge p xy.1 xy.2 * gArm H X par p xy.2) := by
            rw [hs10_eq, hpSeq_0, hpSeq_m, hprod_k]
          calc pe_ref_kappaR d (u i) * pe_ref_kappaR d (u j) * varB (pSeq 0) *
                ((-1 : ℝ) ^ Γ.length * ((∏ k ∈ range Γ.length, pSeq (k + 1) / (1 - pSeq k)) *
                  Real.exp logSum))
              = pe_ref_kappaR d (u i) * pe_ref_kappaR d (u j) * (-1 : ℝ) ^ m *
                (varB (pSeq 0) * ∏ k ∈ range Γ.length, pSeq (k + 1) / (1 - pSeq k)) *
                Real.exp logSum := by rw [hlenΓ]; ring
            _ = termS10 * Real.exp logSum := by rw [h1]; dsimp only [termS10]; ring
        have hlogSum_le : |logSum| ≤
            C_S11' * (alphaArm H X par δ Wstar xy.1 xy.2 + alphaArm H X par δ Wstar xy.2 xy.1) := by
          have h1 := hS11 δ hδ0 hδ L hLL V H X par hdeg hpar Y' Y hY' hY u hu ω ord hord
            i hiY' j hjY' hij Γ hΓ_op hiJ hΓ_1 r hr (by rw [hxr, hyr]; exact hch_r)
          rw [hxr, hyr] at h1
          have h2 : |logSum| ≤ ∑ k ∈ range Γ.length,
              if hk : k < Γ.length then
                |Real.log (SCGen.occf H act Γ[k].1 Γ[k].2 /
                  SCGen.occf H act (J.erase (Lv[k]'(by simp [Lv, opVerts]; omega))) Γ[k].2)|
              else 0 :=
            (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => by split_ifs <;> simp)
          exact h2.trans (h1.trans (mul_le_mul_of_nonneg_right hCS11'_ge
            (add_nonneg (alphaArm_nonneg ..) (alphaArm_nonneg ..))))
        have hdiff_s10 : |termOrd xy - termS10| ≤ C_0 * C_exp *
            (s9Term H X d par u p Wstar A δ xy + s9Term H X d par u p Wstar A δ (xy.2, xy.1)) := by
          rw [htermOrd_eq, show termS10 * Real.exp logSum - termS10 =
              termS10 * (Real.exp logSum - 1) by ring, abs_mul]
          have hexp_le : |Real.exp logSum - 1| ≤
              Real.exp (C_S11' * (alphaArm H X par δ Wstar xy.1 xy.2 +
                alphaArm H X par δ Wstar xy.2 xy.1)) - 1 :=
            (pe_ref_abs_exp_sub_one_le logSum).trans (sub_le_sub_right (Real.exp_le_exp.2 hlogSum_le) 1)
          calc |termS10| * |Real.exp logSum - 1|
              ≤ (C_0 * (gArm H X par p xy.1 * gArm H X par p xy.2)) *
                  (Real.exp (C_S11' * (alphaArm H X par δ Wstar xy.1 xy.2 +
                    alphaArm H X par δ Wstar xy.2 xy.1)) - 1) :=
                mul_le_mul hS10_bd hexp_le (abs_nonneg _)
                  (mul_nonneg hC0_nn (mul_nonneg (prod_nonneg fun _ _ => Real.sqrt_nonneg _)
                    (prod_nonneg fun _ _ => Real.sqrt_nonneg _)))
            _ = C_0 * (gArm H X par p xy.1 * gArm H X par p xy.2 *
                  (Real.exp (C_S11' * (alphaArm H X par δ Wstar xy.1 xy.2 +
                    alphaArm H X par δ Wstar xy.2 xy.1)) - 1)) := by ring
            _ ≤ C_0 * (C_exp * (s9Term H X d par u p Wstar A δ xy +
                  s9Term H X d par u p Wstar A δ (xy.2, xy.1))) :=
                mul_le_mul_of_nonneg_left hExpErr hC0_nn
            _ = C_0 * C_exp * (s9Term H X d par u p Wstar A δ xy +
                  s9Term H X d par u p Wstar A δ (xy.2, xy.1)) := by ring
        calc |termOrd xy - termNom xy|
            ≤ |termOrd xy - termS10| + |termS10 - termNom xy| := by
              simpa [sub_add_sub_cancel] using abs_add_le (termOrd xy - termS10) (termS10 - termNom xy)
          _ ≤ C_pair * (s9Term H X d par u p Wstar A δ xy +
                s9Term H X d par u p Wstar A δ (xy.2, xy.1)) := by
              dsimp only [C_pair]; linarith
      · -- Subcase B2 (killed candidate): 1 ≤ α_x + α_y, so |termS10| ≤ C_0 g_x g_y (e^{C'(α_x+α_y)} - 1)
        have hzero : termOrd xy = 0 := by dsimp only [termOrd]; rw [dif_neg hex]
        rw [hzero, zero_sub, abs_neg]
        have hkilled : ∀ Γ ∈ SCGen.opaths ord J i j, nChords H X par i Γ = 1 →
            ∀ (r : ℕ) (hr : r < Γ.length),
              ¬ ((opVerts i Γ)[r]'(by simp [opVerts]; omega) = xy.1 ∧
                 (opVerts i Γ)[r + 1]'(by simp [opVerts]; omega) = xy.2) := by
          intro Γ hΓ_op h1 r hr ⟨hxr, hyr⟩
          apply hex
          have hΓ_sp : Γ ∈ spList := List.mem_filter.2 ⟨hΓ_op, decide_eq_true h1⟩
          refine ⟨Γ, List.mem_toFinset.2 hΓ_sp, ?_⟩
          have hcp_len : (pe_ref_chordPos H X par i Γ).length = 1 := by
            rw [pe_ref_chordPos_length, h1]
          obtain ⟨r₀, hr₀⟩ := List.length_eq_one_iff.1 hcp_len
          have hrmem : r ∈ pe_ref_chordPos H X par i Γ :=
            pe_ref_mem_chordPos.2 ⟨hr, by rw [hxr, hyr]; exact (mem_filter.1 hxy_ch).2⟩
          rw [hr₀, List.mem_singleton] at hrmem
          subst hrmem
          simp [chordOf, hr₀, hr, hxr, hyr]
        have hα_ge1 := pe_ref_killed_candidate hpar hord hJD hxy_ch htrx htry hij hU.1 hU.2 hkilled δ
        have hexp_ge1 : 1 ≤ Real.exp (C_S11' * (alphaArm H X par δ Wstar xy.1 xy.2 +
            alphaArm H X par δ Wstar xy.2 xy.1)) - 1 := by
          have h1 : (1 : ℝ) ≤ C_S11' * (alphaArm H X par δ Wstar xy.1 xy.2 +
              alphaArm H X par δ Wstar xy.2 xy.1) := by nlinarith
          have h2 := Real.add_one_le_exp (C_S11' * (alphaArm H X par δ Wstar xy.1 xy.2 +
              alphaArm H X par δ Wstar xy.2 xy.1))
          linarith
        have hS10_err : |termS10| ≤ C_0 * C_exp *
            (s9Term H X d par u p Wstar A δ xy + s9Term H X d par u p Wstar A δ (xy.2, xy.1)) := by
          have hgx0 : 0 ≤ gArm H X par p xy.1 := prod_nonneg fun _ _ => Real.sqrt_nonneg _
          have hgy0 : 0 ≤ gArm H X par p xy.2 := prod_nonneg fun _ _ => Real.sqrt_nonneg _
          calc |termS10| ≤ C_0 * (gArm H X par p xy.1 * gArm H X par p xy.2) := hS10_bd
            _ ≤ C_0 * (gArm H X par p xy.1 * gArm H X par p xy.2 *
                  (Real.exp (C_S11' * (alphaArm H X par δ Wstar xy.1 xy.2 +
                    alphaArm H X par δ Wstar xy.2 xy.1)) - 1)) := by
                have := mul_le_mul_of_nonneg_left hexp_ge1 (mul_nonneg hgx0 hgy0)
                have := mul_le_mul_of_nonneg_left this hC0_nn
                linarith
            _ ≤ C_0 * (C_exp * (s9Term H X d par u p Wstar A δ xy +
                  s9Term H X d par u p Wstar A δ (xy.2, xy.1))) :=
                mul_le_mul_of_nonneg_left hExpErr hC0_nn
            _ = C_0 * C_exp * (s9Term H X d par u p Wstar A δ xy +
                  s9Term H X d par u p Wstar A δ (xy.2, xy.1)) := by ring
        calc |termNom xy| ≤ |termS10| + |termS10 - termNom xy| := by
              have : termNom xy = termS10 - (termS10 - termNom xy) := by ring
              calc |termNom xy| = |termS10 - (termS10 - termNom xy)| := by rw [← this]
                _ ≤ |termS10| + |termS10 - termNom xy| := abs_sub _ _
          _ ≤ C_pair * (s9Term H X d par u p Wstar A δ xy +
                s9Term H X d par u p Wstar A δ (xy.2, xy.1)) := by
              dsimp only [C_pair]; linarith
    · -- Subcase B1 (unusable): termOrd xy = 0, bound |termNom xy| by unusable weight
      simp only [pairBound, if_neg hU]
      have hnex : ¬ ∃ Γ ∈ spList.toFinset, chordOf Γ = xy := by
        rintro ⟨Γ, hΓ, rfl⟩
        have hs := hsp_struct Γ (List.mem_toFinset.1 hΓ)
        exact hU ⟨hs.2.1, hs.2.2.1⟩
      rw [show termOrd xy = 0 by dsimp only [termOrd]; rw [dif_neg hnex], zero_sub, abs_neg]
      have hdep := pe_ref_depth_adj_le hxy_adj hx_root
      have hdi0 : (0 : ℝ) ≤ (d : ℝ)⁻¹ := inv_nonneg.2 hd0.le
      have hdi1 : (d : ℝ)⁻¹ ≤ 1 := by rw [inv_le_one_iff₀]; right; linarith
      have hnom_abs : |termNom xy| = C_nom_fac * ((d : ℝ)⁻¹) ^ (depth H X xy.1 + depth H X xy.2 + 1) := by
        dsimp only [termNom]
        rw [abs_mul, abs_of_nonneg hCnom_fac_nn, abs_pow, abs_neg, abs_of_nonneg hdi0]
      rw [hnom_abs]
      refine mul_le_mul_of_nonneg_left ?_ hCnom_fac_nn
      by_cases hu1 : Usable H X par J Y' xy
      · have hu2 : ¬ Usable H X par J Y' (xy.2, xy.1) := fun h => hU ⟨hu1, h⟩
        rw [if_neg (not_not.2 hu1), if_pos hu2, zero_add]
        exact pow_le_pow_of_le_one hdi0 hdi1 (by omega)
      · rw [if_pos hu1]
        have hnn2 : 0 ≤ (if ¬ Usable H X par J Y' (xy.2, xy.1) then
            ((d : ℝ)⁻¹) ^ (2 * depth H X xy.2) else 0) := by split_ifs <;> positivity
        have hle1 : ((d : ℝ)⁻¹) ^ (depth H X xy.1 + depth H X xy.2 + 1) ≤
            ((d : ℝ)⁻¹) ^ (2 * depth H X xy.1) := pow_le_pow_of_le_one hdi0 hdi1 (by omega)
        linarith
  -- Sum over i ∈ Y', j ∈ Y'.erase i: disjoint union of CPij i j inside chordPairs!
  let validPairs := (chordPairs H X par).filter
    (fun xy => treeRoot H X par xy.1 ∈ Y' ∧ treeRoot H X par xy.2 ∈ Y' ∧
      treeRoot H X par xy.1 ≠ treeRoot H X par xy.2)
  have hsum_ij : ∑ i ∈ Y', ∑ j ∈ Y'.erase i, ∑ xy ∈ CPij i j, pairBound xy ≤
      ∑ xy ∈ validPairs, pairBound xy := by
    have h1 : ∀ i ∈ Y', ∑ j ∈ Y'.erase i, ∑ xy ∈ CPij i j, pairBound xy =
        ∑ xy ∈ (Y'.erase i).biUnion (CPij i), pairBound xy := fun i _ =>
      (sum_biUnion (fun j₁ _ j₂ _ hne => Finset.disjoint_left.2 fun xy h1 h2 =>
        hne ((mem_filter.1 h1).2.2.symm.trans (mem_filter.1 h2).2.2))).symm
    rw [sum_congr rfl h1]
    rw [← sum_biUnion (fun i₁ _ i₂ _ hne => Finset.disjoint_left.2 fun xy h1 h2 => by
      obtain ⟨_, _, h1'⟩ := mem_biUnion.1 h1
      obtain ⟨_, _, h2'⟩ := mem_biUnion.1 h2
      exact hne ((mem_filter.1 h1').2.1.symm.trans (mem_filter.1 h2').2.1))]
    refine sum_le_sum_of_subset_of_nonneg (fun xy hxy => ?_) (fun xy _ _ => hpair_nn xy)
    obtain ⟨i, hiY', hxy1⟩ := mem_biUnion.1 hxy
    obtain ⟨j, hjY'e, hxy2⟩ := mem_biUnion.1 hxy1
    obtain ⟨hch, h1, h2⟩ := mem_filter.1 hxy2
    exact mem_filter.2 ⟨hch, h1 ▸ hiY', h2 ▸ (mem_erase.1 hjY'e).2,
      by rw [h1, h2]; exact (mem_erase.1 hjY'e).1.symm⟩
  -- Swap bijection on validPairs: (x, y) ↦ (y, x)
  have hswap_mem : ∀ xy ∈ validPairs, (xy.2, xy.1) ∈ validPairs := by
    intro xy hxy
    obtain ⟨hch, h1, h2, hne⟩ := mem_filter.1 hxy
    have hch' : (xy.2, xy.1) ∈ chordPairs H X par := by
      rw [chordPairs, mem_filter] at hch ⊢
      exact ⟨mem_univ _, by rw [Sym2.eq_swap]; exact hch.2⟩
    exact mem_filter.2 ⟨hch', h2, h1, hne.symm⟩
  have hsum_valid : ∑ xy ∈ validPairs, pairBound xy ≤ C_tot * s9Lhs H X d par u Y' Y D A δ ω := by
    have hpt_le : ∀ xy ∈ validPairs, pairBound xy ≤
        max C_nom_fac C_pair *
          ((if Usable H X par J Y' xy then s9Term H X d par u p Wstar A δ xy
            else ((d : ℝ)⁻¹) ^ (2 * depth H X xy.1)) +
           (if Usable H X par J Y' (xy.2, xy.1) then s9Term H X d par u p Wstar A δ (xy.2, xy.1)
            else ((d : ℝ)⁻¹) ^ (2 * depth H X xy.2))) := by
      intro xy _
      dsimp only [pairBound]
      have hM_nn : 0 ≤ max C_nom_fac C_pair := le_trans hCnom_fac_nn (le_max_left _ _)
      have hs1 := s9Term_nonneg H X d par u p Wstar hA_nn δ xy
      have hs2 := s9Term_nonneg H X d par u p Wstar hA_nn δ (xy.2, xy.1)
      have hd1 : 0 ≤ ((d : ℝ)⁻¹) ^ (2 * depth H X xy.1) := by positivity
      have hd2 : 0 ≤ ((d : ℝ)⁻¹) ^ (2 * depth H X xy.2) := by positivity
      have hle1 : C_nom_fac ≤ max C_nom_fac C_pair := le_max_left _ _
      have hle2 : C_pair ≤ max C_nom_fac C_pair := le_max_right _ _
      by_cases h1 : Usable H X par J Y' xy <;> by_cases h2 : Usable H X par J Y' (xy.2, xy.1)
      · rw [if_pos ⟨h1, h2⟩, if_pos h1, if_pos h2]
        exact mul_le_mul_of_nonneg_right hle2 (add_nonneg hs1 hs2)
      · rw [if_neg (fun h => h2 h.2), if_neg (not_not.2 h1), if_pos h2, if_pos h1, if_neg h2, zero_add]
        exact mul_le_mul hle1 (le_add_of_nonneg_left hs1) hd2 hM_nn
      · rw [if_neg (fun h => h1 h.1), if_pos h1, if_neg (not_not.2 h2), if_neg h1, if_pos h2, add_zero]
        exact mul_le_mul hle1 (le_add_of_nonneg_right hs2) hd1 hM_nn
      · rw [if_neg (fun h => h1 h.1), if_pos h1, if_pos h2, if_neg h1, if_neg h2]
        exact mul_le_mul_of_nonneg_right hle1 (add_nonneg hd1 hd2)
    let fOne : V × V → ℝ := fun xy =>
      if Usable H X par J Y' xy then s9Term H X d par u p Wstar A δ xy
      else ((d : ℝ)⁻¹) ^ (2 * depth H X xy.1)
    have hfOne_nn : ∀ xy, 0 ≤ fOne xy := fun xy => by
      dsimp only [fOne]; split_ifs
      · exact s9Term_nonneg _ _ _ _ _ _ _ hA_nn _ _
      · positivity
    have hswap_sum : ∑ xy ∈ validPairs, fOne (xy.2, xy.1) = ∑ xy ∈ validPairs, fOne xy :=
      sum_bij (fun xy _ => (xy.2, xy.1)) hswap_mem
        (fun a _ b _ h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
        (fun xy hxy => ⟨(xy.2, xy.1), hswap_mem xy hxy, rfl⟩) (fun _ _ => rfl)
    have hfOne_le_s9 : ∑ xy ∈ validPairs, fOne xy ≤ s9Lhs H X d par u Y' Y D A δ ω := by
      have hsplit : ∑ xy ∈ validPairs, fOne xy =
          ∑ xy ∈ validPairs.filter (Usable H X par J Y'), s9Term H X d par u p Wstar A δ xy +
          ∑ xy ∈ validPairs.filter (fun xy => ¬ Usable H X par J Y' xy),
            ((d : ℝ)⁻¹) ^ (2 * depth H X xy.1) := by
        rw [← sum_filter_add_sum_filter_not validPairs (Usable H X par J Y') fOne]
        congr 1
        · exact sum_congr rfl fun xy hxy => by simp [fOne, (mem_filter.1 hxy).2]
        · exact sum_congr rfl fun xy hxy => by simp [fOne, (mem_filter.1 hxy).2]
      rw [hsplit]
      unfold s9Lhs
      refine add_le_add ?_ ?_
      · exact sum_le_sum_of_subset_of_nonneg (fun xy hxy =>
          mem_filter.2 ⟨(mem_filter.1 (mem_filter.1 hxy).1).1, (mem_filter.1 hxy).2⟩)
          (fun xy _ _ => s9Term_nonneg _ _ _ _ _ _ _ hA_nn _ _)
      · exact sum_le_sum_of_subset_of_nonneg (fun xy hxy => by
          obtain ⟨hv, hnu⟩ := mem_filter.1 hxy
          obtain ⟨hch, htr1, _, _⟩ := mem_filter.1 hv
          exact mem_filter.2 ⟨hch, hnu, fun h => (mem_sdiff.1 h).2 htr1⟩)
          (fun _ _ _ => by positivity)
    calc ∑ xy ∈ validPairs, pairBound xy
        ≤ ∑ xy ∈ validPairs, max C_nom_fac C_pair * (fOne xy + fOne (xy.2, xy.1)) :=
          sum_le_sum hpt_le
      _ = max C_nom_fac C_pair * (∑ xy ∈ validPairs, fOne xy + ∑ xy ∈ validPairs, fOne (xy.2, xy.1)) := by
          rw [← mul_sum, sum_add_distrib]
      _ = C_tot * ∑ xy ∈ validPairs, fOne xy := by rw [hswap_sum]; dsimp only [C_tot]; ring
      _ ≤ C_tot * s9Lhs H X d par u Y' Y D A δ ω :=
          mul_le_mul_of_nonneg_left hfOne_le_s9 (by positivity)
  have hs9_le_budget : s9Lhs H X d par u Y' Y D A δ ω ≤
      peBudget H X d par u Y' Y D A δ 1 ω := by
    unfold peBudget
    have hnn : 0 ≤ ∑ t ∈ Icc 1 (Fintype.card V), Real.exp (-(1 * (t : ℝ))) * crowdW H X d par t := by
      refine sum_nonneg fun t _ => mul_nonneg (Real.exp_pos _).le ?_
      unfold crowdW; exact sum_nonneg fun e _ => by split_ifs <;> positivity
    linarith
  calc ∑ i ∈ Y', ∑ j ∈ Y'.erase i,
        ‖covSingle H X d par (actLab X d u Y' (cl u)) ord J (cl u) i j -
          (NMat H X d par i j : ℂ)‖
      ≤ ∑ i ∈ Y', ∑ j ∈ Y'.erase i, ∑ xy ∈ CPij i j, pairBound xy :=
        sum_le_sum fun i hi => sum_le_sum fun j hj => hij_bound i hi j hj
    _ ≤ ∑ xy ∈ validPairs, pairBound xy := hsum_ij
    _ ≤ C_tot * s9Lhs H X d par u Y' Y D A δ ω := hsum_valid
    _ ≤ C_tot * peBudget H X d par u Y' Y D A δ 1 ω :=
        mul_le_mul_of_nonneg_left hs9_le_budget (by positivity)

end single

/-! ## Section 6: Multiple-crossing reference error (`PEMultiStmt d`) -/

section multi

/-- Ordered-deletion occupancy tree from `(T, v)` with `(ord T v).length ≤ d` is a hard-core
descent tree (`SCAng.IsHCDescent`) at discount `0` (`proof/sparse.md:228–232`). -/
private lemma pe_ref_op_isHCDescent {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {d : ℕ} (hd : 2 ≤ d)
    (hdeg : ∀ v, H.degree v ≤ d + 1) {b : V → ℝ}
    (hb0 : ∀ v, 0 ≤ b v) (hb1 : ∀ v, b v ≤ lamc d)
    {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder H ord)
    (T : Finset V) {v : V} (hv : v ∈ T) (hroot : (ord T v).length ≤ d) :
    SCAng.IsHCDescent d (pe_ref_pmax d) (SCGen.opAct b ord T v) (fun _ => 0)
      (fun γ => 1 - SCGen.opZ H b ord T v γ) where
  lam_nonneg γ := by
    unfold SCGen.opAct; split
    · exact hb0 _
    · exact le_rfl
  lam_le γ := by
    unfold SCGen.opAct; split
    · exact hb1 _
    · exact (lamc_pos hd).le
  t_nonneg _ := le_rfl
  child_nonneg γ i := by
    unfold SCGen.opZ; split
    · rename_i p' _; linarith [(SCGen.vacf_bounds (G := H) hb0 hb1 p'.1 p'.2).2]
    · norm_num
  child_le γ i := by
    unfold SCGen.opZ; split
    · rename_i p' _
      have hlo := (SCGen.vacf_bounds (G := H) hb0 hb1 p'.1 p'.2).1
      have hlpos := lamc_pos hd
      unfold pe_ref_pmax
      have h1 : 1 - 1 / (1 + lamc d) = lamc d / (1 + lamc d) := by
        field_simp [(show (0 : ℝ) < 1 + lamc d by linarith).ne']; ring
      linarith
    · rw [sub_self]; exact pe_ref_pmax_nonneg hd
  recur γ := by
    have hopZ_pos : ∀ τ : List (Fin d), 0 < SCGen.opZ H b ord T v τ := fun τ => by
      unfold SCGen.opZ; split
      · rename_i p' _
        have hlo := (SCGen.vacf_bounds (G := H) hb0 hb1 p'.1 p'.2).1
        have hlpos := lamc_pos hd
        exact lt_of_lt_of_le (div_pos one_pos (by linarith)) hlo
      · exact one_pos
    have hact_nn : 0 ≤ SCGen.opAct b ord T v γ := by
      unfold SCGen.opAct; split
      · exact hb0 _
      · exact le_rfl
    have hrec := SCGen.opZ_recur b hb0 hord T hv γ (SCGen.opState_len_le hord hdeg T v hroot γ)
    set Z := SCGen.opZ H b ord T v γ
    set lam := SCGen.opAct b ord T v γ
    set P := ∏ k : Fin d, SCGen.opZ H b ord T v (γ ++ [k])
    have hZ_pos : 0 < Z := hopZ_pos γ
    have hP_pos : 0 < P := prod_pos fun k _ => hopZ_pos (γ ++ [k])
    have hden1 : 0 < 1 + lam * P := by nlinarith
    have hden2 : 0 < P⁻¹ + lam := add_pos_of_pos_of_nonneg (inv_pos.2 hP_pos) hact_nn
    have hZ_eq : Z = (1 + lam * P)⁻¹ := by
      have : (1 / Z)⁻¹ = (1 + lam * P)⁻¹ := congrArg Inv.inv hrec
      simpa [one_div] using this
    unfold parentOcc
    simp only [neg_zero, Real.exp_zero, mul_one, sub_sub_cancel]
    rw [prod_inv_distrib]
    change 1 - Z = lam / (P⁻¹ + lam)
    rw [hZ_eq]
    field_simp [hP_pos.ne', hden1.ne', hden2.ne']
    ring

/-- Telescoping product of occupancies along a word equals `√(p_[] p_γ) · d^{-|γ|} · pathW (hcW)`
(`proof/sparse.md:228–232`). -/
private lemma pe_ref_hcW_path_prod {d : ℕ} (hd : 2 ≤ d) (occ : List (Fin d) → ℝ)
    (h0 : ∀ γ, 0 ≤ occ γ) (γ : List (Fin d)) :
    ∏ k ∈ range (γ.length + 1), occ (γ.take k) =
      Real.sqrt (occ [] * occ γ) * ((d : ℝ)⁻¹) ^ γ.length *
        SCAng.pathW (SCAng.hcW d (fun _ => 0) occ) γ := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  induction γ generalizing occ with
  | nil =>
    simp [Real.sqrt_mul_self (h0 [])]
  | cons i δ ih =>
    have hsh_hcW : SCAng.shift (SCAng.hcW d (fun _ => 0) occ) i =
        SCAng.hcW d (fun _ => 0) (SCAng.shift occ i) := by
      funext τ j; rfl
    have hih := ih (SCAng.shift occ i) (fun τ => h0 (i :: τ))
    have hlhs : ∏ k ∈ range ((i :: δ).length + 1), occ ((i :: δ).take k) =
        occ [] * ∏ k ∈ range (δ.length + 1), SCAng.shift occ i (δ.take k) := by
      rw [List.length_cons, prod_range_succ', mul_comm]
      rfl
    have hsq : Real.sqrt (occ [] * occ (i :: δ)) * Real.sqrt (occ [] * occ [i]) =
        occ [] * Real.sqrt (occ [i] * occ (i :: δ)) := by
      rw [← Real.sqrt_mul (mul_nonneg (h0 []) (h0 (i :: δ))),
        show occ [] * occ (i :: δ) * (occ [] * occ [i]) =
          (occ [] * occ []) * (occ [i] * occ (i :: δ)) by ring,
        Real.sqrt_mul (mul_nonneg (h0 []) (h0 [])), Real.sqrt_mul_self (h0 [])]
    rw [hlhs, hih, List.length_cons, SCAng.pathW_cons, hsh_hcW, SCAng.hcW]
    simp only [mul_zero, Real.exp_zero, one_mul, List.nil_append, SCAng.shift_apply]
    rw [pow_succ]
    calc occ [] * (Real.sqrt (occ [i] * occ (i :: δ)) * ((d : ℝ)⁻¹) ^ δ.length *
            SCAng.pathW (SCAng.hcW d (fun _ => 0) (SCAng.shift occ i)) δ)
        = (occ [] * Real.sqrt (occ [i] * occ (i :: δ))) * ((d : ℝ)⁻¹) ^ δ.length *
            SCAng.pathW (SCAng.hcW d (fun _ => 0) (SCAng.shift occ i)) δ := by ring
      _ = (Real.sqrt (occ [] * occ (i :: δ)) * Real.sqrt (occ [] * occ [i])) *
            ((d : ℝ)⁻¹) ^ δ.length *
            SCAng.pathW (SCAng.hcW d (fun _ => 0) (SCAng.shift occ i)) δ := by rw [← hsq]
      _ = Real.sqrt (occ [] * occ (i :: δ)) * (((d : ℝ)⁻¹) ^ δ.length * ((d : ℝ)⁻¹ * (d : ℝ))) *
            Real.sqrt (occ [] * occ [i]) *
            SCAng.pathW (SCAng.hcW d (fun _ => 0) (SCAng.shift occ i)) δ := by
          rw [inv_mul_cancel₀ hd0.ne', mul_one]; ring
      _ = _ := by ring

private lemma pe_ref_hcW_path_prod_le {d : ℕ} (hd : 2 ≤ d) (occ : List (Fin d) → ℝ)
    (h0 : ∀ γ, 0 ≤ occ γ) (h1 : ∀ γ, occ γ ≤ 1) (γ : List (Fin d)) :
    ∏ k ∈ range (γ.length + 1), occ (γ.take k) ≤
      ((d : ℝ)⁻¹) ^ γ.length * SCAng.pathW (SCAng.hcW d (fun _ => 0) occ) γ := by
  rw [pe_ref_hcW_path_prod hd occ h0 γ]
  have hsq : Real.sqrt (occ [] * occ γ) ≤ 1 := by
    have hmul : occ [] * occ γ ≤ 1 := by
      calc occ [] * occ γ ≤ 1 * 1 := mul_le_mul (h1 []) (h1 γ) (h0 γ) zero_le_one
        _ = 1 := one_mul 1
    exact (Real.sqrt_le_sqrt hmul).trans (by rw [Real.sqrt_one])
  have hnn : 0 ≤ ((d : ℝ)⁻¹) ^ γ.length * SCAng.pathW (SCAng.hcW d (fun _ => 0) occ) γ :=
    mul_nonneg (pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg d)) _)
      (SCAng.pathW_nonneg (fun _ _ => SCAng.hcW_nonneg ..) γ)
  calc Real.sqrt (occ [] * occ γ) * ((d : ℝ)⁻¹) ^ γ.length *
        SCAng.pathW (SCAng.hcW d (fun _ => 0) occ) γ
      = Real.sqrt (occ [] * occ γ) *
          (((d : ℝ)⁻¹) ^ γ.length * SCAng.pathW (SCAng.hcW d (fun _ => 0) occ) γ) := by ring
    _ ≤ 1 * (((d : ℝ)⁻¹) ^ γ.length * SCAng.pathW (SCAng.hcW d (fun _ => 0) occ) γ) :=
        mul_le_mul_of_nonneg_right hsq hnn
    _ = _ := one_mul _

/-- All words of exact length `m` over `Fin d`. -/
private def pe_ref_wordsOfLen (d m : ℕ) : Finset (List (Fin d)) :=
  (univ : Finset (Fin m → Fin d)).image List.ofFn

private lemma pe_ref_mem_wordsOfLen {d m : ℕ} {γ : List (Fin d)} :
    γ ∈ pe_ref_wordsOfLen d m ↔ γ.length = m := by
  constructor
  · intro h
    obtain ⟨f, _, rfl⟩ := mem_image.1 h
    exact List.length_ofFn
  · intro hlen
    refine mem_image.2 ⟨fun i => γ[i.1]'(by omega), mem_univ _, ?_⟩
    refine List.ext_getElem (by simp [hlen]) fun k hk1 hk2 => by simp

private lemma pe_ref_wordsOfLen_prefixFree (d m : ℕ) :
    SCAng.PrefixFree (pe_ref_wordsOfLen d m) := by
  intro a ha b hb hpre
  exact hpre.eq_of_length ((pe_ref_mem_wordsOfLen.1 ha).trans (pe_ref_mem_wordsOfLen.1 hb).symm)

/-! ### Deterministic state tracking and middle-word extraction -/

/-- Follow a list of target vertices deterministically through `SCGen.kids`. -/
private def pe_ref_followVerts {V : Type*} [DecidableEq V] (ord : Finset V → V → List V) :
    Finset V × V → List V → Option (Finset V × V)
  | p, [] => some p
  | p, u :: rest =>
    match (SCGen.kids (p.1.erase p.2) (ord p.1 p.2)).find? (fun q => q.2 == u) with
    | none => none
    | some q => pe_ref_followVerts ord q rest

private lemma pe_ref_kids_find_eq {V : Type*} [DecidableEq V] {R : Finset V} {l : List V}
    (hnd : l.Nodup) {p : Finset V × V} (hp : p ∈ SCGen.kids R l) :
    (SCGen.kids R l).find? (fun q => q.2 == p.2) = some p := by
  induction l generalizing R with
  | nil => simp [SCGen.kids] at hp
  | cons a l ih =>
    simp only [SCGen.kids, List.mem_cons] at hp
    rcases hp with rfl | hp
    · simp [SCGen.kids]
    · have hpa : p.2 ≠ a := by
        intro heq
        have hmem_l : p.2 ∈ l := (SCGen.mem_kids hp).2
        exact (List.nodup_cons.1 hnd).1 (heq ▸ hmem_l)
      simp only [SCGen.kids, List.find?_cons, beq_eq_false_iff_ne.2 hpa.symm]
      exact ih (List.nodup_cons.1 hnd).2 hp

private lemma pe_ref_followVerts_opathsN {V : Type*} [DecidableEq V] {H : SimpleGraph V}
    {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder H ord) :
    ∀ (n : ℕ) (T : Finset V) (i j : V) (Γ : List (Finset V × V)),
      Γ ∈ SCGen.opathsN ord n T i j →
      ∀ (k : ℕ) (hk : k ≤ Γ.length),
        pe_ref_followVerts ord (T, i) ((Γ.take k).map Prod.snd) =
          some (if h0 : k = 0 then (T, i) else Γ[k - 1]'(by omega)) := by
  intro n
  induction n with
  | zero => intro _ _ _ _ h; simp [SCGen.opathsN] at h
  | succ n ih =>
    intro T i j Γ hΓ k hk
    cases k with
    | zero => simp [pe_ref_followVerts]
    | succ k' =>
      by_cases hij : i = j
      · rw [SCGen.opathsN, if_pos hij, List.mem_singleton] at hΓ
        subst hΓ; simp at hk
      · rw [SCGen.opathsN, if_neg hij, List.mem_flatMap] at hΓ
        obtain ⟨q, hq_kids, hrest⟩ := hΓ
        obtain ⟨Γ', hΓ'_op, rfl⟩ := List.mem_map.1 hrest
        simp only [List.take_succ_cons, List.map_cons, pe_ref_followVerts,
          pe_ref_kids_find_eq (hord T i).1 hq_kids]
        have hih := ih q.1 q.2 j Γ' hΓ'_op k' (by simpa using hk)
        rw [hih]
        cases k' with
        | zero => simp
        | succ k'' => simp

private lemma pe_ref_opathsN_step_kids {V : Type*} [DecidableEq V] {H : SimpleGraph V}
    {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder H ord) :
    ∀ (n : ℕ) (T : Finset V) (i j : V) (Γ : List (Finset V × V)),
      Γ ∈ SCGen.opathsN ord n T i j →
      ∀ (k : ℕ) (hk : k < Γ.length),
        let prev := if h0 : k = 0 then (T, i) else Γ[k - 1]'(by omega)
        Γ[k]'hk ∈ SCGen.kids (prev.1.erase prev.2) (ord prev.1 prev.2) := by
  intro n
  induction n with
  | zero => intro _ _ _ _ h; simp [SCGen.opathsN] at h
  | succ n ih =>
    intro T i j Γ hΓ k hk
    by_cases hij : i = j
    · rw [SCGen.opathsN, if_pos hij, List.mem_singleton] at hΓ; subst hΓ; simp at hk
    · rw [SCGen.opathsN, if_neg hij, List.mem_flatMap] at hΓ
      obtain ⟨q, hq_kids, hrest⟩ := hΓ
      obtain ⟨Γ', hΓ'_op, rfl⟩ := List.mem_map.1 hrest
      cases k with
      | zero => simpa using hq_kids
      | succ k' =>
        have hih := ih q.1 q.2 j Γ' hΓ'_op k' (by simpa using hk)
        cases k' with
        | zero => simpa using hih
        | succ k'' => simpa using hih

private lemma pe_ref_kids_len_le {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V}
    [DecidableRel H.Adj] {d : ℕ} (hdeg : ∀ v, H.degree v ≤ d + 1)
    {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder H ord)
    {p₀ p₁ : Finset V × V} (hmem : p₁ ∈ SCGen.kids (p₀.1.erase p₀.2) (ord p₀.1 p₀.2)) :
    (ord p₁.1 p₁.2).length ≤ d := by
  obtain ⟨hsub, hord_mem⟩ := SCGen.mem_kids hmem
  have hadj : H.Adj p₀.2 p₁.2 := (((hord p₀.1 p₀.2).2 p₁.2).1 hord_mem).2.2
  have hp0_not : p₀.2 ∉ p₁.1 := fun h => (mem_erase.1 (hsub h)).1 rfl
  rw [← List.toFinset_card_of_nodup (hord p₁.1 p₁.2).1]
  have hs : (ord p₁.1 p₁.2).toFinset ⊆ (H.neighborFinset p₁.2).erase p₀.2 := by
    intro w hw
    rw [List.mem_toFinset, (hord p₁.1 p₁.2).2 w] at hw
    exact mem_erase.2 ⟨fun h => hp0_not (h ▸ hw.1), (H.mem_neighborFinset _ _).2 hw.2.2⟩
  have hc := card_le_card hs
  rw [card_erase_of_mem ((H.mem_neighborFinset _ _).2 hadj.symm),
    H.card_neighborFinset_eq_degree] at hc
  have := hdeg p₁.2
  omega

private lemma pe_ref_kids_root_mem {V : Type*} [DecidableEq V] {H : SimpleGraph V}
    {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder H ord)
    {p₀ p₁ : Finset V × V} (hmem : p₁ ∈ SCGen.kids (p₀.1.erase p₀.2) (ord p₀.1 p₀.2)) :
    p₁.2 ∈ p₁.1 :=
  SCGen.kids_root_mem (fun x hx => by
    have := ((hord p₀.1 p₀.2).2 x).1 hx; exact mem_erase.2 ⟨this.2.1, this.1⟩) (hord p₀.1 p₀.2).1 hmem

private lemma pe_ref_step_chain_to_word {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V}
    [DecidableRel H.Adj] {d : ℕ} (hdeg : ∀ v, H.degree v ≤ d + 1)
    {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder H ord) :
    ∀ (Δ : List (Finset V × V)) (p₁ : Finset V × V),
      p₁.2 ∈ p₁.1 → (ord p₁.1 p₁.2).length ≤ d →
      (∀ (s : ℕ) (hs : s < Δ.length),
        let prev := if h0 : s = 0 then p₁ else Δ[s - 1]'(by omega)
        Δ[s]'hs ∈ SCGen.kids (prev.1.erase prev.2) (ord prev.1 prev.2)) →
      ∃ γ ∈ pe_ref_wordsOfLen d Δ.length,
        SCGen.opState ord p₁ γ = some (if h0 : Δ.length = 0 then p₁ else Δ[Δ.length - 1]'(by omega)) ∧
        (∀ (s : ℕ) (hs : s ≤ Δ.length),
          SCGen.opState ord p₁ (γ.take s) = some (if h0 : s = 0 then p₁ else Δ[s - 1]'(by omega))) ∧
        pe_ref_opTrace ord p₁ γ = p₁.2 :: Δ.map Prod.snd := by
  intro Δ
  induction Δ with
  | nil =>
    intro p₁ _ _ _
    refine ⟨[], pe_ref_mem_wordsOfLen.2 rfl, rfl, ?_, rfl⟩
    intro s hs; simp at hs; subst hs; rfl
  | cons p₂ Δ' ih =>
    intro p₁ hp₁ hlen₁ hsteps
    have hp₂_kids : p₂ ∈ SCGen.kids (p₁.1.erase p₁.2) (ord p₁.1 p₁.2) := by
      have h0 := hsteps 0 (by simp)
      simpa only [↓reduceDIte, List.getElem_cons_zero] using h0
    obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem hp₂_kids
    have hidx_d : idx < d := by rw [SCGen.length_kids] at hidx_lt; omega
    let k : Fin d := ⟨idx, hidx_d⟩
    have hget_k : (SCGen.kids (p₁.1.erase p₁.2) (ord p₁.1 p₁.2))[(k : ℕ)]? = some p₂ := by
      rw [List.getElem?_eq_getElem hidx_lt]; exact congrArg some hidx_eq
    have hp₂_mem : p₂.2 ∈ p₂.1 := pe_ref_kids_root_mem hord hp₂_kids
    have hp₂_len : (ord p₂.1 p₂.2).length ≤ d := pe_ref_kids_len_le hdeg hord hp₂_kids
    have hsteps' : ∀ (s : ℕ) (hs : s < Δ'.length),
        let prev := if h0 : s = 0 then p₂ else Δ'[s - 1]'(by omega)
        Δ'[s]'hs ∈ SCGen.kids (prev.1.erase prev.2) (ord prev.1 prev.2) := by
      intro s hs
      have h := hsteps (s + 1) (by simp; omega)
      cases s with
      | zero => simpa using h
      | succ s' => simpa using h
    obtain ⟨γ', hγ'_mem, hγ'_end, hγ'_pre, hγ'_tr⟩ := ih p₂ hp₂_mem hp₂_len hsteps'
    have hγ'_len : γ'.length = Δ'.length := pe_ref_mem_wordsOfLen.1 hγ'_mem
    refine ⟨k :: γ', pe_ref_mem_wordsOfLen.2 (by simp [hγ'_len]), ?_, ?_, ?_⟩
    · simp only [SCGen.opState, hget_k, List.length_cons, Nat.add_eq_zero_iff, one_ne_zero,
        and_false, ↓reduceDIte, Nat.add_sub_cancel]
      rw [hγ'_end]
      cases Δ' with
      | nil => simp
      | cons a l => simp
    · intro s hs
      cases s with
      | zero => simp [SCGen.opState]
      | succ s' =>
        simp only [List.take_succ_cons, SCGen.opState, hget_k]
        rw [hγ'_pre s' (by simp at hs; omega)]
        cases s' with
        | zero => simp
        | succ s'' => simp
    · simp [pe_ref_opTrace, hget_k, hγ'_tr]

/-! ### Middle matrix `M_t` and `(S14)` L² operator-norm bound -/

/-- Deterministic state at `x` obtained by walking down its BFS arm from `treeRoot x` in `J`. -/
private def pe_ref_initState {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) (X : Finset V) (par : V → Option V)
    (ord : Finset V → V → List V) (J : Finset V) (x : V) : Option (Finset V × V) :=
  let r := depth H X x
  pe_ref_followVerts ord (J, treeRoot H X par x)
    ((List.range r).map (fun s => armAt H X par x (r - 1 - s)))

open Classical in
/-- Middle-portion transition matrix `M_t(x, y)` for `t ≥ 1` (`proof/sparse.md:228–232`). -/
private def pe_ref_midMat {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (X : Finset V) (d : ℕ) (par : V → Option V)
    (act : V → ℝ) (ord : Finset V → V → List V) (J : Finset V) (t : ℕ) (x y : V) : ℝ :=
  if _ : 1 ≤ t ∧ x ∈ J ∧ Rooted H X x then
    match pe_ref_initState H X par ord J x with
    | none => 0
    | some p₀ =>
      if _ : p₀.1 ⊆ J ∧ p₀.2 = x ∧ x ∈ p₀.1 then
        ∑ p₁ ∈ (SCGen.kids (p₀.1.erase x) (ord p₀.1 x)).toFinset,
          ∑ γ ∈ (pe_ref_wordsOfLen d (t - 1)).filter
              (fun γ => (SCGen.opState ord p₁ γ).map Prod.snd = some y),
            ∏ s ∈ range t, (1 - SCGen.opZ H act ord p₁.1 p₁.2 (γ.take s))
      else 0
  else 0

private lemma pe_ref_midMat_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {X : Finset V} {d : ℕ} {par : V → Option V}
    {act : V → ℝ} (hb0 : ∀ v, 0 ≤ act v) (hb1 : ∀ v, act v ≤ lamc d)
    (ord : Finset V → V → List V) (J : Finset V) (t : ℕ) (x y : V) :
    0 ≤ pe_ref_midMat H X d par act ord J t x y := by
  classical
  unfold pe_ref_midMat
  split_ifs
  · cases pe_ref_initState H X par ord J x with
    | none => exact le_rfl
    | some p₀ =>
      dsimp only
      split_ifs
      · refine sum_nonneg fun p₁ _ => sum_nonneg fun γ _ => prod_nonneg fun s _ => ?_
        unfold SCGen.opZ; split
        · rename_i p' _; linarith [(SCGen.vacf_bounds (G := H) hb0 hb1 p'.1 p'.2).2]
        · norm_num
      · exact le_rfl
  · exact le_rfl

/-- **(S14)** quadratic-form bound `⟨f, M_t f⟩ ≤ C_M e^{-c_* t} ‖f‖₂²` (`proof/sparse.md:228–232`). -/
private lemma pe_ref_s14_quad {d : ℕ} (hd : 2 ≤ d) (H_s7_nb : S7Stmt d) :
    ∃ L₀ : ℕ, ∃ c_star C_M : ℝ, 0 < c_star ∧ 0 ≤ C_M ∧
    ∀ L : ℕ, L₀ ≤ L →
    ∀ (V : Type) [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
      (X : Finset V) (par : V → Option V),
      (∀ v, H.degree v ≤ d + 1) → IsBFSForest H X par →
      ∀ (act : V → ℝ), (∀ v, 0 ≤ act v) → (∀ v, act v ≤ lamc d) →
      ∀ (J : Finset V), (∀ v ∈ J, v ∉ crowdSet H X par L) →
      ∀ (ord : Finset V → V → List V), SCGen.IsSlotOrder H ord →
      ∀ (t : ℕ), 1 ≤ t → ∀ (f : V → ℝ), (∀ v, 0 ≤ f v) →
        ∑ x, ∑ y, f x * pe_ref_midMat H X d par act ord J t x y * f y ≤
          C_M * Real.exp (-(c_star * (t : ℝ))) * ∑ x, f x ^ 2 := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  obtain ⟨s, hs, hstop⟩ :=
    SCAng.angPower_hc_stopped_desc hd (pe_ref_pmax_nonneg hd) (pe_ref_pmax_lt_one hd)
  let pstar : ℝ := 2 + 2 * s
  have hpstar_gt2 : 2 < pstar := by dsimp only [pstar]; linarith
  have hpstar_pos : 0 < pstar := by linarith
  let b : ℝ := pstar / (pstar - 1)
  have hb_gt1 : 1 < b := by dsimp only [b]; rw [one_lt_div (by linarith)]; linarith
  have hb_lt2 : b < 2 := by dsimp only [b]; rw [div_lt_iff₀ (by linarith)]; linarith
  have hb_pos : 0 < b := by linarith
  have hconj : Real.HolderConjugate pstar b := by
    refine ⟨?_, hpstar_pos, hb_pos⟩
    dsimp only [b]; field_simp [hpstar_pos.ne', (show pstar - 1 ≠ 0 by linarith)]; ring
  let q : ℝ := 2 / b
  have hq_gt1 : 1 < q := by dsimp only [q]; rw [one_lt_div hb_pos]; exact hb_lt2
  have hq_pos : 0 < q := by linarith
  obtain ⟨L₀, c_q, C_q, hc_q, hC_q, hs7⟩ := H_s7_nb q hq_gt1
  let c_star : ℝ := c_q / b
  have hc_star : 0 < c_star := div_pos hc_q hb_pos
  let K₁ : ℝ := ((d : ℝ) + 1) * (d : ℝ) ^ (1 / b)
  have hK₁_nn : 0 ≤ K₁ := mul_nonneg (by linarith) (Real.rpow_nonneg hd0.le _)
  let C_M : ℝ := K₁ * C_q ^ (1 / b)
  have hCM_nn : 0 ≤ C_M := mul_nonneg hK₁_nn (Real.rpow_nonneg hC_q _)
  refine ⟨L₀, c_star, C_M, hc_star, hCM_nn, ?_⟩
  intro L hLL V _ _ H _ X par hdeg hpar act hact0 hact1 J hJD ord hord t ht f hf
  classical
  let T_root : Finset V := J.filter (Rooted H X)
  have hT_root : ∀ v ∈ T_root, Rooted H X v ∧ v ∉ crowdSet H X par L := fun v hv =>
    ⟨(mem_filter.1 hv).2, hJD v (mem_filter.1 hv).1⟩
  let Mf : V → ℝ := fun x => ∑ y, pe_ref_midMat H X d par act ord J t x y * f y
  have hMf_nn : ∀ x, 0 ≤ Mf x := fun x =>
    sum_nonneg fun y _ => mul_nonneg (pe_ref_midMat_nonneg hact0 hact1 ord J t x y) (hf y)
  -- Pointwise row bound: Mf x ≤ K₁ * (∑ y, nbP (restr H T_root) d t x y * f y ^ b) ^ (1 / b)
  have hrow : ∀ x, Mf x ≤ K₁ *
      (∑ y, nbP (SCClkRows.restr H T_root) d t x y * f y ^ b) ^ (1 / b) := by
    intro x
    have hnb_nn : 0 ≤ ∑ y, nbP (SCClkRows.restr H T_root) d t x y * f y ^ b :=
      sum_nonneg fun y _ => mul_nonneg
        (mul_nonneg (pow_nonneg (inv_nonneg.2 hd0.le) _) (Nat.cast_nonneg _))
        (Real.rpow_nonneg (hf y) _)
    by_cases hx_ok : 1 ≤ t ∧ x ∈ J ∧ Rooted H X x
    · cases hinit : pe_ref_initState H X par ord J x with
      | none =>
        have hzero : Mf x = 0 := by
          dsimp only [Mf]; refine sum_eq_zero fun y _ => ?_
          simp [pe_ref_midMat, hx_ok, hinit]
        rw [hzero]; exact mul_nonneg hK₁_nn (Real.rpow_nonneg hnb_nn _)
      | some p₀ =>
        by_cases hp₀ : p₀.1 ⊆ J ∧ p₀.2 = x ∧ x ∈ p₀.1
        · let kidsF := (SCGen.kids (p₀.1.erase x) (ord p₀.1 x)).toFinset
          have hkids_card : (kidsF.card : ℝ) ≤ (d : ℝ) + 1 := by
            have h1 : kidsF.card ≤ (ord p₀.1 x).length := by
              calc kidsF.card ≤ (SCGen.kids (p₀.1.erase x) (ord p₀.1 x)).length := List.toFinset_card_le _
                _ = (ord p₀.1 x).length := SCGen.length_kids _ _
            have h2 : (ord p₀.1 x).length ≤ H.degree x := by
              rw [← List.toFinset_card_of_nodup (hord p₀.1 x).1, ← H.card_neighborFinset_eq_degree]
              exact card_le_card fun w hw =>
                (H.mem_neighborFinset _ _).2 (((hord p₀.1 x).2 w).1 (List.mem_toFinset.1 hw)).2.2
            exact_mod_cast (h1.trans (h2.trans (hdeg x)))
          -- Rewrite Mf x as sum over p₁ ∈ kidsF
          have hMf_eq : Mf x = ∑ p₁ ∈ kidsF,
              ∑ y, (∑ γ ∈ (pe_ref_wordsOfLen d (t - 1)).filter
                  (fun γ => (SCGen.opState ord p₁ γ).map Prod.snd = some y),
                ∏ s ∈ range t, (1 - SCGen.opZ H act ord p₁.1 p₁.2 (γ.take s))) * f y := by
            dsimp only [Mf]
            trans ∑ y, ∑ p₁ ∈ kidsF,
              (∑ γ ∈ (pe_ref_wordsOfLen d (t - 1)).filter
                  (fun γ => (SCGen.opState ord p₁ γ).map Prod.snd = some y),
                ∏ s ∈ range t, (1 - SCGen.opZ H act ord p₁.1 p₁.2 (γ.take s))) * f y
            · refine sum_congr rfl fun y _ => ?_
              simp only [pe_ref_midMat, dif_pos hx_ok, hinit, dif_pos hp₀, sum_mul, kidsF]
            · exact sum_comm
          rw [hMf_eq]
          -- Bound each child p₁ ∈ kidsF by d ^ (1/b) * (∑ y, nbP * f^b)^(1/b)
          have hchild_bd : ∀ p₁ ∈ kidsF,
              ∑ y, (∑ γ ∈ (pe_ref_wordsOfLen d (t - 1)).filter
                  (fun γ => (SCGen.opState ord p₁ γ).map Prod.snd = some y),
                ∏ s ∈ range t, (1 - SCGen.opZ H act ord p₁.1 p₁.2 (γ.take s))) * f y ≤
              (d : ℝ) ^ (1 / b) *
                (∑ y, nbP (SCClkRows.restr H T_root) d t x y * f y ^ b) ^ (1 / b) := by
            intro p₁ hp₁F
            have hp₁_kids : p₁ ∈ SCGen.kids (p₀.1.erase x) (ord p₀.1 x) := List.mem_toFinset.1 hp₁F
            have hp₁_kids' : p₁ ∈ SCGen.kids (p₀.1.erase p₀.2) (ord p₀.1 p₀.2) := by
              rw [hp₀.2.1]; exact hp₁_kids
            have hp₁_mem : p₁.2 ∈ p₁.1 := pe_ref_kids_root_mem hord hp₁_kids'
            have hp₁_len : (ord p₁.1 p₁.2).length ≤ d := pe_ref_kids_len_le hdeg hord hp₁_kids'
            have hp₁_sub : p₁.1 ⊆ p₀.1.erase x := (SCGen.mem_kids hp₁_kids).1
            have hp₁_adj : H.Adj x p₁.2 := (((hord p₀.1 x).2 p₁.2).1 (SCGen.mem_kids hp₁_kids).2).2.2
            let occ : List (Fin d) → ℝ := fun τ => 1 - SCGen.opZ H act ord p₁.1 p₁.2 τ
            have hdesc := pe_ref_op_isHCDescent hd hdeg hact0 hact1 hord p₁.1 hp₁_mem hp₁_len
            have hocc_01 : ∀ τ, 0 ≤ occ τ ∧ occ τ ≤ 1 := fun τ => by
              dsimp only [occ]; unfold SCGen.opZ; split
              · rename_i p' _
                have := SCGen.vacf_bounds (G := H) hact0 hact1 p'.1 p'.2
                have hl := lamc_pos hd
                exact ⟨by linarith, by linarith [div_pos one_pos (show 0 < 1 + lamc d by linarith)]⟩
              · norm_num
            let Slive := (pe_ref_wordsOfLen d (t - 1)).filter
              (fun γ => (SCGen.opState ord p₁ γ).isSome)
            let endV : List (Fin d) → V := fun γ => ((SCGen.opState ord p₁ γ).getD p₁).2
            -- Collapse ∑ y, ∑ γ with end=y into ∑ γ ∈ Slive
            have hcoll : ∑ y, (∑ γ ∈ (pe_ref_wordsOfLen d (t - 1)).filter
                (fun γ => (SCGen.opState ord p₁ γ).map Prod.snd = some y),
                ∏ s ∈ range t, occ (γ.take s)) * f y =
                ∑ γ ∈ Slive, (∏ s ∈ range t, occ (γ.take s)) * f (endV γ) := by
              have h1 : ∀ y : V, (∑ γ ∈ (pe_ref_wordsOfLen d (t - 1)).filter
                  (fun γ => (SCGen.opState ord p₁ γ).map Prod.snd = some y),
                  ∏ s ∈ range t, occ (γ.take s)) * f y =
                  ∑ γ ∈ Slive.filter (fun γ => endV γ = y),
                    (∏ s ∈ range t, occ (γ.take s)) * f (endV γ) := fun y => by
                rw [sum_mul]
                refine sum_congr ?_ fun γ hγ => ?_
                · ext γ; simp only [mem_filter, Slive, endV]
                  cases SCGen.opState ord p₁ γ <;> simp
                · rw [(mem_filter.1 hγ).2]
              rw [sum_congr rfl fun y _ => h1 y,
                ← sum_fiberwise_of_maps_to (s := Slive) (t := univ) (g := endV) (fun _ _ => mem_univ _)]
            rw [hcoll]
            -- Apply pe_ref_hcW_path_prod_le and Hölder (pstar, b) on Slive
            have hstep1 : ∑ γ ∈ Slive, (∏ s ∈ range t, occ (γ.take s)) * f (endV γ) ≤
                ∑ γ ∈ Slive, ((((d : ℝ)⁻¹) ^ (t - 1)) ^ (1 / pstar) *
                  SCAng.pathW (SCAng.hcW d (fun _ => 0) occ) γ) *
                  ((((d : ℝ)⁻¹) ^ (t - 1)) ^ (1 / b) * f (endV γ)) := by
              refine sum_le_sum fun γ hγ => ?_
              have hlen : γ.length = t - 1 := pe_ref_mem_wordsOfLen.1 (mem_filter.1 hγ).1
              have ht_eq : γ.length + 1 = t := by omega
              have hprod_le := pe_ref_hcW_path_prod_le hd occ (fun τ => (hocc_01 τ).1)
                (fun τ => (hocc_01 τ).2) γ
              rw [ht_eq, hlen] at hprod_le
              have hpow_split : (((d : ℝ)⁻¹) ^ (t - 1)) ^ (1 / pstar) *
                  (((d : ℝ)⁻¹) ^ (t - 1)) ^ (1 / b) = ((d : ℝ)⁻¹) ^ (t - 1) := by
                rw [← Real.rpow_add (pow_pos (inv_pos.2 hd0) _),
                  one_div, one_div, hconj.inv_add_inv_eq_one, Real.rpow_one]
              calc (∏ s ∈ range t, occ (γ.take s)) * f (endV γ)
                  ≤ (((d : ℝ)⁻¹) ^ (t - 1) * SCAng.pathW (SCAng.hcW d (fun _ => 0) occ) γ) *
                      f (endV γ) := mul_le_mul_of_nonneg_right hprod_le (hf _)
                _ = ((((d : ℝ)⁻¹) ^ (t - 1)) ^ (1 / pstar) *
                      SCAng.pathW (SCAng.hcW d (fun _ => 0) occ) γ) *
                    ((((d : ℝ)⁻¹) ^ (t - 1)) ^ (1 / b) * f (endV γ)) := by
                    conv_lhs => rw [← hpow_split]
                    ring
            have hhold := Real.inner_le_Lp_mul_Lq_of_nonneg (s := Slive)
              (f := fun γ => (((d : ℝ)⁻¹) ^ (t - 1)) ^ (1 / pstar) *
                SCAng.pathW (SCAng.hcW d (fun _ => 0) occ) γ)
              (g := fun γ => (((d : ℝ)⁻¹) ^ (t - 1)) ^ (1 / b) * f (endV γ))
              hconj
              (fun γ _ => mul_nonneg (Real.rpow_nonneg (pow_nonneg (inv_nonneg.2 hd0.le) _) _)
                (SCAng.pathW_nonneg (fun _ _ => SCAng.hcW_nonneg ..) γ))
              (fun γ _ => mul_nonneg (Real.rpow_nonneg (pow_nonneg (inv_nonneg.2 hd0.le) _) _) (hf _))
            -- First Hölder factor ≤ 1 by angPower_hc_stopped_desc
            have hL1 : (∑ γ ∈ Slive, ((((d : ℝ)⁻¹) ^ (t - 1)) ^ (1 / pstar) *
                SCAng.pathW (SCAng.hcW d (fun _ => 0) occ) γ) ^ pstar) ^ (1 / pstar) ≤ 1 := by
              have hsum_le1 : ∑ γ ∈ Slive, ((((d : ℝ)⁻¹) ^ (t - 1)) ^ (1 / pstar) *
                  SCAng.pathW (SCAng.hcW d (fun _ => 0) occ) γ) ^ pstar ≤ 1 := by
                have heq : ∑ γ ∈ Slive, ((((d : ℝ)⁻¹) ^ (t - 1)) ^ (1 / pstar) *
                    SCAng.pathW (SCAng.hcW d (fun _ => 0) occ) γ) ^ pstar =
                    ∑ γ ∈ Slive, ((d : ℝ)⁻¹) ^ γ.length *
                      SCAng.pathW (SCAng.hcW d (fun _ => 0) occ) γ ^ pstar := by
                  refine sum_congr rfl fun γ hγ => ?_
                  have hlen : γ.length = t - 1 := pe_ref_mem_wordsOfLen.1 (mem_filter.1 hγ).1
                  rw [Real.mul_rpow (Real.rpow_nonneg (pow_nonneg (inv_nonneg.2 hd0.le) _) _)
                    (SCAng.pathW_nonneg (fun _ _ => SCAng.hcW_nonneg ..) γ),
                    ← Real.rpow_mul (pow_nonneg (inv_nonneg.2 hd0.le) _),
                    one_div_mul_cancel hpstar_pos.ne', Real.rpow_one, hlen]
                rw [heq]
                have hpf : SCAng.PrefixFree Slive := fun a ha b hb hpre =>
                  pe_ref_wordsOfLen_prefixFree d (t - 1) a (mem_filter.1 ha).1 b (mem_filter.1 hb).1 hpre
                exact hstop pstar hpstar_pos le_rfl _ _ _ hdesc Slive hpf
              exact (Real.rpow_le_rpow (sum_nonneg fun _ _ => Real.rpow_nonneg (mul_nonneg
                (Real.rpow_nonneg (pow_nonneg (inv_nonneg.2 hd0.le) _) _)
                (SCAng.pathW_nonneg (fun _ _ => SCAng.hcW_nonneg ..) _)) _)
                hsum_le1 (by positivity)).trans (by rw [Real.one_rpow])
            -- Second Hölder factor ≤ d^(1/b) * (∑ y, nbP * f^b)^(1/b) via opTrace injection into nbw
            have hL2_inner : ∑ γ ∈ Slive, ((((d : ℝ)⁻¹) ^ (t - 1)) ^ (1 / b) * f (endV γ)) ^ b ≤
                (d : ℝ) * ∑ y, nbP (SCClkRows.restr H T_root) d t x y * f y ^ b := by
              have heq : ∑ γ ∈ Slive, ((((d : ℝ)⁻¹) ^ (t - 1)) ^ (1 / b) * f (endV γ)) ^ b =
                  ∑ y, ((Slive.filter (fun γ => endV γ = y)).card : ℝ) *
                    (((d : ℝ)⁻¹) ^ (t - 1) * f y ^ b) := by
                rw [← sum_fiberwise_of_maps_to (s := Slive) (t := univ) (g := endV)
                  (fun _ _ => mem_univ _)]
                refine sum_congr rfl fun y _ => ?_
                have hcongr : ∀ γ ∈ Slive.filter (fun γ => endV γ = y),
                    ((((d : ℝ)⁻¹) ^ (t - 1)) ^ (1 / b) * f (endV γ)) ^ b =
                    ((d : ℝ)⁻¹) ^ (t - 1) * f y ^ b := fun γ hγ => by
                  rw [(mem_filter.1 hγ).2,
                    Real.mul_rpow (Real.rpow_nonneg (pow_nonneg (inv_nonneg.2 hd0.le) _) _) (hf y),
                    ← Real.rpow_mul (pow_nonneg (inv_nonneg.2 hd0.le) _),
                    one_div_mul_cancel hb_pos.ne', Real.rpow_one]
                rw [sum_congr rfl hcongr, sum_const, nsmul_eq_mul]
              rw [heq, mul_sum]
              refine sum_le_sum fun y _ => ?_
              have hcard_le : ((Slive.filter (fun γ => endV γ = y)).card : ℝ) ≤
                  (((SCGen.nbw (SCClkRows.restr H T_root) t).filter
                    (fun c => c.head? = some x ∧ c.getLast? = some y)).card : ℝ) := by
                refine Nat.cast_le.2 (card_le_card_of_injOn (fun γ => x :: pe_ref_opTrace ord p₁ γ)
                  (fun γ hγ => ?_) (fun γ₁ h₁ γ₂ h₂ heq_tr => ?_))
                · obtain ⟨hγ_live, hγ_end⟩ := mem_filter.1 (mem_coe.1 hγ)
                  obtain ⟨hγ_w, hγ_some⟩ := mem_filter.1 hγ_live
                  have hγ_len : γ.length = t - 1 := pe_ref_mem_wordsOfLen.1 hγ_w
                  obtain ⟨q, hst⟩ := Option.isSome_iff_exists.1 hγ_some
                  have hqy : q.2 = y := by
                    dsimp only [endV] at hγ_end; rw [hst] at hγ_end; exact hγ_end
                  obtain ⟨htr_len, htr_h, htr_l, htr_nd, htr_ch, htr_sub⟩ :=
                    pe_ref_opTrace_spec hord γ p₁ q hp₁_mem hst
                  have hx_not : x ∉ pe_ref_opTrace ord p₁ γ := fun hm =>
                    (mem_erase.1 (hp₁_sub (htr_sub x hm))).1 rfl
                  have hnd_full : (x :: pe_ref_opTrace ord p₁ γ).Nodup :=
                    List.nodup_cons.2 ⟨hx_not, htr_nd⟩
                  have hch_H : (x :: pe_ref_opTrace ord p₁ γ).IsChain H.Adj := by
                    refine List.isChain_cons.2 ⟨fun u hu => ?_, htr_ch.imp fun _ _ h => h.1⟩
                    have : p₁.2 = u := by simpa [htr_h] using hu
                    rw [← this]; exact hp₁_adj
                  have hsub_Troot : ∀ z ∈ x :: pe_ref_opTrace ord p₁ γ, z ∈ T_root := by
                    intro z hz
                    have hzJ : z ∈ J := by
                      rcases List.mem_cons.1 hz with rfl | hz'
                      · exact hx_ok.2.1
                      · exact hp₀.1 (erase_subset _ _ (hp₁_sub (htr_sub z hz')))
                    have hzR : Rooted H X z := by
                      obtain ⟨k, hk, hkeq⟩ := List.getElem_of_mem hz
                      have hne : (x :: pe_ref_opTrace ord p₁ γ).length > 0 := by simp
                      have hed := pe_ref_chain_edist_le hch_H (Nat.zero_le k) hk
                      have hreach : H.Reachable x z := by
                        rw [← hkeq]
                        exact SimpleGraph.edist_ne_top_iff_reachable.1
                          (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hed)
                      obtain ⟨r, hrX, hrx⟩ := hx_ok.2.2
                      exact ⟨r, hrX, hreach.symm.trans hrx⟩
                    exact mem_filter.2 ⟨hzJ, hzR⟩
                  have hch_Troot : (x :: pe_ref_opTrace ord p₁ γ).IsChain
                      (SCClkRows.restr H T_root).Adj := by
                    rw [List.isChain_iff_getElem]
                    intro k hk
                    exact ⟨(List.isChain_iff_getElem.1 hch_H) k hk,
                      hsub_Troot _ (List.getElem_mem _), hsub_Troot _ (List.getElem_mem _)⟩
                  have hlen_full : (x :: pe_ref_opTrace ord p₁ γ).length = t + 1 := by
                    simp [htr_len, hγ_len]; omega
                  have hmem_nbw := pe_ref_mem_nbw_of_nodup_chain hlen_full hnd_full hch_Troot
                  have hne_tr : pe_ref_opTrace ord p₁ γ ≠ [] := by
                    intro h; rw [h] at htr_len; simp at htr_len
                  refine mem_coe.2 (mem_filter.2 ⟨hmem_nbw, rfl, ?_⟩)
                  rw [pe_ref_getLast?_cons_of_ne_nil x hne_tr, htr_l, hqy]
                · obtain ⟨h₁_live, _⟩ := mem_filter.1 (mem_coe.1 h₁)
                  obtain ⟨h₂_live, _⟩ := mem_filter.1 (mem_coe.1 h₂)
                  obtain ⟨q₁, hst₁⟩ := Option.isSome_iff_exists.1 (mem_filter.1 h₁_live).2
                  obtain ⟨q₂, hst₂⟩ := Option.isSome_iff_exists.1 (mem_filter.1 h₂_live).2
                  exact pe_ref_opTrace_inj hord γ₁ γ₂ p₁ q₁ q₂ hp₁_mem hst₁ hst₂ (List.cons.inj heq_tr).2
              have hpow_eq : ((d : ℝ)⁻¹) ^ (t - 1) = (d : ℝ) * ((d : ℝ)⁻¹) ^ t := by
                have ht1 : t = (t - 1) + 1 := by omega
                conv_rhs => rw [ht1, pow_succ]
                field_simp [hd0.ne']
              rw [hpow_eq]
              unfold nbP
              have hfac_nn : 0 ≤ (d : ℝ) * ((d : ℝ)⁻¹) ^ t * f y ^ b :=
                mul_nonneg (mul_nonneg hd0.le (pow_nonneg (inv_nonneg.2 hd0.le) _))
                  (Real.rpow_nonneg (hf y) _)
              calc ((Slive.filter (fun γ => endV γ = y)).card : ℝ) *
                    ((d : ℝ) * ((d : ℝ)⁻¹) ^ t * f y ^ b)
                  ≤ (((SCGen.nbw (SCClkRows.restr H T_root) t).filter
                      (fun c => c.head? = some x ∧ c.getLast? = some y)).card : ℝ) *
                    ((d : ℝ) * ((d : ℝ)⁻¹) ^ t * f y ^ b) :=
                    mul_le_mul_of_nonneg_right hcard_le hfac_nn
                _ = (d : ℝ) * (((d : ℝ)⁻¹) ^ t *
                      (((SCGen.nbw (SCClkRows.restr H T_root) t).filter
                        (fun c => c.head? = some x ∧ c.getLast? = some y)).card : ℝ) *
                      f y ^ b) := by ring
            have hL2 : (∑ γ ∈ Slive, ((((d : ℝ)⁻¹) ^ (t - 1)) ^ (1 / b) * f (endV γ)) ^ b) ^ (1 / b) ≤
                (d : ℝ) ^ (1 / b) *
                  (∑ y, nbP (SCClkRows.restr H T_root) d t x y * f y ^ b) ^ (1 / b) := by
              rw [← Real.mul_rpow hd0.le hnb_nn]
              exact Real.rpow_le_rpow
                (sum_nonneg fun _ _ => Real.rpow_nonneg (mul_nonneg
                  (Real.rpow_nonneg (pow_nonneg (inv_nonneg.2 hd0.le) _) _) (hf _)) _)
                hL2_inner (by positivity)
            calc ∑ γ ∈ Slive, (∏ s ∈ range t, occ (γ.take s)) * f (endV γ)
                ≤ (∑ γ ∈ Slive, ((((d : ℝ)⁻¹) ^ (t - 1)) ^ (1 / pstar) *
                    SCAng.pathW (SCAng.hcW d (fun _ => 0) occ) γ) ^ pstar) ^ (1 / pstar) *
                  (∑ γ ∈ Slive, ((((d : ℝ)⁻¹) ^ (t - 1)) ^ (1 / b) * f (endV γ)) ^ b) ^ (1 / b) :=
                  hstep1.trans hhold
              _ ≤ 1 * ((d : ℝ) ^ (1 / b) *
                    (∑ y, nbP (SCClkRows.restr H T_root) d t x y * f y ^ b) ^ (1 / b)) :=
                  mul_le_mul hL1 hL2 (Real.rpow_nonneg (sum_nonneg fun _ _ => Real.rpow_nonneg
                    (mul_nonneg (Real.rpow_nonneg (pow_nonneg (inv_nonneg.2 hd0.le) _) _) (hf _)) _) _)
                    zero_le_one
              _ = _ := one_mul _
          calc ∑ p₁ ∈ kidsF, ∑ y, (∑ γ ∈ (pe_ref_wordsOfLen d (t - 1)).filter
                  (fun γ => (SCGen.opState ord p₁ γ).map Prod.snd = some y),
                ∏ s ∈ range t, (1 - SCGen.opZ H act ord p₁.1 p₁.2 (γ.take s))) * f y
              ≤ ∑ _p₁ ∈ kidsF, (d : ℝ) ^ (1 / b) *
                  (∑ y, nbP (SCClkRows.restr H T_root) d t x y * f y ^ b) ^ (1 / b) :=
                sum_le_sum hchild_bd
            _ = (kidsF.card : ℝ) * ((d : ℝ) ^ (1 / b) *
                  (∑ y, nbP (SCClkRows.restr H T_root) d t x y * f y ^ b) ^ (1 / b)) := by
                rw [sum_const, nsmul_eq_mul]
            _ ≤ ((d : ℝ) + 1) * ((d : ℝ) ^ (1 / b) *
                  (∑ y, nbP (SCClkRows.restr H T_root) d t x y * f y ^ b) ^ (1 / b)) :=
                mul_le_mul_of_nonneg_right hkids_card
                  (mul_nonneg (Real.rpow_nonneg hd0.le _) (Real.rpow_nonneg hnb_nn _))
            _ = K₁ * (∑ y, nbP (SCClkRows.restr H T_root) d t x y * f y ^ b) ^ (1 / b) := by
                dsimp only [K₁]; ring
        · have hzero : Mf x = 0 := by
            dsimp only [Mf]; refine sum_eq_zero fun y _ => ?_
            simp [pe_ref_midMat, hx_ok, hinit, hp₀]
          rw [hzero]; exact mul_nonneg hK₁_nn (Real.rpow_nonneg hnb_nn _)
    · have hzero : Mf x = 0 := by
        dsimp only [Mf]; refine sum_eq_zero fun y _ => ?_
        simp [pe_ref_midMat, hx_ok]
      rw [hzero]; exact mul_nonneg hK₁_nn (Real.rpow_nonneg hnb_nn _)
  -- Square row bound, sum over x, and apply H_s7_nb at q = 2 / b
  have hMf_l2 : ∑ x, Mf x ^ 2 ≤ (C_M * Real.exp (-(c_star * (t : ℝ)))) ^ 2 * ∑ y, f y ^ 2 := by
    have hsq_step : ∀ x, Mf x ^ 2 ≤ K₁ ^ 2 *
        (∑ y, nbP (SCClkRows.restr H T_root) d t x y * f y ^ b) ^ q := fun x => by
      have hnb_nn : 0 ≤ ∑ y, nbP (SCClkRows.restr H T_root) d t x y * f y ^ b :=
        sum_nonneg fun y _ => mul_nonneg
          (mul_nonneg (pow_nonneg (inv_nonneg.2 hd0.le) _) (Nat.cast_nonneg _))
          (Real.rpow_nonneg (hf y) _)
      have hsq := sq_le_sq' (by linarith [hMf_nn x, mul_nonneg hK₁_nn (Real.rpow_nonneg hnb_nn (1 / b))])
        (hrow x)
      rw [mul_pow] at hsq
      have hrp : ((∑ y, nbP (SCClkRows.restr H T_root) d t x y * f y ^ b) ^ (1 / b)) ^ 2 =
          (∑ y, nbP (SCClkRows.restr H T_root) d t x y * f y ^ b) ^ q := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hnb_nn]
        congr 1; dsimp only [q]; push_cast; ring
      rwa [hrp] at hsq
    have hs7_app := hs7 L hLL V H X par hdeg hpar T_root hT_root t (fun y => f y ^ b)
      (fun y => Real.rpow_nonneg (hf y) _)
    have hfbq : ∀ y, (f y ^ b) ^ q = f y ^ 2 := fun y => by
      rw [← Real.rpow_mul (hf y), show b * q = (2 : ℝ) by dsimp only [q]; field_simp [hb_pos.ne']]
      exact Real.rpow_two (f y)
    have hconst : K₁ ^ 2 * (C_q * Real.exp (-(c_q * (t : ℝ)))) ^ q =
        (C_M * Real.exp (-(c_star * (t : ℝ)))) ^ 2 := by
      rw [Real.mul_rpow hC_q (Real.exp_pos _).le, ← Real.exp_mul, mul_pow, mul_pow]
      have hC : C_q ^ q = (C_q ^ (1 / b)) ^ 2 := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hC_q]
        congr 1; dsimp only [q]; push_cast; ring
      have hE : Real.exp (-(c_q * (t : ℝ)) * q) = Real.exp (-(c_star * (t : ℝ))) ^ 2 := by
        rw [sq, ← Real.exp_add]; congr 1; dsimp only [c_star, q]; field_simp [hb_pos.ne']; ring
      rw [hC, hE]; dsimp only [C_M]; ring
    calc ∑ x, Mf x ^ 2
        ≤ ∑ x, K₁ ^ 2 * (∑ y, nbP (SCClkRows.restr H T_root) d t x y * f y ^ b) ^ q :=
          sum_le_sum fun x _ => hsq_step x
      _ = K₁ ^ 2 * ∑ x, (∑ y, nbP (SCClkRows.restr H T_root) d t x y * f y ^ b) ^ q :=
          (mul_sum ..).symm
      _ ≤ K₁ ^ 2 * ((C_q * Real.exp (-(c_q * (t : ℝ)))) ^ q * ∑ y, (f y ^ b) ^ q) :=
          mul_le_mul_of_nonneg_left hs7_app (sq_nonneg _)
      _ = (C_M * Real.exp (-(c_star * (t : ℝ)))) ^ 2 * ∑ y, f y ^ 2 := by
          simp_rw [hfbq]; rw [← mul_assoc, hconst]
  -- Finish by Cauchy–Schwarz: ∑ x, f x * Mf x ≤ √(∑ f²) * √(∑ Mf²)
  have hrew : ∑ x, ∑ y, f x * pe_ref_midMat H X d par act ord J t x y * f y =
      ∑ x, f x * Mf x := by
    refine sum_congr rfl fun x _ => ?_
    dsimp only [Mf]; rw [mul_sum]; refine sum_congr rfl fun y _ => by ring
  rw [hrew]
  have hcs := sum_mul_sq_le_sq_mul_sq univ f Mf
  have hlhs_nn : 0 ≤ ∑ x, f x * Mf x := sum_nonneg fun x _ => mul_nonneg (hf x) (hMf_nn x)
  have hf2_nn : 0 ≤ ∑ x, f x ^ 2 := sum_nonneg fun x _ => sq_nonneg _
  have hbound_nn : 0 ≤ C_M * Real.exp (-(c_star * (t : ℝ))) := mul_nonneg hCM_nn (Real.exp_pos _).le
  have hsq_le : (∑ x, f x * Mf x) ^ 2 ≤
      (C_M * Real.exp (-(c_star * (t : ℝ))) * ∑ x, f x ^ 2) ^ 2 := by
    calc (∑ x, f x * Mf x) ^ 2
        ≤ (∑ x, f x ^ 2) * (∑ x, Mf x ^ 2) := hcs
      _ ≤ (∑ x, f x ^ 2) * ((C_M * Real.exp (-(c_star * (t : ℝ)))) ^ 2 * ∑ y, f y ^ 2) :=
          mul_le_mul_of_nonneg_left hMf_l2 hf2_nn
      _ = (C_M * Real.exp (-(c_star * (t : ℝ))) * ∑ x, f x ^ 2) ^ 2 := by ring
  have hrt := Real.sqrt_le_sqrt hsq_le
  rwa [Real.sqrt_sq hlhs_nn, Real.sqrt_sq (mul_nonneg hbound_nn hf2_nn)] at hrt

/-! ### `expDistWt` union / arm / middle spacing bounds -/

private lemma pe_ref_expDistWt_mono {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} {δ : ℝ} (hδ : 0 ≤ δ) (v : V) {B₁ B₂ : Finset V} (hsub : B₁ ⊆ B₂) :
    expDistWt H δ v B₁ ≤ expDistWt H δ v B₂ := by
  have hd : setEDist H v B₂ ≤ setEDist H v B₁ := Finset.inf_mono hsub
  unfold expDistWt
  by_cases h1 : setEDist H v B₁ = ⊤ <;> by_cases h2 : setEDist H v B₂ = ⊤
  · simp [h1, h2]
  · simp [h1, h2, (Real.exp_pos _).le]
  · exfalso; exact h1 (top_unique (h2 ▸ hd))
  · simp only [h1, h2, ↓reduceIte]
    refine Real.exp_le_exp.2 ?_
    have hnat : (setEDist H v B₂).toNat ≤ (setEDist H v B₁).toNat :=
      ENat.toNat_le_toNat hd h1
    have hcast : ((setEDist H v B₂).toNat : ℝ) ≤ ((setEDist H v B₁).toNat : ℝ) := by
      exact_mod_cast hnat
    nlinarith

private lemma pe_ref_expDistWt_union_le {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} {δ : ℝ} (v : V) (B₁ B₂ : Finset V) :
    expDistWt H δ v (B₁ ∪ B₂) ≤ expDistWt H δ v B₁ + expDistWt H δ v B₂ := by
  have hinf : setEDist H v (B₁ ∪ B₂) = min (setEDist H v B₁) (setEDist H v B₂) := by
    unfold setEDist; exact Finset.inf_union
  rcases min_cases (setEDist H v B₁) (setEDist H v B₂) with ⟨hmin, _⟩ | ⟨hmin, _⟩
  · have heq : expDistWt H δ v (B₁ ∪ B₂) = expDistWt H δ v B₁ := by
      unfold expDistWt; rw [hinf, hmin]
    rw [heq]; linarith [expDistWt_nonneg H δ v B₂]
  · have heq : expDistWt H δ v (B₁ ∪ B₂) = expDistWt H δ v B₂ := by
      unfold expDistWt; rw [hinf, hmin]
    rw [heq]; linarith [expDistWt_nonneg H δ v B₁]

private lemma pe_ref_expDistWt_le_of_edist_ge {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} {δ : ℝ} (hδ : 0 ≤ δ) (v : V) (B : Finset V) (m : ℕ)
    (hge : (m : ℕ∞) ≤ setEDist H v B) :
    expDistWt H δ v B ≤ Real.exp (-(δ * (m : ℝ))) := by
  unfold expDistWt
  split_ifs with htop
  · exact (Real.exp_pos _).le
  · refine Real.exp_le_exp.2 ?_
    have hm : m ≤ (setEDist H v B).toNat := by
      have := ENat.toNat_le_toNat hge htop
      simpa using this
    have hcast : (m : ℝ) ≤ ((setEDist H v B).toNat : ℝ) := by exact_mod_cast hm
    nlinarith

private lemma pe_ref_arm_expDistWt_le {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} {X : Finset V} {par : V → Option V}
    (hpar : IsBFSForest H X par) {δ : ℝ} (hδ : 0 < δ) (Wstar : Finset V)
    {x x' : V} (hx_root : Rooted H X x) (hadj : H.Adj x x') :
    ∑ v ∈ armSet H X par x, expDistWt H δ v Wstar ≤
      alphaArm H X par δ Wstar x x' + (1 + Real.exp δ) / (1 - Real.exp (-δ)) := by
  have hsub : Wstar ⊆ (Wstar \ {x, x'}) ∪ ({x} ∪ {x'}) := by
    intro w hw
    by_cases h1 : w = x
    · exact mem_union_right _ (mem_union_left _ (mem_singleton.2 h1))
    · by_cases h2 : w = x'
      · exact mem_union_right _ (mem_union_right _ (mem_singleton.2 h2))
      · exact mem_union_left _ (mem_sdiff.2 ⟨hw, by simp [h1, h2]⟩)
  have hpt : ∀ v ∈ armSet H X par x, expDistWt H δ v Wstar ≤
      expDistWt H δ v (Wstar \ {x, x'}) + expDistWt H δ v {x} + expDistWt H δ v {x'} := fun v _ => by
    calc expDistWt H δ v Wstar
        ≤ expDistWt H δ v ((Wstar \ {x, x'}) ∪ ({x} ∪ {x'})) :=
          pe_ref_expDistWt_mono hδ.le v hsub
      _ ≤ expDistWt H δ v (Wstar \ {x, x'}) + expDistWt H δ v ({x} ∪ {x'}) :=
          pe_ref_expDistWt_union_le v _ _
      _ ≤ expDistWt H δ v (Wstar \ {x, x'}) + (expDistWt H δ v {x} + expDistWt H δ v {x'}) :=
          add_le_add le_rfl (pe_ref_expDistWt_union_le v _ _)
      _ = _ := by ring
  -- Bound ∑ v ∈ armSet x, (expDistWt v {x} + expDistWt v {x'}) via depth gap
  have hrem : ∑ v ∈ armSet H X par x, (expDistWt H δ v {x} + expDistWt H δ v {x'}) ≤
      (1 + Real.exp δ) / (1 - Real.exp (-δ)) := by
    let f : ℕ → ℝ := fun s =>
      expDistWt H δ (armAt H X par x s) {x} + expDistWt H δ (armAt H X par x s) {x'}
    have hf_le : ∀ s ∈ range (depth H X x + 1),
        f s ≤ (1 + Real.exp δ) * (Real.exp (-δ)) ^ s := by
      intro s hs
      have hsle : s ≤ depth H X x := Nat.lt_succ_iff.1 (mem_range.1 hs)
      obtain ⟨_, hv_root, hdep_v⟩ := geo_space_arm_spec hpar hx_root s hsle
      have hed_x : (s : ℕ∞) ≤ H.edist (armAt H X par x s) x := by
        rw [SimpleGraph.edist_comm]
        by_cases htop : H.edist x (armAt H X par x s) = ⊤
        · rw [htop]; exact le_top
        · obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top htop
          have hdl := geo_cnt_depth_le_add hv_root p
          rw [← hp]; exact_mod_cast (show s ≤ p.length by omega)
      have hed_x' : ((s - 1 : ℕ) : ℕ∞) ≤ H.edist (armAt H X par x s) x' := by
        rw [SimpleGraph.edist_comm]
        by_cases htop : H.edist x' (armAt H X par x s) = ⊤
        · rw [htop]; exact le_top
        · obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top htop
          have hdl := geo_cnt_depth_le_add hv_root (SimpleGraph.Walk.cons hadj p)
          simp only [SimpleGraph.Walk.length_cons] at hdl
          rw [← hp]; exact_mod_cast (show s - 1 ≤ p.length by omega)
      have h1 : expDistWt H δ (armAt H X par x s) {x} ≤ Real.exp (-δ) ^ s := by
        have := pe_ref_expDistWt_le_of_edist_ge hδ.le (armAt H X par x s) {x} s
          (by simpa [setEDist] using hed_x)
        rwa [show -(δ * (s : ℝ)) = (s : ℝ) * (-δ) by ring, Real.exp_nat_mul] at this
      have h2 : expDistWt H δ (armAt H X par x s) {x'} ≤ Real.exp δ * Real.exp (-δ) ^ s := by
        have hle := pe_ref_expDistWt_le_of_edist_ge hδ.le (armAt H X par x s) {x'} (s - 1)
          (by simpa [setEDist] using hed_x')
        refine hle.trans ?_
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have hcast : (s : ℝ) - 1 ≤ ((s - 1 : ℕ) : ℝ) := by
          cases s with
          | zero => simp
          | succ s' => push_cast; linarith
        nlinarith
      dsimp only [f]; linarith
    have hinj : Set.InjOn (armAt H X par x) (range (depth H X x + 1)) := by
      intro s₁ hs₁ s₂ hs₂ heq
      have h1 := (geo_space_arm_spec hpar hx_root s₁ (Nat.lt_succ_iff.1 (mem_range.1 (mem_coe.1 hs₁)))).2.2
      have h2 := (geo_space_arm_spec hpar hx_root s₂ (Nat.lt_succ_iff.1 (mem_range.1 (mem_coe.1 hs₂)))).2.2
      rw [heq] at h1; omega
    calc ∑ v ∈ armSet H X par x, (expDistWt H δ v {x} + expDistWt H δ v {x'})
        = ∑ s ∈ range (depth H X x + 1), f s := by
          unfold armSet; rw [sum_image hinj]
      _ ≤ ∑ s ∈ range (depth H X x + 1), (1 + Real.exp δ) * Real.exp (-δ) ^ s := sum_le_sum hf_le
      _ = (1 + Real.exp δ) * ∑ s ∈ range (depth H X x + 1), Real.exp (-δ) ^ s := (mul_sum ..).symm
      _ ≤ (1 + Real.exp δ) * (1 / (1 - Real.exp (-δ))) :=
          mul_le_mul_of_nonneg_left
            (pe_ref_geom_sum_le (Real.exp_pos _).le (Real.exp_lt_one_iff.2 (by linarith)) _)
            (by linarith [Real.exp_pos δ])
      _ = (1 + Real.exp δ) / (1 - Real.exp (-δ)) := by ring
  calc ∑ v ∈ armSet H X par x, expDistWt H δ v Wstar
      ≤ ∑ v ∈ armSet H X par x,
          (expDistWt H δ v (Wstar \ {x, x'}) + (expDistWt H δ v {x} + expDistWt H δ v {x'})) :=
        sum_le_sum fun v hv => by linarith [hpt v hv]
    _ = alphaArm H X par δ Wstar x x' +
          ∑ v ∈ armSet H X par x, (expDistWt H δ v {x} + expDistWt H δ v {x'}) := by
        rw [sum_add_distrib]; rfl
    _ ≤ alphaArm H X par δ Wstar x x' + (1 + Real.exp δ) / (1 - Real.exp (-δ)) :=
        add_le_add le_rfl hrem

/-- Middle-portion `expDistWt` sum along a simple `H`-chain in `J` avoiding `crowdSet L`
(`proof/sparse.md:230–232`). -/
private lemma pe_ref_mid_expDistWt_le {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {X : Finset V} {par : V → Option V}
    {d L R : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, H.degree v ≤ d + 1)
    {J : Finset V} (hJD : ∀ v ∈ J, v ∉ crowdSet H X par L)
    {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε)
    (hR : Real.exp (-(δ * ((R : ℝ) + 1))) ≤ ε / 2)
    (hL_ge : 2 * R + 2 ≤ L)
    (hL_rat : (6 * (d : ℝ) ^ R) / ((L : ℝ) - 2 * (R : ℝ)) ≤ ε / 2)
    {Lv : List V} (hnd : Lv.Nodup) (hch : Lv.IsChain H.Adj)
    {r₁ r_last : ℕ} (hr_lt : r₁ < r_last) (hr_len : r_last + 1 < Lv.length)
    (vDef : V) :
    let vOf : ℕ → V := fun k => if hk : k < Lv.length then Lv[k]'hk else vDef
    let t := r_last + 1 - r₁
    ∑ k ∈ Ioo r₁ (r_last + 1), expDistWt H δ (vOf k) (wStar H X par J) ≤
      6 * (d : ℝ) ^ R + ε * (t : ℝ) := by
  intro vOf t
  let Midx := Ioo r₁ (r_last + 1)
  let B_len : ℕ := L - 2 * R
  have hB_pos : 0 < B_len := by dsimp only [B_len]; omega
  let numB : ℕ := t / B_len + 1
  let blk : ℕ → Finset ℕ := fun b =>
    Midx.filter (fun k => b * B_len ≤ k - (r₁ + 1) ∧ k - (r₁ + 1) < (b + 1) * B_len)
  have hcov : Midx ⊆ (range numB).biUnion blk := by
    intro k hk
    obtain ⟨hk1, hk2⟩ := mem_Ioo.1 hk
    let b := (k - (r₁ + 1)) / B_len
    refine mem_biUnion.2 ⟨b, mem_range.2 ?_, mem_filter.2 ⟨hk, ?_, ?_⟩⟩
    · have : k - (r₁ + 1) ≤ t := by omega
      have hdiv : b ≤ t / B_len := Nat.div_le_div_right this
      omega
    · exact Nat.div_mul_le_self _ _
    · rw [add_mul, one_mul]
      have hmod := Nat.div_add_mod (k - (r₁ + 1)) B_len
      have hlt := Nat.mod_lt (k - (r₁ + 1)) hB_pos
      have : b * B_len + (k - (r₁ + 1)) % B_len = k - (r₁ + 1) := by
        rw [mul_comm]; exact hmod
      omega
  -- Within each block b, at most 6 * d^R indices have setEDist ≤ R to wStar J
  let near : ℕ → Finset ℕ := fun b =>
    (blk b).filter (fun k => setEDist H (vOf k) (wStar H X par J) ≤ (R : ℕ∞))
  have hnear_card : ∀ b, (near b).card ≤ 6 * d ^ R := by
    intro b
    by_cases hem : (near b).Nonempty
    · obtain ⟨k₀, hk₀⟩ := hem
      obtain ⟨hk₀_blk, hk₀_ed⟩ := mem_filter.1 hk₀
      obtain ⟨hk₀_M, hk₀_lo, hk₀_hi⟩ := mem_filter.1 hk₀_blk
      have hk₀_lt : k₀ < Lv.length := by have := (mem_Ioo.1 hk₀_M).2; omega
      have htop₀ : setEDist H (vOf k₀) (wStar H X par J) ≠ ⊤ :=
        ne_top_of_le_ne_top (ENat.natCast_ne_top R) hk₀_ed
      -- Find witness w₀ ∈ wStar J attaining ≤ R
      have hw₀_ex : ∃ w₀ ∈ wStar H X par J, H.edist (vOf k₀) w₀ ≤ (R : ℕ∞) := by
        by_contra hnone
        push_neg at hnone
        have hgt : ((R + 1 : ℕ) : ℕ∞) ≤ setEDist H (vOf k₀) (wStar H X par J) := by
          refine Finset.le_inf fun w hw => ?_
          have hlt := hnone w hw
          cases hed : H.edist (vOf k₀) w with
          | top => exact le_top
          | coe m =>
            rw [hed] at hlt
            have : R < m := by exact_mod_cast hlt
            exact_mod_cast (show R + 1 ≤ m by omega)
        have hle := hgt.trans hk₀_ed
        have : R + 1 ≤ R := by exact_mod_cast hle
        omega
      obtain ⟨w₀, hw₀W, hw₀_ed⟩ := hw₀_ex
      obtain ⟨_, e₀, he₀_ch, he₀_subJ, hw₀_e₀⟩ := mem_filter.1 hw₀W
      have hw₀J : w₀ ∈ J := he₀_subJ w₀ hw₀_e₀
      induction e₀ using Sym2.ind with
      | _ u₀ v₀ =>
        -- Every k ∈ near b maps into ball(u₀, R) ∪ ball(v₀, R)
        have hsub_balls : (near b).image vOf ⊆
            geo_cnt_ball H u₀ R ∪ geo_cnt_ball H v₀ R := by
          intro z hz
          obtain ⟨k, hk_near, rfl⟩ := mem_image.1 hz
          obtain ⟨hk_blk, hk_ed⟩ := mem_filter.1 hk_near
          obtain ⟨hk_M, hk_lo, hk_hi⟩ := mem_filter.1 hk_blk
          have hk_lt : k < Lv.length := by have := (mem_Ioo.1 hk_M).2; omega
          have hw_ex : ∃ w ∈ wStar H X par J, H.edist (vOf k) w ≤ (R : ℕ∞) := by
            by_contra hnone
            push_neg at hnone
            have hgt : ((R + 1 : ℕ) : ℕ∞) ≤ setEDist H (vOf k) (wStar H X par J) := by
              refine Finset.le_inf fun w hw => ?_
              have hlt := hnone w hw
              cases hed : H.edist (vOf k) w with
              | top => exact le_top
              | coe m =>
                rw [hed] at hlt
                have : R < m := by exact_mod_cast hlt
                exact_mod_cast (show R + 1 ≤ m by omega)
            have hle := hgt.trans hk_ed
            have : R + 1 ≤ R := by exact_mod_cast hle
            omega
          obtain ⟨w, hwW, hw_ed⟩ := hw_ex
          obtain ⟨_, e, he_ch, _, hw_e⟩ := mem_filter.1 hwW
          -- Show e = s(u₀, v₀) because otherwise w₀ → vOf k₀ → vOf k → w has length ≤ L!
          have he_eq : e = s(u₀, v₀) := by
            by_contra hne
            have hed_kk₀ : H.edist (vOf k₀) (vOf k) ≤ ((B_len : ℕ) : ℕ∞) := by
              have hbb : (b + 1) * B_len = b * B_len + B_len := by ring
              have hk₀_gt : r₁ < k₀ := (mem_Ioo.1 hk₀_M).1
              have hk_gt : r₁ < k := (mem_Ioo.1 hk_M).1
              simp only [vOf, dif_pos hk₀_lt, dif_pos hk_lt]
              rcases le_total k₀ k with hle | hle
              · exact (pe_ref_chain_edist_le hch hle hk_lt).trans (by exact_mod_cast (show k - k₀ ≤ B_len by omega))
              · rw [SimpleGraph.edist_comm]
                exact (pe_ref_chain_edist_le hch hle hk₀_lt).trans (by exact_mod_cast (show k₀ - k ≤ B_len by omega))
            have hed_ww₀ : H.edist w₀ w ≤ (L : ℕ∞) := by
              calc H.edist w₀ w
                  ≤ H.edist w₀ (vOf k₀) + H.edist (vOf k₀) w := SimpleGraph.edist_triangle
                _ ≤ H.edist w₀ (vOf k₀) + (H.edist (vOf k₀) (vOf k) + H.edist (vOf k) w) :=
                    add_le_add le_rfl SimpleGraph.edist_triangle
                _ ≤ (R : ℕ∞) + (((B_len : ℕ) : ℕ∞) + (R : ℕ∞)) :=
                    add_le_add (by rw [SimpleGraph.edist_comm]; exact hw₀_ed)
                      (add_le_add hed_kk₀ hw_ed)
                _ = ((R + B_len + R : ℕ) : ℕ∞) := by push_cast; ring
                _ ≤ (L : ℕ∞) := by exact_mod_cast (show R + B_len + R ≤ L by dsimp only [B_len]; omega)
            obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top
              (ne_top_of_le_ne_top (ENat.natCast_ne_top L) hed_ww₀)
            have hplen : p.length ≤ L := by rw [← hp] at hed_ww₀; exact_mod_cast hed_ww₀
            exact absurd (pe_ref_chord_dist_gt_L he₀_ch he_ch (Ne.symm hne) hw₀_e₀ hw_e (hJD w₀ hw₀J) p)
              (not_lt.2 hplen)
          rw [he_eq] at hw_e
          rcases Sym2.mem_iff.1 hw_e with rfl | rfl
          · exact mem_union_left _ (by rw [geo_cnt_mem_ball, SimpleGraph.edist_comm]; exact hw_ed)
          · exact mem_union_right _ (by rw [geo_cnt_mem_ball, SimpleGraph.edist_comm]; exact hw_ed)
        have hinj : Set.InjOn vOf (near b) := by
          intro k₁ h₁ k₂ h₂ heq
          have hk₁_lt : k₁ < Lv.length := by
            have := (mem_Ioo.1 (mem_filter.1 (mem_filter.1 (mem_coe.1 h₁)).1).1).2; omega
          have hk₂_lt : k₂ < Lv.length := by
            have := (mem_Ioo.1 (mem_filter.1 (mem_filter.1 (mem_coe.1 h₂)).1).1).2; omega
          simp only [vOf, dif_pos hk₁_lt, dif_pos hk₂_lt] at heq
          exact (List.nodup_iff_injective_getElem.1 hnd (a₁ := ⟨k₁, hk₁_lt⟩) (a₂ := ⟨k₂, hk₂_lt⟩) heq
            |> congrArg Fin.val)
        calc (near b).card
            = ((near b).image vOf).card := (card_image_of_injOn hinj).symm
          _ ≤ (geo_cnt_ball H u₀ R ∪ geo_cnt_ball H v₀ R).card := card_le_card hsub_balls
          _ ≤ (geo_cnt_ball H u₀ R).card + (geo_cnt_ball H v₀ R).card := card_union_le _ _
          _ ≤ 3 * d ^ R + 3 * d ^ R :=
              add_le_add (geo_cnt_ball_card hd hdeg u₀ R) (geo_cnt_ball_card hd hdeg v₀ R)
          _ = 6 * d ^ R := by ring
    · rw [not_nonempty_iff_eq_empty.1 hem, card_empty]; exact Nat.zero_le _
  -- Split Midx into near = biUnion near and far = Midx \ near
  let allNear := (range numB).biUnion near
  have hwt_le1 : ∀ k, expDistWt H δ (vOf k) (wStar H X par J) ≤ 1 := fun k => by
    have := pe_ref_expDistWt_le_of_edist_ge (H := H) hδ.le (vOf k) (wStar H X par J) 0 (by simp)
    simp only [Nat.cast_zero, mul_zero, neg_zero, Real.exp_zero] at this
    exact this
  have hnear_sum : ∑ k ∈ Midx ∩ allNear, expDistWt H δ (vOf k) (wStar H X par J) ≤
      (numB : ℝ) * (6 * (d : ℝ) ^ R) := by
    calc ∑ k ∈ Midx ∩ allNear, expDistWt H δ (vOf k) (wStar H X par J)
        ≤ ∑ k ∈ allNear, expDistWt H δ (vOf k) (wStar H X par J) :=
          sum_le_sum_of_subset_of_nonneg inter_subset_right (fun _ _ _ => expDistWt_nonneg ..)
      _ ≤ ∑ b ∈ range numB, ∑ k ∈ near b, expDistWt H δ (vOf k) (wStar H X par J) :=
          pe_ref_sum_biUnion_le _ (fun _ => expDistWt_nonneg ..)
      _ ≤ ∑ _b ∈ range numB, (6 * (d : ℝ) ^ R) := sum_le_sum fun b _ => by
          calc ∑ k ∈ near b, expDistWt H δ (vOf k) (wStar H X par J)
              ≤ ∑ _k ∈ near b, (1 : ℝ) := sum_le_sum fun k _ => hwt_le1 k
            _ = ((near b).card : ℝ) := by simp
            _ ≤ 6 * (d : ℝ) ^ R := by exact_mod_cast hnear_card b
      _ = (numB : ℝ) * (6 * (d : ℝ) ^ R) := by rw [sum_const, card_range, nsmul_eq_mul]
  have hfar_sum : ∑ k ∈ Midx \ allNear, expDistWt H δ (vOf k) (wStar H X par J) ≤
      (t : ℝ) * (ε / 2) := by
    have hpt_far : ∀ k ∈ Midx \ allNear, expDistWt H δ (vOf k) (wStar H X par J) ≤ ε / 2 := by
      intro k hk
      obtain ⟨hkM, hkNot⟩ := mem_sdiff.1 hk
      obtain ⟨b, hbR, hkb⟩ := mem_biUnion.1 (hcov hkM)
      have hgt : ¬ setEDist H (vOf k) (wStar H X par J) ≤ (R : ℕ∞) := fun hle =>
        hkNot (mem_biUnion.2 ⟨b, hbR, mem_filter.2 ⟨hkb, hle⟩⟩)
      have hge : ((R + 1 : ℕ) : ℕ∞) ≤ setEDist H (vOf k) (wStar H X par J) := by
        cases hed : setEDist H (vOf k) (wStar H X par J) with
        | top => exact le_top
        | coe m =>
          rw [hed] at hgt
          have : R < m := by exact_mod_cast lt_of_not_ge hgt
          exact_mod_cast (show R + 1 ≤ m by omega)
      refine (pe_ref_expDistWt_le_of_edist_ge hδ.le (vOf k) (wStar H X par J) (R + 1) hge).trans ?_
      push_cast; exact hR
    have hcard_far : ((Midx \ allNear).card : ℝ) ≤ (t : ℝ) := by
      have h1 : (Midx \ allNear).card ≤ Midx.card := card_le_card sdiff_subset
      have h2 : Midx.card ≤ t := by dsimp only [Midx, t]; rw [Nat.card_Ioo]; omega
      exact_mod_cast h1.trans h2
    calc ∑ k ∈ Midx \ allNear, expDistWt H δ (vOf k) (wStar H X par J)
        ≤ ∑ _k ∈ Midx \ allNear, (ε / 2) := sum_le_sum hpt_far
      _ = ((Midx \ allNear).card : ℝ) * (ε / 2) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (t : ℝ) * (ε / 2) := mul_le_mul_of_nonneg_right hcard_far (by linarith)
  have hnumB_le : (numB : ℝ) ≤ (t : ℝ) / ((L : ℝ) - 2 * (R : ℝ)) + 1 := by
    have hBL_cast : (B_len : ℝ) = (L : ℝ) - 2 * (R : ℝ) := by
      dsimp only [B_len]
      have hle : 2 * R ≤ L := by omega
      rw [Nat.cast_sub hle]; push_cast; ring
    have hBL_pos : (0 : ℝ) < (B_len : ℝ) := by exact_mod_cast hB_pos
    have hdiv : ((t / B_len : ℕ) : ℝ) ≤ (t : ℝ) / (B_len : ℝ) := by
      rw [le_div_iff₀ hBL_pos]
      exact_mod_cast Nat.div_mul_le_self t B_len
    dsimp only [numB]; push_cast; rw [← hBL_cast]; linarith
  have hnum_prod : (numB : ℝ) * (6 * (d : ℝ) ^ R) ≤ 6 * (d : ℝ) ^ R + (t : ℝ) * (ε / 2) := by
    have h6nn : 0 ≤ 6 * (d : ℝ) ^ R := by positivity
    have hstep : (numB : ℝ) * (6 * (d : ℝ) ^ R) ≤
        ((t : ℝ) / ((L : ℝ) - 2 * (R : ℝ)) + 1) * (6 * (d : ℝ) ^ R) :=
      mul_le_mul_of_nonneg_right hnumB_le h6nn
    have hrat_mul : (t : ℝ) * ((6 * (d : ℝ) ^ R) / ((L : ℝ) - 2 * (R : ℝ))) ≤ (t : ℝ) * (ε / 2) :=
      mul_le_mul_of_nonneg_left hL_rat (Nat.cast_nonneg t)
    calc (numB : ℝ) * (6 * (d : ℝ) ^ R)
        ≤ ((t : ℝ) / ((L : ℝ) - 2 * (R : ℝ)) + 1) * (6 * (d : ℝ) ^ R) := hstep
      _ = 6 * (d : ℝ) ^ R + (t : ℝ) * ((6 * (d : ℝ) ^ R) / ((L : ℝ) - 2 * (R : ℝ))) := by ring
      _ ≤ 6 * (d : ℝ) ^ R + (t : ℝ) * (ε / 2) := add_le_add le_rfl hrat_mul
  have hpart : ∑ k ∈ Midx, expDistWt H δ (vOf k) (wStar H X par J) =
      (∑ k ∈ Midx \ allNear, expDistWt H δ (vOf k) (wStar H X par J)) +
      (∑ k ∈ Midx ∩ allNear, expDistWt H δ (vOf k) (wStar H X par J)) := by
    rw [← sum_union (disjoint_sdiff_inter Midx allNear), sdiff_union_inter]
  linarith

/-! ### Multiple-crossing path structure -/

private lemma pe_ref_multi_struct {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {X : Finset V} {par : V → Option V}
    {L : ℕ} (hpar : IsBFSForest H X par)
    {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder H ord)
    {J Y' : Finset V} (hJD : ∀ v ∈ J, v ∉ crowdSet H X par L)
    {i j : V} {Γ : List (Finset V × V)}
    (hiX : i ∈ X) (hjX : j ∈ X) (hiY' : i ∈ Y') (hjY' : j ∈ Y')
    (hij : i ≠ j) (hiJ : i ∈ J)
    (hΓ : Γ ∈ SCGen.opaths ord J i j) (hne1 : nChords H X par i Γ ≠ 1) :
    2 ≤ nChords H X par i Γ ∧
    ∃ (r₁ r_last : ℕ) (hr₁ : r₁ < Γ.length) (hr_last : r_last < Γ.length),
      let cp := pe_ref_chordPos H X par i Γ
      let Lv := opVerts i Γ
      let t := r_last + 1 - r₁
      let x := Lv[r₁]'(by simp [Lv, opVerts]; omega)
      let x' := Lv[r₁ + 1]'(by simp [Lv, opVerts]; omega)
      let y' := Lv[r_last]'(by simp [Lv, opVerts]; omega)
      let y := Lv[r_last + 1]'(by simp [Lv, opVerts]; omega)
      (∃ hpos : 0 < cp.length, r₁ = cp[0]'hpos ∧ r_last = cp[cp.length - 1]'(by omega)) ∧
      r₁ < r_last ∧ 2 ≤ t ∧ t ≤ Fintype.card V ∧
      (x, x') ∈ chordPairs H X par ∧ (y, y') ∈ chordPairs H X par ∧
      r₁ = depth H X x ∧ Γ.length - (r_last + 1) = depth H X y ∧
      treeRoot H X par x = i ∧ treeRoot H X par y = j ∧
      (∀ s (hs : s ≤ r₁), Lv[s]'(by simp [Lv, opVerts]; omega) = armAt H X par x (r₁ - s)) ∧
      (∀ s (hs : s ≤ depth H X y) (hlt : r_last + 1 + s < Lv.length),
        Lv[r_last + 1 + s]'hlt = armAt H X par y s) ∧
      Usable H X par J Y' (x, x') ∧ Usable H X par J Y' (y, y') ∧
      Crowded H X par t s(x, x') ∧ Crowded H X par t s(y, y') ∧
      (nChords H X par i Γ : ℝ) ≤ 1 + (t : ℝ) / ((L : ℝ) + 2) ∧
      Lv.toFinset ⊆ armSet H X par x ∪ armSet H X par y ∪
        (Ioo r₁ (r_last + 1)).image (fun k => if hk : k < Lv.length then Lv[k]'hk else i) := by
  set Lv := opVerts i Γ
  obtain ⟨hnd, hch, hsub, hlast, hhead⟩ := pe_ref_opathsN_spec hord (J.card + 1) J i j Γ hiJ hΓ
  change Lv.Nodup at hnd
  change Lv.IsChain H.Adj at hch
  change ∀ v ∈ Lv, v ∈ J at hsub
  change Lv.getLast? = some j at hlast
  have hLlen : Lv.length = Γ.length + 1 := by simp [Lv, opVerts]
  have hLlen_op : (opVerts i Γ).length = Γ.length + 1 := hLlen
  have hLv_root : ∀ v ∈ Lv, Rooted H X v := by
    intro v hv
    obtain ⟨k, hk, hkeq⟩ := List.getElem_of_mem hv
    have hed := pe_ref_chain_edist_le hch (Nat.zero_le k) hk
    have h0 : Lv[0]'(by omega) = i := by simp [Lv, opVerts]
    rw [h0, hkeq] at hed
    exact ⟨i, hiX, (SimpleGraph.edist_ne_top_iff_reachable.1
      (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hed)).symm⟩
  -- First show nChords ≠ 0 (hence ≥ 2)
  have hge2 : 2 ≤ nChords H X par i Γ := by
    have hne0 : nChords H X par i Γ ≠ 0 := by
      intro h0
      have hfor : Lv.IsChain (forestG H par).Adj := by
        rw [List.isChain_iff_getElem]
        intro k hk
        have hadj := (List.isChain_iff_getElem.1 hch) k hk
        have hnc : s(Lv[k]'(by omega), Lv[k + 1]'(by omega)) ∉ chords H X par := by
          intro hmem
          have hpos : k ∈ pe_ref_chordPos H X par i Γ := by
            rw [pe_ref_mem_chordPos]; exact ⟨by omega, hmem⟩
          have hlen_pos : 0 < (pe_ref_chordPos H X par i Γ).length :=
            List.length_pos_of_mem hpos
          rw [pe_ref_chordPos_length] at hlen_pos; omega
        exact pe_ref_forestAdj_of_not_chord hadj (hLv_root _ (List.getElem_mem _)) hnc
      have hi_mem : i ∈ Lv := by simp [Lv, opVerts]
      have hj_mem : j ∈ Lv := List.mem_of_getLast? hlast
      have htr := pe_ref_treeRoot_of_forestChain hpar hfor i hi_mem j hj_mem
      have htri : treeRoot H X par i = i := by
        unfold treeRoot; rw [geo_space_depth_mem (H := H) hiX]; rfl
      have htrj : treeRoot H X par j = j := by
        unfold treeRoot; rw [geo_space_depth_mem (H := H) hjX]; rfl
      rw [htri, htrj] at htr
      exact hij htr
    omega
  set cp := pe_ref_chordPos H X par i Γ
  have hcp_len : cp.length = nChords H X par i Γ := pe_ref_chordPos_length H X par i Γ
  have hcp_pos : 0 < cp.length := by omega
  have hcp_pw : cp.Pairwise (· < ·) := pe_ref_chordPos_pairwise H X par i Γ
  set r₁ := cp[0]'hcp_pos
  set r_last := cp[cp.length - 1]'(by omega)
  have hr₁_mem : r₁ ∈ cp := List.getElem_mem _
  have hr_last_mem : r_last ∈ cp := List.getElem_mem _
  obtain ⟨hr₁_lt, hch_first⟩ := pe_ref_mem_chordPos.1 hr₁_mem
  obtain ⟨hr_last_lt, hch_last⟩ := pe_ref_mem_chordPos.1 hr_last_mem
  have hr₁_lt_last : r₁ < r_last :=
    (List.pairwise_iff_getElem.1 hcp_pw) 0 (cp.length - 1) hcp_pos (by omega) (by omega)
  set t := r_last + 1 - r₁
  have ht_ge2 : 2 ≤ t := by omega
  have ht_le_card : t ≤ Fintype.card V := by
    have hnd_card : Lv.length ≤ Fintype.card V := hnd.length_le_card
    omega
  set x := Lv[r₁]'(by omega)
  set x' := Lv[r₁ + 1]'(by omega)
  set y' := Lv[r_last]'(by omega)
  set y := Lv[r_last + 1]'(by omega)
  have hxx'_cp : (x, x') ∈ chordPairs H X par := mem_filter.2 ⟨mem_univ _, hch_first⟩
  have hyy'_cp : (y, y') ∈ chordPairs H X par :=
    mem_filter.2 ⟨mem_univ _, by rw [Sym2.eq_swap]; exact hch_last⟩
  -- Initial arm: Lv.take (r₁ + 1) is a forest chain from i to x
  have htake_for : (Lv.take (r₁ + 1)).IsChain (forestG H par).Adj := by
    rw [List.isChain_iff_getElem]
    intro k hk
    rw [List.length_take] at hk
    simp only [List.getElem_take]
    have hadj := (List.isChain_iff_getElem.1 hch) k (by omega)
    have hnc : s(Lv[k]'(by omega), Lv[k + 1]'(by omega)) ∉ chords H X par := by
      intro hm
      have hkcp : k ∈ cp := by rw [pe_ref_mem_chordPos]; exact ⟨by omega, hm⟩
      obtain ⟨idx, hidx, hidx_eq⟩ := List.getElem_of_mem hkcp
      have hge_r1 : r₁ ≤ k := by
        rcases Nat.eq_zero_or_pos idx with rfl | hpos
        · exact le_of_eq hidx_eq
        · exact (List.pairwise_iff_getElem.1 hcp_pw 0 idx hcp_pos hidx hpos).le.trans (le_of_eq hidx_eq)
      omega
    exact pe_ref_forestAdj_of_not_chord hadj (hLv_root _ (List.getElem_mem _)) hnc
  have htake_h : (Lv.take (r₁ + 1)).head? = some i := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by rw [List.length_take]; omega),
      List.getElem_take]; simp [Lv, opVerts]
  have htake_l : (Lv.take (r₁ + 1)).getLast? = some x := by
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by rw [List.length_take]; omega),
      List.getElem_take]
    have hlen_t : (Lv.take (r₁ + 1)).length - 1 = r₁ := by rw [List.length_take]; omega
    simp only [hlen_t]; rfl
  obtain ⟨_, hdep_x, htrx, harm_x⟩ :=
    pe_ref_forest_from_root_arm hpar hnd.take htake_for hiX htake_h htake_l
  have hr₁_eq_dep : r₁ = depth H X x := by
    rw [List.length_take] at hdep_x; omega
  have harm_x' : ∀ s (hs : s ≤ r₁), Lv[s]'(by omega) = armAt H X par x (r₁ - s) := by
    intro s hs
    have h1 := harm_x s (by rw [List.length_take]; omega)
    have hlen_tk : (Lv.take (r₁ + 1)).length - 1 = r₁ := by rw [List.length_take]; omega
    rw [List.getElem_take, hlen_tk] at h1
    exact h1
  -- Final arm: Lv.drop (r_last + 1) is a forest chain from y to j
  have hdrop_for : (Lv.drop (r_last + 1)).IsChain (forestG H par).Adj := by
    rw [List.isChain_iff_getElem]
    intro k hk
    rw [List.length_drop] at hk
    simp only [List.getElem_drop]
    have hadj := (List.isChain_iff_getElem.1 hch) (r_last + 1 + k) (by omega)
    have hnc : s(Lv[r_last + 1 + k]'(by omega), Lv[r_last + 1 + k + 1]'(by omega)) ∉ chords H X par := by
      intro hm
      have hkcp : r_last + 1 + k ∈ cp := by rw [pe_ref_mem_chordPos]; exact ⟨by omega, hm⟩
      obtain ⟨idx, hidx, hidx_eq⟩ := List.getElem_of_mem hkcp
      have hle_last : r_last + 1 + k ≤ r_last := by
        rcases eq_or_lt_of_le (show idx ≤ cp.length - 1 by omega) with hEq | hlt
        · rw [← hidx_eq]; subst hEq; exact le_rfl
        · exact (le_of_eq hidx_eq.symm).trans
            (List.pairwise_iff_getElem.1 hcp_pw idx (cp.length - 1) hidx (by omega) hlt).le
      omega
    simpa [Nat.add_assoc] using pe_ref_forestAdj_of_not_chord hadj
      (hLv_root _ (List.getElem_mem _)) hnc
  have hdrop_h : (Lv.drop (r_last + 1)).head? = some y := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by rw [List.length_drop]; omega),
      List.getElem_drop]
  have hdrop_l : (Lv.drop (r_last + 1)).getLast? = some j := by
    rw [List.getLast?_drop, if_neg (by omega)]; exact hlast
  obtain ⟨_, hdep_y, htry, harm_y⟩ :=
    pe_ref_forest_to_root_arm hpar hnd.drop hdrop_for hjX hdrop_h hdrop_l
  have hlen_y : Γ.length - (r_last + 1) = depth H X y := by
    rw [List.length_drop] at hdep_y; omega
  have harm_y' : ∀ s (hs : s ≤ depth H X y) (hlt : r_last + 1 + s < Lv.length),
      Lv[r_last + 1 + s]'hlt = armAt H X par y s := by
    intro s hs hlt
    have h1 := harm_y s (by rw [List.length_drop]; omega)
    simpa [List.getElem_drop] using h1
  -- Usable (x, x') and Usable (y, y')
  have hux : Usable H X par J Y' (x, x') := by
    refine ⟨hsub _ (List.getElem_mem _), hsub _ (List.getElem_mem _), ?_, by dsimp only; rw [htrx]; exact hiY'⟩
    intro v hv
    obtain ⟨s, hs, rfl⟩ := mem_image.1 hv
    have hs' : s ≤ r₁ := by rw [hr₁_eq_dep]; exact Nat.lt_succ_iff.1 (mem_range.1 hs)
    have heq := harm_x' (r₁ - s) (by omega)
    rw [show r₁ - (r₁ - s) = s by omega] at heq
    rw [← heq]; exact hsub _ (List.getElem_mem _)
  have huy : Usable H X par J Y' (y, y') := by
    refine ⟨hsub _ (List.getElem_mem _), hsub _ (List.getElem_mem _), ?_, by dsimp only; rw [htry]; exact hjY'⟩
    intro v hv
    obtain ⟨s, hs, rfl⟩ := mem_image.1 hv
    have hs' : s ≤ depth H X y := Nat.lt_succ_iff.1 (mem_range.1 hs)
    rw [← harm_y' s hs' (by omega)]; exact hsub _ (List.getElem_mem _)
  -- Distinctness of chords at different positions along Lv
  have hch_ne_of_lt : ∀ (a b : ℕ) (hab : a < b) (hb : b < Γ.length),
      s(Lv[a]'(by omega), Lv[a + 1]'(by omega)) ≠ s(Lv[b]'(by omega), Lv[b + 1]'(by omega)) := by
    intro a b hab hb heq
    have hinj := List.nodup_iff_injective_getElem.1 hnd
    rcases Sym2.eq_iff.1 heq with ⟨h1, _⟩ | ⟨h1, _⟩
    · have hval : a = b := congrArg Fin.val (hinj (a₁ := ⟨a, by omega⟩) (a₂ := ⟨b, by omega⟩) h1); omega
    · have hval : a = b + 1 := congrArg Fin.val (hinj (a₁ := ⟨a, by omega⟩) (a₂ := ⟨b + 1, by omega⟩) h1); omega
  -- Crowded t s(x, x') and Crowded t s(y, y')
  have hed_x'y' : H.edist x' y' ≤ ((r_last - (r₁ + 1) : ℕ) : ℕ∞) :=
    pe_ref_chain_edist_le hch (by omega) (by omega)
  obtain ⟨p_mid, hp_mid⟩ := SimpleGraph.exists_walk_of_edist_ne_top
    (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hed_x'y')
  have hp_mid_len : p_mid.length ≤ t := by
    have : p_mid.length ≤ r_last - (r₁ + 1) := by rw [← hp_mid] at hed_x'y'; exact_mod_cast hed_x'y'
    omega
  have hne_fl : s(x, x') ≠ s(y', y) := hch_ne_of_lt r₁ r_last hr₁_lt_last hr_last_lt
  have hcr_x : Crowded H X par t s(x, x') :=
    ⟨s(y', y), hch_last, hne_fl.symm, x', Sym2.mem_mk_right _ _, y', Sym2.mem_mk_left _ _,
      p_mid, hp_mid_len⟩
  have hcr_y : Crowded H X par t s(y, y') :=
    ⟨s(x, x'), hch_first, by rw [Sym2.eq_swap (a := y) (b := y')]; exact hne_fl, y', Sym2.mem_mk_right _ _,
      x', Sym2.mem_mk_right _ _, p_mid.reverse, by simpa using hp_mid_len⟩
  -- Consecutive chord spacing: cp[q] + (L + 2) ≤ cp[q + 1], hence nChords ≤ 1 + t / (L + 2)
  have hstep_gap : ∀ q (hq : q + 1 < cp.length), cp[q]'(by omega) + (L + 2) ≤ cp[q + 1]'hq := by
    intro q hq
    obtain ⟨ha_lt, ha_ch⟩ := pe_ref_mem_chordPos.1 (List.getElem_mem (l := cp) (n := q) (by omega))
    obtain ⟨hb_lt, hb_ch⟩ := pe_ref_mem_chordPos.1 (List.getElem_mem (l := cp) (n := q + 1) hq)
    have hlt_ab : cp[q]'(by omega) < cp[q + 1]'hq :=
      List.pairwise_iff_getElem.1 hcp_pw q (q + 1) (by omega) hq (Nat.lt_succ_self q)
    have hne_ab := hch_ne_of_lt (cp[q]'(by omega)) (cp[q + 1]'hq) hlt_ab hb_lt
    have hed_ab : H.edist (Lv[cp[q]'(by omega) + 1]'(by omega)) (Lv[cp[q + 1]'hq]'(by omega)) ≤
        ((cp[q + 1]'hq - (cp[q]'(by omega) + 1) : ℕ) : ℕ∞) :=
      pe_ref_chain_edist_le hch (by omega) (by omega)
    obtain ⟨pab, hpab⟩ := SimpleGraph.exists_walk_of_edist_ne_top
      (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hed_ab)
    have hpab_le : pab.length ≤ cp[q + 1]'hq - (cp[q]'(by omega) + 1) := by
      rw [← hpab] at hed_ab; exact_mod_cast hed_ab
    have hgt_L := pe_ref_chord_dist_gt_L ha_ch hb_ch hne_ab (Sym2.mem_mk_right _ _)
      (Sym2.mem_mk_left _ _)
      (hJD _ (hsub _ (List.getElem_mem (l := Lv) (n := cp[q]'(by omega) + 1) (by omega)))) pab
    omega
  have hcum_gap : ∀ q (hq : q < cp.length), r₁ + q * (L + 2) ≤ cp[q]'hq := by
    intro q
    induction q with
    | zero => intro _; simp [r₁]
    | succ q ih =>
      intro hq
      have h1 := ih (by omega)
      have h2 := hstep_gap q hq
      have : (q + 1) * (L + 2) = q * (L + 2) + (L + 2) := by ring
      omega
  have hnch_bd : (nChords H X par i Γ : ℝ) ≤ 1 + (t : ℝ) / ((L : ℝ) + 2) := by
    have hnat : (cp.length - 1) * (L + 2) ≤ t := by
      have := hcum_gap (cp.length - 1) (by omega); omega
    have hreal : (((cp.length - 1 : ℕ) : ℝ)) * ((L : ℝ) + 2) ≤ (t : ℝ) := by
      exact_mod_cast hnat
    have hcast_sub : ((cp.length - 1 : ℕ) : ℝ) = (nChords H X par i Γ : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), hcp_len]; simp
    rw [hcast_sub] at hreal
    have hLpos : (0 : ℝ) < (L : ℝ) + 2 := by positivity
    rw [← sub_le_iff_le_add', le_div_iff₀ hLpos]
    exact hreal
  -- Cover Lv.toFinset by armSet x ∪ armSet y ∪ middle image
  have htoFin_sub : Lv.toFinset ⊆ armSet H X par x ∪ armSet H X par y ∪
      (Ioo r₁ (r_last + 1)).image (fun k => if hk : k < Lv.length then Lv[k]'hk else i) := by
    intro v hv
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.1 hv)
    by_cases h1 : k ≤ r₁
    · exact mem_union_left _ (mem_union_left _ (by
        rw [harm_x' k h1]; exact mem_image.2 ⟨r₁ - k, mem_range.2 (by omega), rfl⟩))
    · by_cases h2 : r_last + 1 ≤ k
      · exact mem_union_left _ (mem_union_right _ (by
          have hks : k - (r_last + 1) ≤ depth H X y := by omega
          have heq := harm_y' (k - (r_last + 1)) hks (by omega)
          simp only [show r_last + 1 + (k - (r_last + 1)) = k by omega] at heq
          rw [heq]; exact mem_image.2 ⟨k - (r_last + 1), mem_range.2 (by omega), rfl⟩))
      · exact mem_union_right _ (mem_image.2 ⟨k, mem_Ioo.2 ⟨by omega, by omega⟩, by simp [hk]⟩)
  exact ⟨hge2, r₁, r_last, hr₁_lt, hr_last_lt, ⟨hcp_pos, rfl, rfl⟩, hr₁_lt_last, ht_ge2, ht_le_card,
    hxx'_cp, hyy'_cp, hr₁_eq_dep, hlen_y, htrx, htry, harm_x', harm_y', hux, huy, hcr_x, hcr_y,
    hnch_bd, htoFin_sub⟩

/-! ### L² norm of the crowded usable-endpoint vector `h_t` and middle-entry helpers -/

open Classical in
private def pe_ref_hVec {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) (X : Finset V) (par : V → Option V) (J Y' : Finset V)
    (p : V → ℝ) (Wstar : Finset V) (C₁ δ : ℝ) (t : ℕ) (x : V) : ℝ :=
  if hx : ∃ x', (x, x') ∈ chordPairs H X par ∧ Usable H X par J Y' (x, x') ∧
      Crowded H X par t s(x, x') then
    gArm H X par p x * Real.exp (C₁ * alphaArm H X par δ Wstar x hx.choose)
  else 0

open Classical in
private def pe_ref_midEntries {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) (X : Finset V) (d : ℕ) (par : V → Option V)
    (ord : Finset V → V → List V) (J : Finset V) :
    Finset (ℕ × V × V × (Finset V × V) × List (Fin d)) :=
  (Icc 1 (Fintype.card V)).biUnion fun t =>
    (univ : Finset V).biUnion fun x =>
      if _ : 1 ≤ t ∧ x ∈ J ∧ Rooted H X x then
        match pe_ref_initState H X par ord J x with
        | none => ∅
        | some p₀ =>
          if _ : p₀.1 ⊆ J ∧ p₀.2 = x ∧ x ∈ p₀.1 then
            (univ : Finset V).biUnion fun y =>
              (SCGen.kids (p₀.1.erase x) (ord p₀.1 x)).toFinset.biUnion fun p₁ =>
                ((pe_ref_wordsOfLen d (t - 1)).filter
                  (fun γ => (SCGen.opState ord p₁ γ).map Prod.snd = some y)).image
                    (fun γ => (t, x, y, p₁, γ))
          else ∅
      else ∅

private def pe_ref_entryW {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (d : ℕ) (act : V → ℝ)
    (ord : Finset V → V → List V) (C_pre c_star : ℝ) (hVec : ℕ → V → ℝ)
    (e : ℕ × V × V × (Finset V × V) × List (Fin d)) : ℝ :=
  let t := e.1
  let x := e.2.1
  let y := e.2.2.1
  let p₁ := e.2.2.2.1
  let γ := e.2.2.2.2
  C_pre * Real.exp ((c_star / 2) * (t : ℝ)) *
    (hVec t x * (∏ s ∈ range t, (1 - SCGen.opZ H act ord p₁.1 p₁.2 (γ.take s))) * hVec t y)

open Classical in
private lemma pe_ref_ht_l2 {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {X : Finset V} {par : V → Option V}
    {d L : ℕ} (hd : 2 ≤ d) {a C₁ A δ cmax : ℝ} (hC₁ : 0 ≤ C₁) (hA : 2 * C₁ ≤ A)
    (hcmax : 0 < cmax) (hcRef : ∀ u : ℝ, 0 ≤ u → u ≤ 1 - a → cRef d u ≤ cmax)
    {Y' Y D ω : Finset V} {u : V → ℝ} (hu : LabelsAdm a X Y' Y u)
    (hJD : ∀ v ∈ jSet H (extAct d X u) D ω, v ∉ crowdSet H X par L)
    (t : ℕ) :
    let act := extAct d X u
    let J := jSet H act D ω
    let p := hcOcc H act J
    let Wstar := wStar H X par J
    ∑ x, pe_ref_hVec H X par J Y' p Wstar C₁ δ t x ^ 2 ≤
      s9Lhs H X d par u Y' Y D A δ ω + 2 * cmax ^ 2 * crowdW H X d par t := by
  intro act J p Wstar
  let U_t := (univ : Finset V).filter (fun x =>
    ∃ x', (x, x') ∈ chordPairs H X par ∧ Usable H X par J Y' (x, x') ∧ Crowded H X par t s(x, x'))
  let h_t : V → ℝ := pe_ref_hVec H X par J Y' p Wstar C₁ δ t
  have hA0 : 0 ≤ A := by linarith
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hdi0 : (0 : ℝ) ≤ (d : ℝ)⁻¹ := inv_nonneg.2 hd0.le
  have hdi1 : (d : ℝ)⁻¹ ≤ 1 := by rw [inv_le_one_iff₀]; right; linarith
  -- Restrict sum to U_t
  have hsum_Ut : ∑ x, h_t x ^ 2 = ∑ x ∈ U_t, h_t x ^ 2 := by
    symm; refine sum_subset (subset_univ _) fun x _ hnot => ?_
    have hnex : ¬ ∃ x', (x, x') ∈ chordPairs H X par ∧ Usable H X par J Y' (x, x') ∧
        Crowded H X par t s(x, x') := fun h => hnot (mem_filter.2 ⟨mem_univ _, h⟩)
    simp [h_t, pe_ref_hVec, dif_neg hnex]
  change ∑ x, h_t x ^ 2 ≤ _
  rw [hsum_Ut]
  -- Pointwise bound on U_t
  let partner : ∀ x, x ∈ U_t → V := fun x hx => (mem_filter.1 hx).2.choose
  have hpt : ∀ x (hx : x ∈ U_t), h_t x ^ 2 ≤
      s9Term H X d par u p Wstar A δ (x, partner x hx) +
        cmax ^ 2 * ((d : ℝ)⁻¹) ^ (2 * depth H X x) := by
    intro x hx
    have hex : ∃ x', (x, x') ∈ chordPairs H X par ∧ Usable H X par J Y' (x, x') ∧
        Crowded H X par t s(x, x') := (mem_filter.1 hx).2
    set x' := hex.choose
    have hx'_spec := hex.choose_spec
    have hu_xx' : Usable H X par J Y' (x, x') := hx'_spec.2.1
    have hiY' : treeRoot H X par x ∈ Y' := hu_xx'.2.2.2
    have hui := hu.1 (treeRoot H X par x) hiY'
    have hci : cRef d (u (treeRoot H X par x)) ≤ cmax := hcRef _ hui.1 hui.2
    have hci0 : 0 ≤ cRef d (u (treeRoot H X par x)) := Real.sqrt_nonneg _
    have hα0 : 0 ≤ alphaArm H X par δ Wstar x x' := alphaArm_nonneg ..
    have hht_sq : h_t x ^ 2 = gArm H X par p x ^ 2 *
        Real.exp (2 * C₁ * alphaArm H X par δ Wstar x x') := by
      dsimp only [h_t, pe_ref_hVec]; rw [dif_pos hex, mul_pow, sq (Real.exp _), ← Real.exp_add]
      congr 2; ring
    have hexp_le : Real.exp (2 * C₁ * alphaArm H X par δ Wstar x x') ≤
        Real.exp (A * alphaArm H X par δ Wstar x x') :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hA hα0)
    have hsplit : gArm H X par p x ^ 2 * Real.exp (2 * C₁ * alphaArm H X par δ Wstar x x') ≤
        gArm H X par p x ^ 2 * (Real.exp (A * alphaArm H X par δ Wstar x x') - 1) +
        |gArm H X par p x ^ 2 - cRef d (u (treeRoot H X par x)) ^ 2 *
          ((d : ℝ)⁻¹) ^ (2 * depth H X x)| +
        cRef d (u (treeRoot H X par x)) ^ 2 * ((d : ℝ)⁻¹) ^ (2 * depth H X x) := by
      have h1 : gArm H X par p x ^ 2 * (Real.exp (2 * C₁ * alphaArm H X par δ Wstar x x') - 1) ≤
          gArm H X par p x ^ 2 * (Real.exp (A * alphaArm H X par δ Wstar x x') - 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
      have h2 := le_abs_self (gArm H X par p x ^ 2 -
        cRef d (u (treeRoot H X par x)) ^ 2 * ((d : ℝ)⁻¹) ^ (2 * depth H X x))
      linarith
    have hs9_ge : gArm H X par p x ^ 2 * (Real.exp (A * alphaArm H X par δ Wstar x x') - 1) +
        |gArm H X par p x ^ 2 - cRef d (u (treeRoot H X par x)) ^ 2 *
          ((d : ℝ)⁻¹) ^ (2 * depth H X x)| ≤
        s9Term H X d par u p Wstar A δ (x, x') := by
      unfold s9Term
      have h3 : 0 ≤ ((d : ℝ)⁻¹) ^ (2 * depth H X x) *
          (|p x - pZero d| + |p (treeRoot H X par x) - bRef d (u (treeRoot H X par x))|) := by
        positivity
      linarith
    have hc_sq : cRef d (u (treeRoot H X par x)) ^ 2 * ((d : ℝ)⁻¹) ^ (2 * depth H X x) ≤
        cmax ^ 2 * ((d : ℝ)⁻¹) ^ (2 * depth H X x) :=
      mul_le_mul_of_nonneg_right (sq_le_sq' (by linarith) hci) (pow_nonneg hdi0 _)
    rw [hht_sq]
    change _ ≤ s9Term H X d par u p Wstar A δ (x, x') + cmax ^ 2 * ((d : ℝ)⁻¹) ^ (2 * depth H X x)
    linarith
  -- Sum the two pieces over U_t
  let pairOf : V → V × V := fun x =>
    if hx : x ∈ U_t then (x, partner x hx) else (x, x)
  have hsum1 : ∑ x ∈ U_t, s9Term H X d par u p Wstar A δ (pairOf x) ≤
      s9Lhs H X d par u Y' Y D A δ ω := by
    have hinj : Set.InjOn pairOf U_t := fun x₁ h₁ x₂ h₂ heq => by
      simp only [pairOf, dif_pos (mem_coe.1 h₁), dif_pos (mem_coe.1 h₂), Prod.mk.injEq] at heq
      exact heq.1
    have hsub : U_t.image pairOf ⊆ (chordPairs H X par).filter (Usable H X par J Y') := by
      intro xy hxy
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hxy
      simp only [pairOf, dif_pos hx]
      have hspec := (mem_filter.1 hx).2.choose_spec
      exact mem_filter.2 ⟨hspec.1, hspec.2.1⟩
    have hle1 : ∑ x ∈ U_t, s9Term H X d par u p Wstar A δ (pairOf x) ≤
        ∑ xy ∈ (chordPairs H X par).filter (Usable H X par J Y'),
          s9Term H X d par u p Wstar A δ xy := by
      rw [← sum_image hinj]
      exact sum_le_sum_of_subset_of_nonneg hsub
        (fun xy _ _ => s9Term_nonneg _ _ _ _ _ _ _ hA0 _ _)
    unfold s9Lhs
    have hnn2 : 0 ≤ ∑ xy ∈ (chordPairs H X par).filter (fun xy =>
        ¬ Usable H X par J Y' xy ∧ treeRoot H X par xy.1 ∉ Y \ Y'),
        ((d : ℝ)⁻¹) ^ (2 * depth H X xy.1) := sum_nonneg fun _ _ => by positivity
    linarith
  have hsum2 : ∑ x ∈ U_t, ((d : ℝ)⁻¹) ^ (2 * depth H X x) ≤ 2 * crowdW H X d par t := by
    let edgeOf : V → Sym2 V := fun x => s((pairOf x).1, (pairOf x).2)
    have hmaps : ∀ x ∈ U_t, edgeOf x ∈ (chords H X par).filter (Crowded H X par t) := by
      intro x hx
      have hspec := (mem_filter.1 hx).2.choose_spec
      simp only [edgeOf, pairOf, dif_pos hx]
      exact mem_filter.2 ⟨(mem_filter.1 hspec.1).2, hspec.2.2⟩
    rw [← sum_fiberwise_of_maps_to hmaps]
    unfold crowdW
    rw [← sum_filter, mul_sum]
    refine sum_le_sum fun e he => ?_
    have hcard : (U_t.filter (fun x => edgeOf x = e)).card ≤ 2 := by
      refine geo_cnt_ends_card e _ fun x hx => ?_
      obtain ⟨hxU, heq⟩ := mem_filter.1 hx
      rw [← heq]; simp only [edgeOf, pairOf, dif_pos hxU]; exact Sym2.mem_mk_left _ _
    calc ∑ x ∈ U_t.filter (fun x => edgeOf x = e), ((d : ℝ)⁻¹) ^ (2 * depth H X x)
        ≤ ∑ _x ∈ U_t.filter (fun x => edgeOf x = e), ((d : ℝ)⁻¹) ^ (2 * edgeDepth H X e) := by
          refine sum_le_sum fun x hx => ?_
          obtain ⟨hxU, heq⟩ := mem_filter.1 hx
          have hxe : x ∈ e := by
            rw [← heq]; simp only [edgeOf, pairOf, dif_pos hxU]; exact Sym2.mem_mk_left _ _
          exact pow_le_pow_of_le_one hdi0 hdi1 (Nat.mul_le_mul_left 2 (geo_cnt_edgeDepth_le hxe))
      _ = ((U_t.filter (fun x => edgeOf x = e)).card : ℝ) * ((d : ℝ)⁻¹) ^ (2 * edgeDepth H X e) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ 2 * ((d : ℝ)⁻¹) ^ (2 * edgeDepth H X e) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (pow_nonneg hdi0 _)
  calc ∑ x ∈ U_t, h_t x ^ 2
      ≤ ∑ x ∈ U_t, (s9Term H X d par u p Wstar A δ (pairOf x) +
          cmax ^ 2 * ((d : ℝ)⁻¹) ^ (2 * depth H X x)) :=
        sum_le_sum fun x hx => by
          have := hpt x hx; simpa only [pairOf, dif_pos hx] using this
    _ = ∑ x ∈ U_t, s9Term H X d par u p Wstar A δ (pairOf x) +
          cmax ^ 2 * ∑ x ∈ U_t, ((d : ℝ)⁻¹) ^ (2 * depth H X x) := by
        rw [sum_add_distrib, ← mul_sum]
    _ ≤ s9Lhs H X d par u Y' Y D A δ ω + cmax ^ 2 * (2 * crowdW H X d par t) :=
        add_le_add hsum1 (mul_le_mul_of_nonneg_left hsum2 (sq_nonneg _))
    _ = s9Lhs H X d par u Y' Y D A δ ω + 2 * cmax ^ 2 * crowdW H X d par t := by ring

open Classical in
/-- Exact identity rewriting the sum of `pe_ref_entryW` over `pe_ref_midEntries` into the
quadratic form `C_pre * ∑ t, exp((c_star / 2) t) * ⟨hVec t, M_t hVec t⟩`. -/
private lemma pe_ref_multi_midEntries_sum {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (X : Finset V) (d : ℕ) (par : V → Option V)
    (act : V → ℝ) (ord : Finset V → V → List V) (J : Finset V)
    (C_pre c_star : ℝ) (hVec : ℕ → V → ℝ) :
    ∑ e ∈ pe_ref_midEntries H X d par ord J, pe_ref_entryW H d act ord C_pre c_star hVec e =
      C_pre * ∑ t ∈ Icc 1 (Fintype.card V), Real.exp ((c_star / 2) * (t : ℝ)) *
        ∑ x, ∑ y, hVec t x * pe_ref_midMat H X d par act ord J t x y * hVec t y := by
  rw [mul_sum]
  unfold pe_ref_midEntries
  rw [sum_biUnion]
  · refine sum_congr rfl fun t _ => ?_
    rw [← mul_assoc, mul_sum]
    rw [sum_biUnion]
    · refine sum_congr rfl fun x _ => ?_
      rw [mul_sum]
      by_cases hx_ok : 1 ≤ t ∧ x ∈ J ∧ Rooted H X x
      · simp only [dif_pos hx_ok]
        cases hinit : pe_ref_initState H X par ord J x with
        | none =>
          simp [pe_ref_midMat, hx_ok, hinit]
        | some p₀ =>
          by_cases hp₀ : p₀.1 ⊆ J ∧ p₀.2 = x ∧ x ∈ p₀.1
          · simp only [dif_pos hp₀]
            rw [sum_biUnion]
            · refine sum_congr rfl fun y _ => ?_
              rw [sum_biUnion]
              · simp only [pe_ref_midMat, dif_pos hx_ok, hinit, dif_pos hp₀]
                rw [mul_sum, sum_mul, mul_sum]
                refine sum_congr rfl fun p₁ _ => ?_
                rw [sum_image (fun a _ b _ h => by simpa using h)]
                rw [mul_sum, sum_mul, mul_sum]
                refine sum_congr rfl fun γ _ => ?_
                dsimp only [pe_ref_entryW]
              · intro p₁ _ p₂ _ hne
                dsimp only [Function.onFun]; rw [Finset.disjoint_left]
                intro e h1 h2
                obtain ⟨_, _, rfl⟩ := mem_image.1 h1
                obtain ⟨_, _, hEq⟩ := mem_image.1 h2
                exact hne (congrArg (fun z => z.2.2.2.1) hEq).symm
            · intro y₁ _ y₂ _ hne
              dsimp only [Function.onFun]; rw [Finset.disjoint_left]
              intro e h1 h2
              obtain ⟨_, _, h1'⟩ := mem_biUnion.1 h1
              obtain ⟨_, _, h2'⟩ := mem_biUnion.1 h2
              obtain ⟨_, _, rfl⟩ := mem_image.1 h1'
              obtain ⟨_, _, hEq⟩ := mem_image.1 h2'
              exact hne (congrArg (fun z => z.2.2.1) hEq).symm
          · simp [pe_ref_midMat, hx_ok, hinit, hp₀]
      · simp [pe_ref_midMat, hx_ok]
    · intro x₁ _ x₂ _ hne
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro e h1 h2
      have hx_eq : ∀ {z}, e ∈ (if _ : 1 ≤ t ∧ z ∈ J ∧ Rooted H X z then
          match pe_ref_initState H X par ord J z with
          | none => ∅
          | some p₀ => if _ : p₀.1 ⊆ J ∧ p₀.2 = z ∧ z ∈ p₀.1 then
              (univ : Finset V).biUnion fun y =>
                (SCGen.kids (p₀.1.erase z) (ord p₀.1 z)).toFinset.biUnion fun p₁ =>
                  ((pe_ref_wordsOfLen d (t - 1)).filter
                    (fun γ => (SCGen.opState ord p₁ γ).map Prod.snd = some y)).image
                      (fun γ => (t, z, y, p₁, γ))
            else ∅
          else ∅) → e.2.1 = z := by
        intro z hz
        by_cases hc1 : 1 ≤ t ∧ z ∈ J ∧ Rooted H X z
        · rw [dif_pos hc1] at hz
          cases hinit : pe_ref_initState H X par ord J z with
          | none => rw [hinit] at hz; simp at hz
          | some p₀ =>
            rw [hinit] at hz; dsimp only at hz
            by_cases hc2 : p₀.1 ⊆ J ∧ p₀.2 = z ∧ z ∈ p₀.1
            · rw [dif_pos hc2] at hz
              obtain ⟨_, _, h'⟩ := mem_biUnion.1 hz
              obtain ⟨_, _, h''⟩ := mem_biUnion.1 h'
              obtain ⟨_, _, rfl⟩ := mem_image.1 h''
              rfl
            · rw [dif_neg hc2] at hz; simp at hz
        · rw [dif_neg hc1] at hz; simp at hz
      exact hne ((hx_eq h1).symm.trans (hx_eq h2))
  · intro t₁ _ t₂ _ hne
    dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro e h1 h2
    have ht_eq : ∀ {s}, e ∈ ((univ : Finset V).biUnion fun x =>
        if _ : 1 ≤ s ∧ x ∈ J ∧ Rooted H X x then
          match pe_ref_initState H X par ord J x with
          | none => ∅
          | some p₀ => if _ : p₀.1 ⊆ J ∧ p₀.2 = x ∧ x ∈ p₀.1 then
              (univ : Finset V).biUnion fun y =>
                (SCGen.kids (p₀.1.erase x) (ord p₀.1 x)).toFinset.biUnion fun p₁ =>
                  ((pe_ref_wordsOfLen d (s - 1)).filter
                    (fun γ => (SCGen.opState ord p₁ γ).map Prod.snd = some y)).image
                      (fun γ => (s, x, y, p₁, γ))
            else ∅
          else ∅) → e.1 = s := by
      intro s hs
      obtain ⟨x, _, hx⟩ := mem_biUnion.1 hs
      by_cases hc1 : 1 ≤ s ∧ x ∈ J ∧ Rooted H X x
      · rw [dif_pos hc1] at hx
        cases hinit : pe_ref_initState H X par ord J x with
        | none => rw [hinit] at hx; simp at hx
        | some p₀ =>
          rw [hinit] at hx; dsimp only at hx
          by_cases hc2 : p₀.1 ⊆ J ∧ p₀.2 = x ∧ x ∈ p₀.1
          · rw [dif_pos hc2] at hx
            obtain ⟨_, _, h'⟩ := mem_biUnion.1 hx
            obtain ⟨_, _, h''⟩ := mem_biUnion.1 h'
            obtain ⟨_, _, rfl⟩ := mem_image.1 h''
            rfl
          · rw [dif_neg hc2] at hx; simp at hx
      · rw [dif_neg hc1] at hx; simp at hx
    exact hne ((ht_eq h1).symm.trans (ht_eq h2))

/-- Pointwise factorization bound on one multiple-crossing ordered path `Γ`. -/
private lemma pe_ref_multi_triple_bd {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {X : Finset V} {par : V → Option V}
    {d L R : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, H.degree v ≤ d + 1) (hpar : IsBFSForest H X par)
    {a δ ε_sl c_star C_S11 C₁ : ℝ} (ha : 0 < a) (hδ0 : 0 < δ) (hε_pos : 0 < ε_sl)
    (hC₁_pos : 0 < C₁) (hC₁_ge : C_S11 ≤ C₁) (hε_eq : ε_sl = c_star / (4 * C₁))
    (hR_exp : Real.exp (-(δ * ((R : ℝ) + 1))) ≤ ε_sl / 2)
    (hL_ge2R : 2 * R + 2 ≤ L)
    (hL_rat : (6 * (d : ℝ) ^ R) / ((L : ℝ) - 2 * (R : ℝ)) ≤ ε_sl / 2)
    (hL_ch : C₁ / ((L : ℝ) + 2) ≤ c_star / 4)
    {Y' Y ω : Finset V} {u : V → ℝ} (hu : LabelsAdm a X Y' Y u)
    {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder H ord)
    {i j : V} (hiY' : i ∈ Y') (hjY' : j ∈ Y')
    (hiJ : i ∈ jSet H (extAct d X u) (crowdSet H X par L) ω)
    {Γ : List (Finset V × V)}
    (hΓ_op : Γ ∈ SCGen.opaths ord (jSet H (extAct d X u) (crowdSet H X par L) ω) i j)
    {r₁ r_last : ℕ} (hr₁ : r₁ < Γ.length) (hr_last : r_last < Γ.length)
    (hr₁_lt_last : r₁ < r_last)
    {p₁ : Finset V × V} {γ : List (Fin d)}
    (hst_k : ∀ k (hk : k ∈ Ico r₁ (r_last + 1)),
      SCGen.opState ord p₁ (γ.take (k - r₁)) = some (Γ[k]'(by have := (mem_Ico.1 hk).2; omega)))
    (hs11 : ∑ k ∈ range r₁ ∪ Ico (r_last + 1) Γ.length,
      (if hk : k < Γ.length then
        |Real.log (SCGen.occf H (extAct d X u) Γ[k].1 Γ[k].2 /
          SCGen.occf H (extAct d X u) ((jSet H (extAct d X u) (crowdSet H X par L) ω).erase
            ((opVerts i Γ)[k]'(by simp [opVerts]; omega))) Γ[k].2)|
      else 0) ≤
      C_S11 * ((nChords H X par i Γ : ℝ) +
        ∑ v ∈ (opVerts i Γ).toFinset,
          expDistWt H δ v (wStar H X par (jSet H (extAct d X u) (crowdSet H X par L) ω))))
    (hact0 : ∀ v, 0 ≤ extAct d X u v) (hact1 : ∀ v, extAct d X u v ≤ lamc d)
    (hJD : ∀ v ∈ jSet H (extAct d X u) (crowdSet H X par L) ω, v ∉ crowdSet H X par L)
    (hr₁_dep : r₁ = depth H X ((opVerts i Γ)[r₁]'(by simp [opVerts]; omega)))
    (hlen_y : Γ.length - (r_last + 1) = depth H X ((opVerts i Γ)[r_last + 1]'(by simp [opVerts]; omega)))
    (harm_x : ∀ s (hs : s ≤ r₁),
      (opVerts i Γ)[s]'(by simp [opVerts]; omega) =
        armAt H X par ((opVerts i Γ)[r₁]'(by simp [opVerts]; omega)) (r₁ - s))
    (harm_y : ∀ s (hs : s ≤ depth H X ((opVerts i Γ)[r_last + 1]'(by simp [opVerts]; omega)))
      (hlt : r_last + 1 + s < (opVerts i Γ).length),
      (opVerts i Γ)[r_last + 1 + s]'hlt =
        armAt H X par ((opVerts i Γ)[r_last + 1]'(by simp [opVerts]; omega)) s)
    (hxx'_cp : ((opVerts i Γ)[r₁]'(by simp [opVerts]; omega),
      (opVerts i Γ)[r₁ + 1]'(by simp [opVerts]; omega)) ∈ chordPairs H X par)
    (hyy'_cp : ((opVerts i Γ)[r_last + 1]'(by simp [opVerts]; omega),
      (opVerts i Γ)[r_last]'(by simp [opVerts]; omega)) ∈ chordPairs H X par)
    (huy1 : (opVerts i Γ)[r_last + 1]'(by simp [opVerts]; omega) ∈
      jSet H (extAct d X u) (crowdSet H X par L) ω)
    (hnch_bd : (nChords H X par i Γ : ℝ) ≤ 1 + ((r_last + 1 - r₁ : ℕ) : ℝ) / ((L : ℝ) + 2))
    (htoFin_sub : (opVerts i Γ).toFinset ⊆
      armSet H X par ((opVerts i Γ)[r₁]'(by simp [opVerts]; omega)) ∪
      armSet H X par ((opVerts i Γ)[r_last + 1]'(by simp [opVerts]; omega)) ∪
      (Ioo r₁ (r_last + 1)).image (fun k => if hk : k < (opVerts i Γ).length then (opVerts i Γ)[k]'hk else i)) :
    let act := extAct d X u
    let J := jSet H act (crowdSet H X par L) ω
    let p := hcOcc H act J
    let Wstar := wStar H X par J
    let Lv := opVerts i Γ
    let t := r_last + 1 - r₁
    let x := Lv[r₁]'(by simp [Lv, opVerts]; omega)
    let x' := Lv[r₁ + 1]'(by simp [Lv, opVerts]; omega)
    let y' := Lv[r_last]'(by simp [Lv, opVerts]; omega)
    let y := Lv[r_last + 1]'(by simp [Lv, opVerts]; omega)
    let C_arm : ℝ := (1 + Real.exp δ) / (1 - Real.exp (-δ))
    let C_const : ℝ := C₁ * (1 + 2 * C_arm + 6 * (d : ℝ) ^ R)
    let C_pre : ℝ := (1 / a + 1) ^ 2 * (pe_ref_pmin d a * (1 - pe_ref_pmax d))⁻¹ * Real.exp C_const
    |pe_ref_kappaR d (u i) * pe_ref_kappaR d (u j) *
      SCGen.varf (K := ℝ) H act J i * SCGen.opathW (K := ℝ) H act Γ| ≤
      C_pre * Real.exp ((c_star / 2) * (t : ℝ)) *
        (gArm H X par p x * Real.exp (C₁ * alphaArm H X par δ Wstar x x') *
          (∏ s ∈ range t, (1 - SCGen.opZ H act ord p₁.1 p₁.2 (γ.take s))) *
          (gArm H X par p y * Real.exp (C₁ * alphaArm H X par δ Wstar y y'))) := by
  intro act J p Wstar Lv t x x' y' y C_arm C_const C_pre
  obtain ⟨hnd, hch, hsub, _, _⟩ := pe_ref_opathsN_spec hord (J.card + 1) J i j Γ hiJ hΓ_op
  change Lv.Nodup at hnd
  change Lv.IsChain H.Adj at hch
  change ∀ v ∈ Lv, v ∈ J at hsub
  have hLlen : Lv.length = Γ.length + 1 := by simp [Lv, opVerts]
  have hLlen_op : (opVerts i Γ).length = Γ.length + 1 := hLlen
  have hr₁_dep' : r₁ = depth H X x := hr₁_dep
  have hlen_y' : Γ.length - (r_last + 1) = depth H X y := hlen_y
  have hp_eq : ∀ v, p v = SCGen.occf H act J v := fun v => (SCGen.occf_eq_hcOcc act J v).symm
  have hpmin_pos := pe_ref_pmin_pos hd ha
  have hpmax_lt1 := pe_ref_pmax_lt_one hd
  have hVmin_pos : 0 < pe_ref_pmin d a * (1 - pe_ref_pmax d) := mul_pos hpmin_pos (by linarith)
  have hx_root : Rooted H X x := (a7_unus_chordPair hxx'_cp).2.1
  have hxx'_adj : H.Adj x x' := (a7_unus_chordPair hxx'_cp).1
  have hy_root : Rooted H X y := (a7_unus_chordPair hyy'_cp).2.1
  have hyy'_adj : H.Adj y y' := (a7_unus_chordPair hyy'_cp).1
  have hV_le1_aux : ∀ z : ℝ, 0 < z → z < 1 → varB z ≤ 1 := fun z hz0 hz1 => by
    unfold varB; nlinarith
  -- Express |opathW| as product over k ∈ range Γ.length of occf Γ[k].1 Γ[k].2
  have hopathW_abs : |SCGen.opathW (K := ℝ) H act Γ| =
      ∏ k ∈ range Γ.length,
        (if hk : k < Γ.length then SCGen.occf H act Γ[k].1 Γ[k].2 else 1) := by
    have hgen : ∀ L : List (Finset V × V),
        |SCGen.opathW (K := ℝ) H act L| =
          ∏ k ∈ range L.length, (if hk : k < L.length then |SCGen.occf H act L[k].1 L[k].2| else 1) := by
      intro L
      induction L with
      | nil => simp [SCGen.opathW]
      | cons q L ih =>
        unfold SCGen.opathW at ih ⊢
        rw [List.map_cons, List.prod_cons, abs_mul, abs_neg, ih]
        conv_rhs => arg 1; rw [List.length_cons]
        rw [prod_range_succ', mul_comm]
        simp only [List.length_cons, Nat.zero_lt_succ, ↓reduceDIte, List.getElem_cons_zero,
          Nat.succ_lt_succ_iff, List.getElem_cons_succ]
    rw [hgen Γ]
    refine prod_congr rfl fun k hk => ?_
    have hk' : k < Γ.length := mem_range.1 hk
    rw [dif_pos hk', dif_pos hk', abs_of_nonneg]
    obtain ⟨_, hvk1_in, hsubR2, _, _, _, _, _⟩ := pe_ref_opaths_step_spec hdeg hord hiJ hΓ_op hk'
    exact hpmin_pos.le.trans
      (pe_ref_occf_bounds hd ha hdeg hu (hsubR2.trans (erase_subset _ _)) hvk1_in).1
  -- Split range Γ.length into range r₁ ∪ Ico r₁ (r_last + 1) ∪ Ico (r_last + 1) Γ.length
  have hsplit_rng : range Γ.length =
      range r₁ ∪ (Ico r₁ (r_last + 1) ∪ Ico (r_last + 1) Γ.length) := by
    ext k; simp only [mem_range, mem_union, mem_Ico]; omega
  have hprod_split : ∏ k ∈ range Γ.length,
      (if hk : k < Γ.length then SCGen.occf H act Γ[k].1 Γ[k].2 else 1) =
      (∏ k ∈ range r₁, (if hk : k < Γ.length then SCGen.occf H act Γ[k].1 Γ[k].2 else 1)) *
      (∏ k ∈ Ico r₁ (r_last + 1), (if hk : k < Γ.length then SCGen.occf H act Γ[k].1 Γ[k].2 else 1)) *
      (∏ k ∈ Ico (r_last + 1) Γ.length, (if hk : k < Γ.length then SCGen.occf H act Γ[k].1 Γ[k].2 else 1)) := by
    rw [hsplit_rng, prod_union (Finset.disjoint_left.2 fun k h1 h2 => by
        simp only [mem_range, mem_union, mem_Ico] at h1 h2; omega),
      prod_union (Finset.disjoint_left.2 fun k h1 h2 => by
        simp only [mem_Ico] at h1 h2; omega), mul_assoc]
  -- Identify middle product with ∏ s ∈ range t, (1 - opZ p₁ (γ.take s))
  have hmid_eq : ∏ k ∈ Ico r₁ (r_last + 1),
      (if hk : k < Γ.length then SCGen.occf H act Γ[k].1 Γ[k].2 else 1) =
      ∏ s ∈ range t, (1 - SCGen.opZ H act ord p₁.1 p₁.2 (γ.take s)) := by
    refine prod_bij (fun k _ => k - r₁)
      (fun k hk => mem_range.2 (by obtain ⟨h1, h2⟩ := mem_Ico.1 hk; omega))
      (fun k₁ h₁ k₂ h₂ heq => by
        obtain ⟨h1, _⟩ := mem_Ico.1 h₁; obtain ⟨h2, _⟩ := mem_Ico.1 h₂; omega)
      (fun s hs => ⟨r₁ + s, mem_Ico.2 ⟨by omega, by rw [mem_range] at hs; omega⟩, by omega⟩)
      (fun k hk => ?_)
    obtain ⟨hk1, hk2⟩ := mem_Ico.1 hk
    have hk_lt : k < Γ.length := by omega
    rw [dif_pos hk_lt]
    obtain ⟨_, hvk1_in, _, _, _, _, _, _⟩ := pe_ref_opaths_step_spec hdeg hord hiJ hΓ_op hk_lt
    unfold SCGen.opZ; rw [hst_k k hk]; dsimp only
    exact pe_ref_occf_eq_one_sub_vacf act hvk1_in
      (lt_of_lt_of_le one_pos (SCGen.one_le_Zf (G := H) hact0 _)).ne'
  -- Compare initial & final arms to gArm x * gArm y * exp(S11 sum)
  let pSeq : ℕ → ℝ := fun k => if hk : k ≤ Γ.length then p (Lv[k]'(by omega)) else 1 / 2
  have hpSeq_rng : ∀ k ≤ Γ.length, 0 < pSeq k ∧ pSeq k < 1 := fun k hk => by
    simp only [pSeq, dif_pos hk, hp_eq]
    obtain ⟨h1, h2⟩ := pe_ref_occf_bounds hd ha hdeg hu Subset.rfl (hsub _ (List.getElem_mem _))
    exact ⟨lt_of_lt_of_le hpmin_pos h1, lt_of_le_of_lt h2 hpmax_lt1⟩
  have hstep_ratio : ∀ k (hk : k < Γ.length),
      SCGen.occf H act Γ[k].1 Γ[k].2 =
        (pSeq (k + 1) / (1 - pSeq k)) * Real.exp (Real.log (SCGen.occf H act Γ[k].1 Γ[k].2 /
          SCGen.occf H act (J.erase (Lv[k]'(by omega))) Γ[k].2)) := by
    intro k hk
    obtain ⟨hvkJ, hvk1_in, hsubR2, hvk1_R2, _, hadj_k, _, _⟩ :=
      pe_ref_opaths_step_spec hdeg hord hiJ hΓ_op hk
    have hp_lt1 : SCGen.occf H act J (Lv[k]'(by omega)) < 1 :=
      lt_of_le_of_lt (pe_ref_occf_bounds hd ha hdeg hu Subset.rfl hvkJ).2 hpmax_lt1
    have herase := pe_ref_occf_erase_adj act hact0 hvkJ hadj_k hp_lt1
    have hvk1_eq : Γ[k].2 = Lv[k + 1]'(by omega) := by simp [Lv, opVerts]
    have hpstar_eq : pSeq (k + 1) / (1 - pSeq k) =
        SCGen.occf H act (J.erase (Lv[k]'(by omega))) Γ[k].2 := by
      simp only [pSeq, dif_pos (show k + 1 ≤ Γ.length by omega),
        dif_pos (show k ≤ Γ.length by omega), hp_eq]
      rw [← hvk1_eq, herase]
    have hp1_pos : 0 < SCGen.occf H act Γ[k].1 Γ[k].2 :=
      lt_of_lt_of_le hpmin_pos
        (pe_ref_occf_bounds hd ha hdeg hu (hsubR2.trans (erase_subset _ _)) hvk1_in).1
    have hp2_pos : 0 < SCGen.occf H act (J.erase (Lv[k]'(by omega))) Γ[k].2 :=
      lt_of_lt_of_le hpmin_pos
        (pe_ref_occf_bounds hd ha hdeg hu (erase_subset _ _) hvk1_R2).1
    rw [hpstar_eq, Real.exp_log (div_pos hp1_pos hp2_pos), mul_div_cancel₀ _ hp2_pos.ne']
  let logF : ℕ → ℝ := fun k =>
    if hk : k < Γ.length then
      Real.log (SCGen.occf H act Γ[k].1 Γ[k].2 /
        SCGen.occf H act (J.erase (Lv[k]'(by omega))) Γ[k].2)
    else 0
  -- Initial arm S10 bound: varf J i * ∏_{k < r₁} p_k^* ≤ gArm x
  have hinit_s10 : SCGen.varf (K := ℝ) H act J i *
      ∏ k ∈ range r₁, (pSeq (k + 1) / (1 - pSeq k)) ≤ gArm H X par p x := by
    have hvar_eq : SCGen.varf (K := ℝ) H act J i = varB (pSeq 0) := by
      unfold SCGen.varf varB; simp [pSeq, hp_eq, Lv, opVerts]
    rw [hvar_eq, pe_ref_s10 r₁ pSeq (fun k hk => hpSeq_rng k (by omega))]
    have hVle1 : Real.sqrt (varB (pSeq 0) * varB (pSeq r₁)) ≤ 1 := by
      refine (Real.sqrt_le_sqrt ?_).trans (by rw [Real.sqrt_one])
      have h0 := hpSeq_rng 0 (Nat.zero_le _)
      have hr := hpSeq_rng r₁ hr₁.le
      have hVrn : 0 ≤ varB (pSeq r₁) := mul_nonneg hr.1.le (by linarith)
      simpa using mul_le_mul (hV_le1_aux _ h0.1 h0.2) (hV_le1_aux _ hr.1 hr.2) hVrn zero_le_one
    have hprod_gx : ∏ k ∈ range r₁, kFac (pSeq k) (pSeq (k + 1)) = gArm H X par p x := by
      unfold gArm; rw [← hr₁_dep]
      refine prod_bij (fun k _ => r₁ - 1 - k)
        (fun k hk => mem_range.2 (by rw [mem_range] at hk; omega))
        (fun k₁ h₁ k₂ h₂ heq => by rw [mem_range] at h₁ h₂; omega)
        (fun k hk => ⟨r₁ - 1 - k, mem_range.2 (by rw [mem_range] at hk; omega),
          by rw [mem_range] at hk; omega⟩)
        (fun k hk => ?_)
      have hkr : k < r₁ := mem_range.1 hk
      simp only [pSeq, dif_pos (show k ≤ Γ.length by omega), dif_pos (show k + 1 ≤ Γ.length by omega)]
      rw [harm_x k (by omega), harm_x (k + 1) (by omega),
        show r₁ - (k + 1) = r₁ - 1 - k by omega, show r₁ - k = r₁ - 1 - k + 1 by omega]
      unfold kFac kEdge; congr 1; ring
    rw [hprod_gx]
    exact le_trans (mul_le_mul_of_nonneg_right hVle1 (prod_nonneg fun _ _ => Real.sqrt_nonneg _))
      (one_mul _).le
  -- Final arm S10 bound: ∏_{k = r_last+1}^{m-1} p_k^* ≤ (pmin*(1-pmax))⁻¹ * gArm y
  have hfin_s10 : ∏ k ∈ Ico (r_last + 1) Γ.length, (pSeq (k + 1) / (1 - pSeq k)) ≤
      (pe_ref_pmin d a * (1 - pe_ref_pmax d))⁻¹ * gArm H X par p y := by
    let qSeq : ℕ → ℝ := fun s => pSeq (r_last + 1 + s)
    have hqSeq_rng : ∀ s ≤ depth H X y, 0 < qSeq s ∧ qSeq s < 1 := fun s hs =>
      hpSeq_rng (r_last + 1 + s) (by omega)
    have hshift : ∏ k ∈ Ico (r_last + 1) Γ.length, (pSeq (k + 1) / (1 - pSeq k)) =
        ∏ s ∈ range (depth H X y), (qSeq (s + 1) / (1 - qSeq s)) := by
      refine prod_bij (fun k _ => k - (r_last + 1))
        (fun k hk => mem_range.2 (by obtain ⟨h1, h2⟩ := mem_Ico.1 hk; omega))
        (fun k₁ h₁ k₂ h₂ heq => by
          obtain ⟨h1, _⟩ := mem_Ico.1 h₁; obtain ⟨h2, _⟩ := mem_Ico.1 h₂; omega)
        (fun s hs => ⟨r_last + 1 + s, mem_Ico.2 ⟨by omega, by rw [mem_range] at hs; omega⟩,
          by omega⟩)
        (fun k hk => ?_)
      obtain ⟨h1, _⟩ := mem_Ico.1 hk
      dsimp only [qSeq]
      rw [show r_last + 1 + (k - (r_last + 1) + 1) = k + 1 by omega,
        show r_last + 1 + (k - (r_last + 1)) = k by omega]
    rw [hshift]
    have hVy_ge : pe_ref_pmin d a * (1 - pe_ref_pmax d) ≤ varB (qSeq 0) := by
      have hq0 : qSeq 0 = SCGen.occf H act J y := by
        dsimp only [qSeq, pSeq]
        rw [Nat.add_zero, dif_pos (by omega), hp_eq]
      rw [hq0]; unfold varB
      obtain ⟨h1, h2⟩ := pe_ref_occf_bounds hd ha hdeg hu Subset.rfl huy1
      exact mul_le_mul h1 (by linarith) (by linarith) (hpmin_pos.le.trans h1)
    have hs10_y := pe_ref_s10 (depth H X y) qSeq hqSeq_rng
    have hVy_le1 : Real.sqrt (varB (qSeq 0) * varB (qSeq (depth H X y))) ≤ 1 := by
      refine (Real.sqrt_le_sqrt ?_).trans (by rw [Real.sqrt_one])
      have h0 := hqSeq_rng 0 (Nat.zero_le _)
      have hd_r := hqSeq_rng (depth H X y) le_rfl
      simpa using mul_le_mul (hV_le1_aux _ h0.1 h0.2) (hV_le1_aux _ hd_r.1 hd_r.2)
        (mul_nonneg hd_r.1.le (by linarith)) zero_le_one
    have hprod_gy : ∏ s ∈ range (depth H X y), kFac (qSeq s) (qSeq (s + 1)) =
        gArm H X par p y := by
      unfold gArm
      refine prod_congr rfl fun s hs => ?_
      have hs_lt : s < depth H X y := mem_range.1 hs
      dsimp only [qSeq, pSeq]
      rw [dif_pos (by omega), dif_pos (by omega),
        harm_y s hs_lt.le (by omega), harm_y (s + 1) hs_lt (by omega)]
      rfl
    have hprod_nn : 0 ≤ ∏ s ∈ range (depth H X y), (qSeq (s + 1) / (1 - qSeq s)) :=
      prod_nonneg fun s hs => div_nonneg (hqSeq_rng (s + 1) (mem_range.1 hs)).1.le
        (by linarith [(hqSeq_rng s (mem_range.1 hs).le).2])
    have hmul_le : pe_ref_pmin d a * (1 - pe_ref_pmax d) *
        ∏ s ∈ range (depth H X y), (qSeq (s + 1) / (1 - qSeq s)) ≤ gArm H X par p y := by
      calc pe_ref_pmin d a * (1 - pe_ref_pmax d) *
            ∏ s ∈ range (depth H X y), (qSeq (s + 1) / (1 - qSeq s))
          ≤ varB (qSeq 0) * ∏ s ∈ range (depth H X y), (qSeq (s + 1) / (1 - qSeq s)) :=
            mul_le_mul_of_nonneg_right hVy_ge hprod_nn
        _ = Real.sqrt (varB (qSeq 0) * varB (qSeq (depth H X y))) * gArm H X par p y := by
            rw [hs10_y, hprod_gy]
        _ ≤ 1 * gArm H X par p y :=
            mul_le_mul_of_nonneg_right hVy_le1 (prod_nonneg fun _ _ => Real.sqrt_nonneg _)
        _ = gArm H X par p y := one_mul _
    rw [inv_mul_eq_div, le_div_iff₀' hVmin_pos]
    exact hmul_le
  -- Combine log ratios via hs11 + arm/middle spacing
  let Kidx := range r₁ ∪ Ico (r_last + 1) Γ.length
  have hdisj_K : Disjoint (range r₁) (Ico (r_last + 1) Γ.length) :=
    Finset.disjoint_left.2 fun k h1 h2 => by
      have := mem_range.1 h1; have := (mem_Ico.1 h2).1; omega
  have hlog_bound : ∑ k ∈ Kidx, logF k ≤
      C₁ * (alphaArm H X par δ Wstar x x' + alphaArm H X par δ Wstar y y') +
      C_const + (c_star / 2) * (t : ℝ) := by
    have hle_s11 : ∑ k ∈ Kidx, logF k ≤ C₁ * ((nChords H X par i Γ : ℝ) +
        ∑ v ∈ Lv.toFinset, expDistWt H δ v Wstar) := by
      have h1 : ∑ k ∈ Kidx, logF k ≤ ∑ k ∈ Kidx, |logF k| :=
        sum_le_sum fun k _ => le_abs_self _
      have h2 : ∑ k ∈ Kidx, |logF k| = ∑ k ∈ Kidx,
          if hk : k < Γ.length then
            |Real.log (SCGen.occf H act Γ[k].1 Γ[k].2 /
              SCGen.occf H act (J.erase (Lv[k]'(by omega))) Γ[k].2)|
          else 0 := sum_congr rfl fun k _ => by dsimp only [logF]; split_ifs <;> simp
      rw [h2] at h1
      exact h1.trans (hs11.trans (mul_le_mul_of_nonneg_right hC₁_ge
        (add_nonneg (Nat.cast_nonneg _) (sum_nonneg fun _ _ => expDistWt_nonneg ..))))
    have haW_le : ∑ v ∈ Lv.toFinset, expDistWt H δ v Wstar ≤
        alphaArm H X par δ Wstar x x' + alphaArm H X par δ Wstar y y' +
        2 * C_arm + 6 * (d : ℝ) ^ R + ε_sl * (t : ℝ) := by
      let vOf : ℕ → V := fun k => if hk : k < Lv.length then Lv[k]'hk else i
      have hmid_bd := pe_ref_mid_expDistWt_le hd hdeg hJD hδ0 hε_pos hR_exp hL_ge2R hL_rat
        hnd hch hr₁_lt_last (by omega) i
      have harm_x_bd := pe_ref_arm_expDistWt_le hpar hδ0 Wstar hx_root hxx'_adj
      have harm_y_bd := pe_ref_arm_expDistWt_le hpar hδ0 Wstar hy_root hyy'_adj
      have hsub_sum := sum_le_sum_of_subset_of_nonneg (f := fun v => expDistWt H δ v Wstar)
        htoFin_sub (fun _ _ _ => expDistWt_nonneg ..)
      have hu1 := pe_ref_sum_union_le (s := armSet H X par x ∪ armSet H X par y)
        (t := (Ioo r₁ (r_last + 1)).image vOf) (fun v => expDistWt H δ v Wstar)
        (fun _ => expDistWt_nonneg ..)
      have hu2 := pe_ref_sum_union_le (s := armSet H X par x) (t := armSet H X par y)
        (fun v => expDistWt H δ v Wstar) (fun _ => expDistWt_nonneg ..)
      have hvOf_inj : Set.InjOn vOf (Ioo r₁ (r_last + 1)) := by
        intro k₁ h₁ k₂ h₂ heq
        have hk₁ : k₁ < Lv.length := by have := (mem_Ioo.1 (mem_coe.1 h₁)).2; omega
        have hk₂ : k₂ < Lv.length := by have := (mem_Ioo.1 (mem_coe.1 h₂)).2; omega
        simp only [vOf, dif_pos hk₁, dif_pos hk₂] at heq
        exact congrArg Fin.val
          (List.nodup_iff_injective_getElem.1 hnd (a₁ := ⟨k₁, hk₁⟩) (a₂ := ⟨k₂, hk₂⟩) heq)
      have him_eq : ∑ v ∈ (Ioo r₁ (r_last + 1)).image vOf, expDistWt H δ v Wstar =
          ∑ k ∈ Ioo r₁ (r_last + 1), expDistWt H δ (vOf k) Wstar := sum_image hvOf_inj
      dsimp only [C_arm] at *
      linarith
    have hch_mul : C₁ * ((t : ℝ) / ((L : ℝ) + 2)) ≤ (c_star / 4) * (t : ℝ) := by
      have := mul_le_mul_of_nonneg_right hL_ch (Nat.cast_nonneg t)
      rw [← mul_div_assoc]
      rwa [div_mul_eq_mul_div] at this
    have hε_mul : C₁ * (ε_sl * (t : ℝ)) = (c_star / 4) * (t : ℝ) := by
      rw [hε_eq]; field_simp [hC₁_pos.ne']
    have hcomb : C₁ * ((nChords H X par i Γ : ℝ) + ∑ v ∈ Lv.toFinset, expDistWt H δ v Wstar) ≤
        C₁ * (alphaArm H X par δ Wstar x x' + alphaArm H X par δ Wstar y y') +
        C_const + (c_star / 2) * (t : ℝ) := by
      have hstep := mul_le_mul_of_nonneg_left (add_le_add hnch_bd haW_le) hC₁_pos.le
      dsimp only [C_const]
      linarith
    exact hle_s11.trans hcomb
  -- Put all factors together
  have hκ_le : |pe_ref_kappaR d (u i) * pe_ref_kappaR d (u j)| ≤ (1 / a + 1) ^ 2 := by
    rw [abs_mul, sq]
    exact mul_le_mul (pe_ref_abs_kappaR_le hd ha (hu.1 i hiY').1 (hu.1 i hiY').2)
      (pe_ref_abs_kappaR_le hd ha (hu.1 j hjY').1 (hu.1 j hjY').2) (abs_nonneg _) (by positivity)
  have hvar_nn : 0 ≤ SCGen.varf (K := ℝ) H act J i := by
    unfold SCGen.varf
    obtain ⟨h1, h2⟩ := pe_ref_occf_bounds hd ha hdeg hu Subset.rfl hiJ
    exact mul_nonneg (hpmin_pos.le.trans h1) (by linarith)
  have hinit_prod : ∏ k ∈ range r₁,
      (if hk : k < Γ.length then SCGen.occf H act Γ[k].1 Γ[k].2 else 1) =
      (∏ k ∈ range r₁, (pSeq (k + 1) / (1 - pSeq k))) *
        Real.exp (∑ k ∈ range r₁, logF k) := by
    rw [Real.exp_sum, ← prod_mul_distrib]
    refine prod_congr rfl fun k hk => ?_
    have hk' : k < Γ.length := (mem_range.1 hk).trans hr₁
    rw [dif_pos hk']; dsimp only [logF]; rw [dif_pos hk']; exact hstep_ratio k hk'
  have hfin_prod : ∏ k ∈ Ico (r_last + 1) Γ.length,
      (if hk : k < Γ.length then SCGen.occf H act Γ[k].1 Γ[k].2 else 1) =
      (∏ k ∈ Ico (r_last + 1) Γ.length, (pSeq (k + 1) / (1 - pSeq k))) *
        Real.exp (∑ k ∈ Ico (r_last + 1) Γ.length, logF k) := by
    rw [Real.exp_sum, ← prod_mul_distrib]
    refine prod_congr rfl fun k hk => ?_
    have hk' : k < Γ.length := (mem_Ico.1 hk).2
    rw [dif_pos hk']; dsimp only [logF]; rw [dif_pos hk']; exact hstep_ratio k hk'
  have hmid_nn : 0 ≤ ∏ s ∈ range t, (1 - SCGen.opZ H act ord p₁.1 p₁.2 (γ.take s)) :=
    prod_nonneg fun s _ => by
      unfold SCGen.opZ; split
      · rename_i p' _; linarith [(SCGen.vacf_bounds (G := H) hact0 hact1 p'.1 p'.2).2]
      · norm_num
  have hfin_nn : 0 ≤ ∏ k ∈ Ico (r_last + 1) Γ.length, (pSeq (k + 1) / (1 - pSeq k)) :=
    prod_nonneg fun k hk => by
      have hk' : k < Γ.length := (mem_Ico.1 hk).2
      exact div_nonneg (hpSeq_rng (k + 1) hk').1.le (by linarith [(hpSeq_rng k hk'.le).2])
  have hexp_all : Real.exp (∑ k ∈ range r₁, logF k) *
      Real.exp (∑ k ∈ Ico (r_last + 1) Γ.length, logF k) ≤
      Real.exp C_const * Real.exp ((c_star / 2) * (t : ℝ)) *
      Real.exp (C₁ * alphaArm H X par δ Wstar x x') *
      Real.exp (C₁ * alphaArm H X par δ Wstar y y') := by
    rw [← Real.exp_add, ← sum_union hdisj_K]
    refine (Real.exp_le_exp.2 hlog_bound).trans ?_
    rw [mul_add, Real.exp_add, Real.exp_add, Real.exp_add]; ring_nf; exact le_rfl
  have hgx_nn : 0 ≤ gArm H X par p x := prod_nonneg fun _ _ => Real.sqrt_nonneg _
  have hgy_nn : 0 ≤ gArm H X par p y := prod_nonneg fun _ _ => Real.sqrt_nonneg _
  have h1_prod : SCGen.varf (K := ℝ) H act J i *
      (∏ k ∈ range r₁, (pSeq (k + 1) / (1 - pSeq k))) *
      (∏ k ∈ Ico (r_last + 1) Γ.length, (pSeq (k + 1) / (1 - pSeq k))) ≤
      (pe_ref_pmin d a * (1 - pe_ref_pmax d))⁻¹ * (gArm H X par p x * gArm H X par p y) := by
    calc SCGen.varf (K := ℝ) H act J i *
          (∏ k ∈ range r₁, (pSeq (k + 1) / (1 - pSeq k))) *
          (∏ k ∈ Ico (r_last + 1) Γ.length, (pSeq (k + 1) / (1 - pSeq k)))
        ≤ gArm H X par p x * ((pe_ref_pmin d a * (1 - pe_ref_pmax d))⁻¹ * gArm H X par p y) :=
          mul_le_mul hinit_s10 hfin_s10 hfin_nn hgx_nn
      _ = (pe_ref_pmin d a * (1 - pe_ref_pmax d))⁻¹ * (gArm H X par p x * gArm H X par p y) := by ring
  rw [mul_assoc (pe_ref_kappaR d (u i) * pe_ref_kappaR d (u j)), abs_mul,
    abs_mul (SCGen.varf (K := ℝ) H act J i),
    abs_of_nonneg hvar_nn, hopathW_abs, hprod_split, hinit_prod, hmid_eq, hfin_prod]
  have hrearr : SCGen.varf (K := ℝ) H act J i *
      (((∏ k ∈ range r₁, pSeq (k + 1) / (1 - pSeq k)) * Real.exp (∑ k ∈ range r₁, logF k)) *
       (∏ s ∈ range t, (1 - SCGen.opZ H act ord p₁.1 p₁.2 (γ.take s))) *
       ((∏ k ∈ Ico (r_last + 1) Γ.length, pSeq (k + 1) / (1 - pSeq k)) *
         Real.exp (∑ k ∈ Ico (r_last + 1) Γ.length, logF k))) =
      (SCGen.varf (K := ℝ) H act J i *
        (∏ k ∈ range r₁, pSeq (k + 1) / (1 - pSeq k)) *
        (∏ k ∈ Ico (r_last + 1) Γ.length, pSeq (k + 1) / (1 - pSeq k))) *
      (Real.exp (∑ k ∈ range r₁, logF k) * Real.exp (∑ k ∈ Ico (r_last + 1) Γ.length, logF k)) *
      (∏ s ∈ range t, (1 - SCGen.opZ H act ord p₁.1 p₁.2 (γ.take s))) := by ring
  rw [hrearr]
  have hcore : (SCGen.varf (K := ℝ) H act J i *
        (∏ k ∈ range r₁, pSeq (k + 1) / (1 - pSeq k)) *
        (∏ k ∈ Ico (r_last + 1) Γ.length, pSeq (k + 1) / (1 - pSeq k))) *
      (Real.exp (∑ k ∈ range r₁, logF k) * Real.exp (∑ k ∈ Ico (r_last + 1) Γ.length, logF k)) ≤
      ((pe_ref_pmin d a * (1 - pe_ref_pmax d))⁻¹ * (gArm H X par p x * gArm H X par p y)) *
      (Real.exp C_const * Real.exp ((c_star / 2) * (t : ℝ)) *
        Real.exp (C₁ * alphaArm H X par δ Wstar x x') *
        Real.exp (C₁ * alphaArm H X par δ Wstar y y')) :=
    mul_le_mul h1_prod hexp_all (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
      (mul_nonneg (inv_nonneg.2 hVmin_pos.le) (mul_nonneg hgx_nn hgy_nn))
  have hcore2 := mul_le_mul_of_nonneg_right hcore hmid_nn
  have hcore3 := mul_le_mul hκ_le hcore2
    (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hvar_nn (prod_nonneg fun k hk =>
      div_nonneg (hpSeq_rng (k + 1) ((mem_range.1 hk).trans hr₁)).1.le
        (by linarith [(hpSeq_rng k ((mem_range.1 hk).trans hr₁).le).2]))) hfin_nn)
      (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)) hmid_nn)
    (sq_nonneg _)
  calc |pe_ref_kappaR d (u i) * pe_ref_kappaR d (u j)| *
        ((SCGen.varf (K := ℝ) H act J i *
          (∏ k ∈ range r₁, pSeq (k + 1) / (1 - pSeq k)) *
          (∏ k ∈ Ico (r_last + 1) Γ.length, pSeq (k + 1) / (1 - pSeq k))) *
        (Real.exp (∑ k ∈ range r₁, logF k) * Real.exp (∑ k ∈ Ico (r_last + 1) Γ.length, logF k)) *
        (∏ s ∈ range t, (1 - SCGen.opZ H act ord p₁.1 p₁.2 (γ.take s))))
      ≤ (1 / a + 1) ^ 2 *
        (((pe_ref_pmin d a * (1 - pe_ref_pmax d))⁻¹ * (gArm H X par p x * gArm H X par p y)) *
         (Real.exp C_const * Real.exp ((c_star / 2) * (t : ℝ)) *
           Real.exp (C₁ * alphaArm H X par δ Wstar x x') *
           Real.exp (C₁ * alphaArm H X par δ Wstar y y')) *
         (∏ s ∈ range t, (1 - SCGen.opZ H act ord p₁.1 p₁.2 (γ.take s)))) := hcore3
    _ = C_pre * Real.exp ((c_star / 2) * (t : ℝ)) *
        (gArm H X par p x * Real.exp (C₁ * alphaArm H X par δ Wstar x x') *
          (∏ s ∈ range t, (1 - SCGen.opZ H act ord p₁.1 p₁.2 (γ.take s))) *
          (gArm H X par p y * Real.exp (C₁ * alphaArm H X par δ Wstar y y'))) := by
        dsimp only [C_pre]; ring

/-- **[PE-MULTI]** (`PEMultiStmt d`, `SCSparseDefsPlan.lean:137`; `proof/sparse.md:228–238`). -/
private theorem pe_ref_multi {d : ℕ} (hd : 2 ≤ d) (H_s7_nb : S7Stmt d) : PEMultiStmt d := by
  intro a ha
  obtain ⟨δ₀, hδ₀, L₀_s11, C_S11, hCS11_nn, hS11⟩ := pe_ref_s11_multi hd H_s7_nb ha
  obtain ⟨L₀_s14, c_star, C_M, hc_star, hCM_nn, hS14⟩ := pe_ref_s14_quad hd H_s7_nb
  obtain ⟨cmin, cmax, hcmin, hcmle, hcRef⟩ := pe_ref_cRef_bounds hd ha
  have hcmax : 0 < cmax := lt_of_lt_of_le hcmin hcmle
  let C₁ : ℝ := max 1 C_S11
  have hC₁_ge1 : 1 ≤ C₁ := le_max_left _ _
  have hC₁_ge : C_S11 ≤ C₁ := le_max_right _ _
  have hC₁_pos : 0 < C₁ := by linarith
  let A₀ : ℝ := max 1 (2 * C₁)
  have hA₀ : 0 < A₀ := lt_of_lt_of_le one_pos (le_max_left _ _)
  refine ⟨A₀, δ₀, hA₀, hδ₀, ?_⟩
  intro A δ hA hδ0 hδ
  have hA_ge : 2 * C₁ ≤ A := (le_max_right _ _).trans hA
  let κ : ℝ := c_star / 2
  have hκ_pos : 0 < κ := div_pos hc_star (by norm_num)
  let ε_sl : ℝ := c_star / (4 * C₁)
  have hε_pos : 0 < ε_sl := div_pos hc_star (by positivity)
  -- Pick R : ℕ so that exp(-δ*(R+1)) ≤ ε_sl / 2
  obtain ⟨R, hR_gt⟩ := exists_nat_gt (Real.log (2 / ε_sl) / δ)
  have hR_exp : Real.exp (-(δ * ((R : ℝ) + 1))) ≤ ε_sl / 2 := by
    have h1 : Real.log (2 / ε_sl) < δ * (R : ℝ) := by linarith [(div_lt_iff₀ hδ0).1 hR_gt]
    have h2 : Real.log (2 / ε_sl) ≤ δ * ((R : ℝ) + 1) := by nlinarith
    have h3 : -(δ * ((R : ℝ) + 1)) ≤ Real.log (ε_sl / 2) := by
      rw [show ε_sl / 2 = (2 / ε_sl)⁻¹ by field_simp [hε_pos.ne'], Real.log_inv]; linarith
    exact (Real.exp_le_exp.2 h3).trans (by rw [Real.exp_log (by linarith)])
  -- Pick L₀ large enough for S11, S14, chord gap, and block ratio
  obtain ⟨L_gap, hL_gap⟩ := exists_nat_gt (4 * C₁ / c_star)
  obtain ⟨L_blk, hL_blk⟩ := exists_nat_gt (12 * (d : ℝ) ^ R / ε_sl)
  let L₀ : ℕ := max (max L₀_s11 L₀_s14) (max (2 * R + 2 + L_blk) L_gap)
  refine ⟨κ, hκ_pos, L₀, fun L hLL => ?_⟩
  have hL_s11 : L₀_s11 ≤ L := (le_trans (le_max_left _ _) (le_max_left _ _)).trans hLL
  have hL_s14 : L₀_s14 ≤ L := (le_trans (le_max_right _ _) (le_max_left _ _)).trans hLL
  have hL_ge2R : 2 * R + 2 ≤ L := by
    have : 2 * R + 2 + L_blk ≤ L := (le_trans (le_max_left _ _) (le_max_right _ _)).trans hLL
    omega
  have hL_rat : (6 * (d : ℝ) ^ R) / ((L : ℝ) - 2 * (R : ℝ)) ≤ ε_sl / 2 := by
    have hsub_ge : (L_blk : ℝ) ≤ (L : ℝ) - 2 * (R : ℝ) := by
      have : 2 * R + L_blk ≤ L := by
        have := (le_trans (le_max_left _ _) (le_max_right _ _)).trans hLL; omega
      have hcast : (2 * R + L_blk : ℝ) ≤ (L : ℝ) := by exact_mod_cast this
      linarith
    have hden_pos : (0 : ℝ) < (L : ℝ) - 2 * (R : ℝ) := by
      have : 12 * (d : ℝ) ^ R / ε_sl > 0 := by positivity
      linarith
    rw [div_le_iff₀ hden_pos]
    have h1 : 12 * (d : ℝ) ^ R ≤ ε_sl * (L_blk : ℝ) := by
      have := (div_lt_iff₀ hε_pos).1 hL_blk; linarith
    nlinarith
  have hL_ch : C₁ / ((L : ℝ) + 2) ≤ c_star / 4 := by
    have hge : (L_gap : ℝ) ≤ (L : ℝ) := by
      exact_mod_cast (le_trans (le_max_right _ _) (le_max_right _ _)).trans hLL
    have h1 : 4 * C₁ ≤ c_star * (L_gap : ℝ) := by
      have := (div_lt_iff₀ hc_star).1 hL_gap; linarith
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  -- Assemble the universal constant C
  have hpmin_pos := pe_ref_pmin_pos hd ha
  have hpmax_lt1 := pe_ref_pmax_lt_one hd
  have hVmin_pos : 0 < pe_ref_pmin d a * (1 - pe_ref_pmax d) := mul_pos hpmin_pos (by linarith)
  let C_arm : ℝ := (1 + Real.exp δ) / (1 - Real.exp (-δ))
  let C_const : ℝ := C₁ * (1 + 2 * C_arm + 6 * (d : ℝ) ^ R)
  let C_pre : ℝ := (1 / a + 1) ^ 2 * (pe_ref_pmin d a * (1 - pe_ref_pmax d))⁻¹ * Real.exp C_const
  have hCpre_nn : 0 ≤ C_pre := by positivity
  let C_geom : ℝ := 1 / (1 - Real.exp (-κ))
  have hCgeom_nn : 0 ≤ C_geom :=
    div_nonneg zero_le_one (by linarith [Real.exp_lt_one_iff.2 (show -κ < 0 by linarith)])
  let C_tot : ℝ := C_pre * C_M * max C_geom (2 * cmax ^ 2)
  refine ⟨C_tot, mul_nonneg (mul_nonneg hCpre_nn hCM_nn) (le_trans hCgeom_nn (le_max_left _ _)), ?_⟩
  intro V _ _ H _ X par hdeg hpar Y' Y hY' hY hFar u hu ω ord hord
  classical
  set D := crowdSet H X par L
  set act := extAct d X u
  set J := jSet H act D ω
  set p := hcOcc H act J
  set Wstar := wStar H X par J
  have hJD : ∀ v ∈ J, v ∉ D := fun v hv => (mem_filter.1 hv).2.1
  have hact_mem := extAct_mem (X := X) hd ha hu
  have hact0 : ∀ v, 0 ≤ act v := fun v => (hact_mem v).1
  have hact1 : ∀ v, act v ≤ lamc d := fun v => (hact_mem v).2
  have hY'_in_J : ∀ i ∈ Y', i ∈ J := fun i hi =>
    mem_filter.2 ⟨mem_univ _, fun hD => (hFar i hi i hD).1 rfl,
      a7_unus_act_ne_zero hd ha (hY (hY' hi)) (hu.1 i hi).1 (hu.1 i hi).2,
      fun z hz _ hadj => (hFar i hi z hz).2 hadj⟩
  let hVec : ℕ → V → ℝ := pe_ref_hVec H X par J Y' p Wstar C₁ δ
  have hhVec_nn : ∀ t x, 0 ≤ hVec t x := fun t x => by
    dsimp only [hVec, pe_ref_hVec]; split_ifs
    · exact mul_nonneg (prod_nonneg fun _ _ => Real.sqrt_nonneg _) (Real.exp_pos _).le
    · exact le_rfl
  have hhVec_eq : ∀ t x x', (x, x') ∈ chordPairs H X par → Usable H X par J Y' (x, x') →
      Crowded H X par t s(x, x') →
      hVec t x = gArm H X par p x * Real.exp (C₁ * alphaArm H X par δ Wstar x x') := by
    intro t x x' hch hux hcr
    have hex : ∃ z, (x, z) ∈ chordPairs H X par ∧ Usable H X par J Y' (x, z) ∧
        Crowded H X par t s(x, z) := ⟨x', hch, hux, hcr⟩
    dsimp only [hVec, pe_ref_hVec]; rw [dif_pos hex]
    have hspec := hex.choose_spec
    have heq_e : s(x, hex.choose) = s(x, x') :=
      pe_ref_chord_unique_of_not_crowd (hJD x hux.1) (mem_filter.1 hspec.1).2
        (mem_filter.1 hch).2 (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)
    have hxne : x ≠ x' := (a7_unus_chordPair hch).1.ne
    have hch_eq : hex.choose = x' := by
      rcases Sym2.eq_iff.1 heq_e with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact h2
      · exact absurd h1 hxne
    rw [hch_eq]
  -- Collect all multiple-crossing triples (i, j, Γ)
  let allTriples : Finset (V × V × List (Finset V × V)) :=
    Y'.biUnion fun i => (Y'.erase i).biUnion fun j =>
      ((SCGen.opaths ord J i j).filter (fun Γ => nChords H X par i Γ ≠ 1)).toFinset.image
        (fun Γ => (i, j, Γ))
  let tripleW : V × V × List (Finset V × V) → ℝ := fun tr =>
    |pe_ref_kappaR d (u tr.1) * pe_ref_kappaR d (u tr.2.1) *
      SCGen.varf (K := ℝ) H act J tr.1 * SCGen.opathW (K := ℝ) H act tr.2.2|
  -- Step 1: Bound ∑ i ∈ Y', ∑ j ∈ Y'.erase i, ‖covMulti‖ by ∑ tr ∈ allTriples, tripleW tr
  have hcov_to_triples : ∑ i ∈ Y', ∑ j ∈ Y'.erase i,
      ‖covMulti H X d par (actLab X d u Y' (cl u)) ord J (cl u) i j‖ ≤
      ∑ tr ∈ allTriples, tripleW tr := by
    have hsum_eq : ∑ tr ∈ allTriples, tripleW tr =
        ∑ i ∈ Y', ∑ j ∈ Y'.erase i,
          ∑ Γ ∈ ((SCGen.opaths ord J i j).filter (fun Γ => nChords H X par i Γ ≠ 1)).toFinset,
            tripleW (i, j, Γ) := by
      dsimp only [allTriples]
      rw [sum_biUnion]
      · refine sum_congr rfl fun i _ => ?_
        rw [sum_biUnion]
        · refine sum_congr rfl fun j _ => ?_
          rw [sum_image (fun a _ b _ h => by simpa using h)]
        · intro j₁ _ j₂ _ hne
          dsimp only [Function.onFun]; rw [Finset.disjoint_left]
          intro tr h1 h2
          obtain ⟨_, _, rfl⟩ := mem_image.1 h1
          obtain ⟨_, _, hEq⟩ := mem_image.1 h2
          exact hne (congrArg (fun z => z.2.1) hEq).symm
      · intro i₁ _ i₂ _ hne
        dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        intro tr h1 h2
        obtain ⟨_, _, h1'⟩ := mem_biUnion.1 h1
        obtain ⟨_, _, h2'⟩ := mem_biUnion.1 h2
        obtain ⟨_, _, rfl⟩ := mem_image.1 h1'
        obtain ⟨_, _, hEq⟩ := mem_image.1 h2'
        exact hne (congrArg Prod.fst hEq).symm
    rw [hsum_eq]
    refine sum_le_sum fun i hiY' => sum_le_sum fun j hjY'e => ?_
    let mpList := (SCGen.opaths ord J i j).filter (fun Γ => nChords H X par i Γ ≠ 1)
    have hmp_nd : mpList.Nodup := (pe_ref_opaths_nodup hord J i j).filter _
    have hreal : covMulti H X d par (actLab X d u Y' (cl u)) ord J (cl u) i j =
        ((pe_ref_kappaR d (u i) * pe_ref_kappaR d (u j) * SCGen.varf (K := ℝ) H act J i *
          (mpList.map (SCGen.opathW (K := ℝ) H act)).sum : ℝ) : ℂ) := by
      unfold covMulti
      rw [pe_ref_actLab_cl_u (hY'.trans hY) u]
      simp only [cl, pe_ref_kappaC_ofReal, pe_ref_varf_ofReal]
      have hmap : (mpList.map (SCGen.opathW H fun v => (act v : ℂ))) =
          ((mpList.map (SCGen.opathW (K := ℝ) H act)).map (fun r : ℝ => (r : ℂ))) := by
        rw [List.map_map]; refine List.map_congr_left fun Γ _ => pe_ref_opathW_ofReal H act Γ
      rw [hmap, pe_ref_list_sum_ofReal]; push_cast; rfl
    rw [hreal, Complex.norm_real, Real.norm_eq_abs, ← List.sum_toFinset _ hmp_nd, mul_sum]
    exact abs_sum_le_sum_abs _ _
  -- Step 2: middle entries and their weights
  let midEntries := pe_ref_midEntries H X d par ord J
  let entryW := pe_ref_entryW H d act ord C_pre c_star hVec
  have hentryW_nn : ∀ e, 0 ≤ entryW e := fun e => by
    dsimp only [entryW, pe_ref_entryW]
    refine mul_nonneg (mul_nonneg hCpre_nn (Real.exp_pos _).le)
      (mul_nonneg (mul_nonneg (hhVec_nn _ _) (prod_nonneg fun s _ => ?_)) (hhVec_nn _ _))
    unfold SCGen.opZ; split
    · rename_i p' _; linarith [(SCGen.vacf_bounds (G := H) hact0 hact1 p'.1 p'.2).2]
    · norm_num
  have hmidEntries_sum : ∑ e ∈ midEntries, entryW e =
      C_pre * ∑ t ∈ Icc 1 (Fintype.card V), Real.exp ((c_star / 2) * (t : ℝ)) *
        ∑ x, ∑ y, hVec t x * pe_ref_midMat H X d par act ord J t x y * hVec t y :=
    pe_ref_multi_midEntries_sum H X d par act ord J C_pre c_star hVec
  -- Step 3: Build an injective map tr ↦ enc tr ∈ midEntries with tripleW tr ≤ entryW (enc tr)
  have henc_ex : ∀ tr ∈ allTriples, ∃ e ∈ midEntries,
      tripleW tr ≤ entryW e ∧
      tr.1 = treeRoot H X par e.2.1 ∧ tr.2.1 = treeRoot H X par e.2.2.1 ∧
      opVerts tr.1 tr.2.2 =
        ((List.range (depth H X e.2.1 + 1)).map (fun s => armAt H X par e.2.1 (depth H X e.2.1 - s))) ++
        pe_ref_opTrace ord e.2.2.2.1 e.2.2.2.2 ++
        ((List.range (depth H X e.2.2.1)).map (fun s => armAt H X par e.2.2.1 (s + 1))) := by
    intro tr htr
    obtain ⟨i, hiY', htr1⟩ := mem_biUnion.1 htr
    obtain ⟨j, hjY'e, htr2⟩ := mem_biUnion.1 htr1
    obtain ⟨Γ, hΓ_fin, htr_eq⟩ := mem_image.1 htr2
    subst htr_eq
    have hij : i ≠ j := (mem_erase.1 hjY'e).1.symm
    have hjY' : j ∈ Y' := (mem_erase.1 hjY'e).2
    have hiX : i ∈ X := hY (hY' hiY')
    have hjX : j ∈ X := hY (hY' hjY')
    have hiJ : i ∈ J := hY'_in_J i hiY'
    have hΓ_flt := List.mem_toFinset.1 hΓ_fin
    have hΓ_op : Γ ∈ SCGen.opaths ord J i j := (List.mem_filter.1 hΓ_flt).1
    have hne1 : nChords H X par i Γ ≠ 1 := of_decide_eq_true (List.mem_filter.1 hΓ_flt).2
    obtain ⟨hge2, r₁, r_last, hr₁, hr_last, ⟨hcp_pos, hr₁_eq, hr_last_eq⟩, hr₁_lt_last, ht_ge2,
      ht_le_card, hxx'_cp, hyy'_cp, hr₁_dep, hlen_y, htrx, htry, harm_x, harm_y, hux, huy,
      hcr_x, hcr_y, hnch_bd, htoFin_sub⟩ :=
      pe_ref_multi_struct hpar hord hJD hiX hjX hiY' hjY' hij hiJ hΓ_op hne1
    set Lv := opVerts i Γ
    set t := r_last + 1 - r₁
    set x := Lv[r₁]'(by simp [Lv, opVerts]; omega)
    set x' := Lv[r₁ + 1]'(by simp [Lv, opVerts]; omega)
    set y' := Lv[r_last]'(by simp [Lv, opVerts]; omega)
    set y := Lv[r_last + 1]'(by simp [Lv, opVerts]; omega)
    have hLlen : Lv.length = Γ.length + 1 := by simp [Lv, opVerts]
    have hLlen_op : (opVerts i Γ).length = Γ.length + 1 := hLlen
    have hx_root : Rooted H X x := (a7_unus_chordPair hxx'_cp).2.1
    -- Identify initState x = some p₀ where p₀ is state right before step r₁
    let p₀ : Finset V × V := if h0 : r₁ = 0 then (J, i) else Γ[r₁ - 1]'(by omega)
    have hinit_eq : pe_ref_initState H X par ord J x = some p₀ := by
      have hfol := pe_ref_followVerts_opathsN hord (J.card + 1) J i j Γ hΓ_op r₁ hr₁.le
      have hdx_le : depth H X x ≤ Γ.length := by omega
      have hlist_eq : (List.range (depth H X x)).map (fun s => armAt H X par x (depth H X x - 1 - s)) =
          (Γ.take r₁).map Prod.snd := by
        refine List.ext_getElem (by simp [hdx_le, hr₁_dep, hr₁.le]) fun s hs1 hs2 => ?_
        have hs_lt : s < r₁ := by simp [hr₁_dep] at hs1; omega
        simp only [List.getElem_map, List.getElem_range, List.getElem_take]
        have h1 := harm_x (s + 1) (by omega)
        have h2 : Lv[s + 1]'(by omega) = (Γ[s]'(by omega)).2 := by simp [Lv, opVerts]
        rw [← hr₁_dep, show r₁ - 1 - s = r₁ - (s + 1) by omega, ← h1, h2]
      unfold pe_ref_initState; dsimp only
      rw [htrx, hlist_eq]; exact hfol
    have hp₀_spec : p₀.1 ⊆ J ∧ p₀.2 = x ∧ x ∈ p₀.1 := by
      by_cases h0 : r₁ = 0
      · simp only [p₀, dif_pos h0]
        have hxi : x = i := by simp [x, Lv, opVerts, h0]
        exact ⟨Subset.rfl, hxi.symm, hxi ▸ hiJ⟩
      · simp only [p₀, dif_neg h0]
        have hst := pe_ref_opaths_step_spec hdeg hord hiJ hΓ_op (show r₁ - 1 < Γ.length by omega)
        have hx_eq : (Γ[r₁ - 1]'(by omega)).2 = x := by
          have : (Γ[r₁ - 1]'(by omega)).2 = Lv[r₁ - 1 + 1]'(by omega) := by simp [Lv, opVerts]
          rw [this]; congr 1; omega
        exact ⟨hst.2.2.1.trans (erase_subset _ _), hx_eq, hx_eq ▸ hst.2.1⟩
    -- Extract p₁ = Γ[r₁] ∈ kids(p₀) and word γ of length t - 1 for middle portion Γ[r₁+1..r_last]
    set p₁ := Γ[r₁]'hr₁
    have hp₁_kids : p₁ ∈ SCGen.kids (p₀.1.erase x) (ord p₀.1 x) := by
      have h := pe_ref_opathsN_step_kids hord (J.card + 1) J i j Γ hΓ_op r₁ hr₁
      rw [← hp₀_spec.2.1]; exact h
    have hp₁_mem : p₁.2 ∈ p₁.1 :=
      pe_ref_kids_root_mem hord (by rw [hp₀_spec.2.1]; exact hp₁_kids)
    have hp₁_len : (ord p₁.1 p₁.2).length ≤ d :=
      pe_ref_kids_len_le hdeg hord (by rw [hp₀_spec.2.1]; exact hp₁_kids)
    let Δ := (Γ.drop (r₁ + 1)).take (r_last - r₁)
    have hΔ_len : Δ.length = t - 1 := by
      simp only [Δ, List.length_take, List.length_drop, t]; omega
    have hΔ_get : ∀ s (hs : s < Δ.length), Δ[s]'hs = Γ[r₁ + 1 + s]'(by omega) := fun s hs => by
      simp only [Δ, List.getElem_take, List.getElem_drop]
    have hΔ_steps : ∀ (s : ℕ) (hs : s < Δ.length),
        let prev := if h0 : s = 0 then p₁ else Δ[s - 1]'(by omega)
        Δ[s]'hs ∈ SCGen.kids (prev.1.erase prev.2) (ord prev.1 prev.2) := by
      intro s hs
      have h := pe_ref_opathsN_step_kids hord (J.card + 1) J i j Γ hΓ_op (r₁ + 1 + s) (by omega)
      rw [hΔ_get s hs]
      cases s with
      | zero =>
        simp only [↓reduceDIte, Nat.add_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false,
          Nat.add_sub_cancel] at h ⊢
        exact h
      | succ s' =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel] at h ⊢
        have hprev : Δ[s']'(by omega) = Γ[r₁ + 1 + s']'(by omega) := hΔ_get s' (by omega)
        rw [hprev]
        simpa [show r₁ + 1 + (s' + 1) - 1 = r₁ + 1 + s' by omega] using h
    obtain ⟨γ, hγ_w, hγ_end, hγ_pre, hγ_tr⟩ :=
      pe_ref_step_chain_to_word hdeg hord Δ p₁ hp₁_mem hp₁_len hΔ_steps
    have hγ_w' : γ ∈ pe_ref_wordsOfLen d (t - 1) := by rw [← hΔ_len]; exact hγ_w
    have hγ_st_end : SCGen.opState ord p₁ γ = some (Γ[r_last]'hr_last) := by
      rw [hγ_end]
      have hne0 : Δ.length ≠ 0 := by omega
      rw [dif_neg hne0, hΔ_get (Δ.length - 1) (by omega)]
      congr 2; omega
    have hγ_end_y : (SCGen.opState ord p₁ γ).map Prod.snd = some y := by
      rw [hγ_st_end]; simp [y, Lv, opVerts]
    -- Show (t, x, y, p₁, γ) ∈ midEntries
    have he_mem : (t, x, y, p₁, γ) ∈ midEntries := by
      unfold midEntries pe_ref_midEntries
      refine mem_biUnion.2 ⟨t, mem_Icc.2 ⟨by omega, ht_le_card⟩,
        mem_biUnion.2 ⟨x, mem_univ _, ?_⟩⟩
      rw [dif_pos ⟨by omega, hux.1, hx_root⟩, hinit_eq]; dsimp only; rw [dif_pos hp₀_spec]
      refine mem_biUnion.2 ⟨y, mem_univ _,
        mem_biUnion.2 ⟨p₁, List.mem_toFinset.2 hp₁_kids,
          mem_image.2 ⟨γ, mem_filter.2 ⟨hγ_w', hγ_end_y⟩, rfl⟩⟩⟩
    -- Verify vertex reconstruction identity
    have hverts_eq : Lv =
        ((List.range (depth H X x + 1)).map (fun s => armAt H X par x (depth H X x - s))) ++
        pe_ref_opTrace ord p₁ γ ++
        ((List.range (depth H X y)).map (fun s => armAt H X par y (s + 1))) := by
      have htr_len : (pe_ref_opTrace ord p₁ γ).length = t := by
        rw [hγ_tr]; simp [hΔ_len]; omega
      have htr_get : ∀ s (hs : s < t), (pe_ref_opTrace ord p₁ γ)[s]'(by omega) = Lv[r₁ + 1 + s]'(by omega) := by
        intro s hs
        have hopt : (pe_ref_opTrace ord p₁ γ)[s]? = Lv[r₁ + 1 + s]? := by
          rw [hγ_tr]
          cases s with
          | zero => simp [p₁, Lv, opVerts, List.getElem?_eq_getElem (by omega : r₁ < Γ.length)]
          | succ s' =>
            rw [show r₁ + 1 + (s' + 1) = (r₁ + 1 + s') + 1 by omega]
            simp only [Lv, opVerts, List.getElem?_cons_succ, List.getElem?_map,
              List.getElem?_eq_getElem (by omega : s' < Δ.length),
              List.getElem?_eq_getElem (by omega : r₁ + 1 + s' < Γ.length),
              hΔ_get s' (by omega)]
        rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at hopt
        exact Option.some.inj hopt
      refine List.ext_getElem (by simp [hLlen, htr_len, hr₁_dep, hlen_y]; omega) fun k hk1 hk2 => ?_
      by_cases hkA : k ≤ r₁
      · rw [List.getElem_append_left (by simp [hr₁_dep]; omega),
          List.getElem_append_left (by simp [hr₁_dep]; omega),
          List.getElem_map, List.getElem_range, ← hr₁_dep, harm_x k hkA]
      · by_cases hkB : k ≤ r_last + 1
        · rw [List.getElem_append_left (by simp [htr_len, hr₁_dep]; omega),
            List.getElem_append_right (by simp [hr₁_dep]; omega)]
          have hsub_idx : k - ((List.range (depth H X x + 1)).map
              (fun s => armAt H X par x (depth H X x - s))).length = k - (r₁ + 1) := by
            simp [hr₁_dep]
          simp only [hsub_idx]
          rw [htr_get (k - (r₁ + 1)) (by omega)]
          congr 1; omega
        · rw [List.getElem_append_right (by simp [htr_len]; omega)]
          have hsub_idx : k - (((List.range (depth H X x + 1)).map
              (fun s => armAt H X par x (depth H X x - s))) ++ pe_ref_opTrace ord p₁ γ).length =
              k - (r_last + 2) := by
            simp [htr_len, hr₁_dep, t]; omega
          simp only [hsub_idx, List.getElem_map, List.getElem_range]
          have hk_lt_Lv : k < Lv.length := hk1
          have h1 := harm_y (k - (r_last + 1)) (by omega) (by omega)
          simp only [show r_last + 1 + (k - (r_last + 1)) = k by omega] at h1
          rw [h1]; congr 1; omega
    -- Apply pe_ref_multi_triple_bd
    have hst_k : ∀ k (hk : k ∈ Ico r₁ (r_last + 1)),
        SCGen.opState ord p₁ (γ.take (k - r₁)) = some (Γ[k]'(by have := (mem_Ico.1 hk).2; omega)) := by
      intro k hk
      obtain ⟨hk1, hk2⟩ := mem_Ico.1 hk
      rw [hγ_pre (k - r₁) (by rw [hΔ_len]; omega)]
      by_cases h0 : k - r₁ = 0
      · rw [dif_pos h0]; congr 1; simp only [p₁]; congr 1; omega
      · rw [dif_neg h0, hΔ_get (k - r₁ - 1) (by rw [hΔ_len]; omega)]
        congr 2; omega
    have hs11_tr : ∑ k ∈ range r₁ ∪ Ico (r_last + 1) Γ.length,
        (if hk : k < Γ.length then
          |Real.log (SCGen.occf H act Γ[k].1 Γ[k].2 /
            SCGen.occf H act (J.erase ((opVerts i Γ)[k]'(by simp [opVerts]; omega))) Γ[k].2)|
        else 0) ≤
        C_S11 * ((nChords H X par i Γ : ℝ) +
          ∑ v ∈ (opVerts i Γ).toFinset, expDistWt H δ v Wstar) := by
      have hs11 := hS11 δ hδ0 hδ L hL_s11 V H X par hdeg hpar Y' Y hY' hY u hu ω ord hord
        i hiY' j hjY' Γ hΓ_op hiJ hge2
      dsimp only at hs11
      rw [← hr₁_eq, ← hr_last_eq] at hs11
      exact hs11
    have htriple_bd : tripleW (i, j, Γ) ≤ entryW (t, x, y, p₁, γ) := by
      dsimp only [tripleW, entryW, pe_ref_entryW]
      rw [hhVec_eq t x x' hxx'_cp hux hcr_x, hhVec_eq t y y' hyy'_cp huy hcr_y]
      exact pe_ref_multi_triple_bd hd hdeg hpar ha hδ0 hε_pos hC₁_pos hC₁_ge rfl hR_exp
        hL_ge2R hL_rat hL_ch hu hord hiY' hjY' hiJ hΓ_op hr₁ hr_last hr₁_lt_last hst_k
        hs11_tr hact0 hact1 hJD hr₁_dep hlen_y harm_x harm_y hxx'_cp hyy'_cp huy.1
        hnch_bd htoFin_sub
    exact ⟨(t, x, y, p₁, γ), he_mem, htriple_bd, htrx.symm, htry.symm, hverts_eq⟩
  -- Pick the injective encoding function enc : allTriples → midEntries
  let enc : V × V × List (Finset V × V) → ℕ × V × V × (Finset V × V) × List (Fin d) :=
    fun tr => if h : tr ∈ allTriples then (henc_ex tr h).choose else (1, tr.1, tr.1, (J, tr.1), [])
  have henc_inj : Set.InjOn enc allTriples := by
    intro tr₁ h₁ tr₂ h₂ heq
    have h₁' : tr₁ ∈ allTriples := mem_coe.1 h₁
    have h₂' : tr₂ ∈ allTriples := mem_coe.1 h₂
    simp only [enc, dif_pos h₁', dif_pos h₂'] at heq
    have hs₁ := (henc_ex tr₁ h₁').choose_spec
    have hs₂ := (henc_ex tr₂ h₂').choose_spec
    have hi_eq : tr₁.1 = tr₂.1 := hs₁.2.2.1.trans (by rw [heq]; exact hs₂.2.2.1.symm)
    have hj_eq : tr₁.2.1 = tr₂.2.1 := hs₁.2.2.2.1.trans (by rw [heq]; exact hs₂.2.2.2.1.symm)
    have hverts : opVerts tr₁.1 tr₁.2.2 = opVerts tr₂.1 tr₂.2.2 :=
      hs₁.2.2.2.2.trans (by rw [heq]; exact hs₂.2.2.2.2.symm)
    have hmap : tr₁.2.2.map Prod.snd = tr₂.2.2.map Prod.snd := (List.cons.inj hverts).2
    have hΓ_op : ∀ tr ∈ allTriples, tr.2.2 ∈ SCGen.opaths ord J tr.1 tr.2.1 := by
      intro tr htr
      obtain ⟨i, _, h1⟩ := mem_biUnion.1 htr
      obtain ⟨j, _, h2⟩ := mem_biUnion.1 h1
      obtain ⟨Γ, hΓf, rfl⟩ := mem_image.1 h2
      exact (List.mem_filter.1 (List.mem_toFinset.1 hΓf)).1
    have hΓ₁ := hΓ_op tr₁ h₁'
    have hΓ₂ := hΓ_op tr₂ h₂'
    rw [← hi_eq, ← hj_eq] at hΓ₂
    have hΓ_eq : tr₁.2.2 = tr₂.2.2 := pe_ref_opaths_eq_of_verts hord hΓ₁ hΓ₂ hmap
    exact Prod.ext hi_eq (Prod.ext hj_eq hΓ_eq)
  have htriples_le_mid : ∑ tr ∈ allTriples, tripleW tr ≤ ∑ e ∈ midEntries, entryW e := by
    calc ∑ tr ∈ allTriples, tripleW tr
        ≤ ∑ tr ∈ allTriples, entryW (enc tr) := sum_le_sum fun tr htr => by
          simp only [enc, dif_pos htr]; exact (henc_ex tr htr).choose_spec.2.1
      _ = ∑ e ∈ allTriples.image enc, entryW e := (sum_image henc_inj).symm
      _ ≤ ∑ e ∈ midEntries, entryW e := sum_le_sum_of_subset_of_nonneg
          (fun e he => by
            obtain ⟨tr, htr, rfl⟩ := mem_image.1 he
            simp only [enc, dif_pos htr]; exact (henc_ex tr htr).choose_spec.1)
          (fun e _ _ => hentryW_nn e)
  -- Step 4: Apply (S14) and pe_ref_ht_l2 at each t ∈ Icc 1 |V|
  have hquad_sum : C_pre * ∑ t ∈ Icc 1 (Fintype.card V), Real.exp ((c_star / 2) * (t : ℝ)) *
        ∑ x, ∑ y, hVec t x * pe_ref_midMat H X d par act ord J t x y * hVec t y ≤
      C_tot * peBudget H X d par u Y' Y D A δ κ ω := by
    have hstep_t : ∀ t ∈ Icc 1 (Fintype.card V),
        Real.exp ((c_star / 2) * (t : ℝ)) *
          ∑ x, ∑ y, hVec t x * pe_ref_midMat H X d par act ord J t x y * hVec t y ≤
        C_M * (Real.exp (-(κ * (t : ℝ))) * s9Lhs H X d par u Y' Y D A δ ω +
          2 * cmax ^ 2 * (Real.exp (-(κ * (t : ℝ))) * crowdW H X d par t)) := by
      intro t ht
      have ht1 : 1 ≤ t := (mem_Icc.1 ht).1
      have hq := hS14 L hL_s14 V H X par hdeg hpar act hact0 hact1 J hJD ord hord t ht1
        (hVec t) (hhVec_nn t)
      have hl2 := pe_ref_ht_l2 (L := L) (δ := δ) hd hC₁_pos.le hA_ge hcmax
        (fun u hu0 hu1 => (hcRef u hu0 hu1).2) hu hJD t
      have hexp_comb : Real.exp ((c_star / 2) * (t : ℝ)) * Real.exp (-(c_star * (t : ℝ))) =
          Real.exp (-(κ * (t : ℝ))) := by
        rw [← Real.exp_add]; congr 1; dsimp only [κ]; ring
      calc Real.exp ((c_star / 2) * (t : ℝ)) *
            ∑ x, ∑ y, hVec t x * pe_ref_midMat H X d par act ord J t x y * hVec t y
          ≤ Real.exp ((c_star / 2) * (t : ℝ)) *
              (C_M * Real.exp (-(c_star * (t : ℝ))) * ∑ x, hVec t x ^ 2) :=
            mul_le_mul_of_nonneg_left hq (Real.exp_pos _).le
        _ = C_M * Real.exp (-(κ * (t : ℝ))) * ∑ x, hVec t x ^ 2 := by
            rw [← hexp_comb]; ring
        _ ≤ C_M * Real.exp (-(κ * (t : ℝ))) *
              (s9Lhs H X d par u Y' Y D A δ ω + 2 * cmax ^ 2 * crowdW H X d par t) :=
            mul_le_mul_of_nonneg_left hl2 (mul_nonneg hCM_nn (Real.exp_pos _).le)
        _ = C_M * (Real.exp (-(κ * (t : ℝ))) * s9Lhs H X d par u Y' Y D A δ ω +
              2 * cmax ^ 2 * (Real.exp (-(κ * (t : ℝ))) * crowdW H X d par t)) := by ring
    have hgeom : ∑ t ∈ Icc 1 (Fintype.card V), Real.exp (-(κ * (t : ℝ))) ≤ C_geom := by
      calc ∑ t ∈ Icc 1 (Fintype.card V), Real.exp (-(κ * (t : ℝ)))
          = ∑ t ∈ Icc 1 (Fintype.card V), (Real.exp (-κ)) ^ t :=
            sum_congr rfl fun t _ => by rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ ∑ t ∈ range (Fintype.card V + 1), (Real.exp (-κ)) ^ t :=
            sum_le_sum_of_subset_of_nonneg (fun t ht => mem_range.2 (Nat.lt_succ_of_le (mem_Icc.1 ht).2))
              (fun _ _ _ => pow_nonneg (Real.exp_pos _).le _)
        _ ≤ C_geom := pe_ref_geom_sum_le (Real.exp_pos _).le
            (Real.exp_lt_one_iff.2 (by linarith)) _
    have hs9_nn : 0 ≤ s9Lhs H X d par u Y' Y D A δ ω :=
      s9Lhs_nonneg H X d par u Y' Y D (by linarith) δ ω
    have hcw_nn : 0 ≤ ∑ t ∈ Icc 1 (Fintype.card V), Real.exp (-(κ * (t : ℝ))) * crowdW H X d par t :=
      sum_nonneg fun t _ => mul_nonneg (Real.exp_pos _).le (by
        unfold crowdW; exact sum_nonneg fun _ _ => by split_ifs <;> positivity)
    calc C_pre * ∑ t ∈ Icc 1 (Fintype.card V), Real.exp ((c_star / 2) * (t : ℝ)) *
          ∑ x, ∑ y, hVec t x * pe_ref_midMat H X d par act ord J t x y * hVec t y
        ≤ C_pre * ∑ t ∈ Icc 1 (Fintype.card V),
            C_M * (Real.exp (-(κ * (t : ℝ))) * s9Lhs H X d par u Y' Y D A δ ω +
              2 * cmax ^ 2 * (Real.exp (-(κ * (t : ℝ))) * crowdW H X d par t)) :=
          mul_le_mul_of_nonneg_left (sum_le_sum hstep_t) hCpre_nn
      _ = (C_pre * C_M) *
            ((∑ t ∈ Icc 1 (Fintype.card V), Real.exp (-(κ * (t : ℝ)))) *
              s9Lhs H X d par u Y' Y D A δ ω +
             (2 * cmax ^ 2) *
              ∑ t ∈ Icc 1 (Fintype.card V), Real.exp (-(κ * (t : ℝ))) * crowdW H X d par t) := by
          rw [← mul_sum, sum_add_distrib, ← sum_mul, ← mul_sum]; ring
      _ ≤ (C_pre * C_M) *
            (C_geom * s9Lhs H X d par u Y' Y D A δ ω +
             (2 * cmax ^ 2) *
              ∑ t ∈ Icc 1 (Fintype.card V), Real.exp (-(κ * (t : ℝ))) * crowdW H X d par t) :=
          mul_le_mul_of_nonneg_left
            (add_le_add (mul_le_mul_of_nonneg_right hgeom hs9_nn) le_rfl)
            (mul_nonneg hCpre_nn hCM_nn)
      _ ≤ (C_pre * C_M) *
            (max C_geom (2 * cmax ^ 2) * s9Lhs H X d par u Y' Y D A δ ω +
             max C_geom (2 * cmax ^ 2) *
              ∑ t ∈ Icc 1 (Fintype.card V), Real.exp (-(κ * (t : ℝ))) * crowdW H X d par t) :=
          mul_le_mul_of_nonneg_left
            (add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hs9_nn)
              (mul_le_mul_of_nonneg_right (le_max_right _ _) hcw_nn))
            (mul_nonneg hCpre_nn hCM_nn)
      _ = C_tot * peBudget H X d par u Y' Y D A δ κ ω := by
          unfold peBudget; dsimp only [C_tot]; ring
  exact hcov_to_triples.trans (htriples_le_mid.trans (by rw [hmidEntries_sum]; exact hquad_sum))

end multi

/-! ## Section 7: Glue (`N.pe_ref` and `pe_ref_proof`) -/

section glue

private lemma pe_ref_list_filter_sum {α : Type*} (L : List α) (p : α → Bool) (f : α → ℂ) :
    (L.map f).sum = ((L.filter p).map f).sum + ((L.filter (fun x => !p x)).map f).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    cases hp : p a <;> simp [hp, ih] <;> ring

private lemma pe_ref_peBudget_antitone {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (X : Finset V) (d : ℕ) (par : V → Option V)
    (u : V → ℝ) (Y' Y D : Finset V) (A δ : ℝ) {κ₁ κ₂ : ℝ} (hκ : κ₁ ≤ κ₂) (ω : Finset V) :
    peBudget H X d par u Y' Y D A δ κ₂ ω ≤ peBudget H X d par u Y' Y D A δ κ₁ ω := by
  unfold peBudget
  refine add_le_add le_rfl (sum_le_sum fun t _ => ?_)
  have hcw_nn : 0 ≤ crowdW H X d par t := by
    unfold crowdW; exact sum_nonneg fun _ _ => by split_ifs <;> positivity
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by
    have ht : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
    nlinarith)) hcw_nn

namespace N

/-- **[PE-REF]** glue (`SCSparseDefsNodes.lean:176`, `SCSparseDefsPlan.lean:105–155`): combines
`PESingleStmt`, `PEMultiStmt`, `HessCovStmt` and `SCGen.op_cov` into `PERefStmt d`. -/
theorem pe_ref {d : ℕ} (hd : 2 ≤ d)
    (H_pe_single : PESingleStmt d) (H_pe_multi : PEMultiStmt d)
    (H_hess_cov : HessCovStmt d) : PERefStmt d := by
  intro a ha
  obtain ⟨A₀_s, δ₀_s, hA₀_s, hδ₀_s, hS⟩ := H_pe_single a ha
  obtain ⟨A₀_m, δ₀_m, hA₀_m, hδ₀_m, hM⟩ := H_pe_multi a ha
  refine ⟨max A₀_s A₀_m, min δ₀_s δ₀_m, lt_of_lt_of_le hA₀_s (le_max_left _ _),
    lt_min hδ₀_s hδ₀_m, ?_⟩
  intro A δ hA hδ0 hδ
  obtain ⟨κ_s, hκ_s, L₀_s, hSL⟩ := hS A δ ((le_max_left _ _).trans hA) hδ0 (hδ.trans (min_le_left _ _))
  obtain ⟨κ_m, hκ_m, L₀_m, hML⟩ := hM A δ ((le_max_right _ _).trans hA) hδ0 (hδ.trans (min_le_right _ _))
  let κ := min κ_s κ_m
  refine ⟨κ, lt_min hκ_s hκ_m, max L₀_s L₀_m, fun L hL => ?_⟩
  obtain ⟨C_s, hCs_nn, hSingle⟩ := hSL L ((le_max_left _ _).trans hL)
  obtain ⟨C_m, hCm_nn, hMulti⟩ := hML L ((le_max_right _ _).trans hL)
  refine ⟨C_s + C_m, add_nonneg hCs_nn hCm_nn, ?_⟩
  intro V _ _ H _ X par hdeg hpar Y' Y hY' hY hFar u hu ω
  classical
  set D := crowdSet H X par L
  set act := extAct d X u
  set J := jSet H act D ω
  let ord := canonOrd H
  have hord : SCGen.IsSlotOrder H ord := pe_ref_isSlotOrder_canon
  have hact_mem := extAct_mem (X := X) hd ha hu
  have hact0 : ∀ v, 0 ≤ act v := fun v => (hact_mem v).1
  have hY'_in_J : ∀ i ∈ Y', i ∈ J := fun i hi =>
    mem_filter.2 ⟨mem_univ _, fun hD => (hFar i hi i hD).1 rfl,
      a7_unus_act_ne_zero hd ha (hY (hY' hi)) (hu.1 i hi).1 (hu.1 i hi).2,
      fun z hz _ hadj => (hFar i hi z hz).2 hadj⟩
  have hY'_adm : ∀ i ∈ Y', i ∈ X ∧ 0 ≤ u i ∧ u i < 1 := fun i hi =>
    ⟨hY (hY' hi), (hu.1 i hi).1, by linarith [(hu.1 i hi).2]⟩
  have hell_ne : ∀ i ∈ Y', ellC d (cl u i) false ≠ 0 := fun i hi => by
    unfold ellC xSpin cl
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
      have : (2 : ℝ) ≤ d := by exact_mod_cast hd
      linarith
    have hpos : (0 : ℝ) < 1 + u i * (1 / ((d : ℝ) - 1)) := by
      have := mul_nonneg (hu.1 i hi).1 (div_nonneg zero_le_one hd1.le); linarith
    have heq : (1 : ℂ) + (u i : ℂ) * ((1 / ((d : ℝ) - 1) : ℝ) : ℂ) =
        ((1 + u i * (1 / ((d : ℝ) - 1)) : ℝ) : ℂ) := by push_cast; rfl
    rw [heq]; exact Complex.ofReal_ne_zero.2 hpos.ne'
  have hZ_ne : ∀ R ⊆ J, SCGen.Zf H (actLab X d u Y' (cl u)) R ≠ 0 := fun R _ => by
    rw [pe_ref_actLab_cl_u (hY'.trans hY) u, pe_ref_Zf_ofReal]
    exact Complex.ofReal_ne_zero.2 (lt_of_lt_of_le one_pos (SCGen.one_le_Zf hact0 R)).ne'
  -- Split hessLog = covSingle + covMulti at each i ∈ Y', j ∈ Y'.erase i
  have hsplit : ∀ i ∈ Y', ∀ j ∈ Y'.erase i,
      hessLog (Fw H X d u Y' D ω) i j (cl u) =
        covSingle H X d par (actLab X d u Y' (cl u)) ord J (cl u) i j +
        covMulti H X d par (actLab X d u Y' (cl u)) ord J (cl u) i j := by
    intro i hiY' j hjY'e
    have hij : i ≠ j := (mem_erase.1 hjY'e).1.symm
    have hjY' : j ∈ Y' := (mem_erase.1 hjY'e).2
    have hhc := H_hess_cov V H X u Y' D ω hY'_adm hact0 hY'_in_J (cl u) hell_ne
      (hZ_ne J Subset.rfl) i hiY' j hjY' hij
      (by simp only [cl]; exact Complex.ofReal_ne_one.2 (by linarith [(hu.1 i hiY').2]))
      (by simp only [cl]; exact Complex.ofReal_ne_one.2 (by linarith [(hu.1 j hjY').2]))
    rw [hhc, SCGen.op_cov _ hord (hY'_in_J i hiY') j hZ_ne]
    unfold covSingle covMulti
    have hfilt := pe_ref_list_filter_sum (SCGen.opaths ord J i j)
      (fun Γ => decide (nChords H X par i Γ = 1))
      (SCGen.opathW H (actLab X d u Y' (cl u)))
    have hnot_eq : (SCGen.opaths ord J i j).filter (fun Γ => !decide (nChords H X par i Γ = 1)) =
        (SCGen.opaths ord J i j).filter (fun Γ => decide (nChords H X par i Γ ≠ 1)) := by
      congr 1; funext Γ; by_cases h : nChords H X par i Γ = 1 <;> simp [h]
    rw [hnot_eq] at hfilt
    rw [hfilt]; ring
  have htri : ∑ i ∈ Y', ∑ j ∈ Y'.erase i,
      ‖hessLog (Fw H X d u Y' D ω) i j (cl u) - (NMat H X d par i j : ℂ)‖ ≤
      ∑ i ∈ Y', ∑ j ∈ Y'.erase i,
        ‖covSingle H X d par (actLab X d u Y' (cl u)) ord J (cl u) i j -
          (NMat H X d par i j : ℂ)‖ +
      ∑ i ∈ Y', ∑ j ∈ Y'.erase i,
        ‖covMulti H X d par (actLab X d u Y' (cl u)) ord J (cl u) i j‖ := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun i hiY' => ?_
    rw [← sum_add_distrib]
    refine sum_le_sum fun j hjY'e => ?_
    rw [hsplit i hiY' j hjY'e, add_sub_right_comm]
    exact norm_add_le _ _
  have h1 := (hSingle V H X par hdeg hpar Y' Y hY' hY hFar u hu ω ord hord).trans
    (mul_le_mul_of_nonneg_left (pe_ref_peBudget_antitone H X d par u Y' Y D A δ
      (min_le_left κ_s κ_m) ω) hCs_nn)
  have h2 := (hMulti V H X par hdeg hpar Y' Y hY' hY hFar u hu ω ord hord).trans
    (mul_le_mul_of_nonneg_left (pe_ref_peBudget_antitone H X d par u Y' Y D A δ
      (min_le_right κ_s κ_m) ω) hCm_nn)
  calc ∑ i ∈ Y', ∑ j ∈ Y'.erase i,
        ‖hessLog (Fw H X d u Y' D ω) i j (cl u) - (NMat H X d par i j : ℂ)‖
      ≤ C_s * peBudget H X d par u Y' Y D A δ κ ω +
          C_m * peBudget H X d par u Y' Y D A δ κ ω := htri.trans (add_le_add h1 h2)
    _ = (C_s + C_m) * peBudget H X d par u Y' Y D A δ κ ω := by ring

end N

/-- **[PE-REF]** = PE(b) (`SCSparseNodes.lean:158`, `SCSparseDefsNodes.lean:176`): proved from the
earlier frozen nodes `s7_nb` and `hess_cov`. -/
theorem pe_ref_proof {d : ℕ} (hd : 2 ≤ d) (H_s7_nb : S7Stmt d) (H_hess_cov : HessCovStmt d) :
    PERefStmt d :=
  N.pe_ref hd (pe_ref_single hd H_s7_nb) (pe_ref_multi hd H_s7_nb) H_hess_cov

end glue

end SCSparse
end CritFPTAS
