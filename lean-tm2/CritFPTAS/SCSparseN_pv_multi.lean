import CritFPTAS.SCSparseDefsPlan
import CritFPTAS.snangFinal
import CritFPTAS.SCGenAPI
import CritFPTAS.SCArmsAssembly
import CritFPTAS.SCArmsN_a5_sq
import CritFPTAS.SCArmsN_a6_alg
import CritFPTAS.SCArmsN_a7_unus
import CritFPTAS.SCArmsN_geo_space
import CritFPTAS.SCForestForeDefs

/-!
# SPARSE-CORE sub-node [PV-MULTI] `pv_multi`

Proves `PVMultiStmt d` (`SCSparseDefsPlan.lean:183`, `SCSparseSubNodes.lean:51`;
`proof/sparse.md` §§4–5, `proof/chain.md` (R1)) from `S8Stmt d`, `ZFStmt d`, `RPCStmt d`, `S7Stmt d`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace CritFPTAS
namespace SCSparse

open Finset SimpleGraph SCForest SCClock SCArms SCClkRows

/-! ## Section 1: Elementary analytic, complex, and occupancy bounds -/

section elem

private lemma pv_multi_norm_exp_sub_one_le (z : ℂ) :
    ‖Complex.exp z - 1‖ ≤ 2 * ‖z‖ * Real.exp ‖z‖ := by
  by_cases hz : ‖z‖ ≤ 1
  · have h1 := Complex.norm_exp_sub_one_le hz
    have h2 : 1 ≤ Real.exp ‖z‖ := Real.one_le_exp (norm_nonneg z)
    nlinarith [norm_nonneg z]
  · push Not at hz
    have h1 : ‖Complex.exp z‖ ≤ Real.exp ‖z‖ := by
      rw [Complex.norm_exp]
      exact Real.exp_le_exp.2 (Complex.re_le_norm z)
    have h2 : 1 ≤ Real.exp ‖z‖ := Real.one_le_exp (norm_nonneg z)
    calc ‖Complex.exp z - 1‖ ≤ ‖Complex.exp z‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ ≤ Real.exp ‖z‖ + 1 := by simpa using h1
      _ ≤ 2 * Real.exp ‖z‖ := by linarith
      _ ≤ 2 * ‖z‖ * Real.exp ‖z‖ := by nlinarith [Real.exp_pos ‖z‖]

private lemma pv_multi_mul_exp_neg_le {c x : ℝ} (hc : 0 < c) :
    x * Real.exp (-(c * x)) ≤ 1 / c := by
  have h1 : c * x + 1 ≤ Real.exp (c * x) := Real.add_one_le_exp (c * x)
  have h2 : c * x ≤ Real.exp (c * x) := by linarith
  have h3 : 0 < Real.exp (-(c * x)) := Real.exp_pos _
  have h4 : c * x * Real.exp (-(c * x)) ≤ 1 := by
    calc c * x * Real.exp (-(c * x)) ≤ Real.exp (c * x) * Real.exp (-(c * x)) :=
          mul_le_mul_of_nonneg_right h2 h3.le
      _ = 1 := by rw [← Real.exp_add]; simp
  rw [le_div_iff₀ hc]
  linarith

private lemma pv_multi_rpow_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    (∑ i ∈ s, f i) ^ α ≤ ∑ i ∈ s, f i ^ α := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Real.zero_rpow hα0.ne']
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hfa : 0 ≤ f a := hf a (mem_insert_self a s)
    have hfs : 0 ≤ ∑ i ∈ s, f i := sum_nonneg fun i hi => hf i (mem_insert_of_mem hi)
    have hadd : (f a + ∑ i ∈ s, f i) ^ α ≤ f a ^ α + (∑ i ∈ s, f i) ^ α :=
      Real.rpow_add_le_add_rpow hfa hfs hα0.le hα1
    have ih' := ih fun i hi => hf i (mem_insert_of_mem hi)
    linarith

private lemma pv_multi_geom_sum_exp {c : ℝ} (hc : 0 < c) (N : ℕ) :
    ∑ k ∈ range N, Real.exp (-(c * (k : ℝ))) ≤ 1 / (1 - Real.exp (-c)) := by
  have hr0 : 0 ≤ Real.exp (-c) := (Real.exp_pos _).le
  have hr1 : Real.exp (-c) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have heq : ∀ k : ℕ, Real.exp (-(c * (k : ℝ))) = (Real.exp (-c)) ^ k := fun k => by
    rw [← Real.exp_nat_mul]; congr 1; ring
  simp_rw [heq]
  rw [geom_sum_eq hr1.ne N, ← neg_sub 1 _, ← neg_sub 1 (Real.exp (-c)), neg_div_neg_eq]
  exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr0 N]) (by linarith)

private lemma pv_multi_crowdSet_mono {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) (X : Finset V) (par : V → Option V) {L₁ L₂ : ℕ} (hL : L₁ ≤ L₂) :
    crowdSet H X par L₁ ⊆ crowdSet H X par L₂ := by
  intro x hx
  simp only [crowdSet, mem_filter, mem_univ, true_and] at hx ⊢
  obtain ⟨e, he, ⟨f, hf, hfe, a, ha, b, hb, p, hp⟩, hxe⟩ := hx
  exact ⟨e, he, ⟨f, hf, hfe, a, ha, b, hb, p, hp.trans hL⟩, hxe⟩

private lemma pv_multi_rootActC_ofReal (d : ℕ) (r : ℝ) :
    rootActC d (r : ℂ) = ((rootAct d r : ℝ) : ℂ) := by
  unfold rootActC rootAct
  push_cast
  rfl

private lemma pv_multi_actLab_cl {V : Type*} [DecidableEq V] (X : Finset V) (d : ℕ) (u : V → ℝ)
    {Y' : Finset V} (hY'X : Y' ⊆ X) :
    actLab X d u Y' (cl u) = fun v => ((extAct d X u v : ℝ) : ℂ) := by
  funext v
  unfold actLab extAct cl
  by_cases hv : v ∈ Y'
  · rw [if_pos hv, if_pos (hY'X hv), pv_multi_rootActC_ofReal]
  · rw [if_neg hv]

private lemma pv_multi_actLab_eq_actC_erase {V : Type*} [DecidableEq V] (X : Finset V) (d : ℕ)
    (u : V → ℝ) {Y' : Finset V} (hY'X : Y' ⊆ X) {i j : V} (hi : i ∈ Y') (hj : j ∈ Y')
    {y : V → ℂ} (hyi : y i = cl u i) (hyj : y j = cl u j) :
    actLab X d u Y' y = actC d (extAct d X u) ((Y'.erase i).erase j) y := by
  funext v
  unfold actLab actC
  by_cases hv : v ∈ Y'
  · by_cases hvj : v = j
    · subst hvj
      rw [if_pos hv, if_neg (notMem_erase v _), hyj, cl, pv_multi_rootActC_ofReal]
      unfold extAct; rw [if_pos (hY'X hv)]
    · by_cases hvi : v = i
      · subst hvi
        rw [if_pos hv, if_neg (fun h => (notMem_erase v Y') (mem_of_mem_erase h)), hyi, cl,
          pv_multi_rootActC_ofReal]
        unfold extAct; rw [if_pos (hY'X hv)]
      · rw [if_pos hv, if_pos (mem_erase.2 ⟨hvj, mem_erase.2 ⟨hvi, hv⟩⟩)]
  · rw [if_neg hv, if_neg (fun h => hv (mem_of_mem_erase (mem_of_mem_erase h)))]

private lemma pv_multi_actC_cl {V : Type*} [DecidableEq V] (X : Finset V) (d : ℕ) (u : V → ℝ)
    {Ch : Finset V} (hChX : Ch ⊆ X) :
    actC d (extAct d X u) Ch (cl u) = fun v => ((extAct d X u v : ℝ) : ℂ) := by
  funext v
  unfold actC extAct cl
  by_cases hv : v ∈ Ch
  · rw [if_pos hv, if_pos (hChX hv), pv_multi_rootActC_ofReal]
  · rw [if_neg hv]

private lemma pv_multi_Zf_ofReal {V : Type*} [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (b : V → ℝ) (R : Finset V) :
    SCGen.Zf H (fun v => (b v : ℂ)) R = ((SCGen.Zf H b R : ℝ) : ℂ) := by
  unfold SCGen.Zf
  push_cast
  rfl

private lemma pv_multi_occf_ofReal {V : Type*} [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (b : V → ℝ) (R : Finset V) (v : V) :
    SCGen.occf H (fun w => (b w : ℂ)) R v = ((SCGen.occf H b R v : ℝ) : ℂ) := by
  unfold SCGen.occf
  rw [pv_multi_Zf_ofReal]
  push_cast
  rfl

private lemma pv_multi_varf_ofReal {V : Type*} [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (b : V → ℝ) (R : Finset V) (v : V) :
    SCGen.varf H (fun w => (b w : ℂ)) R v = ((SCGen.varf H b R v : ℝ) : ℂ) := by
  unfold SCGen.varf
  rw [pv_multi_occf_ofReal]
  push_cast
  rfl

private lemma pv_multi_opathW_ofReal {V : Type*} [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (b : V → ℝ) (Γ : List (Finset V × V)) :
    SCGen.opathW H (fun w => (b w : ℂ)) Γ = ((SCGen.opathW H b Γ : ℝ) : ℂ) := by
  induction Γ with
  | nil => simp [SCGen.opathW]
  | cons p Γ ih =>
    change (-SCGen.occf H (fun w => (b w : ℂ)) p.1 p.2) *
        SCGen.opathW H (fun w => (b w : ℂ)) Γ =
      ((-SCGen.occf H b p.1 p.2 * SCGen.opathW H b Γ : ℝ) : ℂ)
    rw [pv_multi_occf_ofReal, ih]
    push_cast
    rfl

private lemma pv_multi_kappaC_le {d : ℕ} (hd : 2 ≤ d) {a r : ℝ} (ha : 0 < a)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1 - a) :
    ‖kappaC d (r : ℂ)‖ ≤ 1 / a + 1 := by
  have hd1 : (1 : ℝ) ≤ (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have h1r : a ≤ 1 - r := by linarith
  have h2r : 1 ≤ ((d : ℝ) - 1) + r := by linarith
  have heq : kappaC d (r : ℂ) = ((-(1 / (1 - r)) - 1 / (((d : ℝ) - 1) + r) : ℝ) : ℂ) := by
    unfold kappaC; push_cast; rfl
  rw [heq, Complex.norm_real, Real.norm_eq_abs]
  have hneg : -(1 / (1 - r)) - 1 / (((d : ℝ) - 1) + r) ≤ 0 := by
    have : 0 ≤ 1 / (1 - r) := div_nonneg zero_le_one (by linarith)
    have : 0 ≤ 1 / (((d : ℝ) - 1) + r) := div_nonneg zero_le_one (by linarith)
    linarith
  rw [abs_of_nonpos hneg]
  have b1 : 1 / (1 - r) ≤ 1 / a := one_div_le_one_div_of_le ha h1r
  have b2 : 1 / (((d : ℝ) - 1) + r) ≤ 1 := by rw [div_le_one (by linarith)]; exact h2r
  linarith

private lemma pv_multi_jSet_mem_of_far {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {X Y' Y D ω : Finset V} {d : ℕ} (hd : 2 ≤ d)
    {a : ℝ} (ha : 0 < a) {u : V → ℝ} (hY'Y : Y' ⊆ Y) (hYX : Y ⊆ X)
    (hfar : FarFromD H D Y') (hu : LabelsAdm a X Y' Y u) {i : V} (hi : i ∈ Y') :
    i ∈ jSet H (extAct d X u) D ω := by
  simp only [jSet, mem_filter, mem_univ, true_and]
  refine ⟨fun hiD => (hfar i hi i hiD).1 rfl, ?_, fun z hz _ => (hfar i hi z hz).2⟩
  exact SCArms.N.a7_unus_act_ne_zero hd ha (hYX (hY'Y hi)) (hu.1 i hi).1 (hu.1 i hi).2

/-- Occupancy window `[pmin, pbar]` on every induced subgraph of `J`. -/
private def pv_multi_pmin (d : ℕ) (a : ℝ) : ℝ :=
  SCArms.N.a5_sq_lmin d a / ((1 + lamc d) ^ (d + 1) + lamc d)

private def pv_multi_pbar (d : ℕ) : ℝ := 1 - 1 / (1 + lamc d)

private lemma pv_multi_pmin_pos {d : ℕ} (hd : 2 ≤ d) {a : ℝ} (ha : 0 < a) :
    0 < pv_multi_pmin d a := by
  unfold pv_multi_pmin
  have := SCArms.N.a5_sq_lmin_pos hd ha
  have := lamc_pos hd
  positivity

private lemma pv_multi_pbar_mem {d : ℕ} (hd : 2 ≤ d) :
    0 ≤ pv_multi_pbar d ∧ pv_multi_pbar d < 1 := by
  have hl := lamc_pos hd
  unfold pv_multi_pbar
  constructor
  · rw [sub_nonneg, div_le_one (by linarith)]; linarith
  · have : 0 < 1 / (1 + lamc d) := by positivity
    linarith

private lemma pv_multi_occ_window {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {X Y' Y D ω : Finset V} {d : ℕ} (hd : 2 ≤ d)
    (hdeg : ∀ v, H.degree v ≤ d + 1) {a : ℝ} (ha : 0 < a) {u : V → ℝ}
    (hu : LabelsAdm a X Y' Y u) {R : Finset V}
    (hRJ : R ⊆ jSet H (extAct d X u) D ω) {v : V} (hv : v ∈ R) :
    pv_multi_pmin d a ≤ SCGen.occf H (extAct d X u) R v ∧
      SCGen.occf H (extAct d X u) R v ≤ pv_multi_pbar d := by
  have hact := SCArms.extAct_mem (X := X) hd ha hu
  have hb0 : ∀ z, 0 ≤ extAct d X u z := fun z => (hact z).1
  have hb1 : ∀ z, extAct d X u z ≤ lamc d := fun z => (hact z).2
  rw [SCGen.occf_eq_hcOcc]
  constructor
  · have hvJ : v ∈ jSet H (extAct d X u) D ω := hRJ hv
    have hl := SCArms.N.a5_sq_act_lower hd ha hu (SCArms.N.a5_sq_act_ne H hvJ)
    have hlow := SCArms.N.a5_sq_occ_lower H hdeg hb0 hb1 hv
    have hden : 0 < (1 + lamc d) ^ (d + 1) + lamc d := by have := lamc_pos hd; positivity
    exact (div_le_div_of_nonneg_right hl hden.le).trans hlow
  · exact (SCArms.N.a5_sq_occ_le H hb0 hb1 R v).2

private lemma pv_multi_vacf_add_occf {V : Type*} [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] {b : V → ℝ} (hb : ∀ v, 0 ≤ b v) (R : Finset V) (v : V) :
    SCGen.vacf H b R v + SCGen.occf H b R v = 1 := by
  have hZ : 0 < SCGen.Zf H b R := lt_of_lt_of_le one_pos (SCGen.one_le_Zf hb R)
  by_cases hv : v ∈ R
  · rw [SCGen.vacf, SCGen.occf_self b hv, ← add_div, ← SCGen.Zf_delete b hv, div_self hZ.ne']
  · rw [SCGen.vacf, erase_eq_of_notMem hv, div_self hZ.ne', SCGen.occf_of_notMem b hv, add_zero]

private lemma pv_multi_log_ratio_le_ang {pmin p₁ p₂ : ℝ} (hpm : 0 < pmin)
    (hp1 : pmin ≤ p₁) (hp1' : p₁ < 1) (hp2 : pmin ≤ p₂) (hp2' : p₂ < 1) :
    |Real.log (p₁ / p₂)| ≤ (2 / pmin) * |am_ang (1 - p₁) - am_ang (1 - p₂)| := by
  have h1 : 0 < p₁ := lt_of_lt_of_le hpm hp1
  have h2 : 0 < p₂ := lt_of_lt_of_le hpm hp2
  have hlog : |Real.log (p₁ / p₂)| ≤ |p₁ - p₂| / pmin := by
    rw [Real.log_div h1.ne' h2.ne']
    rcases le_total p₁ p₂ with hle | hle
    · rw [abs_of_nonpos (sub_nonpos.2 (Real.log_le_log h1 hle)), neg_sub, ← Real.log_div h2.ne' h1.ne']
      have hlog_le : Real.log (p₂ / p₁) ≤ p₂ / p₁ - 1 := Real.log_le_sub_one_of_pos (div_pos h2 h1)
      have hsub : p₂ / p₁ - 1 = (p₂ - p₁) / p₁ := by field_simp
      rw [hsub] at hlog_le
      calc Real.log (p₂ / p₁) ≤ (p₂ - p₁) / p₁ := hlog_le
        _ ≤ (p₂ - p₁) / pmin := div_le_div_of_nonneg_left (by linarith) hpm hp1
        _ = |p₁ - p₂| / pmin := by rw [abs_of_nonpos (by linarith)]; ring
    · rw [abs_of_nonneg (sub_nonneg.2 (Real.log_le_log h2 hle)), ← Real.log_div h1.ne' h2.ne']
      have hlog_le : Real.log (p₁ / p₂) ≤ p₁ / p₂ - 1 := Real.log_le_sub_one_of_pos (div_pos h1 h2)
      have hsub : p₁ / p₂ - 1 = (p₁ - p₂) / p₂ := by field_simp
      rw [hsub] at hlog_le
      calc Real.log (p₁ / p₂) ≤ (p₁ - p₂) / p₂ := hlog_le
        _ ≤ (p₁ - p₂) / pmin := div_le_div_of_nonneg_left (by linarith) hpm hp2
        _ = |p₁ - p₂| / pmin := by rw [abs_of_nonneg (by linarith)]
  have e1 : 1 - p₁ = 1 - Real.tanh (am_ang (1 - p₁)) ^ 2 :=
    cs_v_eq (by linarith) (by linarith)
  have e2 : 1 - p₂ = 1 - Real.tanh (am_ang (1 - p₂)) ^ 2 :=
    cs_v_eq (by linarith) (by linarith)
  have hlip : |p₁ - p₂| ≤ 2 * |am_ang (1 - p₁) - am_ang (1 - p₂)| := by
    have : p₁ - p₂ = Real.tanh (am_ang (1 - p₁)) ^ 2 - Real.tanh (am_ang (1 - p₂)) ^ 2 := by linarith
    rw [this]
    exact cs_tanh_sq_lip _ _
  calc |Real.log (p₁ / p₂)| ≤ |p₁ - p₂| / pmin := hlog
    _ ≤ (2 * |am_ang (1 - p₁) - am_ang (1 - p₂)|) / pmin :=
        div_le_div_of_nonneg_right hlip hpm.le
    _ = (2 / pmin) * |am_ang (1 - p₁) - am_ang (1 - p₂)| := by ring

/-- (S10) product identity along `p 0, …, p r` (via `SCArms.a6_prod`). -/
private lemma pv_multi_s10 (r : ℕ) (p : ℕ → ℝ) (hp : ∀ k ≤ r, 0 < p k ∧ p k < 1) :
    varB (p 0) * ∏ k ∈ range r, (p (k + 1) / (1 - p k)) =
      Real.sqrt (varB (p 0) * varB (p r)) *
        ∏ k ∈ range r, Real.sqrt (p k * p (k + 1) / ((1 - p k) * (1 - p (k + 1)))) := by
  let q : ℕ → ℝ := fun k => p (r - k)
  have hq : ∀ k ≤ r, 0 < q k ∧ q k < 1 := fun k hk => hp (r - k) (by omega)
  have ha6 := SCArms.a6_prod r q hq
  have hV0 : 0 < varB (p 0) := by
    have := hp 0 (Nat.zero_le _); unfold varB; exact mul_pos this.1 (by linarith [this.2])
  have hVr : 0 < varB (p r) := by
    have := hp r le_rfl; unfold varB; exact mul_pos this.1 (by linarith [this.2])
  have hq0 : q 0 = p r := by simp [q]
  have hqr : q r = p 0 := by simp [q]
  have hprod_k : ∏ k ∈ range r, Real.sqrt (q k * q (k + 1) / ((1 - q k) * (1 - q (k + 1)))) =
      ∏ k ∈ range r, Real.sqrt (p k * p (k + 1) / ((1 - p k) * (1 - p (k + 1)))) := by
    rw [← Finset.prod_range_reflect]
    refine Finset.prod_congr rfl fun k hk => ?_
    have hk' := mem_range.1 hk
    simp only [q, show r - (r - 1 - k) = k + 1 by omega, show r - (r - 1 - k + 1) = k by omega]
    congr 1; ring
  have hprod_p : ∏ k ∈ range r, q k / (1 - q (k + 1)) =
      ∏ k ∈ range r, p (k + 1) / (1 - p k) := by
    rw [← Finset.prod_range_reflect]
    refine Finset.prod_congr rfl fun k hk => ?_
    have hk' := mem_range.1 hk
    simp only [q, show r - (r - 1 - k) = k + 1 by omega, show r - (r - 1 - k + 1) = k by omega]
  rw [hq0, hqr, hprod_k, hprod_p] at ha6
  have hmul := congrArg (fun x => Real.sqrt (varB (p 0) * varB (p r)) * x) ha6
  rw [← mul_assoc, ← Real.sqrt_mul (mul_nonneg hV0.le hVr.le)] at hmul
  have hsimp : varB (p 0) * varB (p r) * (varB (p 0) / varB (p r)) = varB (p 0) ^ 2 := by
    field_simp [hVr.ne']
  rw [hsimp, Real.sqrt_sq hV0.le] at hmul
  exact hmul.symm

/-- `p_h^* = p_{v_h} / (1 - p_{v_{h-1}}) = occf (J.erase v_{h-1}) v_h` when `H.Adj v_{h-1} v_h`. -/
private lemma pv_multi_pstar_eq_erase {V : Type*} [DecidableEq V] {H : SimpleGraph V}
    [DecidableRel H.Adj] {b : V → ℝ} (hb : ∀ v, 0 ≤ b v) {J : Finset V} {u v : V}
    (hu : u ∈ J) (huv : H.Adj u v) :
    SCGen.occf H b J v / (1 - SCGen.occf H b J u) = SCGen.occf H b (J.erase u) v := by
  have hZ : ∀ R ⊆ J, SCGen.Zf H b R ≠ 0 := fun R _ =>
    (lt_of_lt_of_le one_pos (SCGen.one_le_Zf hb R)).ne'
  have hne : v ≠ u := huv.ne.symm
  have htot := SCGen.occf_total (G := H) b hu hne hZ
  have hnot : v ∉ delN H J u := by
    unfold delN
    simp only [mem_filter, mem_erase, not_and]
    intro _ hna; exact hna huv
  rw [SCGen.occf_of_notMem b hnot, mul_zero, zero_add] at htot
  have hvpos : 0 < 1 - SCGen.occf H b J u := by
    have hv := pv_multi_vacf_add_occf H hb J u
    have hvac : 0 < SCGen.vacf H b J u := by
      unfold SCGen.vacf
      exact div_pos (lt_of_lt_of_le one_pos (SCGen.one_le_Zf hb _))
        (lt_of_lt_of_le one_pos (SCGen.one_le_Zf hb _))
    linarith
  rw [htot, mul_div_cancel_left₀ _ hvpos.ne']

end elem

/-! ## Section 2: BFS forest geometry, unique chords in `J`, simple forest paths, middle spacing -/

section forest_geom

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A vertex in `J` (outside `crowdSet L`) belongs to at most one chord. -/
private lemma pv_multi_unique_chord {H : SimpleGraph V} {X : Finset V} {par : V → Option V}
    {L : ℕ} {x : V} (hxD : x ∉ crowdSet H X par L) {e₁ e₂ : Sym2 V}
    (he₁ : e₁ ∈ chords H X par) (he₂ : e₂ ∈ chords H X par)
    (hx₁ : x ∈ e₁) (hx₂ : x ∈ e₂) : e₁ = e₂ := by
  by_contra hne
  apply hxD
  simp only [crowdSet, mem_filter, mem_univ, true_and]
  exact ⟨e₁, he₁, ⟨e₂, he₂, Ne.symm hne, x, hx₁, x, hx₂, Walk.nil, Nat.zero_le _⟩, hx₁⟩

private lemma pv_multi_par_step {H : SimpleGraph V} {X : Finset V} {par : V → Option V}
    (hpar : IsBFSForest H X par) {x y : V} (h : par x = some y) :
    Rooted H X x ∧ x ∉ X ∧ H.Adj x y ∧ depth H X y + 1 = depth H X x ∧
      treeRoot H X par x = treeRoot H X par y := by
  have hx : Rooted H X x ∧ x ∉ X := by
    by_contra hc
    have hor : x ∈ X ∨ ¬ Rooted H X x := by tauto
    rw [(hpar x).2 hor] at h
    exact absurd h (by simp)
  obtain ⟨y', hy', hadj, hdep⟩ := (hpar x).1 hx
  rw [h] at hy'
  obtain rfl := Option.some.inj hy'
  exact ⟨hx.1, hx.2, hadj, hdep, SCForest.N.fd_treeRoot_step h hdep⟩

private lemma pv_multi_forestEdge_treeRoot {H : SimpleGraph V} {X : Finset V} {par : V → Option V}
    (hpar : IsBFSForest H X par) {a b : V} (h : IsForestEdge par s(a, b)) :
    treeRoot H X par a = treeRoot H X par b := by
  obtain ⟨x, y, hxy, hpx⟩ := h
  have htr := (pv_multi_par_step hpar hpx).2.2.2.2
  rcases Sym2.eq_iff.1 hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact htr
  · exact htr.symm

private lemma pv_multi_forestEdge_iff {par : V → Option V} {a b : V} :
    IsForestEdge par s(a, b) ↔ par a = some b ∨ par b = some a := by
  constructor
  · rintro ⟨x, y, hxy, hpx⟩
    rcases Sym2.eq_iff.1 hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl hpx
    · exact Or.inr hpx
  · rintro (h | h)
    · exact ⟨a, b, rfl, h⟩
    · exact ⟨b, a, Sym2.eq_swap, h⟩

/-- On a `Nodup` chain of forest edges, once a step goes upward (`par v_{k+1} = some v_k`),
all subsequent steps go upward too. -/
private lemma pv_multi_forest_chain_up {par : V → Option V} :
    ∀ (L : List V), L.Nodup → L.IsChain (fun a b => IsForestEdge par s(a, b)) →
      ∀ (a b : V) (rest : List V), L = a :: b :: rest → par b = some a →
        ∀ k (hk : k + 1 < L.length), par L[k + 1] = some L[k] := by
  intro L hnd hch a b rest hL hab
  subst hL
  induction rest generalizing a b with
  | nil =>
    intro k hk
    have hk0 : k = 0 := by simp at hk; omega
    subst hk0; exact hab
  | cons c rest ih =>
    intro k hk
    have hch1 := List.isChain_cons_cons.1 hch
    have hch2 := List.isChain_cons_cons.1 hch1.2
    have hbc : par b = some c ∨ par c = some b := pv_multi_forestEdge_iff.1 hch2.1
    have hcb : par c = some b := by
      rcases hbc with h | h
      · exfalso
        rw [hab] at h
        have hac : a = c := Option.some.inj h
        have hna := (List.nodup_cons.1 hnd).1
        exact hna (by simp [hac])
      · exact h
    cases k with
    | zero => exact hab
    | succ k =>
      have := ih b c hcb (List.nodup_cons.1 hnd).2 hch1.2 k (by simp at hk ⊢; omega)
      simpa using this

/-- **V-shape of a simple forest path**: on any `Nodup` forest chain `L`, there is a turning index
`k₀ < L.length` before which steps go down (`par L[k] = some L[k+1]`) and after which steps go up
(`par L[k+1] = some L[k]`). -/
private lemma pv_multi_forest_vshape {par : V → Option V} (L : List V) (hL0 : L ≠ [])
    (hnd : L.Nodup) (hch : L.IsChain (fun a b => IsForestEdge par s(a, b))) :
    ∃ k₀ : ℕ, ∃ hk₀ : k₀ < L.length,
      (∀ k (hk : k < k₀), par (L[k]'(by omega)) = some (L[k + 1]'(by omega))) ∧
      (∀ k (hk : k + 1 < L.length), k₀ ≤ k → par L[k + 1] = some (L[k]'(by omega))) := by
  induction L with
  | nil => exact absurd rfl hL0
  | cons a rest ih =>
    cases rest with
    | nil =>
      refine ⟨0, by simp, fun k hk => by omega, fun k hk _ => by simp at hk⟩
    | cons b rest' =>
      have hch1 := List.isChain_cons_cons.1 hch
      rcases pv_multi_forestEdge_iff.1 hch1.1 with hab | hba
      · obtain ⟨k₀, hk₀, hdn, hup⟩ := ih (by simp) (List.nodup_cons.1 hnd).2 hch1.2
        refine ⟨k₀ + 1, by simp at hk₀ ⊢; omega, ?_, ?_⟩
        · intro k hk
          cases k with
          | zero => simpa using hab
          | succ k =>
            have := hdn k (by omega)
            simpa using this
        · intro k hk hk₀'
          cases k with
          | zero => omega
          | succ k =>
            have := hup k (by simp at hk ⊢; omega) (by omega)
            simpa using this
      · refine ⟨0, by simp, fun k hk => by omega, fun k hk _ => ?_⟩
        exact pv_multi_forest_chain_up (a :: b :: rest') hnd hch a b rest' rfl hba k hk

/-- Depth formula along a V-shaped forest path: `depth L[k] = depth L[k₀] + |k - k₀|`. -/
private lemma pv_multi_forest_vshape_depth {H : SimpleGraph V} {X : Finset V} {par : V → Option V}
    (hpar : IsBFSForest H X par) {L : List V} {k₀ : ℕ} (hk₀ : k₀ < L.length)
    (hdn : ∀ k (hk : k < k₀), par (L[k]'(by omega)) = some (L[k + 1]'(by omega)))
    (hup : ∀ k (hk : k + 1 < L.length), k₀ ≤ k → par L[k + 1] = some (L[k]'(by omega))) :
    (∀ k (hk : k ≤ k₀), depth H X (L[k]'(by omega)) = depth H X L[k₀] + (k₀ - k)) ∧
    (∀ k (hk : k < L.length), k₀ ≤ k → depth H X L[k] = depth H X L[k₀] + (k - k₀)) := by
  constructor
  · intro k hk
    obtain ⟨m, hm⟩ : ∃ m, k₀ - k = m := ⟨_, rfl⟩
    induction m generalizing k with
    | zero =>
      have hke : k = k₀ := by omega
      subst hke; simp
    | succ m ih =>
      have hlt : k < k₀ := by omega
      have hstep := (pv_multi_par_step hpar (hdn k hlt)).2.2.2.1
      have ih' := ih (k + 1) (by omega) (by omega)
      omega
  · intro k hk hge
    obtain ⟨m, hm⟩ : ∃ m, k - k₀ = m := ⟨_, rfl⟩
    induction m generalizing k with
    | zero =>
      have hke : k = k₀ := by omega
      subst hke; simp
    | succ m ih =>
      have hgt : k₀ < k := by omega
      have hstep := (pv_multi_par_step hpar (hup (k - 1) (by omega) (by omega))).2.2.2.1
      have ih' := ih (k - 1) (by omega) (by omega) (by omega)
      have heq : k - 1 + 1 = k := by omega
      simp only [heq] at hstep
      omega

/-- On a `Nodup` forest chain `L`, each depth value occurs at most twice, and at most one vertex
belongs to `X`. -/
private lemma pv_multi_forest_depth_card_le_two {H : SimpleGraph V} {X : Finset V}
    {par : V → Option V} (hpar : IsBFSForest H X par) (L : List V) (hnd : L.Nodup)
    (hch : L.IsChain (fun a b => IsForestEdge par s(a, b))) :
    (∀ q : ℕ, (L.toFinset.filter (fun v => depth H X v = q)).card ≤ 2) ∧
    (L.toFinset.filter (fun v => v ∈ X)).card ≤ 1 := by
  by_cases hL0 : L = []
  · subst hL0; simp
  obtain ⟨k₀, hk₀, hdn, hup⟩ := pv_multi_forest_vshape L hL0 hnd hch
  obtain ⟨hd1, hd2⟩ := pv_multi_forest_vshape_depth hpar hk₀ hdn hup
  constructor
  · intro q
    set d0 := depth H X L[k₀]
    by_cases hq : q < d0
    · have hempty : L.toFinset.filter (fun v => depth H X v = q) = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        intro v hv
        rw [mem_filter, List.mem_toFinset] at hv
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hv.1
        rcases le_or_gt k k₀ with hle | hgt
        · have := hd1 k hle; omega
        · have := hd2 k hk hgt.le; omega
      rw [hempty]; simp
    · set s := L.toFinset.filter (fun v => depth H X v = q)
      have hsub : s ⊆ ({k₀ - (q - d0), k₀ + (q - d0)} : Finset ℕ).biUnion
          (fun k => if hk : k < L.length then {L[k]} else ∅) := by
        intro v hv
        rw [mem_filter, List.mem_toFinset] at hv
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hv.1
        refine mem_biUnion.2 ⟨k, ?_, by rw [dif_pos hk]; exact mem_singleton_self _⟩
        rw [mem_insert, mem_singleton]
        rcases le_or_gt k k₀ with hle | hgt
        · left; have := hd1 k hle; omega
        · right; have := hd2 k hk hgt.le; omega
      calc s.card ≤ _ := card_le_card hsub
        _ ≤ ∑ k ∈ ({k₀ - (q - d0), k₀ + (q - d0)} : Finset ℕ),
              (if hk : k < L.length then ({L[k]} : Finset V) else ∅).card := card_biUnion_le
        _ ≤ ∑ _k ∈ ({k₀ - (q - d0), k₀ + (q - d0)} : Finset ℕ), 1 :=
            sum_le_sum fun k _ => by split_ifs <;> simp
        _ = ({k₀ - (q - d0), k₀ + (q - d0)} : Finset ℕ).card := by simp
        _ ≤ 2 := (card_insert_le _ _).trans (by simp)
  · have hsub : L.toFinset.filter (fun v => v ∈ X) ⊆ {L[k₀]} := by
      intro v hv
      rw [mem_filter, List.mem_toFinset] at hv
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hv.1
      have h0 := SCForest.N.fd_depth_mem (H := H) hv.2
      have hke : k = k₀ := by
        rcases le_or_gt k k₀ with hle | hgt
        · have := hd1 k hle; omega
        · have := hd2 k hk hgt.le; omega
      subst hke; exact mem_singleton_self _
    exact (card_le_card hsub).trans (by simp)

/-- Along a V-shaped forest path, the turning vertex `L[k₀]` is an ancestor of every vertex on `L`. -/
private lemma pv_multi_forest_vshape_iter {par : V → Option V}
    {L : List V} {k₀ : ℕ} (hk₀ : k₀ < L.length)
    (hdn : ∀ k (hk : k < k₀), par (L[k]'(by omega)) = some (L[k + 1]'(by omega)))
    (hup : ∀ k (hk : k + 1 < L.length), k₀ ≤ k → par L[k + 1] = some (L[k]'(by omega))) :
    (∀ k (hk : k ≤ k₀), (fun y => (par y).getD y)^[k₀ - k] (L[k]'(by omega)) = L[k₀]) ∧
    (∀ k (hk : k < L.length), k₀ ≤ k → (fun y => (par y).getD y)^[k - k₀] L[k] = L[k₀]) := by
  constructor
  · intro k hk
    obtain ⟨m, hm⟩ : ∃ m, k₀ - k = m := ⟨_, rfl⟩
    rw [hm]
    induction m generalizing k with
    | zero =>
      have hke : k = k₀ := by omega
      subst hke; simp
    | succ m ih =>
      have hlt : k < k₀ := by omega
      rw [Function.iterate_succ_apply, hdn k hlt]
      simp only [Option.getD_some]
      exact ih (k + 1) (by omega) (by omega)
  · intro k hk hge
    obtain ⟨m, hm⟩ : ∃ m, k - k₀ = m := ⟨_, rfl⟩
    rw [hm]
    induction m generalizing k with
    | zero =>
      have hke : k = k₀ := by omega
      subst hke; simp
    | succ m ih =>
      have hgt : k₀ < k := by omega
      have hstep := hup (k - 1) (by omega) (by omega)
      have heq : k - 1 + 1 = k := by omega
      simp only [heq] at hstep
      rw [Function.iterate_succ_apply, hstep]
      simp only [Option.getD_some]
      exact ih (k - 1) (by omega) (by omega) (by omega)

/-- Uniqueness of simple forest paths between two vertices in a BFS forest. -/
private lemma pv_multi_forest_path_unique {H : SimpleGraph V} {X : Finset V} {par : V → Option V}
    (hpar : IsBFSForest H X par) {L₁ L₂ : List V} (hnd₁ : L₁.Nodup) (hnd₂ : L₂.Nodup)
    (hch₁ : L₁.IsChain (fun a b => IsForestEdge par s(a, b)))
    (hch₂ : L₂.IsChain (fun a b => IsForestEdge par s(a, b)))
    (hhead : L₁.head? = L₂.head?) (hlast : L₁.getLast? = L₂.getLast?) :
    L₁ = L₂ := by
  by_cases h1 : L₁ = []
  · subst h1
    cases L₂ with
    | nil => rfl
    | cons a l => simp at hhead
  have h2 : L₂ ≠ [] := by
    intro h; subst h
    cases L₁ with
    | nil => exact h1 rfl
    | cons a l => simp at hhead
  obtain ⟨k₁, hk₁, hdn₁, hup₁⟩ := pv_multi_forest_vshape L₁ h1 hnd₁ hch₁
  obtain ⟨k₂, hk₂, hdn₂, hup₂⟩ := pv_multi_forest_vshape L₂ h2 hnd₂ hch₂
  obtain ⟨hd1a, hd1b⟩ := pv_multi_forest_vshape_depth hpar hk₁ hdn₁ hup₁
  obtain ⟨hd2a, hd2b⟩ := pv_multi_forest_vshape_depth hpar hk₂ hdn₂ hup₂
  have h0eq : L₁[0]'(by omega) = L₂[0]'(by omega) := by
    rw [List.head?_eq_getElem?, List.head?_eq_getElem?,
      List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at hhead
    exact Option.some.inj hhead
  have hleq : L₁[L₁.length - 1]'(by omega) = L₂[L₂.length - 1]'(by omega) := by
    rw [List.getLast?_eq_getElem?, List.getLast?_eq_getElem?,
      List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at hlast
    exact Option.some.inj hlast
  let f : V → V := fun y => (par y).getD y
  have hiter_dn : ∀ (L : List V) (k₀ : ℕ) (hk₀ : k₀ < L.length),
      (∀ k (hk : k < k₀), par (L[k]'(by omega)) = some (L[k + 1]'(by omega))) →
      ∀ r (hr : r ≤ k₀), f^[r] (L[0]'(by omega)) = L[r]'(by omega) := by
    intro L k₀ hk₀ hdn r hr
    induction r with
    | zero => rfl
    | succ r ih =>
      rw [Function.iterate_succ_apply', ih (by omega)]
      simp only [f, hdn r (by omega), Option.getD_some]
  have hiter_up : ∀ (L : List V) (k₀ : ℕ) (hk₀ : k₀ < L.length),
      (∀ k (hk : k + 1 < L.length), k₀ ≤ k → par L[k + 1] = some (L[k]'(by omega))) →
      ∀ r (hr : r ≤ L.length - 1 - k₀),
        f^[r] (L[L.length - 1]'(by omega)) = L[L.length - 1 - r]'(by omega) := by
    intro L k₀ hk₀ hup r hr
    induction r with
    | zero => simp
    | succ r ih =>
      have hidx : L.length - 1 - (r + 1) + 1 = L.length - 1 - r := by omega
      have hstep := hup (L.length - 1 - (r + 1)) (by omega) (by omega)
      simp only [hidx] at hstep
      rw [Function.iterate_succ_apply', ih (by omega)]
      simp only [f, hstep, Option.getD_some]
  have hd0 : depth H X (L₁[0]'(by omega)) = depth H X (L₂[0]'(by omega)) := congrArg _ h0eq
  have hdl : depth H X (L₁[L₁.length - 1]'(by omega)) = depth H X (L₂[L₂.length - 1]'(by omega)) :=
    congrArg _ hleq
  have h10 := hd1a 0 (Nat.zero_le _); simp only [Nat.sub_zero] at h10
  have h20 := hd2a 0 (Nat.zero_le _); simp only [Nat.sub_zero] at h20
  have h1l := hd1b (L₁.length - 1) (by omega) (by omega)
  have h2l := hd2b (L₂.length - 1) (by omega) (by omega)
  have hk_eq : k₁ = k₂ := by
    rcases lt_trichotomy k₁ k₂ with hlt | heq | hgt
    · exfalso
      have hlen_lt : L₁.length - 1 - k₁ < L₂.length - 1 - k₂ := by omega
      have he1 : f^[k₁] (L₂[0]'(by omega)) = L₂[k₁]'(by omega) := hiter_dn L₂ k₂ hk₂ hdn₂ k₁ hlt.le
      have he2 : f^[L₁.length - 1 - k₁] (L₂[L₂.length - 1]'(by omega)) =
          L₂[L₂.length - 1 - (L₁.length - 1 - k₁)]'(by omega) :=
        hiter_up L₂ k₂ hk₂ hup₂ (L₁.length - 1 - k₁) hlen_lt.le
      have heq_v : L₂[k₁]'(by omega) = L₂[L₂.length - 1 - (L₁.length - 1 - k₁)]'(by omega) := by
        rw [← he1, ← h0eq, hiter_dn L₁ k₁ hk₁ hdn₁ k₁ le_rfl, ← he2, ← hleq]
        have := hiter_up L₁ k₁ hk₁ hup₁ (L₁.length - 1 - k₁) le_rfl
        have hsub : L₁.length - 1 - (L₁.length - 1 - k₁) = k₁ := by omega
        simp only [hsub] at this
        exact this.symm
      have hinj := (List.nodup_iff_injective_getElem.1 hnd₂)
        (a₁ := ⟨k₁, by omega⟩) (a₂ := ⟨L₂.length - 1 - (L₁.length - 1 - k₁), by omega⟩) heq_v
      simp only [Fin.mk.injEq] at hinj
      omega
    · exact heq
    · exfalso
      have hlen_lt : L₂.length - 1 - k₂ < L₁.length - 1 - k₁ := by omega
      have he1 : f^[k₂] (L₁[0]'(by omega)) = L₁[k₂]'(by omega) := hiter_dn L₁ k₁ hk₁ hdn₁ k₂ hgt.le
      have he2 : f^[L₂.length - 1 - k₂] (L₁[L₁.length - 1]'(by omega)) =
          L₁[L₁.length - 1 - (L₂.length - 1 - k₂)]'(by omega) :=
        hiter_up L₁ k₁ hk₁ hup₁ (L₂.length - 1 - k₂) hlen_lt.le
      have heq_v : L₁[k₂]'(by omega) = L₁[L₁.length - 1 - (L₂.length - 1 - k₂)]'(by omega) := by
        rw [← he1, h0eq, hiter_dn L₂ k₂ hk₂ hdn₂ k₂ le_rfl, ← he2, hleq]
        have := hiter_up L₂ k₂ hk₂ hup₂ (L₂.length - 1 - k₂) le_rfl
        have hsub : L₂.length - 1 - (L₂.length - 1 - k₂) = k₂ := by omega
        simp only [hsub] at this
        exact this.symm
      have hinj := (List.nodup_iff_injective_getElem.1 hnd₁)
        (a₁ := ⟨k₂, by omega⟩) (a₂ := ⟨L₁.length - 1 - (L₂.length - 1 - k₂), by omega⟩) heq_v
      simp only [Fin.mk.injEq] at hinj
      omega
  have hlen_eq : L₁.length = L₂.length := by omega
  refine List.ext_getElem hlen_eq fun r hr1 hr2 => ?_
  rcases le_or_gt r k₁ with hle | hgt
  · rw [← hiter_dn L₁ k₁ hk₁ hdn₁ r hle, h0eq, hiter_dn L₂ k₂ hk₂ hdn₂ r (by omega)]
  · have hr1' : L₁.length - 1 - (L₁.length - 1 - r) = r := by omega
    have hr2' : L₂.length - 1 - (L₂.length - 1 - r) = r := by omega
    have hu1 := hiter_up L₁ k₁ hk₁ hup₁ (L₁.length - 1 - r) (by omega)
    have hu2 := hiter_up L₂ k₂ hk₂ hup₂ (L₂.length - 1 - r) (by omega)
    simp only [hr1'] at hu1
    simp only [hr2'] at hu2
    rw [← hu1, hleq, show L₁.length - 1 - r = L₂.length - 1 - r by omega, hu2]

/-- `armSet H X par y` is upward-closed under `par`. -/
private lemma pv_multi_armSet_parent {H : SimpleGraph V} {X : Finset V} {par : V → Option V}
    (hpar : IsBFSForest H X par) {y : V} (hy : Rooted H X y) {w p : V}
    (hw : w ∈ armSet H X par y) (hp : par w = some p) : p ∈ armSet H X par y := by
  obtain ⟨k, hk, rfl⟩ := mem_image.1 hw
  have hkle : k ≤ depth H X y := Nat.lt_succ_iff.1 (mem_range.1 hk)
  obtain ⟨ek, hrk, hdk⟩ := SCArms.N.geo_space_arm_spec hpar hy k hkle
  have hklt : k < depth H X y := by
    by_contra hge
    have hke : k = depth H X y := by omega
    have hmem : armAt H X par y k ∈ X := by
      have : depth H X (armAt H X par y k) = 0 := by omega
      exact SCForest.N.fd_mem_of_depth_zero hrk this
    have := (pv_multi_par_step hpar hp).2.1
    exact this hmem
  obtain ⟨ek1, -, -⟩ := SCArms.N.geo_space_arm_spec hpar hy (k + 1) hklt
  have hpeq : armAt H X par y (k + 1) = p := by
    rw [ek1, Function.iterate_succ_apply', ← ek, hp]; rfl
  rw [← hpeq]
  exact mem_image.2 ⟨k + 1, mem_range.2 (by omega), rfl⟩

/-- Every iterated parent of a vertex in `armSet y` stays in `armSet y`. -/
private lemma pv_multi_armSet_iter {H : SimpleGraph V} {X : Finset V} {par : V → Option V}
    (hpar : IsBFSForest H X par) {y : V} (hy : Rooted H X y) {w : V}
    (hw : w ∈ armSet H X par y) : ∀ m : ℕ, (fun z => (par z).getD z)^[m] w ∈ armSet H X par y
  | 0 => hw
  | m + 1 => by
    rw [Function.iterate_succ_apply']
    have ih := pv_multi_armSet_iter hpar hy hw m
    cases hp : par ((fun z => (par z).getD z)^[m] w) with
    | none => simpa [hp] using ih
    | some p => simpa [hp] using pv_multi_armSet_parent hpar hy ih hp

/-- `(fdArm par (depth y) y).toFinset = armSet H X par y`. -/
private lemma pv_multi_fdArm_toFinset {H : SimpleGraph V} {X : Finset V} {par : V → Option V}
    (y : V) : (SCForest.N.fdArm par (depth H X y) y).toFinset = armSet H X par y := by
  ext v
  rw [List.mem_toFinset, List.mem_iff_getElem]
  simp only [armSet, mem_image, mem_range, SCForest.N.fd_arm_length]
  constructor
  · rintro ⟨k, hk, rfl⟩
    refine ⟨k, hk, ?_⟩
    have h1 := SCForest.N.fd_arm_getElem? par (depth H X y) y k
    rw [List.getElem?_eq_getElem (by rw [SCForest.N.fd_arm_length]; exact hk),
      if_pos (by omega)] at h1
    unfold armAt
    rw [Nat.min_eq_left (by omega)]
    exact Option.some.inj h1.symm
  · rintro ⟨k, hk, rfl⟩
    refine ⟨k, hk, ?_⟩
    have h1 := SCForest.N.fd_arm_getElem? par (depth H X y) y k
    rw [List.getElem?_eq_getElem (by rw [SCForest.N.fd_arm_length]; exact hk),
      if_pos (by omega)] at h1
    unfold armAt
    rw [Nat.min_eq_left (by omega)]
    exact Option.some.inj h1

/-- Iterating `par` from a rooted vertex `z` descends one level per step up to `depth z`. -/
private lemma pv_multi_iter_depth {H : SimpleGraph V} {X : Finset V} {par : V → Option V}
    (hpar : IsBFSForest H X par) {z : V} (hz : Rooted H X z) :
    ∀ k ≤ depth H X z,
      depth H X ((fun w => (par w).getD w)^[k] z) + k = depth H X z := by
  intro k hk
  obtain ⟨e, -, hd⟩ := SCArms.N.geo_space_arm_spec hpar hz k hk
  rwa [← e]

/-- **Attachment of a disjoint forest segment `F` to the final arm `armSet y`**:
Every vertex `z ∈ F` (with `treeRoot z = treeRoot y`, `z ∉ armSet y`) hits `armSet y` at the SAME
first ancestor `w* ∈ armSet y`; for every `u` equal to or a forest neighbor of some `z ∈ F`,
`depth w* ≤ depth u`, and every `Nodup` forest path `P` from `v ∈ armSet y` to `u` has
`P.length - 1 ≥ |depth v - depth w*| + (depth u - depth w*)` (in `ℕ`: `depth v - depth w* + (depth w* - depth v) + (depth u - depth w*)`). -/
private lemma pv_multi_forest_arm_attachment {H : SimpleGraph V} {X : Finset V}
    {par : V → Option V} (hpar : IsBFSForest H X par) {y : V} (hy : Rooted H X y)
    {F : List V} (hFne : F ≠ []) (hFch : F.IsChain (fun a b => IsForestEdge par s(a, b)))
    (hFmem : ∀ z ∈ F, Rooted H X z ∧ treeRoot H X par z = treeRoot H X par y ∧
      z ∉ armSet H X par y) :
    ∃ wstar ∈ armSet H X par y,
      ∀ z ∈ F, ∀ u : V, (u = z ∨ IsForestEdge par s(z, u)) →
        depth H X wstar ≤ depth H X u ∧
        ∀ v ∈ armSet H X par y, ∀ P : List V, P.Nodup →
          P.IsChain (fun a b => IsForestEdge par s(a, b)) →
          P.head? = some v → P.getLast? = some u →
            (depth H X v - depth H X wstar) + (depth H X wstar - depth H X v) +
              (depth H X u - depth H X wstar) ≤ P.length - 1 := by
  classical
  let f : V → V := fun w => (par w).getD w
  -- For any rooted `z` in tree `y`, `f^[depth z] z = treeRoot y ∈ armSet y`.
  have hex : ∀ z : V, Rooted H X z → treeRoot H X par z = treeRoot H X par y →
      ∃ k, f^[k] z ∈ armSet H X par y := fun z _ htr => by
    refine ⟨depth H X z, ?_⟩
    have h1 : f^[depth H X z] z = treeRoot H X par z := rfl
    rw [h1, htr, ← SCArms.N.a7_unus_armAt_depth]
    exact mem_image.2 ⟨depth H X y, mem_range.2 (Nat.lt_succ_self _), rfl⟩
  let hitK : ∀ z : V, Rooted H X z → treeRoot H X par z = treeRoot H X par y → ℕ :=
    fun z hz htr => Nat.find (hex z hz htr)
  let hitV : ∀ z : V, Rooted H X z → treeRoot H X par z = treeRoot H X par y → V :=
    fun z hz htr => f^[hitK z hz htr] z
  have hitK_le : ∀ z hz htr, hitK z hz htr ≤ depth H X z := fun z hz htr =>
    Nat.find_min' (hex z hz htr) (by
      have h1 : f^[depth H X z] z = treeRoot H X par z := rfl
      rw [h1, htr, ← SCArms.N.a7_unus_armAt_depth]
      exact mem_image.2 ⟨depth H X y, mem_range.2 (Nat.lt_succ_self _), rfl⟩)
  -- `hitV` is invariant across a parent step off `armSet y`.
  have hit_step : ∀ {a b : V} (ha : Rooted H X a) (htra : treeRoot H X par a = treeRoot H X par y)
      (hb : Rooted H X b) (htrb : treeRoot H X par b = treeRoot H X par y),
      a ∉ armSet H X par y → par a = some b → hitV a ha htra = hitV b hb htrb := by
    intro a b ha htra hb htrb haA hp
    have hfa : f a = b := by simp [f, hp]
    have hKpos : 0 < hitK a ha htra := by
      by_contra h0
      have h0' : hitK a ha htra = 0 := by omega
      have hspec := Nat.find_spec (hex a ha htra)
      change f^[hitK a ha htra] a ∈ armSet H X par y at hspec
      rw [h0'] at hspec; exact haA hspec
    have hle1 : hitK b hb htrb ≤ hitK a ha htra - 1 := by
      apply Nat.find_min' (hex b hb htrb)
      have hspec := Nat.find_spec (hex a ha htra)
      change f^[hitK a ha htra] a ∈ armSet H X par y at hspec
      rw [show hitK a ha htra = (hitK a ha htra - 1) + 1 by omega,
        Function.iterate_succ_apply, hfa] at hspec
      exact hspec
    have hle2 : hitK a ha htra ≤ hitK b hb htrb + 1 := by
      apply Nat.find_min' (hex a ha htra)
      rw [Function.iterate_succ_apply, hfa]
      exact Nat.find_spec (hex b hb htrb)
    have heq : hitK a ha htra = hitK b hb htrb + 1 := by omega
    simp only [hitV, heq, Function.iterate_succ_apply, hfa]
  -- By induction on `F`, `hitV` is constant on `F`!
  have hconst : ∃ wstar ∈ armSet H X par y,
      ∀ z (hz : z ∈ F), hitV z (hFmem z hz).1 (hFmem z hz).2.1 = wstar := by
    induction F with
    | nil => exact absurd rfl hFne
    | cons a rest ih =>
      cases rest with
      | nil =>
        have ha := hFmem a (by simp)
        refine ⟨hitV a ha.1 ha.2.1, Nat.find_spec (hex a ha.1 ha.2.1), ?_⟩
        intro z hz
        simp only [List.mem_singleton] at hz
        subst hz; rfl
      | cons b rest' =>
        have hch1 := List.isChain_cons_cons.1 hFch
        obtain ⟨wstar, hwA, hrest⟩ := ih (by simp) hch1.2 (fun z hz => hFmem z (List.mem_cons_of_mem a hz))
        have ha := hFmem a (List.mem_cons_self)
        have hb := hFmem b (List.mem_cons_of_mem a List.mem_cons_self)
        have hab : hitV a ha.1 ha.2.1 = hitV b hb.1 hb.2.1 := by
          rcases pv_multi_forestEdge_iff.1 hch1.1 with hp | hp
          · exact hit_step ha.1 ha.2.1 hb.1 hb.2.1 ha.2.2 hp
          · exact (hit_step hb.1 hb.2.1 ha.1 ha.2.1 hb.2.2 hp).symm
        refine ⟨wstar, hwA, fun z hz => ?_⟩
        rcases List.mem_cons.1 hz with rfl | hz
        · exact hab.trans (hrest b List.mem_cons_self)
        · exact hrest z hz
  obtain ⟨wstar, hwA, hFhit⟩ := hconst
  refine ⟨wstar, hwA, fun z hzF u hu => ?_⟩
  have hz := hFmem z hzF
  have hzw : hitV z hz.1 hz.2.1 = wstar := hFhit z hzF
  have hkz_le : hitK z hz.1 hz.2.1 ≤ depth H X z := hitK_le z hz.1 hz.2.1
  have hdw_z : depth H X wstar + hitK z hz.1 hz.2.1 = depth H X z := by
    rw [← hzw]; exact pv_multi_iter_depth hpar hz.1 _ hkz_le
  -- Check `depth wstar ≤ depth u` AND that no strict descendant of `wstar` in `armSet y` can be an
  -- ancestor of `u`!
  have hu_root : Rooted H X u := by
    rcases hu with rfl | hfe
    · exact hz.1
    · rcases pv_multi_forestEdge_iff.1 hfe with hp | hp
      · exact SCForest.N.fd_rooted_of_adj hz.1 (pv_multi_par_step hpar hp).2.2.1.symm
      · exact (pv_multi_par_step hpar hp).1
  have hdw_u : depth H X wstar ≤ depth H X u := by
    rcases hu with rfl | hfe
    · omega
    · rcases pv_multi_forestEdge_iff.1 hfe with hp | hp
      · have hdu := (pv_multi_par_step hpar hp).2.2.2.1
        have hkz_pos : 1 ≤ hitK z hz.1 hz.2.1 := by
          by_contra h0
          have h0' : hitK z hz.1 hz.2.1 = 0 := by omega
          have hspec := Nat.find_spec (hex z hz.1 hz.2.1)
          change f^[hitK z hz.1 hz.2.1] z ∈ armSet H X par y at hspec
          rw [h0'] at hspec; exact hz.2.2 hspec
        omega
      · have hdu := (pv_multi_par_step hpar hp).2.2.2.1; omega
  have hno_deeper : ∀ m : ℕ, m ≤ depth H X u → f^[m] u ∈ armSet H X par y →
      depth H X (f^[m] u) ≤ depth H X wstar := by
    intro m hm hA
    have hdm : depth H X (f^[m] u) + m = depth H X u := pv_multi_iter_depth hpar hu_root m hm
    rcases hu with rfl | hfe
    · have hge : hitK u hz.1 hz.2.1 ≤ m := Nat.find_min' (hex u hz.1 hz.2.1) hA
      omega
    · rcases pv_multi_forestEdge_iff.1 hfe with hp | hp
      · have hdu := (pv_multi_par_step hpar hp).2.2.2.1
        have hfz : f z = u := by simp [f, hp]
        have hge : hitK z hz.1 hz.2.1 ≤ m + 1 := by
          apply Nat.find_min' (hex z hz.1 hz.2.1)
          rw [Function.iterate_succ_apply, hfz]; exact hA
        omega
      · have hdu := (pv_multi_par_step hpar hp).2.2.2.1
        have hfu : f u = z := by simp [f, hp]
        cases m with
        | zero =>
          exfalso
          have huA : u ∈ armSet H X par y := hA
          exact hz.2.2 (pv_multi_armSet_parent hpar hy huA hp)
        | succ m =>
          rw [Function.iterate_succ_apply, hfu] at hA
          have hge : hitK z hz.1 hz.2.1 ≤ m := Nat.find_min' (hex z hz.1 hz.2.1) hA
          omega
  refine ⟨hdw_u, fun v hvA P hPnd hPch hPhead hPlast => ?_⟩
  have hP0 : P ≠ [] := by intro h; subst h; simp at hPhead
  obtain ⟨k₀, hk₀, hdn, hup⟩ := pv_multi_forest_vshape P hP0 hPnd hPch
  obtain ⟨hd1, hd2⟩ := pv_multi_forest_vshape_depth hpar hk₀ hdn hup
  obtain ⟨hi1, hi2⟩ := pv_multi_forest_vshape_iter hk₀ hdn hup
  have hPfirst : P[0]'(by omega) = v := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hPhead
    exact Option.some.inj hPhead
  have hPfinal : P[P.length - 1]'(by omega) = u := by
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hPlast
    exact Option.some.inj hPlast
  have hdv : depth H X v = depth H X P[k₀] + k₀ := by
    have := hd1 0 (Nat.zero_le _); rw [hPfirst] at this; simpa using this
  have hdu : depth H X u = depth H X P[k₀] + (P.length - 1 - k₀) := by
    have := hd2 (P.length - 1) (by omega) (by omega); rwa [hPfinal] at this
  have hPk0_A : P[k₀] ∈ armSet H X par y := by
    have h1 := hi1 0 (Nat.zero_le _); rw [hPfirst] at h1; simp only [Nat.sub_zero] at h1
    rw [← h1]; exact pv_multi_armSet_iter hpar hy hvA k₀
  have hPk0_u : f^[P.length - 1 - k₀] u = P[k₀] := by
    have := hi2 (P.length - 1) (by omega) (by omega); rwa [hPfinal] at this
  have hle_w : depth H X P[k₀] ≤ depth H X wstar := by
    have h := hno_deeper (P.length - 1 - k₀) (by omega) (by rw [hPk0_u]; exact hPk0_A)
    rwa [hPk0_u] at h
  -- Now `P.length - 1 = k₀ + (P.length - 1 - k₀) = (depth v - depth P[k₀]) + (depth u - depth P[k₀])`,
  -- and `depth P[k₀] ≤ min (depth v) (depth wstar)`!
  omega

/-- Ball cardinality bound in a graph of max degree `≤ d + 1`: at most `(d + 2)^R` vertices
within distance `R` of `z`. -/
private lemma pv_multi_ball_card_le {H : SimpleGraph V} [DecidableRel H.Adj] {d : ℕ}
    (hdeg : ∀ v, H.degree v ≤ d + 1) (z : V) :
    ∀ R : ℕ, (univ.filter (fun v => H.edist z v ≤ (R : ℕ∞))).card ≤ (d + 2) ^ R
  | 0 => by
    have hsub : univ.filter (fun v => H.edist z v ≤ (0 : ℕ∞)) ⊆ {z} := by
      intro v hv
      simp only [mem_filter, mem_univ, true_and, nonpos_iff_eq_zero, SimpleGraph.edist_eq_zero_iff] at hv
      exact mem_singleton.2 hv.symm
    exact (card_le_card hsub).trans (by simp)
  | R + 1 => by
    set B := univ.filter (fun v => H.edist z v ≤ (R : ℕ∞))
    have hsub : univ.filter (fun v => H.edist z v ≤ ((R + 1 : ℕ) : ℕ∞)) ⊆
        B.biUnion (fun w => insert w (H.neighborFinset w)) := by
      intro v hv
      simp only [mem_filter, mem_univ, true_and] at hv
      have hne : H.edist z v ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top _) hv
      obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top hne
      have hplen : p.length ≤ R + 1 := by rw [← hp] at hv; exact_mod_cast hv
      cases hr : p.reverse with
      | nil =>
        exact mem_biUnion.2 ⟨z, by simp [B], mem_insert_self _ _⟩
      | cons hadj' q =>
        rename_i w
        have hqlen : q.length ≤ R := by
          have h1 := congrArg Walk.length hr
          rw [Walk.length_reverse, Walk.length_cons] at h1
          omega
        have hwB : w ∈ B := by
          simp only [B, mem_filter, mem_univ, true_and]
          exact (SimpleGraph.edist_le q.reverse).trans (by simp; exact_mod_cast hqlen)
        exact mem_biUnion.2 ⟨w, hwB, mem_insert_of_mem ((mem_neighborFinset _ _ _).2 hadj'.symm)⟩
    have hcard : ∀ w ∈ B, (insert w (H.neighborFinset w)).card ≤ d + 2 := fun w _ => by
      have := card_insert_le w (H.neighborFinset w)
      rw [card_neighborFinset_eq_degree] at this
      have := hdeg w
      omega
    calc (univ.filter (fun v => H.edist z v ≤ ((R + 1 : ℕ) : ℕ∞))).card
        ≤ (B.biUnion (fun w => insert w (H.neighborFinset w))).card := card_le_card hsub
      _ ≤ ∑ w ∈ B, (insert w (H.neighborFinset w)).card := card_biUnion_le
      _ ≤ ∑ _w ∈ B, (d + 2) := sum_le_sum hcard
      _ = B.card * (d + 2) := by rw [sum_const, smul_eq_mul]
      _ ≤ (d + 2) ^ R * (d + 2) := Nat.mul_le_mul_right _ (pv_multi_ball_card_le hdeg z R)
      _ = (d + 2) ^ (R + 1) := by rw [pow_succ]

/-- **Middle-segment spacing count**: along a `Nodup` `H`-chain `M`, at scale `L ≥ 2 R + B`
(`B ≥ 1`), the number of vertices of `M` within distance `R` of `Z ⊆ ncEnds L` is at most
`2 (d + 2)^R * (1 + M.length / B)`. -/
private lemma pv_multi_middle_near_card {H : SimpleGraph V} [DecidableRel H.Adj] {d : ℕ}
    (hdeg : ∀ v, H.degree v ≤ d + 1) {X : Finset V} {par : V → Option V}
    {R B L : ℕ} (hB : 1 ≤ B) (hRBL : 2 * R + B ≤ L)
    {Z : Finset V} (hZ : Z ⊆ ncEnds H X par L)
    (M : List V) (hnd : M.Nodup) (hch : M.IsChain H.Adj) :
    ((M.toFinset.filter (fun v => setEDist H v Z ≤ (R : ℕ∞))).card : ℝ) ≤
      (2 * ((d : ℝ) + 2) ^ R) * (1 + (M.length : ℝ) / (B : ℝ)) := by
  classical
  set Sv := M.toFinset.filter (fun v => setEDist H v Z ≤ (R : ℕ∞))
  set S := (range M.length).filter (fun k => ∃ hk : k < M.length, setEDist H M[k] Z ≤ (R : ℕ∞))
  have hcard_eq : Sv.card = S.card := by
    refine Finset.card_bij' (fun v hv => M.idxOf v)
      (fun k hk => M[k]'(mem_range.1 (mem_filter.1 hk).1)) ?_ ?_ ?_ ?_
    · intro v hv
      rw [mem_filter, List.mem_toFinset] at hv
      have hlt : M.idxOf v < M.length := List.idxOf_lt_length_iff.2 hv.1
      refine mem_filter.2 ⟨mem_range.2 hlt, hlt, ?_⟩
      simpa [List.getElem_idxOf hlt] using hv.2
    · intro k hk
      obtain ⟨hkr, hlt, hdist⟩ := mem_filter.1 hk
      exact mem_filter.2 ⟨List.mem_toFinset.2 (List.getElem_mem hlt), hdist⟩
    · intro v hv
      have hvM : v ∈ M := List.mem_toFinset.1 (mem_filter.1 hv).1
      exact List.getElem_idxOf (List.idxOf_lt_length_iff.2 hvM)
    · intro k hk
      have hlt : k < M.length := mem_range.1 (mem_filter.1 hk).1
      exact List.Nodup.idxOf_getElem hnd k hlt
  rw [hcard_eq]
  have hwalk_M : ∀ k₁ k₂ (hk₂ : k₂ < M.length) (hle : k₁ ≤ k₂),
      H.edist (M[k₁]'(by omega)) M[k₂] ≤ ((k₂ - k₁ : ℕ) : ℕ∞) := by
    intro k₁ k₂ hk₂ hle
    obtain ⟨s, hs⟩ : ∃ s, k₂ - k₁ = s := ⟨_, rfl⟩
    rw [hs]
    induction s generalizing k₂ with
    | zero =>
      have : k₁ = k₂ := by omega
      subst this; simp
    | succ s ih =>
      have hadj : H.Adj (M[k₂ - 1]'(by omega)) M[k₂] := by
        have := List.isChain_iff_getElem.1 hch (k₂ - 1) (by omega)
        have heq : k₂ - 1 + 1 = k₂ := by omega
        simpa [heq] using this
      calc H.edist (M[k₁]'(by omega)) M[k₂]
          ≤ H.edist (M[k₁]'(by omega)) (M[k₂ - 1]'(by omega)) +
              H.edist (M[k₂ - 1]'(by omega)) M[k₂] := SimpleGraph.edist_triangle
        _ ≤ (s : ℕ∞) + 1 := add_le_add (ih (k₂ - 1) (by omega) (by omega) (by omega))
            (SimpleGraph.edist_eq_one_iff_adj.2 hadj).le
        _ = ((s + 1 : ℕ) : ℕ∞) := by push_cast; rfl
  set nb := M.length / B + 1
  have hmaps : ∀ k ∈ S, k / B ∈ range nb := fun k hk => by
    rw [mem_range]
    have hlt : k < M.length := mem_range.1 (mem_filter.1 hk).1
    exact Nat.lt_succ_of_le (Nat.div_le_div_right hlt.le)
  have hblock : ∀ b ∈ range nb,
      (S.filter (fun k => k / B = b)).card ≤ 2 * (d + 2) ^ R := by
    intro b _
    set Sb := S.filter (fun k => k / B = b)
    by_cases hne : Sb.Nonempty
    · obtain ⟨k₀, hk₀⟩ := hne
      have hk₀S := (mem_filter.1 hk₀).1
      obtain ⟨_, hk₀lt, hk₀d⟩ := mem_filter.1 hk₀S
      obtain ⟨z₀, hz₀Z, hz₀d⟩ := (Finset.inf_le_iff (ENat.natCast_lt_top R)).1 hk₀d
      obtain ⟨e₀, he₀, hnc₀, hz₀e⟩ := (mem_filter.1 (hZ hz₀Z)).2
      have hsame : ∀ k (hk : k ∈ Sb), ∃ (hlt : k < M.length) (z : V),
          z ∈ e₀ ∧ H.edist z M[k] ≤ (R : ℕ∞) := by
        intro k hk
        have hkS := (mem_filter.1 hk).1
        obtain ⟨_, hklt, hkd⟩ := mem_filter.1 hkS
        obtain ⟨z, hzZ, hzd⟩ := (Finset.inf_le_iff (ENat.natCast_lt_top R)).1 hkd
        obtain ⟨e, he, _, hze⟩ := (mem_filter.1 (hZ hzZ)).2
        have hq1 : k₀ / B = b := (mem_filter.1 hk₀).2
        have hq2 : k / B = b := (mem_filter.1 hk).2
        have hlo1 : b * B ≤ k₀ := by rw [← hq1]; exact Nat.div_mul_le_self k₀ B
        have hhi1 : k₀ < b * B + B := by
          have := Nat.lt_div_mul_add (a := k₀) (by omega : 0 < B); rw [hq1] at this; linarith
        have hlo2 : b * B ≤ k := by rw [← hq2]; exact Nat.div_mul_le_self k B
        have hhi2 : k < b * B + B := by
          have := Nat.lt_div_mul_add (a := k) (by omega : 0 < B); rw [hq2] at this; linarith
        have hdiff : H.edist M[k₀] M[k] ≤ ((B - 1 : ℕ) : ℕ∞) := by
          rcases le_total k₀ k with hle | hle
          · exact (hwalk_M k₀ k hklt hle).trans (by exact_mod_cast (by omega : k - k₀ ≤ B - 1))
          · rw [SimpleGraph.edist_comm]
            exact (hwalk_M k k₀ hk₀lt hle).trans (by exact_mod_cast (by omega : k₀ - k ≤ B - 1))
        have hzz : H.edist z₀ z ≤ (L : ℕ∞) := by
          calc H.edist z₀ z ≤ H.edist z₀ M[k₀] + H.edist M[k₀] z := SimpleGraph.edist_triangle
            _ ≤ H.edist z₀ M[k₀] + (H.edist M[k₀] M[k] + H.edist M[k] z) :=
                add_le_add le_rfl SimpleGraph.edist_triangle
            _ ≤ (R : ℕ∞) + (((B - 1 : ℕ) : ℕ∞) + (R : ℕ∞)) :=
                add_le_add (by rw [SimpleGraph.edist_comm]; exact hz₀d) (add_le_add hdiff hzd)
            _ ≤ (L : ℕ∞) := by exact_mod_cast (by omega : R + (B - 1 + R) ≤ L)
        have heeq : e = e₀ := by
          by_contra hne_e
          have hne_top : H.edist z₀ z ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top _) hzz
          obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top hne_top
          have hpl : p.length ≤ L := by rw [← hp] at hzz; exact_mod_cast hzz
          exact hnc₀ ⟨e, he, hne_e, z₀, hz₀e, z, hze, p, hpl⟩
        subst heeq
        exact ⟨hklt, z, hze, by rw [SimpleGraph.edist_comm]; exact hzd⟩
      induction e₀ using Sym2.ind with
      | mk u w =>
        set U := univ.filter (fun v => H.edist u v ≤ (R : ℕ∞)) ∪
                 univ.filter (fun v => H.edist w v ≤ (R : ℕ∞))
        have hcard_le : Sb.card ≤ U.card := by
          refine card_le_card_of_injOn (fun k => if hk : k < M.length then M[k] else u) ?_ ?_
          · intro k hk
            obtain ⟨hklt, z, hz, hzd⟩ := hsame k (mem_coe.1 hk)
            dsimp only
            rw [mem_coe, dif_pos hklt, mem_union, mem_filter, mem_filter]
            rcases Sym2.mem_iff.1 hz with rfl | rfl
            · exact Or.inl ⟨mem_univ _, hzd⟩
            · exact Or.inr ⟨mem_univ _, hzd⟩
          · intro k₁ hk₁ k₂ hk₂ heq
            have hlt1 : k₁ < M.length := mem_range.1 (mem_filter.1 (mem_filter.1 (mem_coe.1 hk₁)).1).1
            have hlt2 : k₂ < M.length := mem_range.1 (mem_filter.1 (mem_filter.1 (mem_coe.1 hk₂)).1).1
            dsimp only at heq
            rw [dif_pos hlt1, dif_pos hlt2] at heq
            have := (List.nodup_iff_injective_getElem.1 hnd) (a₁ := ⟨k₁, hlt1⟩) (a₂ := ⟨k₂, hlt2⟩) heq
            simpa using this
        calc Sb.card ≤ U.card := hcard_le
          _ ≤ (univ.filter (fun v => H.edist u v ≤ (R : ℕ∞))).card +
              (univ.filter (fun v => H.edist w v ≤ (R : ℕ∞))).card := card_union_le _ _
          _ ≤ (d + 2) ^ R + (d + 2) ^ R :=
              Nat.add_le_add (pv_multi_ball_card_le hdeg u R) (pv_multi_ball_card_le hdeg w R)
          _ = 2 * (d + 2) ^ R := by ring
    · rw [Finset.not_nonempty_iff_eq_empty.1 hne]; simp
  have hScard : S.card ≤ nb * (2 * (d + 2) ^ R) := by
    have hEq : S = (range nb).biUnion (fun b => S.filter (fun k => k / B = b)) := by
      ext k; simp only [mem_biUnion, mem_filter]
      exact ⟨fun hk => ⟨k / B, hmaps k hk, hk, rfl⟩, fun ⟨_, _, hk, _⟩ => hk⟩
    calc S.card = ((range nb).biUnion (fun b => S.filter (fun k => k / B = b))).card := by rw [← hEq]
      _ ≤ ∑ b ∈ range nb, (S.filter (fun k => k / B = b)).card := card_biUnion_le
      _ ≤ ∑ _b ∈ range nb, (2 * (d + 2) ^ R) := sum_le_sum hblock
      _ = nb * (2 * (d + 2) ^ R) := by rw [sum_const, card_range, smul_eq_mul]
  have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have hdiv : ((M.length / B : ℕ) : ℝ) ≤ (M.length : ℝ) / (B : ℝ) := by
    rw [le_div_iff₀ hBpos]
    exact_mod_cast Nat.div_mul_le_self M.length B
  have hnb : (nb : ℝ) ≤ 1 + (M.length : ℝ) / (B : ℝ) := by
    simp only [nb, Nat.cast_add, Nat.cast_one]; linarith
  have hcast : (S.card : ℝ) ≤ (nb : ℝ) * (2 * ((d : ℝ) + 2) ^ R) := by exact_mod_cast hScard
  calc (S.card : ℝ) ≤ (nb : ℝ) * (2 * ((d : ℝ) + 2) ^ R) := hcast
    _ ≤ (1 + (M.length : ℝ) / (B : ℝ)) * (2 * ((d : ℝ) + 2) ^ R) :=
        mul_le_mul_of_nonneg_right hnb (by positivity)
    _ = (2 * ((d : ℝ) + 2) ^ R) * (1 + (M.length : ℝ) / (B : ℝ)) := mul_comm _ _

/-- **Exponential middle-segment spacing**: for any `δ, ρ > 0`, there exist `C_sp ≥ 0` and `L_sp`
such that for all `L ≥ L_sp` and any `Nodup` `H`-chain `M`,
`∑_{v ∈ M.toFinset} expDistWt H δ v Z ≤ C_sp + ρ * M.length` whenever `Z ⊆ ncEnds L`. -/
private lemma pv_multi_middle_spacing {d : ℕ} {δ ρ : ℝ} (hδ : 0 < δ) (hρ : 0 < ρ) :
    ∃ Csp : ℝ, 0 ≤ Csp ∧ ∃ Lsp : ℕ, ∀ L : ℕ, Lsp ≤ L →
    ∀ (V : Type) [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
      (X : Finset V) (par : V → Option V), (∀ v, H.degree v ≤ d + 1) →
      ∀ Z : Finset V, Z ⊆ ncEnds H X par L →
      ∀ M : List V, M.Nodup → M.IsChain H.Adj →
        ∑ v ∈ M.toFinset, expDistWt H δ v Z ≤ Csp + ρ * (M.length : ℝ) := by
  set R : ℕ := ⌈2 / (δ * ρ)⌉₊
  have hcut : Real.exp (-δ * ((R : ℝ) + 1)) ≤ ρ / 2 := by
    have h1 : 2 / (δ * ρ) ≤ (R : ℝ) := Nat.le_ceil _
    have h2 : 2 ≤ (R : ℝ) * (δ * ρ) := by rwa [div_le_iff₀ (by positivity)] at h1
    have h3 : δ * ((R : ℝ) + 1) + 1 ≤ Real.exp (δ * ((R : ℝ) + 1)) := Real.add_one_le_exp _
    have h4 : 2 / ρ ≤ Real.exp (δ * ((R : ℝ) + 1)) := by
      rw [div_le_iff₀ hρ]
      have : (0 : ℝ) ≤ δ * ρ := by positivity
      nlinarith
    have h5 : Real.exp (-δ * ((R : ℝ) + 1)) = (Real.exp (δ * ((R : ℝ) + 1)))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; ring
    rw [h5, inv_le_comm₀ (Real.exp_pos _) (by positivity), inv_div]
    exact h4
  set K : ℝ := 2 * ((d : ℝ) + 2) ^ R
  have hK0 : 0 ≤ K := by positivity
  set B : ℕ := max 1 ⌈2 * K / ρ⌉₊
  have hB1 : 1 ≤ B := le_max_left _ _
  have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB1
  have hKB : K / (B : ℝ) ≤ ρ / 2 := by
    have h1 : 2 * K / ρ ≤ (B : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right 1 _)
    rw [div_le_iff₀ hρ] at h1
    rw [div_le_iff₀ hBpos]
    linarith
  refine ⟨K, hK0, 2 * R + B, fun L hL V _ _ H _ X par hdeg Z hZ M hnd hch => ?_⟩
  classical
  have hcnt := pv_multi_middle_near_card hdeg hB1 hL hZ M hnd hch
  rw [← sum_filter_add_sum_filter_not M.toFinset (fun v => setEDist H v Z ≤ (R : ℕ∞))]
  have hw1 : ∀ v, expDistWt H δ v Z ≤ 1 := fun v => by
    unfold expDistWt
    split_ifs
    · exact zero_le_one
    · rw [Real.exp_le_one_iff]
      have : (0 : ℝ) ≤ ((setEDist H v Z).toNat : ℝ) := Nat.cast_nonneg _
      nlinarith
  have hwfar : ∀ v, ¬ setEDist H v Z ≤ (R : ℕ∞) → expDistWt H δ v Z ≤ ρ / 2 := fun v hv => by
    unfold expDistWt
    split_ifs with htop
    · positivity
    · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 htop
      rw [← hn] at hv ⊢
      rw [ENat.toNat_natCast]
      have hlt : R < n := by exact_mod_cast not_le.1 hv
      have hle : (R : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hlt
      exact (Real.exp_le_exp.2 (by nlinarith)).trans hcut
  have hS1 : ∑ v ∈ M.toFinset.filter (fun v => setEDist H v Z ≤ (R : ℕ∞)),
      expDistWt H δ v Z ≤ K * (1 + (M.length : ℝ) / (B : ℝ)) := by
    calc _ ≤ ∑ _v ∈ M.toFinset.filter (fun v => setEDist H v Z ≤ (R : ℕ∞)), (1 : ℝ) :=
          sum_le_sum fun v _ => hw1 v
      _ = ((M.toFinset.filter (fun v => setEDist H v Z ≤ (R : ℕ∞))).card : ℝ) := by
          rw [sum_const, nsmul_eq_mul, mul_one]
      _ ≤ K * (1 + (M.length : ℝ) / (B : ℝ)) := hcnt
  have hS2 : ∑ v ∈ M.toFinset.filter (fun v => ¬ setEDist H v Z ≤ (R : ℕ∞)),
      expDistWt H δ v Z ≤ (ρ / 2) * (M.length : ℝ) := by
    calc _ ≤ ∑ _v ∈ M.toFinset.filter (fun v => ¬ setEDist H v Z ≤ (R : ℕ∞)), (ρ / 2) :=
          sum_le_sum fun v hv => hwfar v (mem_filter.1 hv).2
      _ ≤ ∑ _v ∈ M.toFinset, (ρ / 2) :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
      _ = (ρ / 2) * (M.length : ℝ) := by
          rw [sum_const, List.toFinset_card_of_nodup hnd, nsmul_eq_mul]; ring
  have hmul : K * ((M.length : ℝ) / (B : ℝ)) ≤ (ρ / 2) * (M.length : ℝ) := by
    rw [show K * ((M.length : ℝ) / (B : ℝ)) = (K / (B : ℝ)) * (M.length : ℝ) by ring]
    exact mul_le_mul_of_nonneg_right hKB (Nat.cast_nonneg _)
  linarith

end forest_geom

/-! ## Section 3: Ordered-path (`SCGen.opaths`) structural decomposition -/

section opaths_decomp

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Every vertex deleted by `kids R l` from `R` before reaching `p ∈ kids R l` belongs to `l`. -/
private lemma pv_multi_kids_sdiff {R : Finset V} {l : List V} {p : Finset V × V}
    (hp : p ∈ SCGen.kids R l) : ∀ w ∈ R \ p.1, w ∈ l := by
  induction l generalizing R with
  | nil => simp [SCGen.kids] at hp
  | cons u l ih =>
    simp only [SCGen.kids, List.mem_cons] at hp
    rcases hp with rfl | hp
    · intro w hw; simp at hw
    · intro w hw
      by_cases hwu : w = u
      · subst hwu; exact List.mem_cons_self
      · exact List.mem_cons_of_mem u (ih hp w (mem_sdiff.2
          ⟨mem_erase.2 ⟨hwu, (mem_sdiff.1 hw).1⟩, (mem_sdiff.1 hw).2⟩))

/-- `kids R l` maps `Prod.snd` to `l`; hence if `l.Nodup`, distinct entries have distinct `.2`. -/
private lemma pv_multi_kids_map_snd (R : Finset V) (l : List V) :
    (SCGen.kids R l).map Prod.snd = l := by
  induction l generalizing R with
  | nil => rfl
  | cons u l ih => simp [SCGen.kids, ih]

private lemma pv_multi_kids_inj {R : Finset V} {l : List V} (hnd : l.Nodup)
    {p₁ p₂ : Finset V × V} (h1 : p₁ ∈ SCGen.kids R l) (h2 : p₂ ∈ SCGen.kids R l)
    (hsnd : p₁.2 = p₂.2) : p₁ = p₂ := by
  induction l generalizing R with
  | nil => simp [SCGen.kids] at h1
  | cons u l ih =>
    simp only [SCGen.kids, List.mem_cons] at h1 h2
    obtain ⟨hu, hnd'⟩ := List.nodup_cons.1 hnd
    rcases h1 with rfl | h1 <;> rcases h2 with rfl | h2
    · rfl
    · exfalso; have hmem := (SCGen.mem_kids h2).2; rw [← hsnd] at hmem; exact hu hmem
    · exfalso; have hmem := (SCGen.mem_kids h1).2; rw [hsnd] at hmem; exact hu hmem
    · exact ih hnd' h1 h2

/-- A valid step-by-step ordered path from `(T, i)`. -/
private def pv_multi_IsOrdPath (H : SimpleGraph V) (ord : Finset V → V → List V) :
    Finset V → V → List (Finset V × V) → Prop
  | _, _, [] => True
  | T, i, p :: γ => p ∈ SCGen.kids (T.erase i) (ord T i) ∧ pv_multi_IsOrdPath H ord p.1 p.2 γ

/-- Every `Γ ∈ opathsN ord n T i j` is a valid ordered path ending at `j`, with `opVerts` being a
`Nodup` `H`-chain inside `T`. -/
private lemma pv_multi_opathsN_spec {H : SimpleGraph V} [DecidableRel H.Adj]
    {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder H ord) :
    ∀ (n : ℕ) (T : Finset V) (i j : V) (Γ : List (Finset V × V)),
      i ∈ T → Γ ∈ SCGen.opathsN ord n T i j →
      pv_multi_IsOrdPath H ord T i Γ ∧
      (opVerts i Γ).Nodup ∧
      (opVerts i Γ).IsChain H.Adj ∧
      (opVerts i Γ).getLast? = some j ∧
      (∀ v ∈ opVerts i Γ, v ∈ T) ∧
      (∀ p ∈ Γ, p.2 ∈ p.1 ∧ p.1 ⊆ T.erase i) := by
  intro n
  induction n with
  | zero => intro T i j Γ _ h; simp [SCGen.opathsN] at h
  | succ n ih =>
    intro T i j Γ hi hΓ
    unfold SCGen.opathsN at hΓ
    split_ifs at hΓ with hij
    · subst hij
      simp only [List.mem_singleton] at hΓ
      subst hΓ
      refine ⟨trivial, List.nodup_singleton _, List.isChain_singleton _, rfl, ?_, by simp⟩
      intro v hv; simp [opVerts] at hv; exact hv ▸ hi
    · rw [List.mem_flatMap] at hΓ
      obtain ⟨p, hp, hγ⟩ := hΓ
      rw [List.mem_map] at hγ
      obtain ⟨γ, hγ, rfl⟩ := hγ
      have hp1 : p.1 ⊆ T.erase i := (SCGen.mem_kids hp).1
      have hp2 : p.2 ∈ ord T i := (SCGen.mem_kids hp).2
      have hp2_spec := ((hord T i).2 p.2).1 hp2
      have hproot : p.2 ∈ p.1 := SCGen.kids_root_mem (fun x hx => by
          have := ((hord T i).2 x).1 hx
          exact mem_erase.2 ⟨this.2.1, this.1⟩) (hord T i).1 hp
      obtain ⟨hord_γ, hnd_γ, hch_γ, hlast_γ, hmem_γ, hsub_γ⟩ := ih p.1 p.2 j γ hproot hγ
      have hi_not : i ∉ opVerts p.2 γ := fun h =>
        (notMem_erase i T) (hp1 (hmem_γ i h))
      have hV : opVerts i (p :: γ) = i :: opVerts p.2 γ := rfl
      refine ⟨⟨hp, hord_γ⟩, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hV]; exact List.nodup_cons.2 ⟨hi_not, hnd_γ⟩
      · rw [hV]
        change (i :: p.2 :: γ.map Prod.snd).IsChain H.Adj
        exact List.isChain_cons_cons.2 ⟨hp2_spec.2.2, hch_γ⟩
      · rw [hV]
        change (i :: p.2 :: γ.map Prod.snd).getLast? = some j
        rw [List.getLast?_cons_cons]
        exact hlast_γ
      · intro v hv
        rw [hV, List.mem_cons] at hv
        rcases hv with rfl | hv
        · exact hi
        · exact mem_of_mem_erase (hp1 (hmem_γ v hv))
      · intro q hq
        rw [List.mem_cons] at hq
        rcases hq with rfl | hq
        · exact ⟨hproot, hp1⟩
        · obtain ⟨hq1, hq2⟩ := hsub_γ q hq
          exact ⟨hq1, hq2.trans ((erase_subset _ _).trans hp1)⟩

/-- Along any valid ordered path `Γ` from `(T, i)`, the vertices deleted from `T` before step `k`
(`T \ Γ[k].1`) all lie in the closed neighborhood `N_H[v_0, …, v_k]`. -/
private lemma pv_multi_isOrdPath_sdiff {H : SimpleGraph V} [DecidableRel H.Adj]
    {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder H ord) :
    ∀ (Γ : List (Finset V × V)) (T : Finset V) (i : V),
      pv_multi_IsOrdPath H ord T i Γ →
      ∀ k (hk : k < Γ.length), ∀ w ∈ T \ Γ[k].1,
        ∃ r ≤ k, ∃ hr : r < (opVerts i Γ).length,
          w = (opVerts i Γ)[r] ∨ H.Adj (opVerts i Γ)[r] w := by
  intro Γ
  induction Γ with
  | nil => intro _ _ _ k hk; simp at hk
  | cons p γ ih =>
    intro T i ⟨hp, hord_γ⟩ k hk w hw
    have hp1 : p.1 ⊆ T.erase i := (SCGen.mem_kids hp).1
    cases k with
    | zero =>
      by_cases hwi : w = i
      · exact ⟨0, le_rfl, by simp [opVerts], Or.inl hwi⟩
      · have hw' : w ∈ T.erase i \ p.1 := mem_sdiff.2
          ⟨mem_erase.2 ⟨hwi, (mem_sdiff.1 hw).1⟩, (mem_sdiff.1 hw).2⟩
        have hwl : w ∈ ord T i := pv_multi_kids_sdiff hp w hw'
        exact ⟨0, le_rfl, by simp [opVerts], Or.inr (((hord T i).2 w).1 hwl).2.2⟩
    | succ k =>
      by_cases hwp : w ∈ p.1
      · have hklt : k < γ.length := by simp at hk; omega
        have hw' : w ∈ p.1 \ γ[k].1 := mem_sdiff.2 ⟨hwp, (mem_sdiff.1 hw).2⟩
        obtain ⟨r, hrk, hrlen, hrel⟩ := ih p.1 p.2 hord_γ k hklt w hw'
        refine ⟨r + 1, by omega, by simp [opVerts] at hrlen ⊢; omega, ?_⟩
        simpa [opVerts] using hrel
      · by_cases hwi : w = i
        · exact ⟨0, Nat.zero_le _, by simp [opVerts], Or.inl hwi⟩
        · have hw' : w ∈ T.erase i \ p.1 := mem_sdiff.2
            ⟨mem_erase.2 ⟨hwi, (mem_sdiff.1 hw).1⟩, hwp⟩
          have hwl : w ∈ ord T i := pv_multi_kids_sdiff hp w hw'
          exact ⟨0, Nat.zero_le _, by simp [opVerts], Or.inr (((hord T i).2 w).1 hwl).2.2⟩

/-- Valid ordered paths from `(T, i)` are uniquely determined by their vertex sequence `Γ.map Prod.snd`. -/
private lemma pv_multi_isOrdPath_inj {H : SimpleGraph V} [DecidableRel H.Adj]
    {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder H ord) :
    ∀ {Γ₁ Γ₂ : List (Finset V × V)} {T : Finset V} {i : V},
      pv_multi_IsOrdPath H ord T i Γ₁ → pv_multi_IsOrdPath H ord T i Γ₂ →
      Γ₁.map Prod.snd = Γ₂.map Prod.snd → Γ₁ = Γ₂ := by
  intro Γ₁
  induction Γ₁ with
  | nil =>
    intro Γ₂ T i _ _ hm
    cases Γ₂ with
    | nil => rfl
    | cons _ _ => simp at hm
  | cons p₁ γ₁ ih =>
    intro Γ₂ T i ⟨hp₁, hγ₁⟩ h2 hm
    cases Γ₂ with
    | nil => simp at hm
    | cons p₂ γ₂ =>
      obtain ⟨hp₂, hγ₂⟩ := h2
      simp only [List.map_cons, List.cons.injEq] at hm
      have hpeq : p₁ = p₂ := pv_multi_kids_inj (hord T i).1 hp₁ hp₂ hm.1
      subst hpeq
      exact congrArg (p₁ :: ·) (ih hγ₁ hγ₂ hm.2)

/-- Splitting a valid ordered path at index `k`: both `take k` and `drop k` are valid ordered paths. -/
private lemma pv_multi_isOrdPath_split {H : SimpleGraph V} {ord : Finset V → V → List V} :
    ∀ (Γ : List (Finset V × V)) (T : Finset V) (i : V),
      pv_multi_IsOrdPath H ord T i Γ →
      ∀ k (hk : k ≤ Γ.length),
        pv_multi_IsOrdPath H ord T i (Γ.take k) ∧
        pv_multi_IsOrdPath H ord
          (if hk0 : k = 0 then T else (Γ[k - 1]'(by omega)).1)
          (if hk0 : k = 0 then i else (Γ[k - 1]'(by omega)).2)
          (Γ.drop k) := by
  intro Γ
  induction Γ with
  | nil =>
    intro T i _ k hk
    have hk0 : k = 0 := by simp at hk; omega
    subst hk0; simp [pv_multi_IsOrdPath]
  | cons p γ ih =>
    intro T i ⟨hp, hγ⟩ k hk
    cases k with
    | zero =>
      simp only [List.take_zero, List.drop_zero, dite_true]
      exact ⟨trivial, hp, hγ⟩
    | succ k =>
      obtain ⟨ht, hd⟩ := ih p.1 p.2 hγ k (by simp at hk; omega)
      refine ⟨⟨hp, ht⟩, ?_⟩
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, dite_false, Nat.add_sub_cancel,
        List.drop_succ_cons]
      cases k with
      | zero => simpa using hd
      | succ k => simpa using hd

/-- Taking a prefix of a valid ordered path preserves `pv_multi_IsOrdPath`. -/
private lemma pv_multi_isOrdPath_take {H : SimpleGraph V} {ord : Finset V → V → List V}
    {Γ : List (Finset V × V)} {T : Finset V} {i : V} (h : pv_multi_IsOrdPath H ord T i Γ)
    (k : ℕ) : pv_multi_IsOrdPath H ord T i (Γ.take k) := by
  rcases le_or_gt k Γ.length with hle | hgt
  · exact (pv_multi_isOrdPath_split Γ T i h k hle).1
  · rw [List.take_of_length_le hgt.le]; exact h

/-- Express `nChords` as the cardinality of the chord-index set in `range Γ.length`. -/
private lemma pv_multi_nChords_eq_card {H : SimpleGraph V} {X : Finset V} {par : V → Option V}
    (i : V) (Γ : List (Finset V × V)) :
    nChords H X par i Γ =
      ((range Γ.length).filter (fun k => ∃ hk : k < Γ.length,
        s((opVerts i Γ)[k]'(by simp [opVerts]; omega),
          (opVerts i Γ)[k + 1]'(by simp [opVerts]; omega)) ∈ chords H X par)).card := by
  classical
  unfold nChords
  set L := (opVerts i Γ).zip (Γ.map Prod.snd)
  have hLlen : L.length = Γ.length := by simp [L, opVerts]
  have hLget : ∀ k (hk : k < Γ.length),
      L[k]'(by omega) = ((opVerts i Γ)[k]'(by simp [opVerts]; omega),
        (opVerts i Γ)[k + 1]'(by simp [opVerts]; omega)) := by
    intro k hk
    simp only [L, List.getElem_zip, List.getElem_map]
    congr 1
    simp [opVerts]
  rw [List.countP_eq_length_filter]
  -- Count via indices `range L.length`.
  have hcnt : ∀ (xs : List (V × V)) (p : V × V → Bool),
      (xs.filter p).length = ((range xs.length).filter (fun k => ∃ hk : k < xs.length, p xs[k] = true)).card := by
    intro xs p
    induction xs with
    | nil => simp
    | cons a xs ih =>
      simp only [List.filter_cons, List.length_cons]
      have hrange : range (xs.length + 1) = insert 0 (Ico 1 (xs.length + 1)) := by
        ext k; simp only [mem_range, mem_insert, mem_Ico]; omega
      have hcard_tail : ((Ico 1 (xs.length + 1)).filter
          (fun k => ∃ hk : k < xs.length + 1, p ((a :: xs)[k]'(by simp; omega)) = true)).card =
          ((range xs.length).filter (fun k => ∃ hk : k < xs.length, p xs[k] = true)).card := by
        refine Finset.card_bij (fun k _ => k - 1) ?_ ?_ ?_
        · intro k hk
          rw [mem_filter, mem_Ico] at hk
          refine mem_filter.2 ⟨mem_range.2 (by omega), by omega, ?_⟩
          obtain ⟨hlt, hp⟩ := hk.2
          have heq : k = (k - 1) + 1 := by omega
          have hp' : p ((a :: xs)[(k - 1) + 1]'(by simp; omega)) = true := by simpa [← heq] using hp
          simpa using hp'
        · intro k₁ hk₁ k₂ hk₂ h
          rw [mem_filter, mem_Ico] at hk₁ hk₂; omega
        · intro r hr
          rw [mem_filter, mem_range] at hr
          refine ⟨r + 1, mem_filter.2 ⟨mem_Ico.2 ⟨by omega, by omega⟩, by omega, ?_⟩, by omega⟩
          simpa using hr.2.2
      rw [hrange, Finset.filter_insert]
      cases hpa : p a with
      | true =>
        have h0 : ∃ hk : 0 < xs.length + 1, p ((a :: xs)[0]'(by simp)) = true :=
          ⟨Nat.zero_lt_succ _, hpa⟩
        rw [if_pos h0, card_insert_of_notMem (by simp), hcard_tail, ← ih]
        simp
      | false =>
        have h0 : ¬ ∃ hk : 0 < xs.length + 1, p ((a :: xs)[0]'(by simp)) = true := by
          rintro ⟨_, h⟩; simp [hpa] at h
        rw [if_neg h0, hcard_tail, ← ih]
        simp
  rw [hcnt L (fun e => decide (s(e.1, e.2) ∈ chords H X par))]
  congr 1; ext k
  simp only [mem_filter, mem_range, decide_eq_true_eq, hLlen]
  constructor
  · rintro ⟨hk, _, hp⟩
    refine ⟨hk, hk, ?_⟩
    rwa [hLget k hk] at hp
  · rintro ⟨hk, _, hp⟩
    refine ⟨hk, by omega, ?_⟩
    rwa [hLget k hk]

/-- For distinct roots `i, j ∈ X`, any `Γ ∈ opaths ord J i j` with `nChords ≠ 1` has `2 ≤ nChords`. -/
private lemma pv_multi_nChords_ge_two {H : SimpleGraph V} [DecidableRel H.Adj]
    {X : Finset V} {par : V → Option V} (hpar : IsBFSForest H X par)
    {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder H ord)
    {J : Finset V} {i j : V} (hiJ : i ∈ J) (hiX : i ∈ X) (hjX : j ∈ X) (hij : i ≠ j)
    {Γ : List (Finset V × V)} (hΓ : Γ ∈ SCGen.opaths ord J i j)
    (hne1 : nChords H X par i Γ ≠ 1) :
    2 ≤ nChords H X par i Γ := by
  by_contra hlt
  have h0 : nChords H X par i Γ = 0 := by omega
  obtain ⟨-, -, hch, hlast, -, -⟩ := pv_multi_opathsN_spec hord _ J i j Γ hiJ hΓ
  rw [pv_multi_nChords_eq_card, card_eq_zero] at h0
  have hroot_all : ∀ k (hk : k < (opVerts i Γ).length),
      Rooted H X (opVerts i Γ)[k] ∧ treeRoot H X par (opVerts i Γ)[k] = i := by
    intro k hk
    induction k with
    | zero =>
      have h0v : (opVerts i Γ)[0] = i := rfl
      rw [h0v]
      refine ⟨⟨i, hiX, Reachable.refl _⟩, ?_⟩
      simp [treeRoot, SCForest.N.fd_depth_mem hiX]
    | succ k ih =>
      obtain ⟨hrk, htk⟩ := ih (by omega)
      have hadj : H.Adj ((opVerts i Γ)[k]'(by omega)) (opVerts i Γ)[k + 1] :=
        List.isChain_iff_getElem.1 hch k (by omega)
      have hrk1 : Rooted H X (opVerts i Γ)[k + 1] := SCForest.N.fd_rooted_of_adj hrk hadj.symm
      have hnot_ch : s(((opVerts i Γ)[k]'(by omega)), (opVerts i Γ)[k + 1]) ∉ chords H X par := by
        intro hmem
        have hklt : k < Γ.length := by simp [opVerts] at hk; omega
        have : k ∈ (range Γ.length).filter (fun k => ∃ hk : k < Γ.length,
            s((opVerts i Γ)[k]'(by simp [opVerts]; omega),
              (opVerts i Γ)[k + 1]'(by simp [opVerts]; omega)) ∈ chords H X par) :=
          mem_filter.2 ⟨mem_range.2 hklt, hklt, hmem⟩
        rw [h0] at this; exact notMem_empty _ this
      have hfe : IsForestEdge par s(((opVerts i Γ)[k]'(by omega)), (opVerts i Γ)[k + 1]) := by
        by_contra hnf
        apply hnot_ch
        simp only [chords, IsChord, mem_filter, mem_univ, true_and]
        refine ⟨(SimpleGraph.mem_edgeSet H).2 hadj, fun z hz => ?_, hnf⟩
        rcases Sym2.mem_iff.1 hz with rfl | rfl
        · exact hrk
        · exact hrk1
      exact ⟨hrk1, (pv_multi_forestEdge_treeRoot hpar hfe).symm.trans htk⟩
  have hlast_idx : (opVerts i Γ)[((opVerts i Γ).length - 1)]'(by simp [opVerts]) = j := by
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by simp [opVerts])] at hlast
    exact Option.some.inj hlast
  have htrj := (hroot_all ((opVerts i Γ).length - 1) (by simp [opVerts])).2
  rw [hlast_idx] at htrj
  have htrj' : treeRoot H X par j = j := by simp [treeRoot, SCForest.N.fd_depth_mem hjX]
  exact hij (htrj'.symm.trans htrj).symm

/-- On a `Nodup` `H`-chain starting at a root `i ∈ X` using only forest edges, the vertices climb
strictly away from `i` along the reversed arm of the endpoint `x`. -/
private lemma pv_multi_forest_init_arm {H : SimpleGraph V} {X : Finset V} {par : V → Option V}
    (hpar : IsBFSForest H X par) {L : List V} (hL0 : L ≠ []) (hnd : L.Nodup)
    (hch : L.IsChain (fun a b => IsForestEdge par s(a, b)))
    {i x : V} (hiX : i ∈ X) (hhead : L.head? = some i) (hlast : L.getLast? = some x) :
    Rooted H X x ∧ treeRoot H X par x = i ∧ depth H X x = L.length - 1 ∧
      L = (SCForest.N.fdArm par (depth H X x) x).reverse := by
  obtain ⟨k₀, hk₀, hdn, hup⟩ := pv_multi_forest_vshape L hL0 hnd hch
  have h0 : L[0]'(by omega) = i := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hhead
    exact Option.some.inj hhead
  have hk0 : k₀ = 0 := by
    by_contra hpos
    have hstep := hdn 0 (by omega)
    rw [h0, (hpar i).2 (Or.inl hiX)] at hstep
    exact absurd hstep (by simp)
  subst hk0
  obtain ⟨-, hd2⟩ := pv_multi_forest_vshape_depth hpar hk₀ hdn hup
  obtain ⟨-, hi2⟩ := pv_multi_forest_vshape_iter hk₀ hdn hup
  have hl : L[L.length - 1]'(by omega) = x := by
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hlast
    exact Option.some.inj hlast
  have hdi : depth H X i = 0 := SCForest.N.fd_depth_mem hiX
  have hdx : depth H X x = L.length - 1 := by
    have := hd2 (L.length - 1) (by omega) (Nat.zero_le _)
    rw [hl, h0, hdi, zero_add, Nat.sub_zero] at this
    exact this
  have hrx : Rooted H X x := by
    cases hlen : L.length - 1 with
    | zero =>
      have : L.length = 1 := by omega
      have hxi : x = i := by rw [← hl, ← h0]; congr 1
      exact hxi ▸ ⟨i, hiX, Reachable.refl _⟩
    | succ m =>
      have hstep := hup m (by omega) (Nat.zero_le _)
      have hm1 : m + 1 = L.length - 1 := by omega
      simp only [hm1, hl] at hstep
      exact (pv_multi_par_step hpar hstep).1
  have htrx : treeRoot H X par x = i := by
    unfold treeRoot
    rw [hdx]
    have := hi2 (L.length - 1) (by omega) (Nat.zero_le _)
    simpa [hl, h0] using this
  -- Now match `L.reverse` with `fdArm par (depth x) x` by uniqueness of simple forest paths!
  have hArmSpec := SCForest.N.fd_arm_spec hpar (depth H X x) x hrx rfl
  have hArmCh : (SCForest.N.fdArm par (depth H X x) x).IsChain
      (fun a b => IsForestEdge par s(a, b)) := by
    rw [List.isChain_iff_getElem]
    intro k hk
    rw [SCForest.N.fd_arm_length] at hk
    have h1 := SCForest.N.fd_arm_getElem? par (depth H X x) x k
    have h2 := SCForest.N.fd_arm_getElem? par (depth H X x) x (k + 1)
    rw [List.getElem?_eq_getElem (by rw [SCForest.N.fd_arm_length]; omega), if_pos (by omega)] at h1
    rw [List.getElem?_eq_getElem (by rw [SCForest.N.fd_arm_length]; omega), if_pos (by omega)] at h2
    have he1 := Option.some.inj h1
    have he2 := Option.some.inj h2
    have ha := SCArms.N.geo_space_arm_spec hpar hrx k (by omega)
    have hnotX : armAt H X par x k ∉ X := fun h => by
      rw [SCForest.N.fd_depth_mem (H := H) h] at ha; omega
    obtain ⟨p, hp, -, -⟩ := (hpar _).1 ⟨ha.2.1, hnotX⟩
    have hstep : par ((fun y => (par y).getD y)^[k] x) =
        some ((fun y => (par y).getD y)^[k + 1] x) := by
      rw [← ha.1, Function.iterate_succ_apply', ← ha.1, hp]; rfl
    rw [← he1, ← he2] at hstep
    exact pv_multi_forestEdge_iff.2 (Or.inl hstep)
  have hLrevCh : L.reverse.IsChain (fun a b => IsForestEdge par s(a, b)) := by
    rw [List.isChain_reverse]
    exact hch.imp fun a b h => by rwa [Sym2.eq_swap]
  have hrev_eq : L.reverse = SCForest.N.fdArm par (depth H X x) x := by
    refine pv_multi_forest_path_unique hpar (List.nodup_reverse.2 hnd) hArmSpec.2.2.1 hLrevCh hArmCh ?_ ?_
    · rw [List.head?_reverse, hlast]
      obtain ⟨r, hr⟩ := SCForest.N.fd_arm_cons par (depth H X x) x
      rw [hr]; rfl
    · rw [List.getLast?_reverse, hhead, hArmSpec.2.2.2.1, htrx]
  exact ⟨hrx, htrx, hdx, by rw [← hrev_eq, List.reverse_reverse]⟩

/-- Symmetric version for the final forest segment ending at a root `j ∈ X`. -/
private lemma pv_multi_forest_fin_arm {H : SimpleGraph V} {X : Finset V} {par : V → Option V}
    (hpar : IsBFSForest H X par) {L : List V} (hL0 : L ≠ []) (hnd : L.Nodup)
    (hch : L.IsChain (fun a b => IsForestEdge par s(a, b)))
    {y j : V} (hjX : j ∈ X) (hhead : L.head? = some y) (hlast : L.getLast? = some j) :
    Rooted H X y ∧ treeRoot H X par y = j ∧ depth H X y = L.length - 1 ∧
      L = SCForest.N.fdArm par (depth H X y) y := by
  have hrevCh : L.reverse.IsChain (fun a b => IsForestEdge par s(a, b)) := by
    rw [List.isChain_reverse]
    exact hch.imp fun a b h => by rwa [Sym2.eq_swap]
  obtain ⟨hry, htry, hdy, hrev⟩ := pv_multi_forest_init_arm hpar (by simp [hL0])
    (List.nodup_reverse.2 hnd) hrevCh hjX (by rw [List.head?_reverse, hlast])
    (by rw [List.getLast?_reverse, hhead])
  exact ⟨hry, htry, by simpa using hdy, by have := congrArg List.reverse hrev; simpa using this⟩

/-- Data extracted from a multi-crossing ordered path `Γ ∈ opaths ord J i j` (`nChords ≥ 2`). -/
private structure MultiDecomp (V : Type*) where
  aIdx : ℕ
  bIdx : ℕ
  x : V
  x' : V
  y' : V
  y : V
  t : ℕ
  mid : List (Finset V × V)

/-- Full structural decomposition of any multi-crossing ordered path `Γ ∈ opaths ord J i j`. -/
private lemma pv_multi_opaths_decomp {H : SimpleGraph V} [DecidableRel H.Adj]
    {X Y' : Finset V} {par : V → Option V} {L : ℕ} {d : ℕ} {u : V → ℝ} {ω : Finset V}
    (hpar : IsBFSForest H X par) (hY'X : Y' ⊆ X)
    {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder H ord)
    {i j : V} (hiY' : i ∈ Y') (hjY' : j ∈ Y')
    (hiJ : i ∈ jSet H (extAct d X u) (crowdSet H X par L) ω)
    {Γ : List (Finset V × V)}
    (hΓ : Γ ∈ SCGen.opaths ord (jSet H (extAct d X u) (crowdSet H X par L) ω) i j)
    (h2 : 2 ≤ nChords H X par i Γ) :
    let J := jSet H (extAct d X u) (crowdSet H X par L) ω
    ∃ D : MultiDecomp V,
      D.aIdx < D.bIdx ∧ D.bIdx < Γ.length ∧ D.t = D.bIdx + 1 - D.aIdx ∧
      L + 3 ≤ D.t ∧ 1 ≤ D.t ∧ D.t ≤ Fintype.card V ∧
      (nChords H X par i Γ - 1) * (L + 2) ≤ D.t - 1 ∧
      (opVerts i Γ)[D.aIdx]? = some D.x ∧
      (opVerts i Γ)[D.aIdx + 1]? = some D.x' ∧
      (opVerts i Γ)[D.bIdx]? = some D.y' ∧
      (opVerts i Γ)[D.bIdx + 1]? = some D.y ∧
      (D.x, D.x') ∈ chordPairs H X par ∧ Usable H X par J Y' (D.x, D.x') ∧
      Crowded H X par D.t s(D.x, D.x') ∧
      (D.y, D.y') ∈ chordPairs H X par ∧ Usable H X par J Y' (D.y, D.y') ∧
      Crowded H X par D.t s(D.y, D.y') ∧
      D.aIdx = depth H X D.x ∧ treeRoot H X par D.x = i ∧
      (opVerts i Γ).take (D.aIdx + 1) = (SCForest.N.fdArm par (depth H X D.x) D.x).reverse ∧
      Γ.length - (D.bIdx + 1) = depth H X D.y ∧ treeRoot H X par D.y = j ∧
      (opVerts i Γ).drop (D.bIdx + 1) = SCForest.N.fdArm par (depth H X D.y) D.y ∧
      D.mid = (Γ.drop D.aIdx).take D.t ∧ D.mid.length = D.t ∧
      ((opVerts i Γ).take (D.aIdx + 1)).IsChain (fun u w => IsForestEdge par s(u, w)) ∧
      ((opVerts i Γ).drop (D.bIdx + 1)).IsChain (fun u w => IsForestEdge par s(u, w)) := by
  classical
  set J := jSet H (extAct d X u) (crowdSet H X par L) ω
  obtain ⟨hordΓ, hnd, hch, hlast, hmemJ, hsubΓ⟩ := pv_multi_opathsN_spec hord _ J i j Γ hiJ hΓ
  have hVlen : (opVerts i Γ).length = Γ.length + 1 := by simp [opVerts]
  -- Every vertex of `opVerts i Γ` is rooted (connected to `i ∈ X`).
  have hrooted : ∀ k (hk : k < (opVerts i Γ).length), Rooted H X (opVerts i Γ)[k] := by
    intro k hk
    induction k with
    | zero => exact ⟨i, hY'X hiY', Reachable.refl _⟩
    | succ k ih =>
      exact SCForest.N.fd_rooted_of_adj (ih (by omega))
        (List.isChain_iff_getElem.1 hch k (by omega)).symm
  -- Chord indices on `Γ`.
  set C := (range Γ.length).filter (fun k => ∃ hk : k < Γ.length,
    s((opVerts i Γ)[k]'(by omega), (opVerts i Γ)[k + 1]'(by omega)) ∈ chords H X par)
  have hCcard : 2 ≤ C.card := by rwa [pv_multi_nChords_eq_card] at h2
  have hCne : C.Nonempty := card_pos.1 (by omega)
  set a := C.min' hCne
  set b := C.max' hCne
  have haC : a ∈ C := min'_mem C hCne
  have hbC : b ∈ C := max'_mem C hCne
  have halt : a < Γ.length := mem_range.1 (mem_filter.1 haC).1
  have hblt : b < Γ.length := mem_range.1 (mem_filter.1 hbC).1
  have hab : a < b := by
    have hle : a ≤ b := min'_le C b hbC
    by_contra hge
    have heq : a = b := by omega
    have hsub : C ⊆ {a} := fun k hk => mem_singleton.2 (by
      have h1 := min'_le C k hk
      have h2 := le_max' C k hk
      omega)
    have := card_le_card hsub
    simp at this; omega
  set t := b + 1 - a
  set x := (opVerts i Γ)[a]'(by omega)
  set x' := (opVerts i Γ)[a + 1]'(by omega)
  set y' := (opVerts i Γ)[b]'(by omega)
  set y := (opVerts i Γ)[b + 1]'(by omega)
  have he_a : s(x, x') ∈ chords H X par := (mem_filter.1 haC).2.2
  have he_b : s(y', y) ∈ chords H X par := (mem_filter.1 hbC).2.2
  -- Walk along `opVerts i Γ` between indices `k₁ ≤ k₂`.
  have hwalk_op : ∀ k₁ k₂ (hk₂ : k₂ < (opVerts i Γ).length) (hle : k₁ ≤ k₂),
      ∃ p : H.Walk ((opVerts i Γ)[k₁]'(by omega)) (opVerts i Γ)[k₂], p.length = k₂ - k₁ := by
    intro k₁ k₂ hk₂ hle
    obtain ⟨s, hs⟩ : ∃ s, k₂ - k₁ = s := ⟨_, rfl⟩
    induction s generalizing k₂ with
    | zero =>
      have : k₁ = k₂ := by omega
      subst this; exact ⟨Walk.nil, by simp⟩
    | succ s ih =>
      obtain ⟨p, hp⟩ := ih (k₂ - 1) (by omega) (by omega) (by omega)
      have hadj : H.Adj ((opVerts i Γ)[k₂ - 1]'(by omega)) (opVerts i Γ)[k₂] := by
        have := List.isChain_iff_getElem.1 hch (k₂ - 1) (by omega)
        have heq : k₂ - 1 + 1 = k₂ := by omega
        simpa [heq] using this
      exact ⟨p.append (Walk.cons hadj Walk.nil), by simp [hp]; omega⟩
  -- Spacing between any two distinct chord indices `k₁ < k₂` in `C`: `k₁ + L + 2 ≤ k₂`!
  have hgap : ∀ k₁ ∈ C, ∀ k₂ ∈ C, k₁ < k₂ → k₁ + L + 2 ≤ k₂ := by
    intro k₁ hk₁ k₂ hk₂ hlt
    have hk1lt : k₁ < Γ.length := mem_range.1 (mem_filter.1 hk₁).1
    have hk2lt : k₂ < Γ.length := mem_range.1 (mem_filter.1 hk₂).1
    have hc1 : s((opVerts i Γ)[k₁]'(by omega), (opVerts i Γ)[k₁ + 1]'(by omega)) ∈ chords H X par :=
      (mem_filter.1 hk₁).2.2
    have hc2 : s((opVerts i Γ)[k₂]'(by omega), (opVerts i Γ)[k₂ + 1]'(by omega)) ∈ chords H X par :=
      (mem_filter.1 hk₂).2.2
    have hne_e : s((opVerts i Γ)[k₁]'(by omega), (opVerts i Γ)[k₁ + 1]'(by omega)) ≠
        s((opVerts i Γ)[k₂]'(by omega), (opVerts i Γ)[k₂ + 1]'(by omega)) := by
      intro heq
      rcases Sym2.eq_iff.1 heq with ⟨h1, _⟩ | ⟨h1, _⟩
      · have := (List.nodup_iff_injective_getElem.1 hnd)
          (a₁ := ⟨k₁, by omega⟩) (a₂ := ⟨k₂, by omega⟩) h1
        simp only [Fin.mk.injEq] at this; omega
      · have := (List.nodup_iff_injective_getElem.1 hnd)
          (a₁ := ⟨k₁, by omega⟩) (a₂ := ⟨k₂ + 1, by omega⟩) h1
        simp only [Fin.mk.injEq] at this; omega
    have hnotD : (opVerts i Γ)[k₁]'(by omega) ∉ crowdSet H X par L :=
      (mem_filter.1 (hmemJ _ (List.getElem_mem (by omega)))).2.1
    by_contra hclose
    have hleL : k₂ - (k₁ + 1) ≤ L := by omega
    obtain ⟨p, hp⟩ := hwalk_op (k₁ + 1) k₂ (by omega) (by omega)
    apply hnotD
    simp only [crowdSet, mem_filter, mem_univ, true_and]
    exact ⟨_, hc1, ⟨_, hc2, hne_e.symm, _, Sym2.mem_mk_right _ _, _, Sym2.mem_mk_left _ _, p,
      by omega⟩, Sym2.mem_mk_left _ _⟩
  -- Deduce `(C.card - 1) * (L + 2) ≤ b - a = t - 1` by disjoint intervals `[k, k + L + 2)` for `k ∈ C.erase b`!
  have hCbound : (C.card - 1) * (L + 2) ≤ t - 1 := by
    have hdisj : ((C.erase b : Finset ℕ) : Set ℕ).PairwiseDisjoint (fun k => Ico k (k + (L + 2))) := by
      intro k₁ hk₁ k₂ hk₂ hne
      simp only [Function.onFun, Finset.disjoint_left, mem_Ico]
      intro m hm₁ hm₂
      rcases lt_or_gt_of_ne hne with h | h
      · have := hgap k₁ (mem_of_mem_erase hk₁) k₂ (mem_of_mem_erase hk₂) h; omega
      · have := hgap k₂ (mem_of_mem_erase hk₂) k₁ (mem_of_mem_erase hk₁) h; omega
    have hsub : (C.erase b).biUnion (fun k => Ico k (k + (L + 2))) ⊆ Ico a b := by
      intro m hm
      obtain ⟨k, hk, hmk⟩ := mem_biUnion.1 hm
      have hkC := mem_of_mem_erase hk
      have hkne : k ≠ b := (mem_erase.1 hk).1
      have hka : a ≤ k := min'_le C k hkC
      have hkb : k < b := lt_of_le_of_ne (le_max' C k hkC) hkne
      have hg := hgap k hkC b hbC hkb
      rw [mem_Ico] at hmk ⊢
      omega
    have h1 := card_le_card hsub
    rw [card_biUnion hdisj, Nat.card_Ico] at h1
    have h2 : ∑ k ∈ C.erase b, (Ico k (k + (L + 2))).card = (C.card - 1) * (L + 2) := by
      simp only [Nat.card_Ico, Nat.add_sub_cancel_left, sum_const, card_erase_of_mem hbC, smul_eq_mul]
    omega
  have ht_ge : L + 3 ≤ t := by
    have := hgap a haC b hbC hab; omega
  have ht_le : t ≤ Fintype.card V := by
    have hcard := List.Nodup.length_le_card hnd
    omega
  -- Crowding of `s(x, x')` and `s(y', y)` at scale `t`:
  have hne_ab : s(x, x') ≠ s(y', y) := by
    intro heq
    rcases Sym2.eq_iff.1 heq with ⟨h1, _⟩ | ⟨h1, _⟩
    · have := (List.nodup_iff_injective_getElem.1 hnd) (a₁ := ⟨a, by omega⟩) (a₂ := ⟨b, by omega⟩) h1
      simp only [Fin.mk.injEq] at this; omega
    · have := (List.nodup_iff_injective_getElem.1 hnd) (a₁ := ⟨a, by omega⟩) (a₂ := ⟨b + 1, by omega⟩) h1
      simp only [Fin.mk.injEq] at this; omega
  obtain ⟨p_ab, hp_ab⟩ := hwalk_op (a + 1) b (by omega) (by omega)
  have hcr_a : Crowded H X par t s(x, x') :=
    ⟨s(y', y), he_b, hne_ab.symm, x', Sym2.mem_mk_right _ _, y', Sym2.mem_mk_left _ _, p_ab, by omega⟩
  have hcr_b : Crowded H X par t s(y, y') := by
    rw [Sym2.eq_swap]
    exact ⟨s(x, x'), he_a, hne_ab, y', Sym2.mem_mk_left _ _, x', Sym2.mem_mk_right _ _, p_ab.reverse,
      by simp [hp_ab]; omega⟩
  -- Non-chord edges before `a` and after `b` are forest edges.
  have hfe_edge : ∀ k (hk : k < Γ.length), k ∉ C →
      IsForestEdge par s((opVerts i Γ)[k]'(by omega), (opVerts i Γ)[k + 1]'(by omega)) := by
    intro k hk hnot
    by_contra hnf
    apply hnot
    refine mem_filter.2 ⟨mem_range.2 hk, hk, ?_⟩
    simp only [chords, IsChord, mem_filter, mem_univ, true_and]
    refine ⟨(SimpleGraph.mem_edgeSet H).2 (List.isChain_iff_getElem.1 hch k (by omega)), fun z hz => ?_, hnf⟩
    rcases Sym2.mem_iff.1 hz with rfl | rfl
    · exact hrooted k (by omega)
    · exact hrooted (k + 1) (by omega)
  have hfe_init : ∀ k (hk : k < a),
      IsForestEdge par s((opVerts i Γ)[k]'(by omega), (opVerts i Γ)[k + 1]'(by omega)) :=
    fun k hk => hfe_edge k (by omega) (fun h => by have := min'_le C k h; omega)
  have hfe_fin : ∀ k (hk : b + 1 ≤ k) (hk' : k < Γ.length),
      IsForestEdge par s((opVerts i Γ)[k]'(by omega), (opVerts i Γ)[k + 1]'(by omega)) :=
    fun k hk hk' => hfe_edge k hk' (fun h => by have := le_max' C k h; omega)
  -- Initial arm identification.
  set Linit := (opVerts i Γ).take (a + 1)
  have hLinit_len : Linit.length = a + 1 := by simp [Linit]; omega
  have hLinit_ch : Linit.IsChain (fun u w => IsForestEdge par s(u, w)) := by
    rw [List.isChain_iff_getElem]
    intro k hk
    rw [hLinit_len] at hk
    simpa [Linit] using hfe_init k (by omega)
  have hLinit_head : Linit.head? = some i := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
    simp [Linit, opVerts]
  have hLinit_last : Linit.getLast? = some x := by
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
    simp [Linit, hLinit_len, x]
  obtain ⟨-, htrx, hdx, hinit_eq⟩ := pv_multi_forest_init_arm hpar
    (by intro h; have h0 := congrArg List.length h; change Linit.length = 0 at h0; omega)
    (hnd.sublist (List.take_sublist _ _)) hLinit_ch (hY'X hiY') hLinit_head hLinit_last
  rw [hLinit_len, Nat.add_sub_cancel] at hdx
  -- Final arm identification.
  set Lfin := (opVerts i Γ).drop (b + 1)
  have hLfin_len : Lfin.length = Γ.length - b := by simp [Lfin, hVlen]
  have hLfin_ch : Lfin.IsChain (fun u w => IsForestEdge par s(u, w)) := by
    rw [List.isChain_iff_getElem]
    intro k hk
    rw [hLfin_len] at hk
    have h1 := hfe_fin (b + 1 + k) (by omega) (by omega)
    simpa [Lfin, Nat.add_assoc] using h1
  have hLfin_head : Lfin.head? = some y := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
    simp [Lfin, y]
  have hLfin_last : Lfin.getLast? = some j := by
    rw [List.getLast?_drop, if_neg (by omega), hlast]
  obtain ⟨-, htry, hdy, hfin_eq⟩ := pv_multi_forest_fin_arm hpar
    (by intro h; have h0 := congrArg List.length h; change Lfin.length = 0 at h0; omega)
    (hnd.sublist (List.drop_sublist _ _)) hLfin_ch (hY'X hjY') hLfin_head hLfin_last
  have hdy' : Γ.length - (b + 1) = depth H X y := by
    change depth H X y = Lfin.length - 1 at hdy; omega
  -- Usability of `(x, x')` and `(y, y')`.
  have hus_x : Usable H X par J Y' (x, x') := by
    refine ⟨hmemJ x (List.getElem_mem _), hmemJ x' (List.getElem_mem _), ?_, htrx.symm ▸ hiY'⟩
    rw [← pv_multi_fdArm_toFinset]
    intro v hv
    rw [List.mem_toFinset, ← List.mem_reverse, ← hinit_eq] at hv
    exact hmemJ v (List.mem_of_mem_take hv)
  have hus_y : Usable H X par J Y' (y, y') := by
    refine ⟨hmemJ y (List.getElem_mem _), hmemJ y' (List.getElem_mem _), ?_, htry.symm ▸ hjY'⟩
    rw [← pv_multi_fdArm_toFinset]
    intro v hv
    rw [List.mem_toFinset, ← hfin_eq] at hv
    exact hmemJ v (List.mem_of_mem_drop hv)
  refine ⟨⟨a, b, x, x', y', y, t, (Γ.drop a).take t⟩, hab, hblt, rfl, ht_ge, by dsimp only [t]; omega, ht_le, ?_,
    List.getElem?_eq_getElem (by dsimp only; omega),
    List.getElem?_eq_getElem (by dsimp only; omega),
    List.getElem?_eq_getElem (by dsimp only; omega),
    List.getElem?_eq_getElem (by dsimp only; omega),
    mem_filter.2 ⟨mem_univ _, he_a⟩, hus_x, hcr_a,
    mem_filter.2 ⟨mem_univ _, by rwa [Sym2.eq_swap]⟩, hus_y, hcr_b,
    hdx.symm, htrx, hinit_eq, hdy', htry, hfin_eq, rfl,
    by dsimp only; rw [List.length_take, List.length_drop]; omega, hLinit_ch, hLfin_ch⟩
  rwa [pv_multi_nChords_eq_card]

end opaths_decomp

/-! ## Section 4: (S12) via MVT midpoint row-frame, `SCAng.superMean_le`, and `SCAng.psh_hc` -/

section s12

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Setting activities to `0` on `D` equals deleting `D` from the partition function. -/
private lemma pv_multi_Zf_zero_set {H : SimpleGraph V} [DecidableRel H.Adj]
    (b : V → ℝ) (R D : Finset V) :
    SCGen.Zf H (fun w => if w ∈ D then 0 else b w) R = SCGen.Zf H b (R \ D) := by
  unfold SCGen.Zf
  rw [← sum_subset (s₁ := indepSets H (R \ D)) (s₂ := indepSets H R)]
  · refine sum_congr rfl fun I hI => prod_congr rfl fun w hw => ?_
    have hw' := (SCGen.op_mem_indepSets.1 hI).1 hw
    dsimp only; rw [if_neg (mem_sdiff.1 hw').2]
  · intro I hI
    rw [SCGen.op_mem_indepSets] at hI ⊢
    exact ⟨hI.1.trans sdiff_subset, hI.2⟩
  · intro I hI hnot
    rw [SCGen.op_mem_indepSets] at hI
    have hex : ∃ w ∈ I, w ∈ D := by
      by_contra h
      push Not at h
      apply hnot
      rw [SCGen.op_mem_indepSets]
      exact ⟨fun w hw => mem_sdiff.2 ⟨hI.1 hw, h w hw⟩, hI.2⟩
    obtain ⟨w, hwI, hwD⟩ := hex
    exact prod_eq_zero hwI (if_pos hwD)

/-- Setting activities to `0` on `D` equals deleting `D` from `occf` (for `v ∉ D`). -/
private lemma pv_multi_occf_zero_set {H : SimpleGraph V} [DecidableRel H.Adj]
    (b : V → ℝ) (R D : Finset V) {v : V} (_hvD : v ∉ D) :
    SCGen.occf H (fun w => if w ∈ D then 0 else b w) R v = SCGen.occf H b (R \ D) v := by
  unfold SCGen.occf
  rw [pv_multi_Zf_zero_set]
  congr 1
  rw [← sum_subset (s₁ := (indepSets H (R \ D)).filter (fun I => v ∈ I))
      (s₂ := (indepSets H R).filter (fun I => v ∈ I))]
  · refine sum_congr rfl fun I hI => prod_congr rfl fun w hw => ?_
    have hw' := (SCGen.op_mem_indepSets.1 (mem_filter.1 hI).1).1 hw
    dsimp only; rw [if_neg (mem_sdiff.1 hw').2]
  · intro I hI
    rw [mem_filter, SCGen.op_mem_indepSets] at hI ⊢
    exact ⟨⟨hI.1.1.trans sdiff_subset, hI.1.2⟩, hI.2⟩
  · intro I hI hnot
    rw [mem_filter, SCGen.op_mem_indepSets] at hI
    have hex : ∃ w ∈ I, w ∈ D := by
      by_contra h
      push Not at h
      apply hnot
      rw [mem_filter, SCGen.op_mem_indepSets]
      exact ⟨⟨fun w hw => mem_sdiff.2 ⟨hI.1.1 hw, h w hw⟩, hI.1.2⟩, hI.2⟩
    obtain ⟨w, hwI, hwD⟩ := hex
    exact prod_eq_zero hwI (if_pos hwD)

/-- `tanh(am_A0 d)^2 = pv_multi_pbar d = 1 - 1 / (1 + lamc d)`. -/
private lemma pv_multi_tanh_A0_sq {d : ℕ} (hd : 2 ≤ d) :
    Real.tanh (am_A0 d) ^ 2 = pv_multi_pbar d := by
  have hl := lamc_pos hd
  have h1 : 1 / (1 + lamc d) = 1 - Real.tanh (am_A0 d) ^ 2 := by
    have hA : am_A0 d = am_ang (1 / (1 + lamc d)) := by
      unfold am_A0 am_ang
      congr 2
      field_simp
      ring
    rw [hA]
    exact cs_v_eq (by positivity) (by rw [div_le_one (by linarith)]; linarith)
  unfold pv_multi_pbar
  linarith

/-- **Single-row MVT bound for `angF`**: for any `lam ∈ [0, lamc d]` and `z₁, z₂ ∈ [0, am_A0 d]^d`,
there is a midpoint occupancy vector `p ∈ [0, pv_multi_pbar d]^d` such that
`|angF lam z₁ - angF lam z₂| ≤ ∑_k d⁻¹ * infW d lam 0 p k * |z₁ k - z₂ k|`. -/
private lemma pv_multi_angF_mvt {d : ℕ} (hd : 2 ≤ d) {lam : ℝ} (hl0 : 0 ≤ lam)
    (hl1 : lam ≤ lamc d) (z₁ z₂ : Fin d → ℝ)
    (hz₁ : ∀ k, 0 ≤ z₁ k ∧ z₁ k ≤ am_A0 d) (hz₂ : ∀ k, 0 ≤ z₂ k ∧ z₂ k ≤ am_A0 d) :
    ∃ p : Fin d → ℝ, (∀ k, 0 ≤ p k ∧ p k ≤ pv_multi_pbar d) ∧
      |CriticalCounting.angF lam z₁ - CriticalCounting.angF lam z₂| ≤
        ∑ k : Fin d, (d : ℝ)⁻¹ * SCAng.infW d lam 0 p k * |z₁ k - z₂ k| := by
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  rcases hl0.eq_or_lt with rfl | hlpos
  · refine ⟨fun _ => 0, fun _ => ⟨le_rfl, (pv_multi_pbar_mem hd).1⟩, ?_⟩
    have h0 : ∀ z : Fin d → ℝ, CriticalCounting.angF 0 z = 0 := fun z => by
      simp [CriticalCounting.angF]
    rw [h0, h0, sub_self, abs_zero]
    exact sum_nonneg fun k _ =>
      mul_nonneg (mul_nonneg (by positivity) (SCAng.infW_nonneg _ _ _ _ _)) (abs_nonneg _)
  · let δ : Fin d → ℝ := fun k => z₁ k - z₂ k
    let g : ℝ → ℝ := fun t => CriticalCounting.angF lam (fun k => z₂ k + t * δ k)
    let g' : ℝ → ℝ := fun t =>
      (Real.sqrt (1 + (Real.sqrt lam * ∏ k, (Real.cosh (z₂ k + t * δ k))⁻¹) ^ 2))⁻¹ *
        (Real.sqrt lam * ((∏ k, (Real.cosh (z₂ k + t * δ k))⁻¹) *
          -∑ k, Real.tanh (z₂ k + t * δ k) * δ k))
    have hder : ∀ t : ℝ, HasDerivAt g (g' t) t := fun t =>
      CriticalCounting.hasDerivAt_angF_line lam z₂ δ t
    have hcont : ContinuousOn g (Set.Icc 0 1) := fun t _ =>
      (hder t).continuousAt.continuousWithinAt
    obtain ⟨θ, hθ, hslope⟩ := exists_hasDerivAt_eq_slope g g' (by norm_num : (0 : ℝ) < 1)
      hcont (fun t _ => hder t)
    have hg1 : g 1 = CriticalCounting.angF lam z₁ := by
      simp only [g, δ, one_mul]; congr 1; funext k; ring
    have hg0 : g 0 = CriticalCounting.angF lam z₂ := by simp [g]
    rw [sub_zero, div_one, hg1, hg0] at hslope
    let zθ : Fin d → ℝ := fun k => z₂ k + θ * δ k
    let p : Fin d → ℝ := fun k => Real.tanh (zθ k) ^ 2
    have hzθ : ∀ k, 0 ≤ zθ k ∧ zθ k ≤ am_A0 d := fun k => by
      have hθ0 : 0 ≤ θ := hθ.1.le
      have hθ1 : θ ≤ 1 := hθ.2.le
      have hlin : zθ k = (1 - θ) * z₂ k + θ * z₁ k := by simp only [zθ, δ]; ring
      rw [hlin]
      exact ⟨add_nonneg (mul_nonneg (by linarith) (hz₂ k).1) (mul_nonneg hθ0 (hz₁ k).1),
        by nlinarith [(hz₁ k).2, (hz₂ k).2]⟩
    have hp_mem : ∀ k, 0 ≤ p k ∧ p k ≤ pv_multi_pbar d := fun k => by
      refine ⟨sq_nonneg _, ?_⟩
      rw [← pv_multi_tanh_A0_sq hd]
      have ht0 : 0 ≤ Real.tanh (zθ k) := cs_tanh_nonneg (hzθ k).1
      have htA : Real.tanh (zθ k) ≤ Real.tanh (am_A0 d) := by
        have hmono : Monotone Real.tanh := by
          intro a b hab
          rcases hab.eq_or_lt with rfl | hlt
          · exact le_rfl
          · have hc : Continuous Real.tanh :=
              continuous_iff_continuousAt.2 fun x => (am_hasDerivAt_tanh x).continuousAt
            obtain ⟨c, _, hc'⟩ := exists_hasDerivAt_eq_slope Real.tanh
              (fun x => 1 / Real.cosh x ^ 2) hlt hc.continuousOn (fun x _ => am_hasDerivAt_tanh x)
            have hpos : 0 < 1 / Real.cosh c ^ 2 := by have := Real.cosh_pos c; positivity
            rw [eq_div_iff (by linarith : b - a ≠ 0)] at hc'
            nlinarith
        exact hmono (hzθ k).2
      exact pow_le_pow_left₀ ht0 htA 2
    -- Relate the derivative prefactor to `√(parentOcc lam p)`.
    set P : ℝ := ∏ k, (Real.cosh (zθ k))⁻¹
    have hPpos : 0 < P := prod_pos fun k _ => inv_pos.2 (Real.cosh_pos _)
    have h1mp : ∀ k, 1 - p k = (Real.cosh (zθ k))⁻¹ ^ 2 := fun k => by
      have hc := Real.cosh_pos (zθ k)
      have hsq := Real.cosh_sq_sub_sinh_sq (zθ k)
      simp only [p, Real.tanh_eq_sinh_div_cosh]
      field_simp [hc.ne']
      linarith
    have hU : ∏ k, (1 - p k)⁻¹ = P⁻¹ ^ 2 := by
      have he : ∀ k, (1 - p k)⁻¹ = Real.cosh (zθ k) ^ 2 := fun k => by
        rw [h1mp k, inv_pow, inv_inv]
      simp_rw [he, prod_pow, P, prod_inv_distrib, inv_inv]
    set S : ℝ := Real.sqrt lam * P
    have hSpos : 0 < S := mul_pos (Real.sqrt_pos.2 hlpos) hPpos
    have hpar_eq : parentOcc lam p = S ^ 2 / (1 + S ^ 2) := by
      unfold parentOcc
      rw [hU]
      have hS2 : S ^ 2 = lam * P ^ 2 := by rw [mul_pow, Real.sq_sqrt hl0]
      rw [hS2]
      field_simp [hPpos.ne']
    have hpref : (Real.sqrt (1 + S ^ 2))⁻¹ * S = Real.sqrt (parentOcc lam p) := by
      rw [hpar_eq, Real.sqrt_div (sq_nonneg S), Real.sqrt_sq hSpos.le, div_eq_inv_mul, mul_comm]
    refine ⟨p, hp_mem, ?_⟩
    rw [← hslope]
    have hg'_eq : g' θ = -((Real.sqrt (1 + S ^ 2))⁻¹ * S * ∑ k, Real.tanh (zθ k) * δ k) := by
      simp only [g', S, P, zθ]; ring
    rw [hg'_eq, abs_neg, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (Real.sqrt (1 + S ^ 2))⁻¹ * S),
      hpref]
    calc Real.sqrt (parentOcc lam p) * |∑ k, Real.tanh (zθ k) * δ k|
        ≤ Real.sqrt (parentOcc lam p) * ∑ k, |Real.tanh (zθ k) * δ k| :=
          mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (Real.sqrt_nonneg _)
      _ = ∑ k, Real.sqrt (parentOcc lam p) * (Real.sqrt (p k) * |z₁ k - z₂ k|) := by
          rw [mul_sum]
          refine sum_congr rfl fun k _ => ?_
          rw [abs_mul, abs_of_nonneg (cs_tanh_nonneg (hzθ k).1),
            Real.sqrt_sq (cs_tanh_nonneg (hzθ k).1)]
      _ = ∑ k, (d : ℝ)⁻¹ * SCAng.infW d lam 0 p k * |z₁ k - z₂ k| := by
          refine sum_congr rfl fun k _ => ?_
          unfold SCAng.infW SCAng.angW
          simp only [mul_zero, Real.exp_zero, mul_one, neg_zero]
          rw [← mul_assoc, ← Real.sqrt_mul (SCAng.parentOcc_nonneg hl0
            fun j => lt_of_le_of_lt (hp_mem j).2 (pv_multi_pbar_mem hd).2)]
          field_simp [hdpos.ne']

/-- Length bound on `opState`: reaching `(R', w)` at depth `σ.length` drops `|R'|` by at least `σ.length`. -/
private lemma pv_multi_opState_card {H : SimpleGraph V} [DecidableRel H.Adj]
    {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder H ord) {d : ℕ} :
    ∀ (σ : List (Fin d)) (p q : Finset V × V), p.2 ∈ p.1 →
      SCGen.opState ord p σ = some q → q.1.card + σ.length ≤ p.1.card := by
  intro σ
  induction σ with
  | nil =>
    intro p q _ h
    simp only [SCGen.opState, Option.some.injEq] at h
    subst h; simp
  | cons k σ ih =>
    intro p q hp h
    simp only [SCGen.opState] at h
    cases hk : (SCGen.kids (p.1.erase p.2) (ord p.1 p.2))[(k : ℕ)]? with
    | none => rw [hk] at h; simp at h
    | some p' =>
      rw [hk] at h
      have hmem : p' ∈ SCGen.kids (p.1.erase p.2) (ord p.1 p.2) := List.mem_of_getElem? hk
      have hroot : p'.2 ∈ p'.1 := SCGen.kids_root_mem (fun x hx => by
          have := ((hord p.1 p.2).2 x).1 hx
          exact mem_erase.2 ⟨this.2.1, this.1⟩) (hord p.1 p.2).1 hmem
      have hsub : p'.1 ⊆ p.1.erase p.2 := (SCGen.mem_kids hmem).1
      have hc1 : p'.1.card ≤ p.1.card - 1 := by
        have := card_le_card hsub
        rwa [card_erase_of_mem hp] at this
      have hc2 := ih p' q hroot h
      have hppos : 1 ≤ p.1.card := card_pos.2 ⟨p.2, hp⟩
      simp only [List.length_cons]
      omega

/-- Every live `opState` word has length strictly less than `R0.card`. -/
private lemma pv_multi_opState_none_of_ge {H : SimpleGraph V} [DecidableRel H.Adj]
    {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder H ord) {d : ℕ}
    {R0 : Finset V} {v0 : V} (hv0 : v0 ∈ R0) {γ : List (Fin d)} (hge : R0.card ≤ γ.length) :
    SCGen.opState ord (R0, v0) γ = none := by
  cases h : SCGen.opState ord (R0, v0) γ with
  | none => rfl
  | some q =>
    exfalso
    have hinv := SCGen.opState_inv hord γ (R0, v0) q hv0 h
    have hcard := pv_multi_opState_card hord γ (R0, v0) q hv0 h
    dsimp only at hcard
    have hqpos : 1 ≤ q.1.card := card_pos.2 ⟨q.2, hinv.1⟩
    omega

/-- Predicate: `σ` is a first hit of `D` in `opState ord (R0, v0)`. -/
private def pv_multi_IsFirstHit (ord : Finset V → V → List V) (R0 : Finset V) (v0 : V)
    (D : Finset V) {d : ℕ} (σ : List (Fin d)) : Prop :=
  (∃ q, SCGen.opState ord (R0, v0) σ = some q ∧ q.2 ∈ D) ∧
  ∀ k < σ.length, ∀ q, SCGen.opState ord (R0, v0) (σ.take k) = some q → q.2 ∉ D

/-- The finite prefix-free set of first hits of `D` in `opState ord (R0, v0)`. -/
private def pv_multi_hitSet (ord : Finset V → V → List V) (R0 : Finset V) (v0 : V)
    (D : Finset V) (d : ℕ) : Finset (List (Fin d)) :=
  haveI := Classical.decPred (pv_multi_IsFirstHit ord R0 v0 D (d := d))
  ((range (R0.card + 1)).biUnion
    (fun n => (univ : Finset (Fin n → Fin d)).image List.ofFn)).filter
    (pv_multi_IsFirstHit ord R0 v0 D)

private lemma pv_multi_mem_hitSet {H : SimpleGraph V} [DecidableRel H.Adj]
    {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder H ord) {d : ℕ}
    {R0 : Finset V} {v0 : V} (hv0 : v0 ∈ R0) (D : Finset V) (σ : List (Fin d)) :
    σ ∈ pv_multi_hitSet ord R0 v0 D d ↔ pv_multi_IsFirstHit ord R0 v0 D σ := by
  classical
  unfold pv_multi_hitSet
  rw [mem_filter]
  constructor
  · exact And.right
  · intro h
    refine ⟨?_, h⟩
    obtain ⟨q, hq, _⟩ := h.1
    have hlt : σ.length < R0.card := by
      by_contra hge
      rw [pv_multi_opState_none_of_ge hord hv0 (not_lt.1 hge)] at hq
      exact absurd hq (by simp)
    refine mem_biUnion.2 ⟨σ.length, mem_range.2 (by omega), mem_image.2 ⟨fun i => σ[i], mem_univ _, ?_⟩⟩
    exact List.ofFn_getElem

private lemma pv_multi_hitSet_prefixFree {H : SimpleGraph V} [DecidableRel H.Adj]
    {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder H ord) {d : ℕ}
    {R0 : Finset V} {v0 : V} (hv0 : v0 ∈ R0) (D : Finset V) :
    SCAng.PrefixFree (pv_multi_hitSet ord R0 v0 D d) := by
  intro a ha b hb hab
  have ha' := (pv_multi_mem_hitSet hord hv0 D a).1 ha
  have hb' := (pv_multi_mem_hitSet hord hv0 D b).1 hb
  obtain ⟨q, hq, hqD⟩ := ha'.1
  by_contra hne
  have hlt : a.length < b.length := lt_of_le_of_ne hab.length_le fun hlen =>
    hne (hab.eq_of_length hlen)
  have htake : b.take a.length = a := by
    obtain ⟨t, rfl⟩ := hab
    simp
  have := hb'.2 a.length hlt q (by rw [htake]; exact hq)
  exact this hqD

/-- Vertex list traced by a live `opState` word `σ` starting at `(R0, v0)`. -/
private def pv_multi_opStateVerts (ord : Finset V → V → List V) {d : ℕ} :
    Finset V × V → List (Fin d) → List V
  | p, [] => [p.2]
  | p, k :: σ =>
      match (SCGen.kids (p.1.erase p.2) (ord p.1 p.2))[(k : ℕ)]? with
      | some p' => p.2 :: pv_multi_opStateVerts ord p' σ
      | none => [p.2]

private lemma pv_multi_opStateVerts_spec {H : SimpleGraph V} [DecidableRel H.Adj]
    {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder H ord) {d : ℕ} :
    ∀ (σ : List (Fin d)) (p q : Finset V × V), p.2 ∈ p.1 →
      SCGen.opState ord p σ = some q →
      let L := pv_multi_opStateVerts ord p σ
      L.length = σ.length + 1 ∧ L.head? = some p.2 ∧ L.getLast? = some q.2 ∧
      L.Nodup ∧ L.IsChain H.Adj ∧ (∀ v ∈ L, v ∈ p.1) := by
  intro σ
  induction σ with
  | nil =>
    intro p q hp h
    simp only [SCGen.opState, Option.some.injEq] at h
    subst h
    refine ⟨rfl, rfl, rfl, List.nodup_singleton _, List.isChain_singleton _, ?_⟩
    intro v hv; simp [pv_multi_opStateVerts] at hv; exact hv ▸ hp
  | cons k σ ih =>
    intro p q hp h
    simp only [SCGen.opState] at h
    cases hk : (SCGen.kids (p.1.erase p.2) (ord p.1 p.2))[(k : ℕ)]? with
    | none => rw [hk] at h; simp at h
    | some p' =>
      rw [hk] at h
      have hmem : p' ∈ SCGen.kids (p.1.erase p.2) (ord p.1 p.2) := List.mem_of_getElem? hk
      have hsub : p'.1 ⊆ p.1.erase p.2 := (SCGen.mem_kids hmem).1
      have hadj : H.Adj p.2 p'.2 := (((hord p.1 p.2).2 p'.2).1 (SCGen.mem_kids hmem).2).2.2
      have hroot : p'.2 ∈ p'.1 := SCGen.kids_root_mem (fun x hx => by
          have := ((hord p.1 p.2).2 x).1 hx
          exact mem_erase.2 ⟨this.2.1, this.1⟩) (hord p.1 p.2).1 hmem
      obtain ⟨hlen, hhead, hlast, hnd, hch, hmem'⟩ := ih p' q hroot h
      have hL : pv_multi_opStateVerts ord p (k :: σ) = p.2 :: pv_multi_opStateVerts ord p' σ := by
        simp [pv_multi_opStateVerts, hk]
      have hnot : p.2 ∉ pv_multi_opStateVerts ord p' σ := fun hm =>
        (notMem_erase p.2 p.1) (hsub (hmem' p.2 hm))
      obtain ⟨r, hr⟩ : ∃ r, pv_multi_opStateVerts ord p' σ = p'.2 :: r := by
        cases hm : pv_multi_opStateVerts ord p' σ with
        | nil => rw [hm] at hhead; simp at hhead
        | cons a r => rw [hm] at hhead; simp at hhead; exact ⟨r, by rw [hhead]⟩
      refine ⟨by rw [hL]; simp [hlen], by rw [hL]; rfl, ?_, ?_, ?_, ?_⟩
      · rw [hL, hr, List.getLast?_cons_cons, ← hr]; exact hlast
      · rw [hL]; exact List.nodup_cons.2 ⟨hnot, hnd⟩
      · rw [hL, hr]; exact List.isChain_cons_cons.2 ⟨hadj, hr ▸ hch⟩
      · intro v hv
        rw [hL, List.mem_cons] at hv
        rcases hv with rfl | hv
        · exact hp
        · exact mem_of_mem_erase (hsub (hmem' v hv))

/-- Injectivity of `pv_multi_opStateVerts` on live words starting at `(R0, v0)`. -/
private lemma pv_multi_opStateVerts_inj {H : SimpleGraph V} [DecidableRel H.Adj]
    {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder H ord) {d : ℕ} :
    ∀ (σ₁ σ₂ : List (Fin d)) (p : Finset V × V),
      (SCGen.opState ord p σ₁).isSome → (SCGen.opState ord p σ₂).isSome →
      pv_multi_opStateVerts ord p σ₁ = pv_multi_opStateVerts ord p σ₂ → σ₁ = σ₂ := by
  intro σ₁
  induction σ₁ with
  | nil =>
    intro σ₂ p _ h2 heq
    cases σ₂ with
    | nil => rfl
    | cons k₂ σ₂ =>
      simp only [SCGen.opState] at h2
      cases hk₂ : (SCGen.kids (p.1.erase p.2) (ord p.1 p.2))[(k₂ : ℕ)]? with
      | none => rw [hk₂] at h2; simp at h2
      | some p₂ =>
        rw [hk₂] at h2
        have hL2 : pv_multi_opStateVerts ord p (k₂ :: σ₂) = p.2 :: pv_multi_opStateVerts ord p₂ σ₂ := by
          simp [pv_multi_opStateVerts, hk₂]
        rw [hL2] at heq
        simp only [pv_multi_opStateVerts, List.cons.injEq] at heq
        cases σ₂ with
        | nil => simp [pv_multi_opStateVerts] at heq
        | cons _ _ =>
          unfold pv_multi_opStateVerts at heq
          split at heq <;> simp at heq
  | cons k₁ σ₁ ih =>
    intro σ₂ p h1 h2 heq
    simp only [SCGen.opState] at h1
    cases hk₁ : (SCGen.kids (p.1.erase p.2) (ord p.1 p.2))[(k₁ : ℕ)]? with
    | none => rw [hk₁] at h1; simp at h1
    | some p₁ =>
      rw [hk₁] at h1
      cases σ₂ with
      | nil =>
        have hL1 : pv_multi_opStateVerts ord p (k₁ :: σ₁) = p.2 :: pv_multi_opStateVerts ord p₁ σ₁ := by
          simp [pv_multi_opStateVerts, hk₁]
        rw [hL1] at heq
        simp only [pv_multi_opStateVerts, List.cons.injEq] at heq
        cases σ₁ with
        | nil => simp [pv_multi_opStateVerts] at heq
        | cons _ _ =>
          unfold pv_multi_opStateVerts at heq
          split at heq <;> simp at heq
      | cons k₂ σ₂ =>
        simp only [SCGen.opState] at h2
        cases hk₂ : (SCGen.kids (p.1.erase p.2) (ord p.1 p.2))[(k₂ : ℕ)]? with
        | none => rw [hk₂] at h2; simp at h2
        | some p₂ =>
          rw [hk₂] at h2
          have hL1 : pv_multi_opStateVerts ord p (k₁ :: σ₁) = p.2 :: pv_multi_opStateVerts ord p₁ σ₁ := by
            simp [pv_multi_opStateVerts, hk₁]
          have hL2 : pv_multi_opStateVerts ord p (k₂ :: σ₂) = p.2 :: pv_multi_opStateVerts ord p₂ σ₂ := by
            simp [pv_multi_opStateVerts, hk₂]
          rw [hL1, hL2] at heq
          have htail : pv_multi_opStateVerts ord p₁ σ₁ = pv_multi_opStateVerts ord p₂ σ₂ :=
            (List.cons.inj heq).2
          have hhead1 : (pv_multi_opStateVerts ord p₁ σ₁).head? = some p₁.2 := by
            cases σ₁ with
            | nil => rfl
            | cons _ _ => unfold pv_multi_opStateVerts; split <;> rfl
          have hhead2 : (pv_multi_opStateVerts ord p₂ σ₂).head? = some p₂.2 := by
            cases σ₂ with
            | nil => rfl
            | cons _ _ => unfold pv_multi_opStateVerts; split <;> rfl
          have hsnd : p₁.2 = p₂.2 := Option.some.inj (hhead1.symm.trans (htail ▸ hhead2))
          -- Use `(ord p.1 p.2).Nodup` to get `k₁ = k₂`!
          have hlen1 : (k₁ : ℕ) < (ord p.1 p.2).length := by
            rw [← SCGen.length_kids (p.1.erase p.2)]; exact (List.getElem?_eq_some_iff.1 hk₁).1
          have hlen2 : (k₂ : ℕ) < (ord p.1 p.2).length := by
            rw [← SCGen.length_kids (p.1.erase p.2)]; exact (List.getElem?_eq_some_iff.1 hk₂).1
          have helem1 : (ord p.1 p.2)[(k₁ : ℕ)]'hlen1 = p₁.2 := by
            have := congrArg (Option.map Prod.snd) hk₁
            rw [← List.getElem?_map, pv_multi_kids_map_snd, List.getElem?_eq_getElem hlen1] at this
            exact Option.some.inj this
          have helem2 : (ord p.1 p.2)[(k₂ : ℕ)]'hlen2 = p₂.2 := by
            have := congrArg (Option.map Prod.snd) hk₂
            rw [← List.getElem?_map, pv_multi_kids_map_snd, List.getElem?_eq_getElem hlen2] at this
            exact Option.some.inj this
          have hkeq : k₁ = k₂ := Fin.ext (by
            have := (List.nodup_iff_injective_getElem.1 (hord p.1 p.2).1)
              (a₁ := ⟨k₁, hlen1⟩) (a₂ := ⟨k₂, hlen2⟩) (helem1.trans (hsnd.trans helem2.symm))
            simpa using this)
          subst hkeq
          rw [hk₁] at hk₂
          obtain rfl := Option.some.inj hk₂
          exact congrArg (k₁ :: ·) (ih σ₂ p₁ h1 h2 htail)

/-- Every `Nodup` `G`-chain is a non-backtracking walk `IsNBW G`, hence lies in `SCGen.nbw G`. -/
private lemma pv_multi_nodup_chain_isNBW {G : SimpleGraph V} [DecidableRel G.Adj] :
    ∀ L : List V, L ≠ [] → L.Nodup → L.IsChain G.Adj → IntersectionBound.IsNBW G L
  | [], h, _, _ => absurd rfl h
  | [_], _, _, _ => trivial
  | [a, b], _, _, hch => (List.isChain_cons_cons.1 hch).1
  | a :: b :: c :: rest, _, hnd, hch => by
    have hch1 := List.isChain_cons_cons.1 hch
    have hnd1 := List.nodup_cons.1 hnd
    have hac : a ≠ c := fun h => hnd1.1 (by simp [h])
    exact ⟨hch1.1, hac, pv_multi_nodup_chain_isNBW (b :: c :: rest) (by simp) hnd1.2 hch1.2⟩

private lemma pv_multi_mem_nbw {G : SimpleGraph V} [DecidableRel G.Adj] {L : List V} {l : ℕ}
    (hlen : L.length = l + 1) (hnbw : IntersectionBound.IsNBW G L) : L ∈ SCGen.nbw G l := by
  classical
  unfold SCGen.nbw
  refine mem_filter.2 ⟨mem_image.2 ⟨fun i : Fin (l + 1) => L[i.1]'(by omega), mem_univ _, ?_⟩, hnbw⟩
  refine List.ext_getElem (by simp [hlen]) fun k hk1 hk2 => ?_
  rw [List.getElem_ofFn]

/-- **(S12)** (`sparse.md:166`): for any `R0 ⊆ J`, `v0 ∈ R0` with `(ord R0 v0).length ≤ d`, and
any `D ⊆ R0` with `v0 ∉ D`, the angle difference `|am_ang(vac(R0, v0)) - am_ang(vac(R0 \ D, v0))|`
is bounded by `am_A0 d` times the sum over any partition `S = S₁ ∪ S₂` of the first-hit set `S`
of `(∑_{σ ∈ S_r} d^{-|σ|})^{1 - 1/p_*}`, where `p_* = 2 + 2s > 2` comes from `SCAng.psh_hc`. -/
private lemma pv_multi_s12 {d : ℕ} (hd : 2 ≤ d) :
    ∃ pstar : ℝ, 2 < pstar ∧
    ∀ {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj],
      (∀ v, H.degree v ≤ d + 1) →
      ∀ (b : V → ℝ), (∀ v, 0 ≤ b v) → (∀ v, b v ≤ lamc d) →
      ∀ (ord : Finset V → V → List V), SCGen.IsSlotOrder H ord →
      ∀ (R0 D : Finset V) (v0 : V), v0 ∈ R0 → v0 ∉ D → (ord R0 v0).length ≤ d →
      ∀ (P : List (Fin d) → Prop) [DecidablePred P],
        let S := pv_multi_hitSet ord R0 v0 D d
        |am_ang (1 - SCGen.occf H b R0 v0) - am_ang (1 - SCGen.occf H b (R0 \ D) v0)| ≤
          am_A0 d *
            ((∑ σ ∈ S.filter P, ((d : ℝ)⁻¹) ^ σ.length) ^ (1 - pstar⁻¹) +
             (∑ σ ∈ S.filter (fun σ => ¬ P σ), ((d : ℝ)⁻¹) ^ σ.length) ^ (1 - pstar⁻¹)) := by
  obtain ⟨s, hs, hpsh⟩ := SCAng.psh_hc hd (pv_multi_pbar_mem hd).1 (pv_multi_pbar_mem hd).2
  refine ⟨2 + 2 * s, by linarith, ?_⟩
  intro V _ _ H _ hdeg b hb0 hb1 ord hord R0 D v0 hv0 hv0D hroot P _
  classical
  set b₂ : V → ℝ := fun w => if w ∈ D then 0 else b w
  have hb₂0 : ∀ v, 0 ≤ b₂ v := fun v => by simp only [b₂]; split_ifs; exacts [le_rfl, hb0 v]
  have hb₂1 : ∀ v, b₂ v ≤ lamc d := fun v => by
    simp only [b₂]; split_ifs; exacts [(lamc_pos hd).le, hb1 v]
  set R : ℕ := R0.card + 1
  have hVT₁ : SCAng.IsVacTree d R (SCGen.opAct b ord R0 v0) (SCGen.opZ H b ord R0 v0) :=
    SCGen.op_isVacTree hd hdeg b hb0 hb1 hord R0 hv0 hroot R
  have hVT₂ : SCAng.IsVacTree d R (SCGen.opAct b₂ ord R0 v0) (SCGen.opZ H b₂ ord R0 v0) :=
    SCGen.op_isVacTree hd hdeg b₂ hb₂0 hb₂1 hord R0 hv0 hroot R
  have hAT₁ := hVT₁.toAng hd
  have hAT₂ := hVT₂.toAng hd
  set z₁ : List (Fin d) → ℝ := fun γ => am_ang (SCGen.opZ H b ord R0 v0 γ)
  set z₂ : List (Fin d) → ℝ := fun γ => am_ang (SCGen.opZ H b₂ ord R0 v0 γ)
  set S := pv_multi_hitSet ord R0 v0 D d
  have hS_pf : SCAng.PrefixFree S := pv_multi_hitSet_prefixFree hord hv0 D
  have hS_len : ∀ σ ∈ S, σ.length ≤ R := fun σ hσ => by
    have h1 := ((pv_multi_mem_hitSet hord hv0 D σ).1 hσ).1
    obtain ⟨q, hq, _⟩ := h1
    have hlt : σ.length < R0.card := by
      by_contra hge
      rw [pv_multi_opState_none_of_ge hord hv0 (not_lt.1 hge)] at hq
      exact absurd hq (by simp)
    omega
  -- For every `γ` with `γ.length < R` and no prefix in `S`, build the midpoint occupancy vector `p_γ`.
  have hrow_ex : ∀ γ : List (Fin d),
      ∃ p : Fin d → ℝ, (∀ k, 0 ≤ p k ∧ p k ≤ pv_multi_pbar d) ∧
        (γ.length < R → (∀ σ ∈ S, ¬ σ <+: γ) →
          |z₁ γ - z₂ γ| ≤
            ∑ k : Fin d, (d : ℝ)⁻¹ * SCAng.infW d (SCGen.opAct b ord R0 v0 γ) 0 p k *
              |z₁ (γ ++ [k]) - z₂ (γ ++ [k])|) := by
    intro γ
    by_cases hcond : γ.length < R ∧ ∀ σ ∈ S, ¬ σ <+: γ
    · obtain ⟨hγR, hnoS⟩ := hcond
      -- Show `opAct b₂ γ = opAct b γ`!
      have hact_eq : SCGen.opAct b₂ ord R0 v0 γ = SCGen.opAct b ord R0 v0 γ := by
        unfold SCGen.opAct
        cases hst : SCGen.opState ord (R0, v0) γ with
        | none => rfl
        | some q =>
          have hqD : q.2 ∉ D := by
            intro hqD
            -- Take the smallest `k ≤ γ.length` such that `γ.take k` hits `D`.
            have hex : ∃ k, ∃ q', SCGen.opState ord (R0, v0) (γ.take k) = some q' ∧ q'.2 ∈ D :=
              ⟨γ.length, q, by simp [hst], hqD⟩
            set k₀ := Nat.find hex
            have hk₀_spec := Nat.find_spec hex
            have hk₀_le : k₀ ≤ γ.length := Nat.find_min' hex ⟨q, by simp [hst], hqD⟩
            have hfh : pv_multi_IsFirstHit ord R0 v0 D (γ.take k₀) := by
              refine ⟨hk₀_spec, fun k hk q' hq' hq'D => ?_⟩
              have hklt : k < k₀ := by
                have : (γ.take k₀).length = k₀ := List.length_take_of_le hk₀_le
                omega
              have htk : (γ.take k₀).take k = γ.take k := by
                rw [List.take_take, Nat.min_eq_left hklt.le]
              rw [htk] at hq'
              exact Nat.find_min hex hklt ⟨q', hq', hq'D⟩
            exact hnoS (γ.take k₀) ((pv_multi_mem_hitSet hord hv0 D _).2 hfh) (List.take_prefix k₀ γ)
          simp [b₂, hqD]
      have hz1_rec := hAT₁.recur γ hγR
      have hz2_rec := hAT₂.recur γ hγR
      rw [hact_eq] at hz2_rec
      have hr1 : ∀ k : Fin d, 0 ≤ z₁ (γ ++ [k]) ∧ z₁ (γ ++ [k]) ≤ am_A0 d := fun k =>
        hAT₁.range (γ ++ [k]) (by simp; omega)
      have hr2 : ∀ k : Fin d, 0 ≤ z₂ (γ ++ [k]) ∧ z₂ (γ ++ [k]) ≤ am_A0 d := fun k =>
        hAT₂.range (γ ++ [k]) (by simp; omega)
      obtain ⟨p, hp, hmvt⟩ := pv_multi_angF_mvt hd (hAT₁.act_nonneg γ hγR) (hAT₁.act_le γ hγR)
        (fun k => z₁ (γ ++ [k])) (fun k => z₂ (γ ++ [k])) hr1 hr2
      refine ⟨p, hp, fun _ _ => ?_⟩
      rw [show z₁ γ = CriticalCounting.angF (SCGen.opAct b ord R0 v0 γ) (fun k => z₁ (γ ++ [k]))
            from hz1_rec,
          show z₂ γ = CriticalCounting.angF (SCGen.opAct b ord R0 v0 γ) (fun k => z₂ (γ ++ [k]))
            from hz2_rec]
      exact hmvt
    · exact ⟨fun _ => 0, fun _ => ⟨le_rfl, (pv_multi_pbar_mem hd).1⟩,
        fun h1 h2 => absurd ⟨h1, h2⟩ hcond⟩
  let pRow : List (Fin d) → Fin d → ℝ := fun γ => (hrow_ex γ).choose
  have hpRow_mem : ∀ γ k, 0 ≤ pRow γ k ∧ pRow γ k ≤ pv_multi_pbar d := fun γ k =>
    (hrow_ex γ).choose_spec.1 k
  have hpRow_mvt : ∀ γ, γ.length < R → (∀ σ ∈ S, ¬ σ <+: γ) →
      |z₁ γ - z₂ γ| ≤ ∑ k : Fin d, (d : ℝ)⁻¹ *
        SCAng.infW d (SCGen.opAct b ord R0 v0 γ) 0 (pRow γ) k * |z₁ (γ ++ [k]) - z₂ (γ ++ [k])| :=
    fun γ => (hrow_ex γ).choose_spec.2
  -- Package `pRow` into `occ : List (Fin d) → ℝ` via `τ.dropLast` and `τ.getLast`!
  let occ : List (Fin d) → ℝ := fun τ =>
    if h : τ = [] then 0 else pRow τ.dropLast (τ.getLast h)
  have hocc_child : ∀ (γ : List (Fin d)) (k : Fin d), occ (γ ++ [k]) = pRow γ k := fun γ k => by
    simp [occ]
  have hRows : SCAng.IsHCRows d (pv_multi_pbar d) (SCGen.opAct b ord R0 v0) (fun _ => 0) occ := {
    lam_nonneg := fun γ => by
      unfold SCGen.opAct; cases SCGen.opState ord (R0, v0) γ <;> simp [hb0]
    lam_le := fun γ => by
      unfold SCGen.opAct; cases SCGen.opState ord (R0, v0) γ <;> simp [(lamc_pos hd).le, hb1]
    t_nonneg := fun _ => le_rfl
    child_nonneg := fun γ k => by rw [hocc_child]; exact (hpRow_mem γ k).1
    child_le := fun γ k => by rw [hocc_child]; exact (hpRow_mem γ k).2
  }
  let ν : List (Fin d) → Fin d → ℝ := fun γ k =>
    (d : ℝ)⁻¹ * SCAng.rowW d (SCGen.opAct b ord R0 v0) (fun _ => 0) occ γ k
  have hν0 : ∀ γ k, 0 ≤ ν γ k := fun γ k =>
    mul_nonneg (by positivity) (SCAng.rowW_nonneg _ _ _ _ _ _)
  have hsup := SCAng.superMean_le R ν (fun γ => |z₁ γ - z₂ γ|) S hν0 hS_pf hS_len
    (fun γ hγ hγS => by
      have h := hpRow_mvt γ hγ hγS
      refine h.trans (le_of_eq (sum_congr rfl fun k _ => ?_))
      congr 2; unfold SCAng.rowW; congr 1; funext j; exact (hocc_child γ j).symm)
    (fun γ hγ _ => by
      have hnone : SCGen.opState ord (R0, v0) γ = none :=
        pv_multi_opState_none_of_ge hord hv0 (by omega)
      simp only [z₁, z₂, SCGen.opZ, hnone, sub_self, abs_zero, le_rfl])
  -- Bound `|z₁ σ - z₂ σ| ≤ am_A0 d` on `S`, then split `S` and apply `SCAng.psh_hc`!
  have hS_bd : ∀ σ ∈ S, |z₁ σ - z₂ σ| ≤ am_A0 d := fun σ hσ => by
    have hr1 := hAT₁.range σ (hS_len σ hσ)
    have hr2 := hAT₂.range σ (hS_len σ hσ)
    rw [abs_le]; constructor <;> linarith [hr1.1, hr1.2, hr2.1, hr2.2]
  have hmain : |z₁ [] - z₂ []| ≤ am_A0 d * ∑ σ ∈ S, SCAng.pathW ν σ := by
    calc |z₁ [] - z₂ []| ≤ ∑ σ ∈ S, SCAng.pathW ν σ * |z₁ σ - z₂ σ| := hsup
      _ ≤ ∑ σ ∈ S, SCAng.pathW ν σ * am_A0 d :=
          sum_le_sum fun σ hσ => mul_le_mul_of_nonneg_left (hS_bd σ hσ) (SCAng.pathW_nonneg hν0 σ)
      _ = am_A0 d * ∑ σ ∈ S, SCAng.pathW ν σ := by rw [← sum_mul, mul_comm]
  -- Evaluate `z₁ []` and `z₂ []`.
  have hz1_0 : z₁ [] = am_ang (1 - SCGen.occf H b R0 v0) := by
    simp only [z₁, SCGen.opZ, SCGen.opState]
    congr 1; linarith [pv_multi_vacf_add_occf H hb0 R0 v0]
  have hz2_0 : z₂ [] = am_ang (1 - SCGen.occf H b (R0 \ D) v0) := by
    simp only [z₂, SCGen.opZ, SCGen.opState]
    rw [← pv_multi_occf_zero_set b R0 D hv0D]
    congr 1; linarith [pv_multi_vacf_add_occf H hb₂0 R0 v0]
  rw [hz1_0, hz2_0] at hmain
  have hS1_pf : SCAng.PrefixFree (S.filter P) :=
    fun a ha b hb => hS_pf a (mem_filter.1 ha).1 b (mem_filter.1 hb).1
  have hS2_pf : SCAng.PrefixFree (S.filter (fun σ => ¬ P σ)) :=
    fun a ha b hb => hS_pf a (mem_filter.1 ha).1 b (mem_filter.1 hb).1
  have h1 := hpsh (2 + 2 * s) (by linarith) le_rfl (SCGen.opAct b ord R0 v0) (fun _ => 0) occ
    hRows (S.filter P) hS1_pf
  have h2 := hpsh (2 + 2 * s) (by linarith) le_rfl (SCGen.opAct b ord R0 v0) (fun _ => 0) occ
    hRows (S.filter (fun σ => ¬ P σ)) hS2_pf
  have hA0 : 0 ≤ am_A0 d := (cs_A0_pos hd).le
  rw [← sum_filter_add_sum_filter_not S P] at hmain
  exact hmain.trans (mul_le_mul_of_nonneg_left (add_le_add h1 h2) hA0)

end s12

/-! ## Section 5: (S11) Arm log-ratio bound (`sparse.md:155-171`) -/

section s11

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Canonical slot order on `H` (sorry-free via `SCGen.isSlotOrder_canon`). -/
private def pv_multi_canonOrd (H : SimpleGraph V) [DecidableRel H.Adj] :
    Finset V → V → List V :=
  fun T v => ((T.erase v).filter (H.Adj v)).toList

private lemma pv_multi_canonOrd_valid (H : SimpleGraph V) [DecidableRel H.Adj] :
    SCGen.IsSlotOrder H (pv_multi_canonOrd H) :=
  SCGen.isSlotOrder_canon

/-- At step `k` of a valid ordered path, `Γ[k].1 ⊆ T.erase (opVerts i Γ)[k]` and `Γ[k].2 ∈ Γ[k].1`. -/
private lemma pv_multi_isOrdPath_step_subset {H : SimpleGraph V} [DecidableRel H.Adj]
    {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder H ord) :
    ∀ (Γ : List (Finset V × V)) (T : Finset V) (i : V),
      pv_multi_IsOrdPath H ord T i Γ →
      ∀ k (hk : k < Γ.length),
        Γ[k].1 ⊆ T.erase ((opVerts i Γ)[k]'(by simp [opVerts]; omega)) ∧ Γ[k].2 ∈ Γ[k].1 := by
  intro Γ
  induction Γ with
  | nil => intro _ _ _ k hk; simp at hk
  | cons p γ ih =>
    intro T i hordΓ k hk
    obtain ⟨hp, hγ⟩ := hordΓ
    have hp1 : p.1 ⊆ T.erase i := (SCGen.mem_kids hp).1
    have hproot : p.2 ∈ p.1 := SCGen.kids_root_mem (fun x hx => by
      have := ((hord T i).2 x).1 hx
      exact mem_erase.2 ⟨this.2.1, this.1⟩) (hord T i).1 hp
    cases k with
    | zero => exact ⟨hp1, hproot⟩
    | succ k' =>
      obtain ⟨hsub, hmem⟩ := ih p.1 p.2 hγ k' (by simp at hk; omega)
      refine ⟨fun x hx => ?_, hmem⟩
      have hx' := mem_erase.1 (hsub hx)
      exact mem_erase.2 ⟨hx'.1, mem_of_mem_erase (hp1 hx'.2)⟩

/-- Sum over a `biUnion` is at most the double sum for nonnegative functions. -/
private lemma pv_multi_sum_biUnion_le {ι α : Type*} [DecidableEq α] (s : Finset ι)
    (t : ι → Finset α) (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ a ∈ s, ∑ x ∈ t a, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [biUnion_insert, sum_insert ha]
    have h1 : ∑ x ∈ t a ∪ s.biUnion t, f x ≤ ∑ x ∈ t a, f x + ∑ x ∈ s.biUnion t, f x := by
      rw [← sum_union_inter]
      have h0 : 0 ≤ ∑ x ∈ t a ∩ s.biUnion t, f x := sum_nonneg fun x _ => hf x
      linarith
    exact h1.trans (add_le_add le_rfl ih)

/-- Along an `H`-chain `L`, `edist L[k₁] L[k₂] ≤ k₂ - k₁` for `k₁ ≤ k₂ < L.length`. -/
private lemma pv_multi_chain_edist_le {H : SimpleGraph V} {L : List V} (hch : L.IsChain H.Adj) :
    ∀ k₁ k₂ (hk₂ : k₂ < L.length) (hle : k₁ ≤ k₂),
      H.edist (L[k₁]'(by omega)) L[k₂] ≤ ((k₂ - k₁ : ℕ) : ℕ∞) := by
  intro k₁ k₂ hk₂ hle
  have hmain : ∀ s k₂ (hk₂ : k₂ < L.length) (hle : k₁ ≤ k₂), k₂ - k₁ = s →
      H.edist (L[k₁]'(by omega)) L[k₂] ≤ (s : ℕ∞) := by
    intro s
    induction s with
    | zero =>
      intro k₂ hk₂ hle hs
      have heq : k₁ = k₂ := by omega
      subst heq; simp
    | succ s ih =>
      intro k₂ hk₂ hle hs
      have hadj : H.Adj (L[k₂ - 1]'(by omega)) L[k₂] := by
        have := List.isChain_iff_getElem.1 hch (k₂ - 1) (by omega)
        have heq : k₂ - 1 + 1 = k₂ := by omega
        simpa [heq] using this
      calc H.edist (L[k₁]'(by omega)) L[k₂]
          ≤ H.edist (L[k₁]'(by omega)) (L[k₂ - 1]'(by omega)) +
              H.edist (L[k₂ - 1]'(by omega)) L[k₂] := SimpleGraph.edist_triangle
        _ ≤ (s : ℕ∞) + 1 := add_le_add (ih (k₂ - 1) (by omega) (by omega) (by omega))
            (SimpleGraph.edist_eq_one_iff_adj.2 hadj).le
        _ = ((s + 1 : ℕ) : ℕ∞) := by push_cast; rfl
  exact hmain (k₂ - k₁) k₂ hk₂ hle rfl

/-- Minkowski's triangle inequality in `L^2` over finite sums. -/
private lemma pv_multi_Minkowski_L2 {ι α : Type*} [DecidableEq ι] (s : Finset ι) (u : Finset α)
    (f : ι → α → ℝ) (hf : ∀ i ∈ s, ∀ x ∈ u, 0 ≤ f i x) :
    Real.sqrt (∑ x ∈ u, (∑ i ∈ s, f i x) ^ 2) ≤ ∑ i ∈ s, Real.sqrt (∑ x ∈ u, f i x ^ 2) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hA : ∀ x ∈ u, 0 ≤ f a x := fun x hx => hf a (mem_insert_self _ _) x hx
    have hB : ∀ x ∈ u, 0 ≤ ∑ i ∈ s, f i x := fun x hx =>
      sum_nonneg fun i hi => hf i (mem_insert_of_mem hi) x hx
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq u (fun x => f a x) (fun x => ∑ i ∈ s, f i x)
    have hAB : ∑ x ∈ u, f a x * (∑ i ∈ s, f i x) ≤
        Real.sqrt (∑ x ∈ u, f a x ^ 2) * Real.sqrt (∑ x ∈ u, (∑ i ∈ s, f i x) ^ 2) := by
      have h0 : 0 ≤ ∑ x ∈ u, f a x * (∑ i ∈ s, f i x) :=
        sum_nonneg fun x hx => mul_nonneg (hA x hx) (hB x hx)
      rw [← Real.sqrt_sq h0, ← Real.sqrt_mul (sum_nonneg fun x _ => sq_nonneg _)]
      exact Real.sqrt_le_sqrt hcs
    have hexp : ∑ x ∈ u, (∑ i ∈ insert a s, f i x) ^ 2 ≤
        (Real.sqrt (∑ x ∈ u, f a x ^ 2) + Real.sqrt (∑ x ∈ u, (∑ i ∈ s, f i x) ^ 2)) ^ 2 := by
      have h1 : ∑ x ∈ u, (∑ i ∈ insert a s, f i x) ^ 2 =
          (∑ x ∈ u, f a x ^ 2) + 2 * (∑ x ∈ u, f a x * (∑ i ∈ s, f i x)) +
            (∑ x ∈ u, (∑ i ∈ s, f i x) ^ 2) := by
        simp_rw [sum_insert ha, add_sq, sum_add_distrib, mul_assoc, ← mul_sum]
      have h2 : (Real.sqrt (∑ x ∈ u, f a x ^ 2) + Real.sqrt (∑ x ∈ u, (∑ i ∈ s, f i x) ^ 2)) ^ 2 =
          (∑ x ∈ u, f a x ^ 2) +
            2 * (Real.sqrt (∑ x ∈ u, f a x ^ 2) * Real.sqrt (∑ x ∈ u, (∑ i ∈ s, f i x) ^ 2)) +
            (∑ x ∈ u, (∑ i ∈ s, f i x) ^ 2) := by
        rw [add_sq, Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _),
          Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
        ring
      linarith
    have hstep : Real.sqrt (∑ x ∈ u, (∑ i ∈ insert a s, f i x) ^ 2) ≤
        Real.sqrt (∑ x ∈ u, f a x ^ 2) + Real.sqrt (∑ x ∈ u, (∑ i ∈ s, f i x) ^ 2) := by
      calc Real.sqrt (∑ x ∈ u, (∑ i ∈ insert a s, f i x) ^ 2)
          ≤ Real.sqrt ((Real.sqrt (∑ x ∈ u, f a x ^ 2) +
              Real.sqrt (∑ x ∈ u, (∑ i ∈ s, f i x) ^ 2)) ^ 2) := Real.sqrt_le_sqrt hexp
        _ = Real.sqrt (∑ x ∈ u, f a x ^ 2) + Real.sqrt (∑ x ∈ u, (∑ i ∈ s, f i x) ^ 2) :=
            Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    rw [sum_insert ha]
    exact hstep.trans (add_le_add le_rfl (ih fun i hi => hf i (mem_insert_of_mem hi)))

/-- `L^2 → L^2` bound for the exponentially weighted nonbacktracking operator `P'` via `H_s7_nb 2`. -/
private lemma pv_multi_Pprime_L2 {d : ℕ} (H_s7_nb : S7Stmt d) :
    ∃ L72 : ℕ, ∃ η M72 : ℝ, 0 < η ∧ 0 ≤ M72 ∧
    ∀ L : ℕ, L72 ≤ L →
    ∀ (V : Type) [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
      (X : Finset V) (par : V → Option V), (∀ v, H.degree v ≤ d + 1) → IsBFSForest H X par →
      ∀ T : Finset V, (∀ v ∈ T, Rooted H X v ∧ v ∉ crowdSet H X par L) →
      ∀ g : V → ℝ, (∀ v, 0 ≤ g v) →
        Real.sqrt (∑ x : V, (∑ l ∈ Icc 1 (Fintype.card V), Real.exp (η * l) *
            ∑ y : V, nbP (SCClkRows.restr H T) d l x y * g y) ^ 2) ≤
          M72 * Real.sqrt (∑ y : V, g y ^ 2) := by
  obtain ⟨L72, c72, C72, hc72, hC72, h72⟩ := H_s7_nb 2 (by norm_num)
  set η : ℝ := c72 / 2
  have hη : 0 < η := by positivity
  have hden : 0 < 1 - Real.exp (-η) := by
    have : Real.exp (-η) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    linarith
  refine ⟨L72, η, C72 / (1 - Real.exp (-η)), hη, div_nonneg hC72 hden.le, ?_⟩
  intro L hL V _ _ H _ X par hdeg hpar T hT g hg
  set G := SCClkRows.restr H T
  have hnbP0 : ∀ l x y, 0 ≤ nbP G d l x y := fun l x y => by unfold nbP; positivity
  have hmink := pv_multi_Minkowski_L2 (Icc 1 (Fintype.card V)) (univ : Finset V)
    (fun l x => Real.exp (η * l) * ∑ y : V, nbP G d l x y * g y)
    (fun l _ x _ => mul_nonneg (Real.exp_pos _).le (sum_nonneg fun y _ => mul_nonneg (hnbP0 l x y) (hg y)))
  have hterm : ∀ l ∈ Icc 1 (Fintype.card V),
      Real.sqrt (∑ x : V, (Real.exp (η * l) * ∑ y : V, nbP G d l x y * g y) ^ 2) ≤
        C72 * Real.exp (-(η * l)) * Real.sqrt (∑ y : V, g y ^ 2) := by
    intro l _
    have h7 := h72 L hL V H X par hdeg hpar T hT l g hg
    have hsq : ∑ x : V, (∑ y : V, nbP G d l x y * g y) ^ 2 ≤
        (C72 * Real.exp (-(c72 * l))) ^ 2 * ∑ y : V, g y ^ 2 := by
      simpa only [Real.rpow_two] using h7
    have hsqrt : Real.sqrt (∑ x : V, (∑ y : V, nbP G d l x y * g y) ^ 2) ≤
        C72 * Real.exp (-(c72 * l)) * Real.sqrt (∑ y : V, g y ^ 2) := by
      calc Real.sqrt (∑ x : V, (∑ y : V, nbP G d l x y * g y) ^ 2)
          ≤ Real.sqrt ((C72 * Real.exp (-(c72 * l))) ^ 2 * ∑ y : V, g y ^ 2) :=
            Real.sqrt_le_sqrt hsq
        _ = Real.sqrt ((C72 * Real.exp (-(c72 * l))) ^ 2) * Real.sqrt (∑ y : V, g y ^ 2) :=
            Real.sqrt_mul (sq_nonneg _) _
        _ = C72 * Real.exp (-(c72 * l)) * Real.sqrt (∑ y : V, g y ^ 2) := by
            rw [Real.sqrt_sq (mul_nonneg hC72 (Real.exp_pos _).le)]
    have hfact : Real.sqrt (∑ x : V, (Real.exp (η * l) * ∑ y : V, nbP G d l x y * g y) ^ 2) =
        Real.exp (η * l) * Real.sqrt (∑ x : V, (∑ y : V, nbP G d l x y * g y) ^ 2) := by
      have heq : ∑ x : V, (Real.exp (η * l) * ∑ y : V, nbP G d l x y * g y) ^ 2 =
          Real.exp (η * l) ^ 2 * ∑ x : V, (∑ y : V, nbP G d l x y * g y) ^ 2 := by
        simp_rw [mul_pow, ← mul_sum]
      rw [heq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.exp_pos _).le]
    rw [hfact]
    calc Real.exp (η * l) * Real.sqrt (∑ x : V, (∑ y : V, nbP G d l x y * g y) ^ 2)
        ≤ Real.exp (η * l) * (C72 * Real.exp (-(c72 * l)) * Real.sqrt (∑ y : V, g y ^ 2)) :=
          mul_le_mul_of_nonneg_left hsqrt (Real.exp_pos _).le
      _ = C72 * (Real.exp (η * l) * Real.exp (-(c72 * l))) * Real.sqrt (∑ y : V, g y ^ 2) := by ring
      _ = C72 * Real.exp (-(η * l)) * Real.sqrt (∑ y : V, g y ^ 2) := by
          rw [← Real.exp_add]; congr 2; simp only [η]; ring
  have hgeom : ∑ l ∈ Icc 1 (Fintype.card V), Real.exp (-(η * l)) ≤ 1 / (1 - Real.exp (-η)) := by
    have hsub : Icc 1 (Fintype.card V) ⊆ range (Fintype.card V + 1) := by
      intro l hl; rw [mem_Icc] at hl; rw [mem_range]; omega
    exact (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => (Real.exp_pos _).le).trans
      (pv_multi_geom_sum_exp hη _)
  calc Real.sqrt (∑ x : V, (∑ l ∈ Icc 1 (Fintype.card V), Real.exp (η * l) *
          ∑ y : V, nbP G d l x y * g y) ^ 2)
      ≤ ∑ l ∈ Icc 1 (Fintype.card V),
          Real.sqrt (∑ x : V, (Real.exp (η * l) * ∑ y : V, nbP G d l x y * g y) ^ 2) := hmink
    _ ≤ ∑ l ∈ Icc 1 (Fintype.card V),
          C72 * Real.exp (-(η * l)) * Real.sqrt (∑ y : V, g y ^ 2) := sum_le_sum hterm
    _ = C72 * (∑ l ∈ Icc 1 (Fintype.card V), Real.exp (-(η * l))) *
          Real.sqrt (∑ y : V, g y ^ 2) := by rw [← sum_mul, ← mul_sum]
    _ ≤ C72 * (1 / (1 - Real.exp (-η))) * Real.sqrt (∑ y : V, g y ^ 2) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
          exact mul_le_mul_of_nonneg_left hgeom hC72
    _ = C72 / (1 - Real.exp (-η)) * Real.sqrt (∑ y : V, g y ^ 2) := by ring

/-- One-step Lipschitz bound for `expDistWt`. -/
private lemma pv_multi_expDistWt_le_of_adj {H : SimpleGraph V} {η : ℝ} (hη : 0 < η)
    {B : Finset V} {v w : V} (hvw : v = w ∨ H.Adj v w) :
    expDistWt H η w B ≤ Real.exp η * expDistWt H η v B := by
  unfold expDistWt
  by_cases h1 : setEDist H w B = ⊤
  · rw [if_pos h1]
    exact mul_nonneg (Real.exp_pos _).le (by split_ifs <;> positivity)
  · rw [if_neg h1]
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 h1
    have hle : setEDist H w B ≤ (n : ℕ∞) := hn.symm.le
    obtain ⟨z, hzB, hdz⟩ := (Finset.inf_le_iff (ENat.natCast_lt_top n)).1 hle
    have hvw1 : H.edist v w ≤ 1 := by
      rcases hvw with rfl | hadj
      · simp
      · exact (SimpleGraph.edist_eq_one_iff_adj.2 hadj).le
    have hdvz : H.edist v z ≤ ((n + 1 : ℕ) : ℕ∞) := by
      calc H.edist v z ≤ H.edist v w + H.edist w z := SimpleGraph.edist_triangle
        _ ≤ 1 + (n : ℕ∞) := add_le_add hvw1 hdz
        _ = ((n + 1 : ℕ) : ℕ∞) := by push_cast; rw [add_comm]
    have hfin : setEDist H v B ≤ ((n + 1 : ℕ) : ℕ∞) := Finset.inf_le_of_le hzB hdvz
    have h2 : setEDist H v B ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top _) hfin
    rw [if_neg h2]
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 h2
    have hmn : m ≤ n + 1 := by rw [← hm] at hfin; exact_mod_cast hfin
    rw [← hn, ← hm, ENat.toNat_natCast, ENat.toNat_natCast, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have hmn' : (m : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hmn
    nlinarith

/-- Power monotonicity of `expDistWt`: `(expDistWt η)^p ≤ expDistWt δ` when `δ ≤ p * η`. -/
private lemma pv_multi_expDistWt_rpow {H : SimpleGraph V} {η p δ : ℝ} (hp : 0 < p)
    (hδ : δ ≤ p * η) (v : V) (B : Finset V) :
    (expDistWt H η v B) ^ p ≤ expDistWt H δ v B := by
  unfold expDistWt
  split_ifs with htop
  · rw [Real.zero_rpow hp.ne']
  · rw [← Real.exp_mul]
    refine Real.exp_le_exp.2 ?_
    have hd0 : (0 : ℝ) ≤ ((setEDist H v B).toNat : ℝ) := Nat.cast_nonneg _
    nlinarith

/-- Triangle bound for an `H`-chain hitting `W`: `1 ≤ exp(η l) * expDistWt η v W * expDistWt η w W`. -/
private lemma pv_multi_expDistWt_triangle_hit {H : SimpleGraph V} {η : ℝ} (hη : 0 < η)
    {W : Finset V} {L : List V} {l : ℕ} {v w : V}
    (hch : L.IsChain H.Adj) (hlen : L.length = l + 1)
    (hhead : L.head? = some v) (hlast : L.getLast? = some w)
    (hhit : ∃ z ∈ L, z ∈ W) :
    1 ≤ Real.exp (η * l) * expDistWt H η v W * expDistWt H η w W := by
  obtain ⟨z, hzL, hzW⟩ := hhit
  obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hzL
  have hv0 : L[0]'(by omega) = v := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hhead
    exact Option.some.inj hhead
  have hwl : L[l]'(by omega) = w := by
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hlast
    have hidx : L.length - 1 = l := by omega
    simpa [hidx] using Option.some.inj hlast
  have hdv : setEDist H v W ≤ (r : ℕ∞) := by
    refine Finset.inf_le_of_le hzW ?_
    rw [← hv0]
    simpa using pv_multi_chain_edist_le hch 0 r hr (Nat.zero_le r)
  have hdw : setEDist H w W ≤ ((l - r : ℕ) : ℕ∞) := by
    refine Finset.inf_le_of_le hzW ?_
    rw [← hwl, SimpleGraph.edist_comm]
    exact pv_multi_chain_edist_le hch r l (by omega) (by omega)
  have htv : setEDist H v W ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top _) hdv
  have htw : setEDist H w W ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top _) hdw
  obtain ⟨dv, hdv_eq⟩ := ENat.ne_top_iff_exists.1 htv
  obtain ⟨dw, hdw_eq⟩ := ENat.ne_top_iff_exists.1 htw
  have hdv_le : dv ≤ r := by rw [← hdv_eq] at hdv; exact_mod_cast hdv
  have hdw_le : dw ≤ l - r := by rw [← hdw_eq] at hdw; exact_mod_cast hdw
  unfold expDistWt
  rw [if_neg htv, if_neg htw, ← hdv_eq, ← hdw_eq, ENat.toNat_natCast, ENat.toNat_natCast,
    ← Real.exp_add, ← Real.exp_add]
  have hsum : (dv : ℝ) + (dw : ℝ) ≤ (l : ℝ) := by exact_mod_cast (show dv + dw ≤ l by omega)
  calc (1 : ℝ) = Real.exp 0 := Real.exp_zero.symm
    _ ≤ Real.exp (η * l + -η * dv + -η * dw) := Real.exp_le_exp.2 (by nlinarith)

/-- **(S11) Chord-hitting half**: summing `(∑_{σ ∈ S_ch(k)} d^{-|σ|})^{1 - 1/p_*}` over arm steps
is bounded by `C_ch * ∑_{v ∈ opVerts i Γ} expDistWt H δ v W_*`. -/
private lemma pv_multi_s11_ch {d : ℕ} (hd : 2 ≤ d) (H_s7_nb : S7Stmt d) {pstar : ℝ}
    (hpstar : 2 < pstar) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∃ L72 : ℕ, ∃ Cch : ℝ, 0 ≤ Cch ∧
    ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∀ L : ℕ, L72 ≤ L →
    ∀ (V : Type) [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
      (X : Finset V) (par : V → Option V), (∀ v, H.degree v ≤ d + 1) → IsBFSForest H X par →
      ∀ Y' : Finset V, Y' ⊆ X → ∀ u : V → ℝ, ∀ ω : Finset V,
      ∀ ord : Finset V → V → List V, SCGen.IsSlotOrder H ord →
      ∀ i ∈ Y', ∀ j ∈ Y',
      ∀ Γ ∈ SCGen.opaths ord (jSet H (extAct d X u) (crowdSet H X par L) ω) i j,
      let J := jSet H (extAct d X u) (crowdSet H X par L) ω
      i ∈ J →
      ∀ armIdxs : Finset ℕ, (∀ k ∈ armIdxs, k < Γ.length) →
        ∑ k ∈ armIdxs,
          (if hk : k < Γ.length then
            let u_k := (opVerts i Γ)[k]'(by simp [opVerts]; omega)
            let v_k := (opVerts i Γ)[k + 1]'(by simp [opVerts]; omega)
            let D_k := (J.erase u_k) \ Γ[k].1
            let S_k := pv_multi_hitSet (pv_multi_canonOrd H) (J.erase u_k) v_k D_k d
            (∑ σ ∈ S_k.filter (fun σ =>
                ∃ w ∈ pv_multi_opStateVerts (pv_multi_canonOrd H) (J.erase u_k, v_k) σ,
                  w ∈ wStar H X par J),
              ((d : ℝ)⁻¹) ^ σ.length) ^ (1 - pstar⁻¹)
          else 0) ≤
        Cch * ∑ v ∈ (opVerts i Γ).toFinset, expDistWt H δ v (wStar H X par J) := by
  obtain ⟨L72, η, M72, hη, hM72, hP'⟩ := pv_multi_Pprime_L2 H_s7_nb
  set β : ℝ := 1 - pstar⁻¹
  have hpinv_lt : pstar⁻¹ < 1 / 2 := by
    rw [inv_lt_comm₀ (by linarith) (by norm_num : (0 : ℝ) < 1 / 2)]
    norm_num; exact hpstar
  have hpinv_pos : 0 < pstar⁻¹ := inv_pos.2 (by linarith)
  have hβ_gt : 1 / 2 < β := by simp only [β]; linarith
  have hβ_pos : 0 < β := by linarith
  have hβ_lt : β < 1 := by simp only [β]; linarith
  set pH : ℝ := 2 / (2 - β)
  set qH : ℝ := 2 / β
  have h2mβ : 0 < 2 - β := by linarith
  have hpH_gt : 1 < pH := by simp only [pH]; rw [one_lt_div h2mβ]; linarith
  have hqH_gt : 1 < qH := by simp only [qH]; rw [one_lt_div hβ_pos]; linarith
  have hHC : Real.HolderConjugate pH qH := by
    rw [Real.holderConjugate_iff]
    refine ⟨hpH_gt, ?_⟩
    simp only [pH, qH, inv_div]
    field_simp; ring
  set δ₀ : ℝ := 2 * η * β / (2 - β)
  have hδ₀ : 0 < δ₀ := by positivity
  set Knbr : ℝ := ((d : ℝ) + 2) * Real.exp (2 * η)
  have hKnbr : 0 ≤ Knbr := by positivity
  set Cch : ℝ := (M72 * Real.sqrt Knbr) ^ β
  have hCch : 0 ≤ Cch := Real.rpow_nonneg (mul_nonneg hM72 (Real.sqrt_nonneg _)) _
  refine ⟨δ₀, hδ₀, L72, Cch, hCch, ?_⟩
  intro δ hδ hδle L hL V _ _ H _ X par hdeg hpar Y' hY'X u ω ord hord i hiY' j hjY' Γ hΓ J hiJ armIdxs harm
  classical
  obtain ⟨hordΓ, hnd, hch, _, hmemJ, _⟩ := pv_multi_opathsN_spec hord _ J i j Γ hiJ hΓ
  have hVlen : (opVerts i Γ).length = Γ.length + 1 := by simp [opVerts]
  have hrooted : ∀ k (hk : k < (opVerts i Γ).length), Rooted H X (opVerts i Γ)[k] := by
    intro k hk
    induction k with
    | zero => exact ⟨i, hY'X hiY', Reachable.refl _⟩
    | succ k ih =>
      exact SCForest.N.fd_rooted_of_adj (ih (by omega))
        (List.isChain_iff_getElem.1 hch k (by omega)).symm
  set Tr : Finset V := J.filter (Rooted H X)
  have hTr : ∀ v ∈ Tr, Rooted H X v ∧ v ∉ crowdSet H X par L := fun v hv => by
    obtain ⟨hvJ, hvr⟩ := mem_filter.1 hv
    exact ⟨hvr, (mem_filter.1 hvJ).2.1⟩
  set G := SCClkRows.restr H Tr
  set W := wStar H X par J
  set afn : V → ℝ := fun v => expDistWt H η v W
  have hafn0 : ∀ v, 0 ≤ afn v := fun v => SCArms.expDistWt_nonneg H η v W
  set VΓ : Finset V := (opVerts i Γ).toFinset
  set YΓ : Finset V := VΓ.biUnion (fun v => insert v (H.neighborFinset v))
  set g : V → ℝ := fun y => if y ∈ YΓ then afn y else 0
  have hg0 : ∀ v, 0 ≤ g v := fun v => by simp only [g]; split_ifs; exacts [hafn0 v, le_rfl]
  set P' : V → ℝ := fun x =>
    ∑ l ∈ Icc 1 (Fintype.card V), Real.exp (η * l) * ∑ y : V, nbP G d l x y * g y
  have hP'0 : ∀ x, 0 ≤ P' x := fun x => sum_nonneg fun l _ =>
    mul_nonneg (Real.exp_pos _).le (sum_nonneg fun y _ => mul_nonneg (by unfold nbP; positivity) (hg0 y))
  have hP'L2 := hP' L hL V H X par hdeg hpar Tr hTr g hg0
  -- Pointwise bound at each `k ∈ armIdxs`: `∑_{σ ∈ S_ch(k)} d^{-|σ|} ≤ afn v_k * P' v_k`.
  have hpt : ∀ k (hk : k < Γ.length),
      let u_k := (opVerts i Γ)[k]'(by omega)
      let v_k := (opVerts i Γ)[k + 1]'(by omega)
      let D_k := (J.erase u_k) \ Γ[k].1
      let S_k := pv_multi_hitSet (pv_multi_canonOrd H) (J.erase u_k) v_k D_k d
      ∑ σ ∈ S_k.filter (fun σ =>
          ∃ w ∈ pv_multi_opStateVerts (pv_multi_canonOrd H) (J.erase u_k, v_k) σ, w ∈ W),
        ((d : ℝ)⁻¹) ^ σ.length ≤ afn v_k * P' v_k := by
    intro k hk
    dsimp only
    set u_k := (opVerts i Γ)[k]'(by omega)
    set v_k := (opVerts i Γ)[k + 1]'(by omega)
    set D_k := (J.erase u_k) \ Γ[k].1
    set S_k := pv_multi_hitSet (pv_multi_canonOrd H) (J.erase u_k) v_k D_k d
    set Sch := S_k.filter (fun σ =>
      ∃ w ∈ pv_multi_opStateVerts (pv_multi_canonOrd H) (J.erase u_k, v_k) σ, w ∈ W)
    obtain ⟨hsub_k, hmem_k⟩ := pv_multi_isOrdPath_step_subset hord Γ J i hordΓ k hk
    have hv_eq : Γ[k].2 = v_k := by simp [v_k, opVerts]
    have hv_in_R : v_k ∈ J.erase u_k := hsub_k (hv_eq ▸ hmem_k)
    have hv_not_D : v_k ∉ D_k := fun h => (mem_sdiff.1 h).2 (hv_eq ▸ hmem_k)
    have hvk_root : Rooted H X v_k := hrooted (k + 1) (by omega)
    -- Extract endpoint and path properties for each `σ ∈ Sch`.
    have hσ_props : ∀ σ ∈ Sch,
        let Lσ := pv_multi_opStateVerts (pv_multi_canonOrd H) (J.erase u_k, v_k) σ
        ∃ q, SCGen.opState (pv_multi_canonOrd H) (J.erase u_k, v_k) σ = some q ∧
          q.2 ∈ YΓ ∧ 1 ≤ σ.length ∧ σ.length ≤ Fintype.card V ∧
          Lσ ∈ (SCGen.nbw G σ.length).filter (fun c => c.head? = some v_k ∧ c.getLast? = some q.2) ∧
          1 ≤ Real.exp (η * σ.length) * afn v_k * afn q.2 := by
      intro σ hσ
      obtain ⟨hσS, hhit⟩ := mem_filter.1 hσ
      have hfh := (pv_multi_mem_hitSet (pv_multi_canonOrd_valid H) hv_in_R D_k σ).1 hσS
      obtain ⟨q, hq, hqD⟩ := hfh.1
      obtain ⟨hlen, hhead, hlast, hndσ, hchσ, hmemR⟩ :=
        pv_multi_opStateVerts_spec (pv_multi_canonOrd_valid H) σ (J.erase u_k, v_k) q hv_in_R hq
      have hlen1 : 1 ≤ σ.length := by
        cases σ with
        | nil =>
          simp only [SCGen.opState, Option.some.injEq] at hq
          have : q.2 = v_k := congrArg Prod.snd hq.symm
          exact absurd (this ▸ hqD) hv_not_D
        | cons _ _ => simp
      have hlen_le : σ.length ≤ Fintype.card V := by
        have := List.Nodup.length_le_card hndσ; omega
      have hqY : q.2 ∈ YΓ := by
        have hqsdiff : q.2 ∈ J \ Γ[k].1 :=
          mem_sdiff.2 ⟨mem_of_mem_erase (mem_sdiff.1 hqD).1, (mem_sdiff.1 hqD).2⟩
        obtain ⟨r, hrk, hrv, hor⟩ := pv_multi_isOrdPath_sdiff hord Γ J i hordΓ k hk q.2 hqsdiff
        refine mem_biUnion.2 ⟨(opVerts i Γ)[r]'hrv, List.mem_toFinset.2 (List.getElem_mem hrv), ?_⟩
        rcases hor with hEq | hadj
        · rw [hEq]; exact mem_insert_self _ _
        · exact mem_insert_of_mem ((H.mem_neighborFinset _ _).2 hadj)
      have hLroot_idx : ∀ idx (hidx : idx < (pv_multi_opStateVerts (pv_multi_canonOrd H) (J.erase u_k, v_k) σ).length),
          Rooted H X ((pv_multi_opStateVerts (pv_multi_canonOrd H) (J.erase u_k, v_k) σ)[idx]'hidx) := by
        intro idx hidx
        induction idx with
        | zero =>
          have h0 : (pv_multi_opStateVerts (pv_multi_canonOrd H) (J.erase u_k, v_k) σ)[0]'hidx = v_k := by
            rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hidx] at hhead
            exact Option.some.inj hhead
          rwa [h0]
        | succ idx ih =>
          exact SCForest.N.fd_rooted_of_adj (ih (by omega))
            (List.isChain_iff_getElem.1 hchσ idx (by omega)).symm
      have hLroot : ∀ w ∈ pv_multi_opStateVerts (pv_multi_canonOrd H) (J.erase u_k, v_k) σ,
          Rooted H X w := fun w hw => by
        obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hw
        exact hLroot_idx idx hidx
      have hchG : (pv_multi_opStateVerts (pv_multi_canonOrd H) (J.erase u_k, v_k) σ).IsChain G.Adj := by
        rw [List.isChain_iff_getElem]
        intro t ht
        refine ⟨List.isChain_iff_getElem.1 hchσ t ht, ?_, ?_⟩
        · exact mem_filter.2 ⟨mem_of_mem_erase (hmemR _ (List.getElem_mem _)),
            hLroot _ (List.getElem_mem _)⟩
        · exact mem_filter.2 ⟨mem_of_mem_erase (hmemR _ (List.getElem_mem _)),
            hLroot _ (List.getElem_mem _)⟩
      have hnbw : pv_multi_opStateVerts (pv_multi_canonOrd H) (J.erase u_k, v_k) σ ∈
          (SCGen.nbw G σ.length).filter (fun c => c.head? = some v_k ∧ c.getLast? = some q.2) := by
        refine mem_filter.2 ⟨pv_multi_mem_nbw hlen (pv_multi_nodup_chain_isNBW _
          (by intro h; have := congrArg List.length h; simp [hlen] at this) hndσ hchG),
          hhead, hlast⟩
      have htri := pv_multi_expDistWt_triangle_hit hη hchσ hlen hhead hlast hhit
      exact ⟨q, hq, hqY, hlen1, hlen_le, hnbw, htri⟩
    -- Group `Sch` by `(σ.length, last vertex)`!
    let endV : List (Fin d) → V := fun σ =>
      (pv_multi_opStateVerts (pv_multi_canonOrd H) (J.erase u_k, v_k) σ).getLast?.getD v_k
    have hmap_pair : ∀ σ ∈ Sch, (σ.length, endV σ) ∈ (Icc 1 (Fintype.card V)) ×ˢ YΓ := by
      intro σ hσ
      obtain ⟨q, _, hqY, h1, hle, hnbw, _⟩ := hσ_props σ hσ
      have hlast : (pv_multi_opStateVerts (pv_multi_canonOrd H) (J.erase u_k, v_k) σ).getLast? = some q.2 :=
        (mem_filter.1 hnbw).2.2
      have hend : endV σ = q.2 := by
        simp only [endV, hlast, Option.getD_some]
      rw [hend]
      exact mem_product.2 ⟨mem_Icc.2 ⟨h1, hle⟩, hqY⟩
    have hfiber : ∀ ly ∈ (Icc 1 (Fintype.card V)) ×ˢ YΓ,
        ∑ σ ∈ Sch.filter (fun σ => (σ.length, endV σ) = ly), ((d : ℝ)⁻¹) ^ σ.length ≤
          afn v_k * (Real.exp (η * ly.1) * nbP G d ly.1 v_k ly.2 * g ly.2) := by
      intro ⟨l, y⟩ hly
      have hyY : y ∈ YΓ := (mem_product.1 hly).2
      set Fib := Sch.filter (fun σ => (σ.length, endV σ) = (l, y))
      have hle_each : ∀ σ ∈ Fib,
          ((d : ℝ)⁻¹) ^ σ.length ≤ afn v_k * (Real.exp (η * l) * ((d : ℝ)⁻¹) ^ l * g y) := by
        intro σ hσ
        obtain ⟨hσSch, hpair⟩ := mem_filter.1 hσ
        have hlen_eq : σ.length = l := congrArg Prod.fst hpair
        have hend_eq : endV σ = y := congrArg Prod.snd hpair
        obtain ⟨q, _, _, _, _, hnbw, htri⟩ := hσ_props σ hσSch
        have hlast : (pv_multi_opStateVerts (pv_multi_canonOrd H) (J.erase u_k, v_k) σ).getLast? = some q.2 :=
          (mem_filter.1 hnbw).2.2
        have hqy : q.2 = y := by
          rw [← hend_eq]; simp [endV, hlast]
        subst hqy; rw [hlen_eq] at htri ⊢
        have hgy : g q.2 = afn q.2 := if_pos hyY
        rw [hgy]
        have hpow0 : (0 : ℝ) ≤ ((d : ℝ)⁻¹) ^ l := by positivity
        calc ((d : ℝ)⁻¹) ^ l = ((d : ℝ)⁻¹) ^ l * 1 := (mul_one _).symm
          _ ≤ ((d : ℝ)⁻¹) ^ l * (Real.exp (η * l) * afn v_k * afn q.2) :=
              mul_le_mul_of_nonneg_left htri hpow0
          _ = afn v_k * (Real.exp (η * l) * ((d : ℝ)⁻¹) ^ l * afn q.2) := by ring
      have hcard_le : Fib.card ≤
          ((SCGen.nbw G l).filter (fun c => c.head? = some v_k ∧ c.getLast? = some y)).card := by
        refine Finset.card_le_card_of_injOn
          (pv_multi_opStateVerts (pv_multi_canonOrd H) (J.erase u_k, v_k)) ?_ ?_
        · intro σ hσ
          obtain ⟨hσSch, hpair⟩ := mem_filter.1 hσ
          have hlen_eq : σ.length = l := congrArg Prod.fst hpair
          have hend_eq : endV σ = y := congrArg Prod.snd hpair
          obtain ⟨q, _, _, _, _, hnbw, _⟩ := hσ_props σ hσSch
          have hlast : (pv_multi_opStateVerts (pv_multi_canonOrd H) (J.erase u_k, v_k) σ).getLast? = some q.2 :=
            (mem_filter.1 hnbw).2.2
          have hqy : q.2 = y := by
            rw [← hend_eq]; simp [endV, hlast]
          rwa [← hlen_eq, ← hqy]
        · intro σ₁ h1 σ₂ h2 heq
          obtain ⟨q₁, hq₁, _⟩ := hσ_props σ₁ (mem_filter.1 h1).1
          obtain ⟨q₂, hq₂, _⟩ := hσ_props σ₂ (mem_filter.1 h2).1
          exact pv_multi_opStateVerts_inj (pv_multi_canonOrd_valid H) σ₁ σ₂ _
            (by rw [hq₁]; simp) (by rw [hq₂]; simp) heq
      calc ∑ σ ∈ Fib, ((d : ℝ)⁻¹) ^ σ.length
          ≤ ∑ _σ ∈ Fib, afn v_k * (Real.exp (η * l) * ((d : ℝ)⁻¹) ^ l * g y) :=
            sum_le_sum hle_each
        _ = (Fib.card : ℝ) * (afn v_k * (Real.exp (η * l) * ((d : ℝ)⁻¹) ^ l * g y)) := by
            rw [sum_const, nsmul_eq_mul]
        _ ≤ (((SCGen.nbw G l).filter (fun c => c.head? = some v_k ∧ c.getLast? = some y)).card : ℝ) *
              (afn v_k * (Real.exp (η * l) * ((d : ℝ)⁻¹) ^ l * g y)) := by
            refine mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) ?_
            exact mul_nonneg (hafn0 _) (mul_nonneg (mul_nonneg (Real.exp_pos _).le (by positivity)) (hg0 _))
        _ = afn v_k * (Real.exp (η * l) * nbP G d l v_k y * g y) := by unfold nbP; ring
    calc ∑ σ ∈ Sch, ((d : ℝ)⁻¹) ^ σ.length
        = ∑ ly ∈ (Icc 1 (Fintype.card V)) ×ˢ YΓ,
            ∑ σ ∈ Sch.filter (fun σ => (σ.length, endV σ) = ly), ((d : ℝ)⁻¹) ^ σ.length :=
          (Finset.sum_fiberwise_of_maps_to hmap_pair _).symm
      _ ≤ ∑ ly ∈ (Icc 1 (Fintype.card V)) ×ˢ YΓ,
            afn v_k * (Real.exp (η * ly.1) * nbP G d ly.1 v_k ly.2 * g ly.2) := sum_le_sum hfiber
      _ = afn v_k * ∑ l ∈ Icc 1 (Fintype.card V), Real.exp (η * l) *
            ∑ y ∈ YΓ, nbP G d l v_k y * g y := by
          rw [Finset.sum_product]
          simp_rw [← mul_sum]
          congr 1; refine sum_congr rfl fun l _ => ?_
          rw [mul_sum]; refine sum_congr rfl fun y _ => by ring
      _ = afn v_k * P' v_k := by
          congr 1; refine sum_congr rfl fun l _ => ?_
          congr 1
          refine (Finset.sum_subset (subset_univ YΓ) ?_).trans rfl
          intro y _ hy; simp [g, hy]
  -- Map `armIdxs` injectively into `VΓ` via `k ↦ (opVerts i Γ)[k + 1]`.
  have hsum_VΓ : ∑ k ∈ armIdxs,
      (if hk : k < Γ.length then
        let u_k := (opVerts i Γ)[k]'(by omega)
        let v_k := (opVerts i Γ)[k + 1]'(by omega)
        let D_k := (J.erase u_k) \ Γ[k].1
        let S_k := pv_multi_hitSet (pv_multi_canonOrd H) (J.erase u_k) v_k D_k d
        (∑ σ ∈ S_k.filter (fun σ =>
            ∃ w ∈ pv_multi_opStateVerts (pv_multi_canonOrd H) (J.erase u_k, v_k) σ, w ∈ W),
          ((d : ℝ)⁻¹) ^ σ.length) ^ β
      else 0) ≤ ∑ v ∈ VΓ, (afn v) ^ β * (P' v) ^ β := by
    let fidx : ℕ → V := fun k => if hk : k < Γ.length then (opVerts i Γ)[k + 1]'(by omega) else i
    have hinj : Set.InjOn fidx (armIdxs : Set ℕ) := by
      intro k₁ h1 k₂ h2 heq
      have hk1 := harm k₁ h1; have hk2 := harm k₂ h2
      simp only [fidx, dif_pos hk1, dif_pos hk2] at heq
      have := (List.nodup_iff_injective_getElem.1 hnd)
        (a₁ := ⟨k₁ + 1, by omega⟩) (a₂ := ⟨k₂ + 1, by omega⟩) heq
      simp only [Fin.mk.injEq] at this; omega
    have hsub_im : armIdxs.image fidx ⊆ VΓ := by
      intro v hv
      obtain ⟨k, hk, rfl⟩ := mem_image.1 hv
      simp only [fidx, dif_pos (harm k hk)]
      exact List.mem_toFinset.2 (List.getElem_mem _)
    calc _ ≤ ∑ k ∈ armIdxs, ((afn (fidx k)) ^ β * (P' (fidx k)) ^ β) := by
          refine sum_le_sum fun k hk_in => ?_
          have hk : k < Γ.length := harm k hk_in
          simp only [fidx, dif_pos hk]
          rw [← Real.mul_rpow (hafn0 _) (hP'0 _)]
          exact Real.rpow_le_rpow (sum_nonneg fun _ _ => by positivity) (hpt k hk) hβ_pos.le
      _ = ∑ v ∈ armIdxs.image fidx, ((afn v) ^ β * (P' v) ^ β) :=
          (Finset.sum_image (f := fun v => (afn v) ^ β * (P' v) ^ β)
            (fun k₁ h1 k₂ h2 heq => hinj h1 h2 heq)).symm
      _ ≤ ∑ v ∈ VΓ, (afn v) ^ β * (P' v) ^ β :=
          sum_le_sum_of_subset_of_nonneg hsub_im fun v _ _ =>
            mul_nonneg (Real.rpow_nonneg (hafn0 v) _) (Real.rpow_nonneg (hP'0 v) _)
  -- Apply Hölder on `VΓ` with `(pH, qH)`!
  have hholder := Real.inner_le_Lp_mul_Lq_of_nonneg (s := VΓ) hHC
    (fun v _ => Real.rpow_nonneg (hafn0 v) β) (fun v _ => Real.rpow_nonneg (hP'0 v) β)
  -- Bound the `YΓ` L2 norm by `Knbr * ∑_{v ∈ VΓ} afn v ^ 2`.
  have hYΓ_L2 : ∑ y : V, g y ^ 2 ≤ Knbr * ∑ v ∈ VΓ, afn v ^ 2 := by
    have hg_eq : ∑ y : V, g y ^ 2 = ∑ y ∈ YΓ, afn y ^ 2 := by
      rw [← Finset.sum_subset (subset_univ YΓ)]
      · exact sum_congr rfl fun y hy => by simp [g, hy]
      · intro y _ hy; simp [g, hy]
    rw [hg_eq]
    calc ∑ y ∈ YΓ, afn y ^ 2
        ≤ ∑ v ∈ VΓ, ∑ y ∈ insert v (H.neighborFinset v), afn y ^ 2 :=
          pv_multi_sum_biUnion_le VΓ _ (fun y => afn y ^ 2) (fun _ => sq_nonneg _)
      _ ≤ ∑ v ∈ VΓ, ∑ _y ∈ insert v (H.neighborFinset v), (Real.exp (2 * η) * afn v ^ 2) := by
          refine sum_le_sum fun v _ => sum_le_sum fun y hy => ?_
          have hvw : v = y ∨ H.Adj v y := by
            rcases mem_insert.1 hy with rfl | hy'
            · exact Or.inl rfl
            · exact Or.inr ((H.mem_neighborFinset _ _).1 hy')
          have h1 := pv_multi_expDistWt_le_of_adj (B := W) hη hvw
          calc afn y ^ 2 ≤ (Real.exp η * afn v) ^ 2 := pow_le_pow_left₀ (hafn0 y) h1 2
            _ = Real.exp (2 * η) * afn v ^ 2 := by
                rw [mul_pow, sq (Real.exp η), ← Real.exp_add, show η + η = 2 * η by ring]
      _ ≤ ∑ v ∈ VΓ, Knbr * afn v ^ 2 := by
          refine sum_le_sum fun v _ => ?_
          rw [sum_const, nsmul_eq_mul]
          have hc : ((insert v (H.neighborFinset v)).card : ℝ) ≤ (d : ℝ) + 2 := by
            have h1 := card_insert_le v (H.neighborFinset v)
            rw [card_neighborFinset_eq_degree] at h1
            have h2 := hdeg v
            exact_mod_cast (show (insert v (H.neighborFinset v)).card ≤ d + 2 by omega)
          calc ((insert v (H.neighborFinset v)).card : ℝ) * (Real.exp (2 * η) * afn v ^ 2)
              ≤ ((d : ℝ) + 2) * (Real.exp (2 * η) * afn v ^ 2) :=
                mul_le_mul_of_nonneg_right hc (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
            _ = Knbr * afn v ^ 2 := by simp only [Knbr]; ring
      _ = Knbr * ∑ v ∈ VΓ, afn v ^ 2 := by rw [← mul_sum]
  -- Bound both Hölder factors in terms of `Swt := ∑ v ∈ VΓ, expDistWt H δ v W`.
  set Swt : ℝ := ∑ v ∈ VΓ, expDistWt H δ v W
  have hSwt0 : 0 ≤ Swt := sum_nonneg fun v _ => SCArms.expDistWt_nonneg H δ v W
  have hF1 : (∑ v ∈ VΓ, ((afn v) ^ β) ^ pH) ^ (1 / pH) ≤ Swt ^ (1 / pH) := by
    refine Real.rpow_le_rpow (sum_nonneg fun v _ => Real.rpow_nonneg (Real.rpow_nonneg (hafn0 v) _) _)
      (sum_le_sum fun v _ => ?_) (by positivity)
    rw [← Real.rpow_mul (hafn0 v)]
    exact pv_multi_expDistWt_rpow (by positivity) (by
      have heq : β * pH * η = δ₀ := by simp only [pH, δ₀]; ring
      linarith) v W
  have hF2 : (∑ v ∈ VΓ, ((P' v) ^ β) ^ qH) ^ (1 / qH) ≤ Cch * Swt ^ (β / 2) := by
    have hq_simp : ∀ v, ((P' v) ^ β) ^ qH = P' v ^ 2 := fun v => by
      rw [← Real.rpow_mul (hP'0 v), show β * qH = 2 by simp only [qH]; field_simp, Real.rpow_two]
    simp_rw [hq_simp]
    have h1q : 1 / qH = β / 2 := by simp only [qH]; field_simp
    rw [h1q]
    have hle1 : ∑ v ∈ VΓ, P' v ^ 2 ≤ ∑ v : V, P' v ^ 2 :=
      sum_le_sum_of_subset_of_nonneg (subset_univ VΓ) fun _ _ _ => sq_nonneg _
    have hle2 : ∑ v : V, P' v ^ 2 ≤ (M72 * Real.sqrt Knbr) ^ 2 * ∑ v ∈ VΓ, afn v ^ 2 := by
      have hsq : ∑ v : V, P' v ^ 2 ≤ (M72 * Real.sqrt (∑ y : V, g y ^ 2)) ^ 2 := by
        rw [← Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
        exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hP'L2 2
      calc ∑ v : V, P' v ^ 2
          ≤ M72 ^ 2 * (Real.sqrt (∑ y : V, g y ^ 2)) ^ 2 := by rw [mul_pow] at hsq; exact hsq
        _ = M72 ^ 2 * (∑ y : V, g y ^ 2) := by
            rw [Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
        _ ≤ M72 ^ 2 * (Knbr * ∑ v ∈ VΓ, afn v ^ 2) := mul_le_mul_of_nonneg_left hYΓ_L2 (sq_nonneg _)
        _ = (M72 * Real.sqrt Knbr) ^ 2 * ∑ v ∈ VΓ, afn v ^ 2 := by
            rw [mul_pow, Real.sq_sqrt hKnbr]; ring
    have hle3 : ∑ v ∈ VΓ, afn v ^ 2 ≤ Swt := by
      refine sum_le_sum fun v _ => ?_
      rw [← Real.rpow_two]
      exact pv_multi_expDistWt_rpow (by norm_num) (by
        have hδ₀_le : δ₀ ≤ 2 * η := by
          simp only [δ₀]; rw [div_le_iff₀ h2mβ]; nlinarith
        linarith) v W
    have htot : ∑ v ∈ VΓ, P' v ^ 2 ≤ (M72 * Real.sqrt Knbr) ^ 2 * Swt :=
      hle1.trans (hle2.trans (mul_le_mul_of_nonneg_left hle3 (sq_nonneg _)))
    calc (∑ v ∈ VΓ, P' v ^ 2) ^ (β / 2)
        ≤ ((M72 * Real.sqrt Knbr) ^ 2 * Swt) ^ (β / 2) :=
          Real.rpow_le_rpow (sum_nonneg fun _ _ => sq_nonneg _) htot (by positivity)
      _ = ((M72 * Real.sqrt Knbr) ^ 2) ^ (β / 2) * Swt ^ (β / 2) :=
          Real.mul_rpow (sq_nonneg _) hSwt0
      _ = Cch * Swt ^ (β / 2) := by
          congr 1; rw [← Real.rpow_natCast, ← Real.rpow_mul (mul_nonneg hM72 (Real.sqrt_nonneg _))]
          simp only [Cch]; congr 1; push_cast; ring
  have hcombine : Swt ^ (1 / pH) * (Cch * Swt ^ (β / 2)) = Cch * Swt := by
    by_cases h0 : Swt = 0
    · rw [h0, Real.zero_rpow (by positivity), Real.zero_rpow (by positivity)]; ring
    · rw [show Swt ^ (1 / pH) * (Cch * Swt ^ (β / 2)) = Cch * (Swt ^ (1 / pH) * Swt ^ (β / 2)) by ring,
        ← Real.rpow_add (lt_of_le_of_ne hSwt0 (Ne.symm h0)),
        show 1 / pH + β / 2 = 1 by simp only [pH]; field_simp; ring, Real.rpow_one]
  calc _ ≤ ∑ v ∈ VΓ, (afn v) ^ β * (P' v) ^ β := hsum_VΓ
    _ ≤ (∑ v ∈ VΓ, ((afn v) ^ β) ^ pH) ^ (1 / pH) * (∑ v ∈ VΓ, ((P' v) ^ β) ^ qH) ^ (1 / qH) :=
        hholder
    _ ≤ Swt ^ (1 / pH) * (Cch * Swt ^ (β / 2)) :=
        mul_le_mul hF1 hF2 (Real.rpow_nonneg (sum_nonneg fun _ _ => Real.rpow_nonneg (Real.rpow_nonneg (hP'0 _) _) _) _)
          (Real.rpow_nonneg hSwt0 _)
    _ = Cch * Swt := hcombine

/-- Along a `Nodup` forest chain starting at a root `i ∈ X`, depths increase by `1` per step
and each step moves from parent to child. -/
private lemma pv_multi_init_arm_par {H : SimpleGraph V} {X : Finset V} {par : V → Option V}
    (hpar : IsBFSForest H X par) {L : List V} {i : V}
    (hnd : L.Nodup) (hch : L.IsChain (fun u w => IsForestEdge par s(u, w)))
    (hiX : i ∈ X) (hhead : L.head? = some i) :
    (∀ r (hr : r < L.length), depth H X L[r] = r) ∧
    (∀ r (hr : r + 1 < L.length), par (L[r + 1]'hr) = some (L[r]'(by omega))) := by
  have hne : L ≠ [] := by intro h; subst h; simp at hhead
  have hL0 : L[0]'(List.length_pos_of_ne_nil hne) = i := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (List.length_pos_of_ne_nil hne)] at hhead
    exact Option.some.inj hhead
  have hstep : ∀ r (hr : r + 1 < L.length), par (L[r + 1]'hr) = some (L[r]'(by omega)) := by
    intro r hr
    cases L with
    | nil => simp at hr
    | cons a rest =>
      cases rest with
      | nil => simp at hr
      | cons b rest' =>
        have ha : a = i := Option.some.inj hhead
        subst a
        have hch1 := List.isChain_cons_cons.1 hch
        have hpar_i : par i = none := (hpar i).2 (Or.inl hiX)
        have hpar_b : par b = some i := by
          rcases pv_multi_forestEdge_iff.1 hch1.1 with hp | hp
          · rw [hpar_i] at hp; exact absurd hp (by simp)
          · exact hp
        have hup := pv_multi_forest_chain_up (i :: b :: rest') hnd hch i b rest' rfl hpar_b
        exact hup r hr
  refine ⟨?_, hstep⟩
  intro r hr
  induction r with
  | zero => rw [hL0]; exact SCForest.N.fd_depth_mem hiX
  | succ r ih =>
    have hp := hstep r hr
    have hdp := (pv_multi_par_step hpar hp).2.2.2.1
    have := ih (by omega)
    omega

/-- Along a `Nodup` forest chain ending at a root `j ∈ X`, depths decrease by `1` per step
and each step moves from child to parent. -/
private lemma pv_multi_fin_arm_par {H : SimpleGraph V} {X : Finset V} {par : V → Option V}
    (hpar : IsBFSForest H X par) {L : List V} {j : V}
    (hnd : L.Nodup) (hch : L.IsChain (fun u w => IsForestEdge par s(u, w)))
    (hjX : j ∈ X) (hlast : L.getLast? = some j) :
    (∀ r (hr : r < L.length), depth H X L[r] = L.length - 1 - r) ∧
    (∀ r (hr : r + 1 < L.length), par (L[r]'(by omega)) = some (L[r + 1]'hr)) := by
  have hrev_ch : L.reverse.IsChain (fun u w => IsForestEdge par s(u, w)) := by
    rw [List.isChain_reverse]
    refine hch.imp ?_
    intro a b hab; rwa [Sym2.eq_swap]
  have hrev_head : L.reverse.head? = some j := by rwa [List.head?_reverse]
  obtain ⟨hd, hp⟩ := pv_multi_init_arm_par hpar (List.nodup_reverse.2 hnd) hrev_ch hjX hrev_head
  refine ⟨fun r hr => ?_, fun r hr => ?_⟩
  · have hidx : L.length - 1 - r < L.reverse.length := by simp; omega
    have h1 := hd (L.length - 1 - r) hidx
    rw [List.getElem_reverse] at h1
    have heq : L.length - 1 - (L.length - 1 - r) = r := by omega
    simpa [heq] using h1
  · have hidx : L.length - 2 - r + 1 < L.reverse.length := by simp; omega
    have h1 := hp (L.length - 2 - r) hidx
    rw [List.getElem_reverse, List.getElem_reverse] at h1
    have heq1 : L.length - 1 - (L.length - 2 - r + 1) = r := by omega
    have heq2 : L.length - 1 - (L.length - 2 - r) = r + 1 := by omega
    simpa [heq1, heq2] using h1

/-- Two-sided geometric sum `∑_{m < N} r^{|m - d₀|} ≤ 2 / (1 - r)` for `0 ≤ r < 1`. -/
private lemma pv_multi_geom_abs_sum {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (d₀ N : ℕ) :
    ∑ m ∈ range N, r ^ ((m - d₀) + (d₀ - m)) ≤ 2 / (1 - r) := by
  have h1r : 0 < 1 - r := by linarith
  have hgeom : ∀ M : ℕ, ∑ k ∈ range M, r ^ k ≤ 1 / (1 - r) := fun M => by
    rw [geom_sum_eq hr1.ne, show (r ^ M - 1) / (r - 1) = (1 - r ^ M) / (1 - r) by
      have : r - 1 ≠ 0 := by linarith
      field_simp; ring]
    rw [div_le_div_iff_of_pos_right h1r]
    have : 0 ≤ r ^ M := pow_nonneg hr0 M
    linarith
  rw [← sum_filter_add_sum_filter_not (range N) (fun m => m ≤ d₀)]
  have hleft : ∑ m ∈ (range N).filter (fun m => m ≤ d₀), r ^ ((m - d₀) + (d₀ - m)) ≤ 1 / (1 - r) := by
    have hinj : Set.InjOn (fun m => d₀ - m) (((range N).filter (fun m => m ≤ d₀)) : Set ℕ) := by
      intro a ha b hb hab
      dsimp only at hab
      have ha' := (mem_filter.1 ha).2; have hb' := (mem_filter.1 hb).2; omega
    have hsub : ((range N).filter (fun m => m ≤ d₀)).image (fun m => d₀ - m) ⊆ range (d₀ + 1) := by
      intro k hk
      obtain ⟨m, hm, rfl⟩ := mem_image.1 hk
      have := (mem_filter.1 hm).2; rw [mem_range]; omega
    calc _ = ∑ m ∈ (range N).filter (fun m => m ≤ d₀), r ^ (d₀ - m) :=
          sum_congr rfl fun m hm => by have hmd := (mem_filter.1 hm).2; congr 1; omega
      _ = ∑ k ∈ ((range N).filter (fun m => m ≤ d₀)).image (fun m => d₀ - m), r ^ k :=
          (Finset.sum_image (fun a ha b hb hab => hinj ha hb hab)).symm
      _ ≤ ∑ k ∈ range (d₀ + 1), r ^ k :=
          sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => pow_nonneg hr0 k
      _ ≤ 1 / (1 - r) := hgeom (d₀ + 1)
  have hright : ∑ m ∈ (range N).filter (fun m => ¬ m ≤ d₀), r ^ ((m - d₀) + (d₀ - m)) ≤ 1 / (1 - r) := by
    have hinj : Set.InjOn (fun m => m - d₀) (((range N).filter (fun m => ¬ m ≤ d₀)) : Set ℕ) := by
      intro a ha b hb hab
      dsimp only at hab
      have ha' := (mem_filter.1 ha).2; have hb' := (mem_filter.1 hb).2; omega
    have hsub : ((range N).filter (fun m => ¬ m ≤ d₀)).image (fun m => m - d₀) ⊆ range (N + 1) := by
      intro k hk
      obtain ⟨m, hm, rfl⟩ := mem_image.1 hk
      have := mem_range.1 (mem_filter.1 hm).1; rw [mem_range]; omega
    calc _ = ∑ m ∈ (range N).filter (fun m => ¬ m ≤ d₀), r ^ (m - d₀) :=
          sum_congr rfl fun m hm => by have hmd := (mem_filter.1 hm).2; congr 1; omega
      _ = ∑ k ∈ ((range N).filter (fun m => ¬ m ≤ d₀)).image (fun m => m - d₀), r ^ k :=
          (Finset.sum_image (fun a ha b hb hab => hinj ha hb hab)).symm
      _ ≤ ∑ k ∈ range (N + 1), r ^ k :=
          sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => pow_nonneg hr0 k
      _ ≤ 1 / (1 - r) := hgeom (N + 1)
  have hadd : 1 / (1 - r) + 1 / (1 - r) = 2 / (1 - r) := by ring
  linarith

/-- Single-segment forest bound for `S_for`: for a disjoint forest segment `F` in tree `y` with
attachment `wstar ∈ armSet y`, the sum of `d^{-|σ|}` over first-hit forest paths from `v ∈ armSet y`
ending in `N_for[F]` is at most `4 d (d + 2) * d^{-|depth v - depth wstar|}`. -/
private lemma pv_multi_s11_for_seg_bound {d : ℕ} (hd : 2 ≤ d)
    {H : SimpleGraph V} [DecidableRel H.Adj] {X : Finset V} {par : V → Option V}
    (hdeg : ∀ v, H.degree v ≤ d + 1) (hpar : IsBFSForest H X par)
    {y : V} (_hy : Rooted H X y)
    {F : List V} (_hFne : F ≠ []) (hFnd : F.Nodup)
    (hFch : F.IsChain (fun a b => IsForestEdge par s(a, b)))
    (_hFmem : ∀ z ∈ F, Rooted H X z ∧ treeRoot H X par z = treeRoot H X par y ∧
      z ∉ armSet H X par y)
    {wstar : V} (hwstar_spec : ∀ z ∈ F, ∀ u : V, (u = z ∨ IsForestEdge par s(z, u)) →
      depth H X wstar ≤ depth H X u ∧
      ∀ v ∈ armSet H X par y, ∀ P : List V, P.Nodup →
        P.IsChain (fun a b => IsForestEdge par s(a, b)) →
        P.head? = some v → P.getLast? = some u →
          (depth H X v - depth H X wstar) + (depth H X wstar - depth H X v) +
            (depth H X u - depth H X wstar) ≤ P.length - 1)
    {R0 : Finset V} {v : V} (hvR : v ∈ R0) (hvA : v ∈ armSet H X par y)
    (Sq : Finset (List (Fin d)))
    (hSq : ∀ σ ∈ Sq,
      let Lσ := pv_multi_opStateVerts (pv_multi_canonOrd H) (R0, v) σ
      (SCGen.opState (pv_multi_canonOrd H) (R0, v) σ).isSome ∧
      Lσ.IsChain (fun a b => IsForestEdge par s(a, b)) ∧
      ∃ z ∈ F, Lσ.getLast?.getD v = z ∨ IsForestEdge par s(z, Lσ.getLast?.getD v)) :
    ∑ σ ∈ Sq, ((d : ℝ)⁻¹) ^ σ.length ≤
      (4 * (d : ℝ) * ((d : ℝ) + 2)) *
        ((d : ℝ)⁻¹) ^ ((depth H X v - depth H X wstar) + (depth H X wstar - depth H X v)) := by
  classical
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hdinv_le1 : ((d : ℝ)⁻¹) ≤ 1 := by
    rw [inv_le_one₀ hd_pos]; linarith
  set distVW := (depth H X v - depth H X wstar) + (depth H X wstar - depth H X v)
  let endV : List (Fin d) → V := fun σ =>
    (pv_multi_opStateVerts (pv_multi_canonOrd H) (R0, v) σ).getLast?.getD v
  set NforF : Finset V := F.toFinset.biUnion (fun z =>
    (insert z (H.neighborFinset z)).filter (fun u => u = z ∨ IsForestEdge par s(z, u)))
  have hmap : ∀ σ ∈ Sq, endV σ ∈ NforF := by
    intro σ hσ
    obtain ⟨_, _, z, hzF, hzu⟩ := hSq σ hσ
    refine mem_biUnion.2 ⟨z, List.mem_toFinset.2 hzF, mem_filter.2 ⟨?_, hzu⟩⟩
    rcases hzu with heq | hfe
    · change endV σ = z at heq; rw [heq]; exact mem_insert_self _ _
    · rcases pv_multi_forestEdge_iff.1 hfe with hp | hp
      · exact mem_insert_of_mem ((H.mem_neighborFinset _ _).2 (pv_multi_par_step hpar hp).2.2.1)
      · exact mem_insert_of_mem ((H.mem_neighborFinset _ _).2 (pv_multi_par_step hpar hp).2.2.1.symm)
  have hinj : Set.InjOn endV (Sq : Set (List (Fin d))) := by
    intro σ₁ h1 σ₂ h2 heq
    obtain ⟨hs1, hch1, _⟩ := hSq σ₁ h1
    obtain ⟨hs2, hch2, _⟩ := hSq σ₂ h2
    obtain ⟨q₁, hq₁⟩ := Option.isSome_iff_exists.1 hs1
    obtain ⟨q₂, hq₂⟩ := Option.isSome_iff_exists.1 hs2
    obtain ⟨_, hhead1, hlast1, hnd1, _, _⟩ :=
      pv_multi_opStateVerts_spec (pv_multi_canonOrd_valid H) σ₁ (R0, v) q₁ hvR hq₁
    obtain ⟨_, hhead2, hlast2, hnd2, _, _⟩ :=
      pv_multi_opStateVerts_spec (pv_multi_canonOrd_valid H) σ₂ (R0, v) q₂ hvR hq₂
    have he1 : endV σ₁ = q₁.2 := by simp [endV, hlast1]
    have he2 : endV σ₂ = q₂.2 := by simp [endV, hlast2]
    have hqeq : q₁.2 = q₂.2 := he1.symm.trans (heq.trans he2)
    have hLeq := pv_multi_forest_path_unique hpar hnd1 hnd2 hch1 hch2
      (hhead1.trans hhead2.symm) (hlast1.trans (hqeq ▸ hlast2).symm)
    exact pv_multi_opStateVerts_inj (pv_multi_canonOrd_valid H) σ₁ σ₂ _ hs1 hs2 hLeq
  have hlen_bd : ∀ σ ∈ Sq,
      ((d : ℝ)⁻¹) ^ σ.length ≤
        ((d : ℝ)⁻¹) ^ distVW * ((d : ℝ)⁻¹) ^ (depth H X (endV σ) - depth H X wstar) := by
    intro σ hσ
    obtain ⟨hs, hch, z, hzF, hzu⟩ := hSq σ hσ
    obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 hs
    obtain ⟨hlen, hhead, hlast, hnd, _, _⟩ :=
      pv_multi_opStateVerts_spec (pv_multi_canonOrd_valid H) σ (R0, v) q hvR hq
    have he : endV σ = q.2 := by simp [endV, hlast]
    have hspec := (hwstar_spec z hzF (endV σ) hzu).2 v hvA _ hnd hch hhead (he ▸ hlast)
    have hge : distVW + (depth H X (endV σ) - depth H X wstar) ≤ σ.length := by
      have : (pv_multi_opStateVerts (pv_multi_canonOrd H) (R0, v) σ).length - 1 = σ.length := by omega
      omega
    rw [← pow_add]
    exact pow_le_pow_of_le_one (by positivity) hdinv_le1 hge
  have hsum_N : ∑ u ∈ NforF, ((d : ℝ)⁻¹) ^ (depth H X u - depth H X wstar) ≤
      4 * (d : ℝ) * ((d : ℝ) + 2) := by
    have hstep1 : ∑ u ∈ NforF, ((d : ℝ)⁻¹) ^ (depth H X u - depth H X wstar) ≤
        ∑ z ∈ F.toFinset, ((d : ℝ) + 2) * (d : ℝ) *
          ((d : ℝ)⁻¹) ^ (depth H X z - depth H X wstar) := by
      calc ∑ u ∈ NforF, ((d : ℝ)⁻¹) ^ (depth H X u - depth H X wstar)
          ≤ ∑ z ∈ F.toFinset,
              ∑ u ∈ (insert z (H.neighborFinset z)).filter (fun u => u = z ∨ IsForestEdge par s(z, u)),
                ((d : ℝ)⁻¹) ^ (depth H X u - depth H X wstar) :=
            pv_multi_sum_biUnion_le F.toFinset _ _ (fun _ => by positivity)
        _ ≤ ∑ z ∈ F.toFinset,
              ∑ _u ∈ (insert z (H.neighborFinset z)).filter (fun u => u = z ∨ IsForestEdge par s(z, u)),
                (d : ℝ) * ((d : ℝ)⁻¹) ^ (depth H X z - depth H X wstar) := by
            refine sum_le_sum fun z hz => sum_le_sum fun u hu => ?_
            have hzF := List.mem_toFinset.1 hz
            have hzu := (mem_filter.1 hu).2
            have hdwu := (hwstar_spec z hzF u hzu).1
            have hdwz := (hwstar_spec z hzF z (Or.inl rfl)).1
            have hdz_le : depth H X z ≤ depth H X u + 1 := by
              rcases hzu with rfl | hfe
              · omega
              · rcases pv_multi_forestEdge_iff.1 hfe with hp | hp
                · have := (pv_multi_par_step hpar hp).2.2.2.1; omega
                · have := (pv_multi_par_step hpar hp).2.2.2.1; omega
            have hexp : depth H X z - depth H X wstar ≤ (depth H X u - depth H X wstar) + 1 := by omega
            calc ((d : ℝ)⁻¹) ^ (depth H X u - depth H X wstar)
                = (d : ℝ) * ((d : ℝ)⁻¹) ^ ((depth H X u - depth H X wstar) + 1) := by
                  rw [pow_succ', ← mul_assoc, mul_inv_cancel₀ hd_pos.ne', one_mul]
              _ ≤ (d : ℝ) * ((d : ℝ)⁻¹) ^ (depth H X z - depth H X wstar) :=
                  mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by positivity) hdinv_le1 hexp) hd_pos.le
        _ ≤ ∑ z ∈ F.toFinset, ((d : ℝ) + 2) * (d : ℝ) *
              ((d : ℝ)⁻¹) ^ (depth H X z - depth H X wstar) := by
            refine sum_le_sum fun z _ => ?_
            rw [sum_const, nsmul_eq_mul, ← mul_assoc]
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            refine mul_le_mul_of_nonneg_right ?_ hd_pos.le
            have h1 : ((insert z (H.neighborFinset z)).filter
                (fun u => u = z ∨ IsForestEdge par s(z, u))).card ≤ (insert z (H.neighborFinset z)).card :=
              card_filter_le _ _
            have h2 := card_insert_le z (H.neighborFinset z)
            rw [card_neighborFinset_eq_degree] at h2
            have h3 := hdeg z
            have h4 : ((insert z (H.neighborFinset z)).filter
                (fun u => u = z ∨ IsForestEdge par s(z, u))).card ≤ d + 2 := by omega
            have h5 : (((insert z (H.neighborFinset z)).filter
                (fun u => u = z ∨ IsForestEdge par s(z, u))).card : ℝ) ≤ ((d + 2 : ℕ) : ℝ) := by
              exact_mod_cast h4
            simpa only [Nat.cast_add, Nat.cast_ofNat] using h5
    -- Bound `∑ z ∈ F.toFinset, d^{-(depth z - depth wstar)} ≤ 4` using depth multiplicity ≤ 2!
    set M : ℕ := F.toFinset.sup (depth H X) + 1
    have hmap_dep : ∀ z ∈ F.toFinset, depth H X z - depth H X wstar ∈ range M := fun z hz => by
      rw [mem_range]
      have : depth H X z ≤ F.toFinset.sup (depth H X) := le_sup (f := depth H X) hz
      omega
    have hsum_F : ∑ z ∈ F.toFinset, ((d : ℝ)⁻¹) ^ (depth H X z - depth H X wstar) ≤ 4 := by
      rw [← Finset.sum_fiberwise_of_maps_to hmap_dep]
      calc ∑ m ∈ range M, ∑ z ∈ F.toFinset.filter (fun z => depth H X z - depth H X wstar = m),
              ((d : ℝ)⁻¹) ^ (depth H X z - depth H X wstar)
          = ∑ m ∈ range M, ((F.toFinset.filter (fun z => depth H X z - depth H X wstar = m)).card : ℝ) *
              ((d : ℝ)⁻¹) ^ m := by
            refine sum_congr rfl fun m _ => ?_
            rw [sum_congr rfl fun z hz => by rw [(mem_filter.1 hz).2], sum_const, nsmul_eq_mul]
        _ ≤ ∑ m ∈ range M, (2 : ℝ) * ((d : ℝ)⁻¹) ^ m := by
            refine sum_le_sum fun m _ => mul_le_mul_of_nonneg_right ?_ (by positivity)
            have hsub : F.toFinset.filter (fun z => depth H X z - depth H X wstar = m) ⊆
                F.toFinset.filter (fun z => depth H X z = depth H X wstar + m) := by
              intro z hz
              obtain ⟨hzF, hm⟩ := mem_filter.1 hz
              have hdwz := (hwstar_spec z (List.mem_toFinset.1 hzF) z (Or.inl rfl)).1
              exact mem_filter.2 ⟨hzF, by omega⟩
            have h2 := (card_le_card hsub).trans
              ((pv_multi_forest_depth_card_le_two hpar F hFnd hFch).1 (depth H X wstar + m))
            exact_mod_cast h2
        _ = 2 * ∑ m ∈ range M, ((d : ℝ)⁻¹) ^ m := by rw [← mul_sum]
        _ ≤ 2 * (1 / (1 - (d : ℝ)⁻¹)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
            have hdinv_lt : (d : ℝ)⁻¹ < 1 := by rw [inv_lt_one₀ hd_pos]; linarith
            rw [geom_sum_eq hdinv_lt.ne,
              show ((d : ℝ)⁻¹ ^ M - 1) / ((d : ℝ)⁻¹ - 1) = (1 - (d : ℝ)⁻¹ ^ M) / (1 - (d : ℝ)⁻¹) by
                have hne1 : (d : ℝ)⁻¹ - 1 ≠ 0 := by linarith
                have hne2 : 1 - (d : ℝ)⁻¹ ≠ 0 := by linarith
                rw [div_eq_div_iff hne1 hne2]; ring]
            rw [div_le_div_iff_of_pos_right (by linarith)]
            have : (0 : ℝ) ≤ (d : ℝ)⁻¹ ^ M := by positivity
            linarith
        _ ≤ 4 := by
            have h12 : (1 / 2 : ℝ) ≤ 1 - (d : ℝ)⁻¹ := by
              have : (d : ℝ)⁻¹ ≤ 1 / 2 := by
                rw [inv_le_comm₀ hd_pos (by norm_num : (0 : ℝ) < 1 / 2)]; norm_num; exact hd
              linarith
            have : 1 / (1 - (d : ℝ)⁻¹) ≤ 2 := by
              rw [div_le_iff₀ (by linarith)]; linarith
            linarith
    calc ∑ u ∈ NforF, ((d : ℝ)⁻¹) ^ (depth H X u - depth H X wstar)
        ≤ ∑ z ∈ F.toFinset, ((d : ℝ) + 2) * (d : ℝ) *
            ((d : ℝ)⁻¹) ^ (depth H X z - depth H X wstar) := hstep1
      _ = ((d : ℝ) + 2) * (d : ℝ) *
            ∑ z ∈ F.toFinset, ((d : ℝ)⁻¹) ^ (depth H X z - depth H X wstar) := by rw [← mul_sum]
      _ ≤ ((d : ℝ) + 2) * (d : ℝ) * 4 := mul_le_mul_of_nonneg_left hsum_F (by positivity)
      _ = 4 * (d : ℝ) * ((d : ℝ) + 2) := by ring
  calc ∑ σ ∈ Sq, ((d : ℝ)⁻¹) ^ σ.length
      ≤ ∑ σ ∈ Sq, ((d : ℝ)⁻¹) ^ distVW * ((d : ℝ)⁻¹) ^ (depth H X (endV σ) - depth H X wstar) :=
        sum_le_sum hlen_bd
    _ = ((d : ℝ)⁻¹) ^ distVW * ∑ σ ∈ Sq, ((d : ℝ)⁻¹) ^ (depth H X (endV σ) - depth H X wstar) := by
        rw [← mul_sum]
    _ = ((d : ℝ)⁻¹) ^ distVW * ∑ u ∈ Sq.image endV, ((d : ℝ)⁻¹) ^ (depth H X u - depth H X wstar) := by
        rw [Finset.sum_image (fun a ha b hb hab => hinj ha hb hab)]
    _ ≤ ((d : ℝ)⁻¹) ^ distVW * ∑ u ∈ NforF, ((d : ℝ)⁻¹) ^ (depth H X u - depth H X wstar) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
        intro u hu; obtain ⟨σ, hσ, rfl⟩ := mem_image.1 hu; exact hmap σ hσ
    _ ≤ ((d : ℝ)⁻¹) ^ distVW * (4 * (d : ℝ) * ((d : ℝ) + 2)) :=
        mul_le_mul_of_nonneg_left hsum_N (by positivity)
    _ = (4 * (d : ℝ) * ((d : ℝ) + 2)) * ((d : ℝ)⁻¹) ^ distVW := mul_comm _ _

/-- Helper for `pv_multi_s11_for`: properties of a forest-only hit `σ ∈ S_for(k)`, including that
`S_for(k)` is empty on the initial arm and only hits indices `≤ D.bIdx` on the final arm. -/
private lemma pv_multi_s11_for_props {d : ℕ}
    {H : SimpleGraph V} [DecidableRel H.Adj] {X : Finset V} {par : V → Option V}
    (hpar : IsBFSForest H X par) {Y' : Finset V} (hY'X : Y' ⊆ X) {L : ℕ} {u : V → ℝ} {ω : Finset V}
    {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder H ord)
    {i j : V} (hiY' : i ∈ Y') (hjY' : j ∈ Y')
    {Γ : List (Finset V × V)}
    (hΓ : Γ ∈ SCGen.opaths ord (jSet H (extAct d X u) (crowdSet H X par L) ω) i j)
    (hiJ : i ∈ jSet H (extAct d X u) (crowdSet H X par L) ω)
    {D : MultiDecomp V} (hab : D.aIdx < D.bIdx) (hblt : D.bIdx < Γ.length)
    (hinit_ch : ((opVerts i Γ).take (D.aIdx + 1)).IsChain (fun u w => IsForestEdge par s(u, w)))
    (hfin_ch : ((opVerts i Γ).drop (D.bIdx + 1)).IsChain (fun u w => IsForestEdge par s(u, w))) :
    let J := jSet H (extAct d X u) (crowdSet H X par L) ω
    (∀ k (hk : k < Γ.length) (σ : List (Fin d)),
      let u_k := (opVerts i Γ)[k]'(by simp [opVerts]; omega)
      let v_k := (opVerts i Γ)[k + 1]'(by simp [opVerts]; omega)
      let D_k := (J.erase u_k) \ Γ[k].1
      let S_k := pv_multi_hitSet (pv_multi_canonOrd H) (J.erase u_k) v_k D_k d
      σ ∈ S_k.filter (fun σ =>
          ¬ ∃ w ∈ pv_multi_opStateVerts (pv_multi_canonOrd H) (J.erase u_k, v_k) σ,
            w ∈ wStar H X par J) →
      let Lσ := pv_multi_opStateVerts (pv_multi_canonOrd H) (J.erase u_k, v_k) σ
      ∃ q, SCGen.opState (pv_multi_canonOrd H) (J.erase u_k, v_k) σ = some q ∧
        1 ≤ σ.length ∧ Lσ.Nodup ∧ Lσ.IsChain (fun a b => IsForestEdge par s(a, b)) ∧
        Lσ.head? = some v_k ∧ Lσ.getLast? = some q.2 ∧ u_k ∉ Lσ ∧
        ∃ idx ≤ k, ∃ hidx : idx < (opVerts i Γ).length,
          q.2 = (opVerts i Γ)[idx]'hidx ∨ IsForestEdge par s((opVerts i Γ)[idx]'hidx, q.2)) ∧
    (∀ k (hka : k < D.aIdx),
      let u_k := (opVerts i Γ)[k]'(by simp [opVerts]; omega)
      let v_k := (opVerts i Γ)[k + 1]'(by simp [opVerts]; omega)
      let D_k := (J.erase u_k) \ Γ[k].1
      let S_k := pv_multi_hitSet (pv_multi_canonOrd H) (J.erase u_k) v_k D_k d
      S_k.filter (fun σ =>
          ¬ ∃ w ∈ pv_multi_opStateVerts (pv_multi_canonOrd H) (J.erase u_k, v_k) σ,
            w ∈ wStar H X par J) = ∅) ∧
    (∀ k (hk_lo : D.bIdx + 1 ≤ k) (hk : k < Γ.length) (σ : List (Fin d)),
      let u_k := (opVerts i Γ)[k]'(by simp [opVerts]; omega)
      let v_k := (opVerts i Γ)[k + 1]'(by simp [opVerts]; omega)
      let D_k := (J.erase u_k) \ Γ[k].1
      let S_k := pv_multi_hitSet (pv_multi_canonOrd H) (J.erase u_k) v_k D_k d
      σ ∈ S_k.filter (fun σ =>
          ¬ ∃ w ∈ pv_multi_opStateVerts (pv_multi_canonOrd H) (J.erase u_k, v_k) σ,
            w ∈ wStar H X par J) →
      ∃ idx ≤ D.bIdx, ∃ hidx : idx < (opVerts i Γ).length,
        let w := (pv_multi_opStateVerts (pv_multi_canonOrd H) (J.erase u_k, v_k) σ).getLast?.getD v_k
        w = (opVerts i Γ)[idx]'hidx ∨ IsForestEdge par s((opVerts i Γ)[idx]'hidx, w)) := by
  classical
  dsimp only
  set J := jSet H (extAct d X u) (crowdSet H X par L) ω
  obtain ⟨hordΓ, hnd, hch, hlast, hmemJ, _⟩ := pv_multi_opathsN_spec hord _ J i j Γ hiJ hΓ
  have hVlen : (opVerts i Γ).length = Γ.length + 1 := by simp [opVerts]
  have hrooted : ∀ k (hk : k < (opVerts i Γ).length), Rooted H X (opVerts i Γ)[k] := by
    intro k hk
    induction k with
    | zero => exact ⟨i, hY'X hiY', Reachable.refl _⟩
    | succ k ih =>
      exact SCForest.N.fd_rooted_of_adj (ih (by omega))
        (List.isChain_iff_getElem.1 hch k (by omega)).symm
  have hfor_props : ∀ k (hk : k < Γ.length) (σ : List (Fin d)),
      let u_k := (opVerts i Γ)[k]'(by omega)
      let v_k := (opVerts i Γ)[k + 1]'(by omega)
      let D_k := (J.erase u_k) \ Γ[k].1
      let S_k := pv_multi_hitSet (pv_multi_canonOrd H) (J.erase u_k) v_k D_k d
      σ ∈ S_k.filter (fun σ =>
          ¬ ∃ w ∈ pv_multi_opStateVerts (pv_multi_canonOrd H) (J.erase u_k, v_k) σ,
            w ∈ wStar H X par J) →
      let Lσ := pv_multi_opStateVerts (pv_multi_canonOrd H) (J.erase u_k, v_k) σ
      ∃ q, SCGen.opState (pv_multi_canonOrd H) (J.erase u_k, v_k) σ = some q ∧
        1 ≤ σ.length ∧ Lσ.Nodup ∧ Lσ.IsChain (fun a b => IsForestEdge par s(a, b)) ∧
        Lσ.head? = some v_k ∧ Lσ.getLast? = some q.2 ∧ u_k ∉ Lσ ∧
        ∃ idx ≤ k, ∃ hidx : idx < (opVerts i Γ).length,
          q.2 = (opVerts i Γ)[idx]'hidx ∨ IsForestEdge par s((opVerts i Γ)[idx]'hidx, q.2) := by
    intro k hk σ
    dsimp only
    intro hσ
    set u_k := (opVerts i Γ)[k]'(by omega)
    set v_k := (opVerts i Γ)[k + 1]'(by omega)
    set D_k := (J.erase u_k) \ Γ[k].1
    obtain ⟨hsub_k, hmem_k⟩ := pv_multi_isOrdPath_step_subset hord Γ J i hordΓ k hk
    have hv_eq : Γ[k].2 = v_k := by simp [v_k, opVerts]
    have hv_in_R : v_k ∈ J.erase u_k := hsub_k (hv_eq ▸ hmem_k)
    have hv_not_D : v_k ∉ D_k := fun h => (mem_sdiff.1 h).2 (hv_eq ▸ hmem_k)
    obtain ⟨hσS, hnoW⟩ := mem_filter.1 hσ
    have hfh := (pv_multi_mem_hitSet (pv_multi_canonOrd_valid H) hv_in_R D_k σ).1 hσS
    obtain ⟨q, hq, hqD⟩ := hfh.1
    obtain ⟨hlen, hhead, hlast, hndσ, hchσ, hmemR⟩ :=
      pv_multi_opStateVerts_spec (pv_multi_canonOrd_valid H) σ (J.erase u_k, v_k) q hv_in_R hq
    have hlen1 : 1 ≤ σ.length := by
      cases σ with
      | nil =>
        simp only [SCGen.opState, Option.some.injEq] at hq
        have hqv : q.2 = v_k := congrArg Prod.snd hq.symm
        rw [hqv] at hqD; exact absurd hqD hv_not_D
      | cons _ _ => simp
    have hLroot_idx : ∀ idx (hidx : idx < (pv_multi_opStateVerts (pv_multi_canonOrd H) (J.erase u_k, v_k) σ).length),
        Rooted H X ((pv_multi_opStateVerts (pv_multi_canonOrd H) (J.erase u_k, v_k) σ)[idx]'hidx) := by
      intro idx hidx
      induction idx with
      | zero =>
        have h0 : (pv_multi_opStateVerts (pv_multi_canonOrd H) (J.erase u_k, v_k) σ)[0]'hidx = v_k := by
          rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hidx] at hhead
          exact Option.some.inj hhead
        rw [h0]; exact hrooted (k + 1) (by omega)
      | succ idx ih =>
        exact SCForest.N.fd_rooted_of_adj (ih (by omega))
          (List.isChain_iff_getElem.1 hchσ idx (by omega)).symm
    have hLroot : ∀ w ∈ pv_multi_opStateVerts (pv_multi_canonOrd H) (J.erase u_k, v_k) σ,
        Rooted H X w := fun w hw => by
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hw
      exact hLroot_idx idx hidx
    have hch_for : (pv_multi_opStateVerts (pv_multi_canonOrd H) (J.erase u_k, v_k) σ).IsChain
        (fun a b => IsForestEdge par s(a, b)) := by
      rw [List.isChain_iff_getElem]
      intro t ht
      by_contra hnf
      apply hnoW
      refine ⟨(pv_multi_opStateVerts (pv_multi_canonOrd H) (J.erase u_k, v_k) σ)[t]'(by omega),
        List.getElem_mem (by omega), mem_filter.2 ⟨mem_univ _,
        s((pv_multi_opStateVerts (pv_multi_canonOrd H) (J.erase u_k, v_k) σ)[t]'(by omega),
          (pv_multi_opStateVerts (pv_multi_canonOrd H) (J.erase u_k, v_k) σ)[t + 1]'ht), ?_, ?_,
        Sym2.mem_mk_left _ _⟩⟩
      · refine mem_filter.2 ⟨mem_univ _, (SimpleGraph.mem_edgeSet H).2 (List.isChain_iff_getElem.1 hchσ t ht),
          fun z hz => ?_, hnf⟩
        rcases Sym2.mem_iff.1 hz with rfl | rfl
        · exact hLroot _ (List.getElem_mem _)
        · exact hLroot _ (List.getElem_mem _)
      · intro z hz
        rcases Sym2.mem_iff.1 hz with rfl | rfl
        · exact mem_of_mem_erase (hmemR _ (List.getElem_mem _))
        · exact mem_of_mem_erase (hmemR _ (List.getElem_mem _))
    have hu_not : u_k ∉ pv_multi_opStateVerts (pv_multi_canonOrd H) (J.erase u_k, v_k) σ := fun h =>
      (notMem_erase u_k J) (hmemR u_k h)
    have hq_memL : q.2 ∈ pv_multi_opStateVerts (pv_multi_canonOrd H) (J.erase u_k, v_k) σ :=
      List.mem_of_getLast? hlast
    have hqsdiff : q.2 ∈ J \ Γ[k].1 :=
      mem_sdiff.2 ⟨mem_of_mem_erase (mem_sdiff.1 hqD).1, (mem_sdiff.1 hqD).2⟩
    obtain ⟨idx, hidxk, hidxV, hor⟩ := pv_multi_isOrdPath_sdiff hord Γ J i hordΓ k hk q.2 hqsdiff
    have hfor_end : q.2 = (opVerts i Γ)[idx]'hidxV ∨
        IsForestEdge par s((opVerts i Γ)[idx]'hidxV, q.2) := by
      rcases hor with hEq | hadj
      · exact Or.inl hEq
      · right
        by_contra hnf
        apply hnoW
        refine ⟨q.2, hq_memL, mem_filter.2 ⟨mem_univ _, s((opVerts i Γ)[idx]'hidxV, q.2), ?_, ?_,
          Sym2.mem_mk_right _ _⟩⟩
        · refine mem_filter.2 ⟨mem_univ _, (SimpleGraph.mem_edgeSet H).2 hadj, fun z hz => ?_, hnf⟩
          rcases Sym2.mem_iff.1 hz with rfl | rfl
          · exact hrooted idx hidxV
          · exact hLroot q.2 hq_memL
        · intro z hz
          rcases Sym2.mem_iff.1 hz with rfl | rfl
          · exact hmemJ _ (List.getElem_mem hidxV)
          · exact mem_of_mem_erase (hmemR q.2 hq_memL)
    exact ⟨q, hq, hlen1, hndσ, hch_for, hhead, hlast, hu_not, idx, hidxk, hidxV, hfor_end⟩
  have hLinit_len : ((opVerts i Γ).take (D.aIdx + 1)).length = D.aIdx + 1 := by
    simp [hVlen]; omega
  have hLinit_head : ((opVerts i Γ).take (D.aIdx + 1)).head? = some i := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)]; simp [opVerts]
  obtain ⟨hd_init, hp_init⟩ := pv_multi_init_arm_par hpar (hnd.sublist (List.take_sublist _ _))
    hinit_ch (hY'X hiY') hLinit_head
  have hLfin_len : ((opVerts i Γ).drop (D.bIdx + 1)).length = Γ.length - D.bIdx := by
    simp [hVlen]
  have hLfin_last : ((opVerts i Γ).drop (D.bIdx + 1)).getLast? = some j := by
    rw [List.getLast?_drop, if_neg (by omega), hlast]
  obtain ⟨hd_fin, hp_fin⟩ := pv_multi_fin_arm_par hpar (hnd.sublist (List.drop_sublist _ _))
    hfin_ch (hY'X hjY') hLfin_last
  refine ⟨hfor_props, ?_, ?_⟩
  · -- Initial arm: `S_for(k) = ∅`.
    intro k hka
    have hk : k < Γ.length := by omega
    rw [eq_empty_iff_forall_notMem]
    intro σ hσ
    obtain ⟨q, hq, hlen1, hndσ, hchσ, hheadσ, hlastσ, hu_not, idx, hidxk, hidxV, hfor_end⟩ :=
      hfor_props k hk σ hσ
    set u_k := (opVerts i Γ)[k]'(by omega)
    set v_k := (opVerts i Γ)[k + 1]'(by omega)
    have hLσ_len : (pv_multi_opStateVerts (pv_multi_canonOrd H) (J.erase u_k, v_k) σ).length =
        σ.length + 1 :=
      (pv_multi_opStateVerts_spec (pv_multi_canonOrd_valid H) σ (J.erase u_k, v_k) q
        ((pv_multi_isOrdPath_step_subset hord Γ J i hordΓ k hk).1
          (by simpa [v_k, opVerts] using (pv_multi_isOrdPath_step_subset hord Γ J i hordΓ k hk).2)) hq).1
    have hLσ0 : (pv_multi_opStateVerts (pv_multi_canonOrd H) (J.erase u_k, v_k) σ)[0]'(by omega) = v_k := by
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hheadσ
      exact Option.some.inj hheadσ
    have hLσ_last : (pv_multi_opStateVerts (pv_multi_canonOrd H) (J.erase u_k, v_k) σ)[σ.length]'(by omega) = q.2 := by
      rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hlastσ
      have hlenm : (pv_multi_opStateVerts (pv_multi_canonOrd H) (J.erase u_k, v_k) σ).length - 1 = σ.length := by omega
      simpa [hlenm] using Option.some.inj hlastσ
    have hpar_vk : par v_k = some u_k := by
      have := hp_init k (by omega)
      simpa [u_k, v_k] using this
    have hpar_L1 : par ((pv_multi_opStateVerts (pv_multi_canonOrd H) (J.erase u_k, v_k) σ)[1]'(by omega)) =
        some v_k := by
      have hfe1 := List.isChain_iff_getElem.1 hchσ 0 (by omega)
      rw [hLσ0] at hfe1
      rcases pv_multi_forestEdge_iff.1 hfe1 with hp | hp
      · rw [hpar_vk] at hp
        have hmem1 : (pv_multi_opStateVerts (pv_multi_canonOrd H) (J.erase u_k, v_k) σ)[1]'(by omega) ∈
            pv_multi_opStateVerts (pv_multi_canonOrd H) (J.erase u_k, v_k) σ := List.getElem_mem _
        rw [← Option.some.inj hp] at hmem1
        exact absurd hmem1 hu_not
      · exact hp
    have hup_aux : ∀ (L : List V), L.Nodup → L.IsChain (fun a b => IsForestEdge par s(a, b)) →
        (h2 : 2 ≤ L.length) → L[0]'(by omega) = v_k → par (L[1]'(by omega)) = some v_k →
        ∀ t (ht : t + 1 < L.length), par (L[t + 1]'ht) = some (L[t]'(by omega)) := by
      intro L hLnd hLch h2 h0 h1
      cases L with
      | nil => simp at h2
      | cons a rest =>
        cases rest with
        | nil => simp at h2
        | cons b rest' =>
          simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h0 h1
          exact pv_multi_forest_chain_up (a :: b :: rest') hLnd hLch a b rest' rfl (h0.symm ▸ h1)
    have hup := hup_aux _ hndσ hchσ (by omega) hLσ0 hpar_L1
    have hdep_up : ∀ t (ht : t < (pv_multi_opStateVerts (pv_multi_canonOrd H) (J.erase u_k, v_k) σ).length),
        depth H X ((pv_multi_opStateVerts (pv_multi_canonOrd H) (J.erase u_k, v_k) σ)[t]'ht) =
          depth H X v_k + t := by
      intro t ht
      induction t with
      | zero => simp [hLσ0]
      | succ t ih =>
        have hp := hup t ht
        have hdp := (pv_multi_par_step hpar hp).2.2.2.1
        have := ih (by omega); omega
    have hdep_vk : depth H X v_k = k + 1 := by
      have := hd_init (k + 1) (by omega); simpa [v_k] using this
    have hdep_q : depth H X q.2 = k + 1 + σ.length := by
      have := hdep_up σ.length (by omega); rwa [hLσ_last, hdep_vk] at this
    have hdep_idx : depth H X ((opVerts i Γ)[idx]'hidxV) = idx := by
      have := hd_init idx (by omega); simpa using this
    have hdep_q_le : depth H X q.2 ≤ idx + 1 := by
      rcases hfor_end with heq | hfe
      · rw [heq, hdep_idx]; omega
      · rcases pv_multi_forestEdge_iff.1 hfe with hp | hp
        · have := (pv_multi_par_step hpar hp).2.2.2.1; omega
        · have := (pv_multi_par_step hpar hp).2.2.2.1; omega
    omega
  · -- Final arm: witness `idx ≤ D.bIdx`.
    intro k hk_lo hk σ hσ
    obtain ⟨q, hq, _, hndσ, hchσ, hheadσ, hlastσ, hu_not, idx, hidxk, hidxV, hfor_end⟩ :=
      hfor_props k hk σ hσ
    set u_k := (opVerts i Γ)[k]'(by omega)
    set v_k := (opVerts i Γ)[k + 1]'(by omega)
    have hwend : (pv_multi_opStateVerts (pv_multi_canonOrd H) (J.erase u_k, v_k) σ).getLast?.getD v_k = q.2 := by
      simp [hlastσ]
    by_cases hleb : idx ≤ D.bIdx
    · exact ⟨idx, hleb, hidxV, by simpa only [hwend] using hfor_end⟩
    · exfalso
      have hsubarm : ∀ r (hr_lo : D.bIdx + 1 ≤ r) (hr_hi : r ≤ k),
          ∃ P : List V, P.Nodup ∧ P.IsChain (fun a b => IsForestEdge par s(a, b)) ∧
            P.head? = some v_k ∧ P.getLast? = some ((opVerts i Γ)[r]'(by omega)) ∧
            u_k ∈ P ∧ ∀ z ∈ P, depth H X z ≤ depth H X ((opVerts i Γ)[r]'(by omega)) := by
        intro r hr_lo hr_hi
        set Q := ((opVerts i Γ).drop r).take (k + 2 - r)
        have hQlen : Q.length = k + 2 - r := by simp [Q, hVlen]; omega
        have hQnd : Q.Nodup := (hnd.sublist (List.drop_sublist _ _)).sublist (List.take_sublist _ _)
        have hQch : Q.IsChain (fun a b => IsForestEdge par s(a, b)) := by
          rw [List.isChain_iff_getElem]
          intro t ht
          have h1 := List.isChain_iff_getElem.1 hfin_ch (r - (D.bIdx + 1) + t) (by omega)
          have hidx1 : D.bIdx + 1 + (r - (D.bIdx + 1) + t) = r + t := by omega
          have hidx2 : D.bIdx + 1 + (r - (D.bIdx + 1) + t + 1) = r + (t + 1) := by omega
          simpa [Q, hidx1, hidx2] using h1
        refine ⟨Q.reverse, List.nodup_reverse.2 hQnd, ?_, ?_, ?_, ?_, ?_⟩
        · rw [List.isChain_reverse]; exact hQch.imp fun a b h => by rwa [Sym2.eq_swap]
        · rw [List.head?_reverse, List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
          have hqlast : Q[Q.length - 1]'(by omega) = v_k := by
            simp only [Q, List.getElem_take, List.getElem_drop]
            have hidx_eq : r + ((List.take (k + 2 - r) (List.drop r (opVerts i Γ))).length - 1) = k + 1 := by
              change r + (Q.length - 1) = k + 1; omega
            simp only [v_k, hidx_eq]
          rw [hqlast]
        · rw [List.getLast?_reverse, List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
          simp [Q]
        · rw [List.mem_reverse]
          have hidx_u : k - r < Q.length := by omega
          have heq_u : Q[k - r]'hidx_u = u_k := by
            have : r + (k - r) = k := by omega
            simp [Q, u_k, this]
          rw [← heq_u]; exact List.getElem_mem hidx_u
        · intro z hz
          rw [List.mem_reverse] at hz
          obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hz
          have h1 := hd_fin (r - (D.bIdx + 1) + t) (by omega)
          have h2 := hd_fin (r - (D.bIdx + 1)) (by omega)
          have hidx1 : D.bIdx + 1 + (r - (D.bIdx + 1) + t) = r + t := by omega
          have hidx2 : D.bIdx + 1 + (r - (D.bIdx + 1)) = r := by omega
          simp only [Q, List.getElem_take, List.getElem_drop]
          simp only [List.getElem_drop, hidx1, hidx2] at h1 h2
          omega
      rcases hfor_end with heq | hfe
      · obtain ⟨P, hPnd, hPch, hPhead, hPlast, huP, _⟩ := hsubarm idx (by omega) hidxk
        have hEq := pv_multi_forest_path_unique hpar hndσ hPnd hchσ hPch
          (hheadσ.trans hPhead.symm) (hlastσ.trans (heq ▸ hPlast).symm)
        exact hu_not (hEq ▸ huP)
      · rcases pv_multi_forestEdge_iff.1 hfe with hp | hp
        · have hpar_idx : par ((opVerts i Γ)[idx]'hidxV) = some ((opVerts i Γ)[idx + 1]'(by omega)) := by
            have h1 := hp_fin (idx - (D.bIdx + 1)) (by omega)
            have hidx1 : D.bIdx + 1 + (idx - (D.bIdx + 1)) = idx := by omega
            have hidx2 : D.bIdx + 1 + (idx - (D.bIdx + 1) + 1) = idx + 1 := by omega
            simpa [hidx1, hidx2] using h1
          have hq_eq : q.2 = (opVerts i Γ)[idx + 1]'(by omega) := Option.some.inj (hp.symm.trans hpar_idx)
          by_cases hidx_eq : idx = k
          · subst idx
            have hqv : q.2 = v_k := hq_eq
            obtain ⟨hsub_k, hmem_k⟩ := pv_multi_isOrdPath_step_subset hord Γ J i hordΓ k hk
            have hv_eq : Γ[k].2 = v_k := by simp [v_k, opVerts]
            have hqD := ((pv_multi_mem_hitSet (pv_multi_canonOrd_valid H) (hsub_k (hv_eq ▸ hmem_k)) _ σ).1
              (mem_filter.1 hσ).1).1
            obtain ⟨q', hq', hq'D⟩ := hqD
            rw [hq] at hq'; obtain rfl := Option.some.inj hq'
            exact (mem_sdiff.1 hq'D).2 (hqv ▸ hv_eq ▸ hmem_k)
          · obtain ⟨P, hPnd, hPch, hPhead, hPlast, huP, _⟩ := hsubarm (idx + 1) (by omega) (by omega)
            have hEq := pv_multi_forest_path_unique hpar hndσ hPnd hchσ hPch
              (hheadσ.trans hPhead.symm) (hlastσ.trans (hq_eq ▸ hPlast).symm)
            exact hu_not (hEq ▸ huP)
        · obtain ⟨P, hPnd, hPch, hPhead, hPlast, huP, hPdep⟩ := hsubarm idx (by omega) hidxk
          have hdp := (pv_multi_par_step hpar hp).2.2.2.1
          have hq_not_P : q.2 ∉ P := fun h => by have := hPdep q.2 h; omega
          have hP'nd : (P ++ [q.2]).Nodup := by
            rw [List.nodup_append]; exact ⟨hPnd, List.nodup_singleton _, fun a ha b hb => by
              simp only [List.mem_singleton] at hb; subst hb; exact fun h => hq_not_P (h ▸ ha)⟩
          have hP'ch : (P ++ [q.2]).IsChain (fun a b => IsForestEdge par s(a, b)) := by
            have hneP : P ≠ [] := by intro h; subst h; simp at hPhead
            rw [← List.dropLast_append_getLast hneP, List.append_assoc]
            rw [List.getLast?_eq_some_getLast hneP] at hPlast
            have hgl : P.getLast hneP = (opVerts i Γ)[idx]'hidxV := Option.some.inj hPlast
            rw [List.isChain_append]
            refine ⟨(List.isChain_append.1 (by rwa [List.dropLast_append_getLast hneP])).1,
              List.isChain_cons_cons.2 ⟨by rw [hgl]; exact pv_multi_forestEdge_iff.2 (Or.inr hp),
                List.isChain_singleton _⟩, ?_⟩
            intro x hx y hy
            simp only [List.singleton_append, List.head?_cons, Option.mem_def, Option.some.injEq] at hy
            subst hy
            exact (List.isChain_append.1 (by rwa [List.dropLast_append_getLast hneP])).2.2 x hx
              (P.getLast hneP) (by simp)
          have hP'head : (P ++ [q.2]).head? = some v_k := by
            rw [List.head?_append, hPhead]; rfl
          have hP'last : (P ++ [q.2]).getLast? = some q.2 := by simp
          have hEq := pv_multi_forest_path_unique hpar hndσ hP'nd hchσ hP'ch
            (hheadσ.trans hP'head.symm) (hlastσ.trans hP'last.symm)
          exact hu_not (hEq ▸ List.mem_append_left _ huP)

/-- **(S11) Forest-only half**: summing `(∑_{σ ∈ S_for(k)} d^{-|σ|})^{1 - 1/p_*}` over arm steps
is bounded by `C_for * nChords`. -/
private lemma pv_multi_s11_for {d : ℕ} (hd : 2 ≤ d) {pstar : ℝ} (hpstar : 2 < pstar) :
    ∃ Cfor : ℝ, 0 ≤ Cfor ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
      (X : Finset V) (par : V → Option V), (∀ v, H.degree v ≤ d + 1) → IsBFSForest H X par →
      ∀ Y' : Finset V, Y' ⊆ X → ∀ (L : ℕ) (u : V → ℝ) (ω : Finset V),
      ∀ ord : Finset V → V → List V, SCGen.IsSlotOrder H ord →
      ∀ i ∈ Y', ∀ j ∈ Y',
      ∀ Γ ∈ SCGen.opaths ord (jSet H (extAct d X u) (crowdSet H X par L) ω) i j,
      let J := jSet H (extAct d X u) (crowdSet H X par L) ω
      i ∈ J →
      ∀ (D : MultiDecomp V),
        ∀ (_hab : D.aIdx < D.bIdx) (hblt : D.bIdx < Γ.length),
        (opVerts i Γ).take (D.aIdx + 1) =
          (SCForest.N.fdArm par (depth H X D.x) D.x).reverse →
        (opVerts i Γ).drop (D.bIdx + 1) =
          SCForest.N.fdArm par (depth H X D.y) D.y →
        Γ.length - (D.bIdx + 1) = depth H X D.y →
        treeRoot H X par D.y = j →
        ((opVerts i Γ).take (D.aIdx + 1)).IsChain (fun u w => IsForestEdge par s(u, w)) →
        ((opVerts i Γ).drop (D.bIdx + 1)).IsChain (fun u w => IsForestEdge par s(u, w)) →
        s((opVerts i Γ)[D.bIdx]'(by simp [opVerts]; omega),
          (opVerts i Γ)[D.bIdx + 1]'(by simp [opVerts]; omega)) ∈ chords H X par →
        ∑ k ∈ (range D.aIdx ∪ Ico (D.bIdx + 1) Γ.length),
          (if hk : k < Γ.length then
            let u_k := (opVerts i Γ)[k]'(by simp [opVerts]; omega)
            let v_k := (opVerts i Γ)[k + 1]'(by simp [opVerts]; omega)
            let D_k := (J.erase u_k) \ Γ[k].1
            let S_k := pv_multi_hitSet (pv_multi_canonOrd H) (J.erase u_k) v_k D_k d
            (∑ σ ∈ S_k.filter (fun σ =>
                ¬ ∃ w ∈ pv_multi_opStateVerts (pv_multi_canonOrd H) (J.erase u_k, v_k) σ,
                  w ∈ wStar H X par J),
              ((d : ℝ)⁻¹) ^ σ.length) ^ (1 - pstar⁻¹)
          else 0) ≤
        Cfor * (nChords H X par i Γ : ℝ) := by
  set β : ℝ := 1 - pstar⁻¹
  have hpinv_lt : pstar⁻¹ < 1 / 2 := by
    rw [inv_lt_comm₀ (by linarith) (by norm_num : (0 : ℝ) < 1 / 2)]; norm_num; exact hpstar
  have hβ_pos : 0 < β := by simp only [β]; linarith
  have hβ_le1 : β ≤ 1 := by
    have : 0 < pstar⁻¹ := inv_pos.2 (by linarith)
    simp only [β]; linarith
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hdinv_lt : (d : ℝ)⁻¹ < 1 := by
    rw [inv_lt_one₀ hd_pos]; exact_mod_cast (by omega : 1 < d)
  set r : ℝ := ((d : ℝ)⁻¹) ^ β
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := Real.rpow_lt_one (by positivity) hdinv_lt hβ_pos
  set Cfor : ℝ := (4 * (d : ℝ) * ((d : ℝ) + 2)) ^ β * (2 / (1 - r))
  refine ⟨Cfor, mul_nonneg (Real.rpow_nonneg (by positivity) _) (div_nonneg (by norm_num) (by linarith)), ?_⟩
  intro V _ _ H _ X par hdeg hpar Y' hY'X L u ω ord hord i hiY' j hjY' Γ hΓ J hiJ D
    hab hblt hinit hfin hdy htry hinit_ch hfin_ch hb_chord
  classical
  obtain ⟨hordΓ, hnd, hch, hlast, hmemJ, _⟩ := pv_multi_opathsN_spec hord _ J i j Γ hiJ hΓ
  have hVlen : (opVerts i Γ).length = Γ.length + 1 := by simp [opVerts]
  have hrooted : ∀ k (hk : k < (opVerts i Γ).length), Rooted H X (opVerts i Γ)[k] := by
    intro k hk
    induction k with
    | zero => exact ⟨i, hY'X hiY', Reachable.refl _⟩
    | succ k ih =>
      exact SCForest.N.fd_rooted_of_adj (ih (by omega))
        (List.isChain_iff_getElem.1 hch k (by omega)).symm
  obtain ⟨hfor_props, hinit_emp, hidx_le_b⟩ :=
    pv_multi_s11_for_props hpar hY'X hord hiY' hjY' hΓ hiJ hab hblt hinit_ch hfin_ch
  have hdisj_arm : Disjoint (range D.aIdx) (Ico (D.bIdx + 1) Γ.length) := by
    rw [Finset.disjoint_left]; intro k h1 h2; rw [mem_range] at h1; rw [mem_Ico] at h2; omega
  rw [sum_union hdisj_arm]
  have hinit_zero : ∑ k ∈ range D.aIdx,
      (if hk : k < Γ.length then
        let u_k := (opVerts i Γ)[k]'(by omega)
        let v_k := (opVerts i Γ)[k + 1]'(by omega)
        let D_k := (J.erase u_k) \ Γ[k].1
        let S_k := pv_multi_hitSet (pv_multi_canonOrd H) (J.erase u_k) v_k D_k d
        (∑ σ ∈ S_k.filter (fun σ =>
            ¬ ∃ w ∈ pv_multi_opStateVerts (pv_multi_canonOrd H) (J.erase u_k, v_k) σ,
              w ∈ wStar H X par J),
          ((d : ℝ)⁻¹) ^ σ.length) ^ β
      else 0) = 0 := by
    refine sum_eq_zero fun k hk_mem => ?_
    have hka : k < D.aIdx := mem_range.1 hk_mem
    have hemp_k := hinit_emp k hka
    rw [dif_pos (by omega)]
    dsimp only at hemp_k ⊢
    rw [hemp_k, sum_empty, Real.zero_rpow hβ_pos.ne']
  rw [hinit_zero, zero_add]
  have hLfin_len : ((opVerts i Γ).drop (D.bIdx + 1)).length = Γ.length - D.bIdx := by simp [hVlen]
  have hLfin_last : ((opVerts i Γ).drop (D.bIdx + 1)).getLast? = some j := by
    rw [List.getLast?_drop, if_neg (by omega), hlast]
  obtain ⟨hd_fin, _⟩ := pv_multi_fin_arm_par hpar (hnd.sublist (List.drop_sublist _ _))
    hfin_ch (hY'X hjY') hLfin_last
  have hLfin_toFinset : ((opVerts i Γ).drop (D.bIdx + 1)).toFinset = armSet H X par D.y := by
    rw [hfin, pv_multi_fdArm_toFinset]
  have hy_root : Rooted H X D.y := by
    have h0 : ((opVerts i Γ).drop (D.bIdx + 1))[0]'(by omega) = D.y := by
      have h1 : (SCForest.N.fdArm par (depth H X D.y) D.y).head? = some D.y := by
        cases depth H X D.y <;> rfl
      rw [← hfin, List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at h1
      exact Option.some.inj h1
    rw [← h0]; simp only [List.getElem_drop, Nat.add_zero]
    exact hrooted (D.bIdx + 1) (by omega)
  -- Partition `0 .. D.bIdx` into the `C.card = nChords` forest segments `seg q`!
  set C := (range Γ.length).filter (fun k => ∃ hk : k < Γ.length,
    s((opVerts i Γ)[k]'(by omega), (opVerts i Γ)[k + 1]'(by omega)) ∈ chords H X par)
  have hCcard : C.card = nChords H X par i Γ := (pv_multi_nChords_eq_card (H := H) (X := X) (par := par) i Γ).symm
  have hbC : D.bIdx ∈ C := mem_filter.2 ⟨mem_range.2 hblt, hblt, hb_chord⟩
  have hC_le_b : ∀ c ∈ C, c ≤ D.bIdx := by
    intro c hc
    by_contra hgt
    have hc_lt : c < Γ.length := mem_range.1 (mem_filter.1 hc).1
    have hch_c := (mem_filter.1 hc).2.2
    have hfe := List.isChain_iff_getElem.1 hfin_ch (c - (D.bIdx + 1)) (by omega)
    have hidx1 : D.bIdx + 1 + (c - (D.bIdx + 1)) = c := by omega
    have hidx2 : D.bIdx + 1 + (c - (D.bIdx + 1) + 1) = c + 1 := by omega
    simp only [List.getElem_drop, hidx1, hidx2] at hfe
    exact (mem_filter.1 hch_c).2.2.2 hfe
  set cs : List ℕ := C.sort (· ≤ ·)
  have hcs_len : cs.length = C.card := Finset.length_sort _
  have hcs_pos : 0 < cs.length := by rw [hcs_len]; exact Finset.card_pos.2 ⟨D.bIdx, hbC⟩
  have hcs_mem : ∀ q (hq : q < cs.length), cs[q]'hq ∈ C := fun q hq =>
    (Finset.mem_sort (· ≤ ·)).1 (List.getElem_mem hq)
  have hcs_mono : ∀ p q (hp : p < cs.length) (hq : q < cs.length), p < q → cs[p]'hp < cs[q]'hq := by
    intro p q hp hq hpq
    have hle : cs[p]'hp ≤ cs[q]'hq :=
      List.pairwise_iff_getElem.1 (Finset.pairwise_sort C (· ≤ ·)) p q hp hq hpq
    have hne : cs[p]'hp ≠ cs[q]'hq := fun heq => by
      have := (List.nodup_iff_injective_getElem.1 (Finset.sort_nodup C (· ≤ ·)))
        (a₁ := ⟨p, hp⟩) (a₂ := ⟨q, hq⟩) heq
      simp only [Fin.mk.injEq] at this; omega
    omega
  have hcs_last : cs[cs.length - 1]'(by omega) = D.bIdx := by
    have h1 : cs[cs.length - 1]'(by omega) ≤ D.bIdx := hC_le_b _ (hcs_mem _ _)
    have hb_in : D.bIdx ∈ cs := (Finset.mem_sort (· ≤ ·)).2 hbC
    obtain ⟨p, hp, hpeq⟩ := List.getElem_of_mem hb_in
    have h2 : D.bIdx ≤ cs[cs.length - 1]'(by omega) := by
      rw [← hpeq]
      by_cases hp_last : p = cs.length - 1
      · subst hp_last; exact le_rfl
      · exact (hcs_mono p (cs.length - 1) hp (by omega) (by omega)).le
    omega
  -- Segment endpoints `lo q ≤ hi q ≤ D.bIdx` and `seg q`.
  let lo : ℕ → ℕ := fun q => if hq : 0 < q ∧ q - 1 < cs.length then cs[q - 1]'hq.2 + 1 else 0
  let hi : ℕ → ℕ := fun q => if hq : q < cs.length then cs[q]'hq else 0
  let seg : ℕ → List V := fun q => ((opVerts i Γ).drop (lo q)).take (hi q + 1 - lo q)
  have hseg_bounds : ∀ q (hq : q < cs.length), lo q ≤ hi q ∧ hi q ≤ D.bIdx := by
    intro q hq
    have hhi : hi q = cs[q]'hq := dif_pos hq
    have hhi_le : hi q ≤ D.bIdx := by rw [hhi]; exact hC_le_b _ (hcs_mem q hq)
    refine ⟨?_, hhi_le⟩
    by_cases h0 : q = 0
    · subst h0; simp [lo]
    · have hlo : lo q = cs[q - 1]'(by omega) + 1 := dif_pos ⟨by omega, by omega⟩
      have hlt := hcs_mono (q - 1) q (by omega) hq (by omega)
      omega
  have hseg_len : ∀ q (hq : q < cs.length), (seg q).length = hi q + 1 - lo q := by
    intro q hq
    obtain ⟨h1, h2⟩ := hseg_bounds q hq
    simp only [seg, List.length_take, List.length_drop, hVlen]; omega
  have hseg_ch : ∀ q (hq : q < cs.length), (seg q).IsChain (fun a b => IsForestEdge par s(a, b)) := by
    intro q hq
    obtain ⟨h1, h2⟩ := hseg_bounds q hq
    rw [List.isChain_iff_getElem]
    intro t ht
    rw [hseg_len q hq] at ht
    set m := lo q + t
    have hm_lt : m < hi q := by omega
    have hm_Γ : m < Γ.length := by omega
    have hm_notC : m ∉ C := by
      intro hmC
      obtain ⟨p, hp0, hpeq⟩ := List.getElem_of_mem ((Finset.mem_sort (· ≤ ·)).2 hmC)
      have hp : p < cs.length := hp0
      have hcs_m : cs[p]'hp = m := hpeq
      have hhi : hi q = cs[q]'hq := dif_pos hq
      have hlt_pq : p < q := by
        by_contra hge
        rcases eq_or_lt_of_le (not_lt.1 hge) with rfl | hqp
        · omega
        · have := hcs_mono q p hq hp hqp; omega
      have hlo : lo q = cs[q - 1]'(by omega) + 1 := dif_pos ⟨by omega, by omega⟩
      have hle_p : cs[p]'hp ≤ cs[q - 1]'(by omega) := by
        by_cases hpe : p = q - 1
        · subst hpe; exact le_rfl
        · exact (hcs_mono p (q - 1) hp (by omega) (by omega)).le
      omega
    have hfe : IsForestEdge par s((opVerts i Γ)[m]'(by omega), (opVerts i Γ)[m + 1]'(by omega)) := by
      by_contra hnf
      apply hm_notC
      refine mem_filter.2 ⟨mem_range.2 hm_Γ, hm_Γ, mem_filter.2 ⟨mem_univ _,
        (SimpleGraph.mem_edgeSet H).2 (List.isChain_iff_getElem.1 hch m (by omega)), fun z hz => ?_, hnf⟩⟩
      rcases Sym2.mem_iff.1 hz with rfl | rfl
      · exact hrooted m (by omega)
      · exact hrooted (m + 1) (by omega)
    simpa [seg, m, Nat.add_assoc] using hfe
  have hseg_root_disj : ∀ q (hq : q < cs.length), ∀ z ∈ seg q,
      Rooted H X z ∧ z ∉ armSet H X par D.y := by
    intro q hq z hz
    obtain ⟨h1, h2⟩ := hseg_bounds q hq
    obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hz
    rw [hseg_len q hq] at ht
    have hzeq : (seg q)[t]'(by rw [hseg_len q hq]; exact ht) = (opVerts i Γ)[lo q + t]'(by omega) := by
      simp [seg]
    rw [hzeq]
    refine ⟨hrooted (lo q + t) (by omega), fun hmemA => ?_⟩
    rw [← hLfin_toFinset, List.mem_toFinset] at hmemA
    obtain ⟨s, hs, hseq⟩ := List.getElem_of_mem hmemA
    have hseq' : (opVerts i Γ)[D.bIdx + 1 + s]'(by omega) = (opVerts i Γ)[lo q + t]'(by omega) := by
      simpa using hseq
    have := (List.nodup_iff_injective_getElem.1 hnd)
      (a₁ := ⟨D.bIdx + 1 + s, by omega⟩) (a₂ := ⟨lo q + t, by omega⟩) hseq'
    simp only [Fin.mk.injEq] at this; omega
  have hseg_tr_const : ∀ q (hq : q < cs.length), ∀ z ∈ seg q,
      treeRoot H X par z = treeRoot H X par ((opVerts i Γ)[lo q]'(by
        have := hseg_bounds q hq; omega)) := by
    intro q hq z hz
    obtain ⟨h1, h2⟩ := hseg_bounds q hq
    obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hz
    rw [hseg_len q hq] at ht
    have hstep : ∀ s (hs : s < (seg q).length),
        treeRoot H X par ((seg q)[s]'hs) = treeRoot H X par ((seg q)[0]'(by rw [hseg_len q hq]; omega)) := by
      intro s hs
      induction s with
      | zero => rfl
      | succ s ih =>
        have hfe := List.isChain_iff_getElem.1 (hseg_ch q hq) s (by omega)
        exact (pv_multi_forestEdge_treeRoot hpar hfe).symm.trans (ih (by omega))
    have h0 : (seg q)[0]'(by rw [hseg_len q hq]; omega) = (opVerts i Γ)[lo q]'(by omega) := by
      simp [seg]
    rw [hstep t (by rw [hseg_len q hq]; exact ht), h0]
  have hcover_idx : ∀ (idx) (hidx : idx ≤ D.bIdx), ∃ q, ∃ hq : q < cs.length,
      (opVerts i Γ)[idx]'(by omega) ∈ seg q := by
    intro idx hidx
    have hex : ∃ q, ∃ hq : q < cs.length, idx ≤ cs[q]'hq :=
      ⟨cs.length - 1, by omega, by rw [hcs_last]; exact hidx⟩
    set q := Nat.find hex
    obtain ⟨hq, hle⟩ : ∃ hq : q < cs.length, idx ≤ cs[q]'hq := Nat.find_spec hex
    obtain ⟨h1, h2⟩ := hseg_bounds q hq
    have hlo_le : lo q ≤ idx := by
      by_cases h0 : q = 0
      · rw [h0]; simp [lo]
      · have hlo_eq : lo q = cs[q - 1]'(by omega) + 1 := dif_pos ⟨by omega, by omega⟩
        have hnot := Nat.find_min hex (m := q - 1) (by omega)
        push Not at hnot
        have hgt : cs[q - 1]'(by omega) < idx := hnot (by omega)
        omega
    have hhi_ge : idx ≤ hi q := by
      have hhi_eq : hi q = cs[q]'hq := dif_pos hq
      omega
    refine ⟨q, hq, ?_⟩
    have ht : idx - lo q < (seg q).length := by rw [hseg_len q hq]; omega
    have heq : (seg q)[idx - lo q]'ht = (opVerts i Γ)[idx]'(by omega) := by
      have : lo q + (idx - lo q) = idx := by omega
      simp [seg, this]
    rw [← heq]; exact List.getElem_mem ht
  set Qj := (range cs.length).filter (fun q => ∃ hq : q < cs.length,
    treeRoot H X par ((opVerts i Γ)[lo q]'(by have := hseg_bounds q hq; omega)) = j)
  have hwstar_ex : ∀ q ∈ Qj, ∃ w ∈ armSet H X par D.y,
      ∀ z ∈ seg q, ∀ u : V, (u = z ∨ IsForestEdge par s(z, u)) →
        depth H X w ≤ depth H X u ∧
        ∀ v ∈ armSet H X par D.y, ∀ P : List V, P.Nodup →
          P.IsChain (fun a b => IsForestEdge par s(a, b)) →
          P.head? = some v → P.getLast? = some u →
            (depth H X v - depth H X w) + (depth H X w - depth H X v) +
              (depth H X u - depth H X w) ≤ P.length - 1 := by
    intro q hq_mem
    obtain ⟨_, hq, htrq⟩ := mem_filter.1 hq_mem
    obtain ⟨h1, h2⟩ := hseg_bounds q hq
    refine pv_multi_forest_arm_attachment hpar hy_root
      (by intro h; have h0 := congrArg List.length h; rw [hseg_len q hq] at h0; simp at h0; omega)
      (hseg_ch q hq) fun z hz => ?_
    obtain ⟨hzr, hzA⟩ := hseg_root_disj q hq z hz
    exact ⟨hzr, (hseg_tr_const q hq z hz).trans (htrq.trans htry.symm), hzA⟩
  let wstar : ℕ → V := fun q => if hq : q ∈ Qj then (hwstar_ex q hq).choose else D.y
  -- `treeRoot` along the final arm is constantly `j`.
  have htr_fin : ∀ t (ht : t < ((opVerts i Γ).drop (D.bIdx + 1)).length),
      treeRoot H X par (((opVerts i Γ).drop (D.bIdx + 1))[t]'ht) = j := by
    have hgen : ∀ (L : List V), L.IsChain (fun a b => IsForestEdge par s(a, b)) →
        L.getLast? = some j → ∀ t (ht : t < L.length), treeRoot H X par (L[t]'ht) = j := by
      intro L hLch hLlast t ht
      have hrev : ∀ s (hs : s < L.length),
          treeRoot H X par (L[L.length - 1 - s]'(by omega)) = j := by
        intro s hs
        induction s with
        | zero =>
          have hl : L[L.length - 1]'(by omega) = j := by
            rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hLlast
            exact Option.some.inj hLlast
          have htrj : treeRoot H X par j = j := by
            unfold treeRoot; rw [SCForest.N.fd_depth_mem (hY'X hjY')]; rfl
          simpa [Nat.sub_zero, hl] using htrj
        | succ s ih =>
          have hfe := List.isChain_iff_getElem.1 hLch (L.length - 1 - (s + 1)) (by omega)
          have hfe' : IsForestEdge par
              s(L[L.length - 1 - (s + 1)]'(by omega), L[L.length - 1 - s]'(by omega)) := by
            convert hfe using 2; congr 1; omega
          exact (pv_multi_forestEdge_treeRoot hpar hfe').trans (ih (by omega))
      have h1 := hrev (L.length - 1 - t) (by omega)
      convert h1 using 2; congr 1; omega
    exact hgen _ hfin_ch hLfin_last
  -- Bound each final-arm step `k ∈ Ico (D.bIdx + 1) Γ.length` by summing over `q ∈ Qj`!
  have hfin_step : ∀ (k) (hk_mem : k ∈ Ico (D.bIdx + 1) Γ.length),
      (if hk : k < Γ.length then
        let u_k := (opVerts i Γ)[k]'(by omega)
        let v_k := (opVerts i Γ)[k + 1]'(by omega)
        let D_k := (J.erase u_k) \ Γ[k].1
        let S_k := pv_multi_hitSet (pv_multi_canonOrd H) (J.erase u_k) v_k D_k d
        (∑ σ ∈ S_k.filter (fun σ =>
            ¬ ∃ w ∈ pv_multi_opStateVerts (pv_multi_canonOrd H) (J.erase u_k, v_k) σ,
              w ∈ wStar H X par J),
          ((d : ℝ)⁻¹) ^ σ.length) ^ β
      else 0) ≤
      ∑ q ∈ Qj, (4 * (d : ℝ) * ((d : ℝ) + 2)) ^ β *
        r ^ ((depth H X ((opVerts i Γ)[k + 1]'(by have := (mem_Ico.1 hk_mem).2; omega)) -
              depth H X (wstar q)) +
            (depth H X (wstar q) -
              depth H X ((opVerts i Γ)[k + 1]'(by have := (mem_Ico.1 hk_mem).2; omega)))) := by
    intro k hk_mem
    obtain ⟨hk_lo, hk⟩ := mem_Ico.1 hk_mem
    rw [dif_pos hk]
    set u_k := (opVerts i Γ)[k]'(by omega)
    set v_k := (opVerts i Γ)[k + 1]'(by omega)
    set D_k := (J.erase u_k) \ Γ[k].1
    set S_k := pv_multi_hitSet (pv_multi_canonOrd H) (J.erase u_k) v_k D_k d
    set Sfor := S_k.filter (fun σ =>
      ¬ ∃ w ∈ pv_multi_opStateVerts (pv_multi_canonOrd H) (J.erase u_k, v_k) σ,
        w ∈ wStar H X par J)
    obtain ⟨hsub_k, hmem_k⟩ := pv_multi_isOrdPath_step_subset hord Γ J i hordΓ k hk
    have hv_eq : Γ[k].2 = v_k := by simp [v_k, opVerts]
    have hv_in_R : v_k ∈ J.erase u_k := hsub_k (hv_eq ▸ hmem_k)
    have hidx_fin : k - D.bIdx < ((opVerts i Γ).drop (D.bIdx + 1)).length := by omega
    have hvk_fin : ((opVerts i Γ).drop (D.bIdx + 1))[k - D.bIdx]'hidx_fin = v_k := by
      have : D.bIdx + 1 + (k - D.bIdx) = k + 1 := by omega
      simp [v_k, this]
    have hv_in_A : v_k ∈ armSet H X par D.y := by
      rw [← hLfin_toFinset, List.mem_toFinset, ← hvk_fin]
      exact List.getElem_mem hidx_fin
    let Sq : ℕ → Finset (List (Fin d)) := fun q => Sfor.filter (fun σ =>
      let w := (pv_multi_opStateVerts (pv_multi_canonOrd H) (J.erase u_k, v_k) σ).getLast?.getD v_k
      ∃ z ∈ seg q, w = z ∨ IsForestEdge par s(z, w))
    have hcov : Sfor ⊆ Qj.biUnion Sq := by
      intro σ hσ
      obtain ⟨q_st, hq_st, _, hndσ, hchσ, hheadσ, hlastσ, _, _⟩ := hfor_props k hk σ hσ
      obtain ⟨idx, hidxb, hidxV, hfor_end⟩ := hidx_le_b k hk_lo hk σ hσ
      obtain ⟨q, hq, hz_seg⟩ := hcover_idx idx hidxb
      have htr_vk : treeRoot H X par v_k = j := hvk_fin ▸ htr_fin (k - D.bIdx) hidx_fin
      have htr_Lσ : treeRoot H X par
          ((pv_multi_opStateVerts (pv_multi_canonOrd H) (J.erase u_k, v_k) σ).getLast?.getD v_k) = j := by
        set Lσ := pv_multi_opStateVerts (pv_multi_canonOrd H) (J.erase u_k, v_k) σ
        have hne : Lσ ≠ [] := by intro h; rw [h] at hheadσ; simp at hheadσ
        have h0 : Lσ[0]'(List.length_pos_of_ne_nil hne) = v_k := by
          rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (List.length_pos_of_ne_nil hne)] at hheadσ
          exact Option.some.inj hheadσ
        have htr_all : ∀ s (hs : s < Lσ.length), treeRoot H X par (Lσ[s]'hs) = j := by
          intro s hs
          induction s with
          | zero => rw [h0]; exact htr_vk
          | succ s ih =>
            have hfe := List.isChain_iff_getElem.1 hchσ s (by omega)
            exact (pv_multi_forestEdge_treeRoot hpar hfe).symm.trans (ih (by omega))
        have hlast_eq : Lσ.getLast?.getD v_k = Lσ[Lσ.length - 1]'(by have := List.length_pos_of_ne_nil hne; omega) := by
          rw [List.getLast?_eq_getElem?,
            List.getElem?_eq_getElem (by have := List.length_pos_of_ne_nil hne; omega), Option.getD_some]
        rw [hlast_eq]; exact htr_all _ _
      have htr_idx : treeRoot H X par ((opVerts i Γ)[idx]'hidxV) = j := by
        rcases hfor_end with heq | hfe
        · rwa [← heq]
        · exact (pv_multi_forestEdge_treeRoot hpar hfe).trans htr_Lσ
      have hq_in : q ∈ Qj := by
        refine mem_filter.2 ⟨mem_range.2 hq, hq, ?_⟩
        rw [← hseg_tr_const q hq _ hz_seg, htr_idx]
      exact mem_biUnion.2 ⟨q, hq_in, mem_filter.2 ⟨hσ, (opVerts i Γ)[idx]'hidxV, hz_seg, hfor_end⟩⟩
    have hsum_le : ∑ σ ∈ Sfor, ((d : ℝ)⁻¹) ^ σ.length ≤
        ∑ q ∈ Qj, ∑ σ ∈ Sq q, ((d : ℝ)⁻¹) ^ σ.length :=
      (sum_le_sum_of_subset_of_nonneg hcov fun _ _ _ => by positivity).trans
        (pv_multi_sum_biUnion_le Qj Sq _ (fun _ => by positivity))
    calc (∑ σ ∈ Sfor, ((d : ℝ)⁻¹) ^ σ.length) ^ β
        ≤ (∑ q ∈ Qj, ∑ σ ∈ Sq q, ((d : ℝ)⁻¹) ^ σ.length) ^ β :=
          Real.rpow_le_rpow (sum_nonneg fun _ _ => by positivity) hsum_le hβ_pos.le
      _ ≤ ∑ q ∈ Qj, (∑ σ ∈ Sq q, ((d : ℝ)⁻¹) ^ σ.length) ^ β :=
          pv_multi_rpow_sum_le Qj (fun q => ∑ σ ∈ Sq q, ((d : ℝ)⁻¹) ^ σ.length)
            (fun q _ => sum_nonneg fun _ _ => by positivity) hβ_pos hβ_le1
      _ ≤ ∑ q ∈ Qj, (4 * (d : ℝ) * ((d : ℝ) + 2)) ^ β *
            r ^ ((depth H X v_k - depth H X (wstar q)) + (depth H X (wstar q) - depth H X v_k)) := by
          refine sum_le_sum fun q hq_in => ?_
          obtain ⟨_, hq, htrq⟩ := mem_filter.1 hq_in
          obtain ⟨h1, h2⟩ := hseg_bounds q hq
          have hwspec := (hwstar_ex q hq_in).choose_spec.2
          have hweq : wstar q = (hwstar_ex q hq_in).choose := dif_pos hq_in
          rw [hweq]
          have hseg_bd := pv_multi_s11_for_seg_bound hd hdeg hpar hy_root
            (by intro h; have h0 := congrArg List.length h; rw [hseg_len q hq] at h0; simp at h0; omega)
            ((hnd.sublist (List.drop_sublist _ _)).sublist (List.take_sublist _ _))
            (hseg_ch q hq)
            (fun z hz => ⟨(hseg_root_disj q hq z hz).1,
              (hseg_tr_const q hq z hz).trans (htrq.trans htry.symm), (hseg_root_disj q hq z hz).2⟩)
            hwspec hv_in_R hv_in_A (Sq q)
            (fun σ hσ => by
              obtain ⟨hσfor, z, hzF, hzu⟩ := mem_filter.1 hσ
              obtain ⟨q_st, hq_st, _, _, hchσ, _, _, _, _⟩ := hfor_props k hk σ hσfor
              exact ⟨by rw [hq_st]; simp, hchσ, z, hzF, hzu⟩)
          set mdist := (depth H X v_k - depth H X (hwstar_ex q hq_in).choose) +
            (depth H X (hwstar_ex q hq_in).choose - depth H X v_k)
          calc (∑ σ ∈ Sq q, ((d : ℝ)⁻¹) ^ σ.length) ^ β
              ≤ ((4 * (d : ℝ) * ((d : ℝ) + 2)) * ((d : ℝ)⁻¹) ^ mdist) ^ β :=
                Real.rpow_le_rpow (sum_nonneg fun _ _ => by positivity) hseg_bd hβ_pos.le
            _ = (4 * (d : ℝ) * ((d : ℝ) + 2)) ^ β * r ^ mdist := by
                rw [Real.mul_rpow (by positivity) (by positivity)]
                congr 1
                rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
                  mul_comm (mdist : ℝ) β, Real.rpow_mul (by positivity), Real.rpow_natCast]
  -- Sum over `k ∈ Ico (D.bIdx + 1) Γ.length`, swap with `q ∈ Qj`, and use `pv_multi_geom_abs_sum`!
  calc ∑ k ∈ Ico (D.bIdx + 1) Γ.length,
        (if hk : k < Γ.length then
          let u_k := (opVerts i Γ)[k]'(by omega)
          let v_k := (opVerts i Γ)[k + 1]'(by omega)
          let D_k := (J.erase u_k) \ Γ[k].1
          let S_k := pv_multi_hitSet (pv_multi_canonOrd H) (J.erase u_k) v_k D_k d
          (∑ σ ∈ S_k.filter (fun σ =>
              ¬ ∃ w ∈ pv_multi_opStateVerts (pv_multi_canonOrd H) (J.erase u_k, v_k) σ,
                w ∈ wStar H X par J),
            ((d : ℝ)⁻¹) ^ σ.length) ^ β
        else 0)
      ≤ ∑ k ∈ Ico (D.bIdx + 1) Γ.length,
          ∑ q ∈ Qj, (4 * (d : ℝ) * ((d : ℝ) + 2)) ^ β *
            (if hk : k < Γ.length then
              r ^ ((depth H X ((opVerts i Γ)[k + 1]'(by omega)) - depth H X (wstar q)) +
                   (depth H X (wstar q) - depth H X ((opVerts i Γ)[k + 1]'(by omega))))
            else 0) :=
        sum_le_sum fun k hk => by
          refine (hfin_step k hk).trans (le_of_eq (sum_congr rfl fun q _ => ?_))
          rw [dif_pos (mem_Ico.1 hk).2]
    _ = ∑ q ∈ Qj, (4 * (d : ℝ) * ((d : ℝ) + 2)) ^ β *
          ∑ k ∈ Ico (D.bIdx + 1) Γ.length,
            (if hk : k < Γ.length then
              r ^ ((depth H X ((opVerts i Γ)[k + 1]'(by omega)) - depth H X (wstar q)) +
                   (depth H X (wstar q) - depth H X ((opVerts i Γ)[k + 1]'(by omega))))
            else 0) := by
        rw [Finset.sum_comm]; refine sum_congr rfl fun q _ => (mul_sum _ _ _).symm
    _ ≤ ∑ _q ∈ Qj, Cfor := by
        refine sum_le_sum fun q _ => ?_
        simp only [Cfor]
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by positivity) _)
        have hdepth_k : ∀ (k) (hk : k ∈ Ico (D.bIdx + 1) Γ.length),
            depth H X ((opVerts i Γ)[k + 1]'(by have := (mem_Ico.1 hk).2; omega)) =
              Γ.length - 1 - k := by
          intro k hk
          obtain ⟨hlo, hhi⟩ := mem_Ico.1 hk
          have h1 := hd_fin (k - D.bIdx) (by omega)
          have hidx : D.bIdx + 1 + (k - D.bIdx) = k + 1 := by omega
          simp only [List.getElem_drop, hidx] at h1
          omega
        have hinj : Set.InjOn (fun k => Γ.length - 1 - k)
            ((Ico (D.bIdx + 1) Γ.length : Finset ℕ) : Set ℕ) := by
          intro a ha b hb hab
          dsimp only at hab
          have ha' := mem_Ico.1 ha; have hb' := mem_Ico.1 hb; omega
        have hsub : (Ico (D.bIdx + 1) Γ.length).image (fun k => Γ.length - 1 - k) ⊆
            range (depth H X D.y) := by
          intro m hm
          obtain ⟨k, hk, rfl⟩ := mem_image.1 hm
          have hk' := mem_Ico.1 hk; rw [mem_range]; omega
        calc ∑ k ∈ Ico (D.bIdx + 1) Γ.length,
              (if hk : k < Γ.length then
                r ^ ((depth H X ((opVerts i Γ)[k + 1]'(by omega)) - depth H X (wstar q)) +
                     (depth H X (wstar q) - depth H X ((opVerts i Γ)[k + 1]'(by omega))))
              else 0)
            = ∑ k ∈ Ico (D.bIdx + 1) Γ.length,
                r ^ (((Γ.length - 1 - k) - depth H X (wstar q)) +
                     (depth H X (wstar q) - (Γ.length - 1 - k))) :=
              sum_congr rfl fun k hk => by rw [dif_pos (mem_Ico.1 hk).2, hdepth_k k hk]
          _ = ∑ m ∈ (Ico (D.bIdx + 1) Γ.length).image (fun k => Γ.length - 1 - k),
                r ^ ((m - depth H X (wstar q)) + (depth H X (wstar q) - m)) :=
              (Finset.sum_image (f := fun m => r ^ ((m - depth H X (wstar q)) + (depth H X (wstar q) - m)))
                (fun a ha b hb hab => hinj ha hb hab)).symm
          _ ≤ ∑ m ∈ range (depth H X D.y),
                r ^ ((m - depth H X (wstar q)) + (depth H X (wstar q) - m)) :=
              sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => pow_nonneg hr0 _
          _ ≤ 2 / (1 - r) := pv_multi_geom_abs_sum hr0 hr1 _ _
    _ = (Qj.card : ℝ) * Cfor := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (nChords H X par i Γ : ℝ) * Cfor := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have hcard : Qj.card ≤ nChords H X par i Γ := by
          calc Qj.card ≤ (range cs.length).card := card_filter_le _ _
            _ = cs.length := card_range _
            _ = nChords H X par i Γ := by rw [hcs_len, hCcard]
        exact_mod_cast hcard
    _ = Cfor * (nChords H X par i Γ : ℝ) := mul_comm _ _

/-- **(S11)** (`sparse.md:155-171`): along the initial and final arms of a multi-crossing ordered
path `Γ`, the sum of `|log (p_k^ord / p_k^*)|` is bounded by
`C11 * (nChords + ∑_{v ∈ opVerts i Γ} expDistWt H δ v W_*)`. -/
private lemma pv_multi_s11 {d : ℕ} (hd : 2 ≤ d) (H_s7_nb : S7Stmt d) {a : ℝ} (ha : 0 < a) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∃ L72 : ℕ, ∃ C11 : ℝ, 0 ≤ C11 ∧
    ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∀ L : ℕ, L72 ≤ L →
    ∀ (V : Type) [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
      (X : Finset V) (par : V → Option V), (∀ v, H.degree v ≤ d + 1) → IsBFSForest H X par →
      ∀ Y' Y : Finset V, Y' ⊆ Y → Y ⊆ X → FarFromD H (crowdSet H X par L) Y' →
      ∀ u : V → ℝ, LabelsAdm a X Y' Y u → ∀ ω : Finset V,
      ∀ ord : Finset V → V → List V, SCGen.IsSlotOrder H ord →
      ∀ i ∈ Y', ∀ j ∈ Y',
      ∀ Γ ∈ SCGen.opaths ord (jSet H (extAct d X u) (crowdSet H X par L) ω) i j,
      let J := jSet H (extAct d X u) (crowdSet H X par L) ω
      let bu := extAct d X u
      ∀ (D : MultiDecomp V),
        ∀ (_hab : D.aIdx < D.bIdx) (hblt : D.bIdx < Γ.length),
        (opVerts i Γ).take (D.aIdx + 1) =
          (SCForest.N.fdArm par (depth H X D.x) D.x).reverse →
        (opVerts i Γ).drop (D.bIdx + 1) =
          SCForest.N.fdArm par (depth H X D.y) D.y →
        Γ.length - (D.bIdx + 1) = depth H X D.y →
        treeRoot H X par D.y = j →
        ((opVerts i Γ).take (D.aIdx + 1)).IsChain (fun u w => IsForestEdge par s(u, w)) →
        ((opVerts i Γ).drop (D.bIdx + 1)).IsChain (fun u w => IsForestEdge par s(u, w)) →
        s((opVerts i Γ)[D.bIdx]'(by simp [opVerts]; omega),
          (opVerts i Γ)[D.bIdx + 1]'(by simp [opVerts]; omega)) ∈ chords H X par →
        ∑ k ∈ (range D.aIdx ∪ Ico (D.bIdx + 1) Γ.length),
          (if hk : k < Γ.length then
            |Real.log (SCGen.occf H bu Γ[k].1 Γ[k].2 /
              (SCGen.occf H bu J ((opVerts i Γ)[k + 1]'(by simp [opVerts]; omega)) /
                (1 - SCGen.occf H bu J ((opVerts i Γ)[k]'(by simp [opVerts]; omega)))))|
          else 0) ≤
        C11 * ((nChords H X par i Γ : ℝ) +
          ∑ v ∈ (opVerts i Γ).toFinset, expDistWt H δ v (wStar H X par J)) := by
  obtain ⟨pstar, hpstar, hs12⟩ := pv_multi_s12 hd
  set Cang : ℝ := 2 / pv_multi_pmin d a
  have hCang : 0 ≤ Cang := div_nonneg (by norm_num) (pv_multi_pmin_pos hd ha).le
  obtain ⟨δ₀, hδ₀, L72, Cch, hCch, hch_bd⟩ := pv_multi_s11_ch hd H_s7_nb hpstar
  obtain ⟨Cfor, hCfor, hfor_bd⟩ := pv_multi_s11_for hd hpstar
  set C11 : ℝ := Cang * am_A0 d * max Cch Cfor
  have hA0 : 0 ≤ am_A0 d := (cs_A0_pos hd).le
  refine ⟨δ₀, hδ₀, L72, C11, mul_nonneg (mul_nonneg hCang hA0) (le_max_of_le_left hCch), ?_⟩
  intro δ hδ hδle L hL V _ _ H _ X par hdeg hpar Y' Y hY'Y hYX hfar u hadm ω ord hord
    i hiY' j hjY' Γ hΓ J bu D hab hblt hinit hfin hdy htry hinit_ch hfin_ch hb_chord
  classical
  have hY'X : Y' ⊆ X := hY'Y.trans hYX
  have hiJ : i ∈ J := pv_multi_jSet_mem_of_far hd ha hY'Y hYX hfar hadm hiY'
  obtain ⟨hordΓ, hnd, hch, hlast, hmemJ, _⟩ := pv_multi_opathsN_spec hord _ J i j Γ hiJ hΓ
  have hVlen : (opVerts i Γ).length = Γ.length + 1 := by simp [opVerts]
  have hbu0 : ∀ v, 0 ≤ bu v := fun v => (SCArms.extAct_mem (X := X) hd ha hadm v).1
  have hbu1 : ∀ v, bu v ≤ lamc d := fun v => (SCArms.extAct_mem (X := X) hd ha hadm v).2
  set armIdxs : Finset ℕ := range D.aIdx ∪ Ico (D.bIdx + 1) Γ.length
  have harm_lt : ∀ k ∈ armIdxs, k < Γ.length := fun k hk => by
    rcases mem_union.1 hk with h | h
    · have := mem_range.1 h; omega
    · exact (mem_Ico.1 h).2
  -- Pointwise bound on each `k ∈ armIdxs` via `pv_multi_log_ratio_le_ang` + `pv_multi_s12`!
  have hstep : ∀ k ∈ armIdxs,
      (if hk : k < Γ.length then
        |Real.log (SCGen.occf H bu Γ[k].1 Γ[k].2 /
          (SCGen.occf H bu J ((opVerts i Γ)[k + 1]'(by simp [opVerts]; omega)) /
            (1 - SCGen.occf H bu J ((opVerts i Γ)[k]'(by simp [opVerts]; omega)))))|
      else 0) ≤
      Cang * am_A0 d *
        ((if hk : k < Γ.length then
            let u_k := (opVerts i Γ)[k]'(by omega)
            let v_k := (opVerts i Γ)[k + 1]'(by omega)
            let D_k := (J.erase u_k) \ Γ[k].1
            let S_k := pv_multi_hitSet (pv_multi_canonOrd H) (J.erase u_k) v_k D_k d
            (∑ σ ∈ S_k.filter (fun σ =>
                ∃ w ∈ pv_multi_opStateVerts (pv_multi_canonOrd H) (J.erase u_k, v_k) σ,
                  w ∈ wStar H X par J),
              ((d : ℝ)⁻¹) ^ σ.length) ^ (1 - pstar⁻¹)
          else 0) +
         (if hk : k < Γ.length then
            let u_k := (opVerts i Γ)[k]'(by omega)
            let v_k := (opVerts i Γ)[k + 1]'(by omega)
            let D_k := (J.erase u_k) \ Γ[k].1
            let S_k := pv_multi_hitSet (pv_multi_canonOrd H) (J.erase u_k) v_k D_k d
            (∑ σ ∈ S_k.filter (fun σ =>
                ¬ ∃ w ∈ pv_multi_opStateVerts (pv_multi_canonOrd H) (J.erase u_k, v_k) σ,
                  w ∈ wStar H X par J),
              ((d : ℝ)⁻¹) ^ σ.length) ^ (1 - pstar⁻¹)
          else 0)) := by
    intro k hk_in
    have hk : k < Γ.length := harm_lt k hk_in
    rw [dif_pos hk, dif_pos hk, dif_pos hk]
    set u_k := (opVerts i Γ)[k]'(by omega)
    set v_k := (opVerts i Γ)[k + 1]'(by omega)
    set R0 := J.erase u_k
    set D_k := R0 \ Γ[k].1
    obtain ⟨hsub_k, hmem_k⟩ := pv_multi_isOrdPath_step_subset hord Γ J i hordΓ k hk
    have hv_eq : Γ[k].2 = v_k := by simp [v_k, opVerts]
    have hv_in_R : v_k ∈ R0 := hsub_k (hv_eq ▸ hmem_k)
    have hv_not_D : v_k ∉ D_k := fun h => (mem_sdiff.1 h).2 (hv_eq ▸ hmem_k)
    have hR0_sdiff : R0 \ D_k = Γ[k].1 := by
      ext z; simp only [D_k, mem_sdiff]; constructor
      · rintro ⟨hzR, hnot⟩; by_contra h; exact hnot ⟨hzR, h⟩
      · intro hz; exact ⟨hsub_k hz, fun h => h.2 hz⟩
    have hadj_uv : H.Adj u_k v_k := List.isChain_iff_getElem.1 hch k (by omega)
    have hroot_len : (pv_multi_canonOrd H R0 v_k).length ≤ d := by
      rw [← List.toFinset_card_of_nodup (pv_multi_canonOrd_valid H R0 v_k).1]
      have hsub_nb : (pv_multi_canonOrd H R0 v_k).toFinset ⊆ (H.neighborFinset v_k).erase u_k := by
        intro w hw
        rw [List.mem_toFinset, (pv_multi_canonOrd_valid H R0 v_k).2 w] at hw
        exact mem_erase.2 ⟨fun h => by rw [h] at hw; exact notMem_erase u_k J hw.1,
          (H.mem_neighborFinset _ _).2 hw.2.2⟩
      have h1 := card_le_card hsub_nb
      rw [card_erase_of_mem ((H.mem_neighborFinset _ _).2 hadj_uv.symm),
        H.card_neighborFinset_eq_degree] at h1
      have := hdeg v_k; omega
    have huJ : u_k ∈ J := hmemJ u_k (List.getElem_mem _)
    have hpstar_eq : SCGen.occf H bu J v_k / (1 - SCGen.occf H bu J u_k) = SCGen.occf H bu R0 v_k :=
      pv_multi_pstar_eq_erase hbu0 huJ hadj_uv
    have hw_ord := pv_multi_occ_window hd hdeg ha hadm (hsub_k.trans (erase_subset _ _)) (hv_eq ▸ hmem_k)
    have hw_star := pv_multi_occ_window hd hdeg ha hadm (erase_subset _ _) hv_in_R
    rw [hv_eq, hpstar_eq]
    have hlog := pv_multi_log_ratio_le_ang (pv_multi_pmin_pos hd ha)
      hw_ord.1 (lt_of_le_of_lt hw_ord.2 (pv_multi_pbar_mem hd).2)
      hw_star.1 (lt_of_le_of_lt hw_star.2 (pv_multi_pbar_mem hd).2)
    have h12 := hs12 H hdeg bu hbu0 hbu1 (pv_multi_canonOrd H) (pv_multi_canonOrd_valid H)
      R0 D_k v_k hv_in_R hv_not_D hroot_len
      (fun σ => ∃ w ∈ pv_multi_opStateVerts (pv_multi_canonOrd H) (R0, v_k) σ, w ∈ wStar H X par J)
    rw [hR0_sdiff] at h12
    have habs_symm : |am_ang (1 - SCGen.occf H bu Γ[k].1 v_k) - am_ang (1 - SCGen.occf H bu R0 v_k)| =
        |am_ang (1 - SCGen.occf H bu R0 v_k) - am_ang (1 - SCGen.occf H bu Γ[k].1 v_k)| := abs_sub_comm _ _
    rw [habs_symm] at hlog
    calc |Real.log (SCGen.occf H bu Γ[k].1 v_k / SCGen.occf H bu R0 v_k)|
        ≤ Cang * |am_ang (1 - SCGen.occf H bu R0 v_k) - am_ang (1 - SCGen.occf H bu Γ[k].1 v_k)| := hlog
      _ ≤ Cang * (am_A0 d * _) := mul_le_mul_of_nonneg_left h12 hCang
      _ = Cang * am_A0 d * _ := by ring
  have hch_tot := hch_bd δ hδ hδle L hL V H X par hdeg hpar Y' hY'X u ω ord hord i hiY' j hjY' Γ hΓ hiJ armIdxs harm_lt
  have hfor_tot := hfor_bd V H X par hdeg hpar Y' hY'X L u ω ord hord i hiY' j hjY' Γ hΓ hiJ D
    hab hblt hinit hfin hdy htry hinit_ch hfin_ch hb_chord
  calc ∑ k ∈ armIdxs,
        (if hk : k < Γ.length then
          |Real.log (SCGen.occf H bu Γ[k].1 Γ[k].2 /
            (SCGen.occf H bu J ((opVerts i Γ)[k + 1]'(by simp [opVerts]; omega)) /
              (1 - SCGen.occf H bu J ((opVerts i Γ)[k]'(by simp [opVerts]; omega)))))|
        else 0)
      ≤ ∑ k ∈ armIdxs, Cang * am_A0 d * _ := sum_le_sum hstep
    _ = Cang * am_A0 d * ((∑ k ∈ armIdxs, _) + (∑ k ∈ armIdxs, _)) := by
        rw [← mul_sum, sum_add_distrib]
    _ ≤ Cang * am_A0 d * (Cch * (∑ v ∈ (opVerts i Γ).toFinset, expDistWt H δ v (wStar H X par J)) +
          Cfor * (nChords H X par i Γ : ℝ)) :=
        mul_le_mul_of_nonneg_left (add_le_add hch_tot hfor_tot) (mul_nonneg hCang hA0)
    _ ≤ C11 * ((nChords H X par i Γ : ℝ) +
          ∑ v ∈ (opVerts i Γ).toFinset, expDistWt H δ v (wStar H X par J)) := by
        have hSwt0 : 0 ≤ ∑ v ∈ (opVerts i Γ).toFinset, expDistWt H δ v (wStar H X par J) :=
          sum_nonneg fun v _ => SCArms.expDistWt_nonneg H δ v _
        have hnc0 : (0 : ℝ) ≤ (nChords H X par i Γ : ℝ) := Nat.cast_nonneg _
        have h1 : Cch * (∑ v ∈ (opVerts i Γ).toFinset, expDistWt H δ v (wStar H X par J)) ≤
            max Cch Cfor * (∑ v ∈ (opVerts i Γ).toFinset, expDistWt H δ v (wStar H X par J)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hSwt0
        have h2 : Cfor * (nChords H X par i Γ : ℝ) ≤ max Cch Cfor * (nChords H X par i Γ : ℝ) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hnc0
        have h3 : Cch * (∑ v ∈ (opVerts i Γ).toFinset, expDistWt H δ v (wStar H X par J)) +
            Cfor * (nChords H X par i Γ : ℝ) ≤
            max Cch Cfor * ((nChords H X par i Γ : ℝ) +
              ∑ v ∈ (opVerts i Γ).toFinset, expDistWt H δ v (wStar H X par J)) := by linarith
        simpa only [C11, mul_assoc] using mul_le_mul_of_nonneg_left h3 (mul_nonneg hCang hA0)

end s11

/-! ## Section 6: (S14) Middle operator `M_t` and `L^2 → L^2` decay (`sparse.md:175-189`) -/

section s14

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Deterministically walk a list of target vertices in the ordered-deletion tree `ord`. -/
private def pv_multi_walkOrd (ord : Finset V → V → List V) :
    Finset V → V → List V → Option (Finset V × V)
  | T, v, [] => some (T, v)
  | T, v, w :: rest =>
      match (SCGen.kids (T.erase v) (ord T v)).find? (fun p => decide (p.2 = w)) with
      | some p => pv_multi_walkOrd ord p.1 p.2 rest
      | none => none

/-- Walking the vertex sequence of a valid ordered path recovers its final state. -/
private lemma pv_multi_walkOrd_of_isOrdPath {H : SimpleGraph V} [DecidableRel H.Adj]
    {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder H ord) :
    ∀ (Γ : List (Finset V × V)) (T : Finset V) (i : V),
      pv_multi_IsOrdPath H ord T i Γ →
      pv_multi_walkOrd ord T i (Γ.map Prod.snd) = some (Γ.getLast?.getD (T, i)) := by
  intro Γ
  induction Γ with
  | nil => intro T i _; rfl
  | cons p γ ih =>
    intro T i hordΓ
    obtain ⟨hp, hγ⟩ := hordΓ
    simp only [List.map_cons, pv_multi_walkOrd]
    have hfind : (SCGen.kids (T.erase i) (ord T i)).find? (fun q => decide (q.2 = p.2)) = some p := by
      cases hf : (SCGen.kids (T.erase i) (ord T i)).find? (fun q => decide (q.2 = p.2)) with
      | none =>
        have hfalse := List.find?_eq_none.1 hf p hp
        simp at hfalse
      | some q =>
        have hq_mem : q ∈ SCGen.kids (T.erase i) (ord T i) := List.mem_of_find?_eq_some hf
        have hq_eq : q.2 = p.2 := of_decide_eq_true
          (List.find?_some (p := fun r : Finset V × V => decide (r.2 = p.2)) hf)
        exact congrArg some (pv_multi_kids_inj (hord T i).1 hq_mem hp hq_eq)
    rw [hfind]
    have hlast : (p :: γ).getLast?.getD (T, i) = γ.getLast?.getD (p.1, p.2) := by
      cases γ with
      | nil => simp
      | cons a rest => simp [List.getLast?_eq_some_getLast]
    rw [hlast]
    exact ih p.1 p.2 hγ

/-- Splitting a valid ordered path at index `a ≤ Γ.length`: `walkOrd` reaches state `p`, `Γ.drop a`
is a valid ordered path from `p`, and `p.2 = (opVerts i Γ)[a]`. -/
private lemma pv_multi_isOrdPath_drop_split {H : SimpleGraph V} [DecidableRel H.Adj]
    {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder H ord) :
    ∀ (a : ℕ) (Γ : List (Finset V × V)) (T : Finset V) (i : V) (ha : a ≤ Γ.length),
      i ∈ T → pv_multi_IsOrdPath H ord T i Γ →
      let p := (Γ.take a).getLast?.getD (T, i)
      pv_multi_walkOrd ord T i ((Γ.take a).map Prod.snd) = some p ∧
      pv_multi_IsOrdPath H ord p.1 p.2 (Γ.drop a) ∧
      p.2 = (opVerts i Γ)[a]'(by simp [opVerts]; omega) ∧
      p.2 ∈ p.1 ∧ p.1 ⊆ T := by
  intro a
  induction a with
  | zero =>
    intro Γ T i _ hi hordΓ
    exact ⟨rfl, hordΓ, rfl, hi, subset_refl T⟩
  | succ a ih =>
    intro Γ T i ha hi hordΓ
    cases Γ with
    | nil => simp at ha
    | cons q γ =>
      have ⟨hq, hγ⟩ := hordΓ
      have hq1 : q.1 ⊆ T.erase i := (SCGen.mem_kids hq).1
      have hqroot : q.2 ∈ q.1 := SCGen.kids_root_mem (fun x hx => by
        have := ((hord T i).2 x).1 hx
        exact mem_erase.2 ⟨this.2.1, this.1⟩) (hord T i).1 hq
      obtain ⟨hw, hdrop, hvert, hmem, hsub⟩ := ih γ q.1 q.2 (by simp at ha; omega) hqroot hγ
      have hp_eq : ((q :: γ).take (a + 1)).getLast?.getD (T, i) = (γ.take a).getLast?.getD (q.1, q.2) := by
        simp only [List.take_succ_cons]
        cases γ.take a with
        | nil => simp
        | cons b rest => simp [List.getLast?_eq_some_getLast]
      have hord_take : pv_multi_IsOrdPath H ord T i ((q :: γ).take (a + 1)) :=
        pv_multi_isOrdPath_take hordΓ (a + 1)
      refine ⟨pv_multi_walkOrd_of_isOrdPath hord _ T i hord_take, ?_, ?_, ?_, ?_⟩
      · rw [hp_eq]; exact hdrop
      · rw [hp_eq]; exact hvert
      · rw [hp_eq]; exact hmem
      · rw [hp_eq]; exact hsub.trans (hq1.trans (erase_subset _ _))

/-- All length-`t` ordered paths starting from `(T, v)`. -/
private def pv_multi_midPaths (ord : Finset V → V → List V) :
    ℕ → Finset V → V → List (List (Finset V × V))
  | 0, _, _ => [[]]
  | t + 1, T, v =>
      (SCGen.kids (T.erase v) (ord T v)).flatMap
        (fun p => (pv_multi_midPaths ord t p.1 p.2).map (fun γ => p :: γ))

private lemma pv_multi_mem_midPaths_iff {H : SimpleGraph V} {ord : Finset V → V → List V} :
    ∀ (t : ℕ) (T : Finset V) (v : V) (γ : List (Finset V × V)),
      γ ∈ pv_multi_midPaths ord t T v ↔ γ.length = t ∧ pv_multi_IsOrdPath H ord T v γ := by
  intro t
  induction t with
  | zero =>
    intro T v γ
    cases γ <;> simp [pv_multi_midPaths, pv_multi_IsOrdPath]
  | succ t ih =>
    intro T v γ
    simp only [pv_multi_midPaths, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨p, hp, γ', hγ', rfl⟩
      obtain ⟨hlen, hord⟩ := (ih p.1 p.2 γ').1 hγ'
      exact ⟨by simp [hlen], hp, hord⟩
    · rintro ⟨hlen, hord⟩
      cases γ with
      | nil => simp at hlen
      | cons p γ' =>
        obtain ⟨hp, hγ'⟩ := hord
        exact ⟨p, hp, γ', (ih p.1 p.2 γ').2 ⟨by simp at hlen; omega, hγ'⟩, rfl⟩

/-- The middle-segment transition matrix `M_t(x, y)` (`sparse.md:175`). -/
private def pv_multi_Mt (H : SimpleGraph V) [DecidableRel H.Adj] (X : Finset V)
    (par : V → Option V) (b : V → ℝ) (ord : Finset V → V → List V)
    (J : Finset V) (t : ℕ) (x y : V) : ℝ :=
  open Classical in
  match pv_multi_walkOrd ord J (treeRoot H X par x)
      ((SCForest.N.fdArm par (depth H X x) x).reverse.tail) with
  | none => 0
  | some p =>
      if Rooted H X x ∧ p.2 = x ∧ p.2 ∈ p.1 ∧ p.1 ⊆ J then
        ∑ γ ∈ (pv_multi_midPaths ord t p.1 x).toFinset.filter
            (fun γ => γ.getLast?.map Prod.snd = some y),
          (γ.map (fun q => SCGen.occf H b q.1 q.2)).prod
      else 0

/-- Sequence of child states visited by a slot word `σ : List (Fin d)` from `p`. -/
private def pv_multi_opPath (ord : Finset V → V → List V) {d : ℕ} :
    Finset V × V → List (Fin d) → List (Finset V × V)
  | _, [] => []
  | p, k :: σ =>
      match (SCGen.kids (p.1.erase p.2) (ord p.1 p.2))[(k : ℕ)]? with
      | some p' => p' :: pv_multi_opPath ord p' σ
      | none => []

private lemma pv_multi_opPath_verts (ord : Finset V → V → List V) {d : ℕ} :
    ∀ (σ : List (Fin d)) (p : Finset V × V),
      p.2 :: (pv_multi_opPath ord p σ).map Prod.snd = pv_multi_opStateVerts ord p σ
  | [], _ => rfl
  | k :: σ, p => by
    unfold pv_multi_opPath pv_multi_opStateVerts
    cases (SCGen.kids (p.1.erase p.2) (ord p.1 p.2))[(k : ℕ)]? with
    | none => simp
    | some p' => simp [pv_multi_opPath_verts ord σ p']

private lemma pv_multi_opPath_inj {H : SimpleGraph V} [DecidableRel H.Adj]
    {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder H ord) {d : ℕ}
    (σ₁ σ₂ : List (Fin d)) (p : Finset V × V)
    (h1 : (SCGen.opState ord p σ₁).isSome) (h2 : (SCGen.opState ord p σ₂).isSome)
    (heq : pv_multi_opPath ord p σ₁ = pv_multi_opPath ord p σ₂) : σ₁ = σ₂ :=
  pv_multi_opStateVerts_inj hord σ₁ σ₂ p h1 h2 (by
    rw [← pv_multi_opPath_verts, ← pv_multi_opPath_verts, heq])

private lemma pv_multi_opPath_of_midPaths {H : SimpleGraph V} [DecidableRel H.Adj]
    {d : ℕ} (hdeg : ∀ v, H.degree v ≤ d + 1)
    {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder H ord) :
    ∀ (m : ℕ) (p : Finset V × V) (γ : List (Finset V × V)),
      p.2 ∈ p.1 → (ord p.1 p.2).length ≤ d →
      γ ∈ pv_multi_midPaths ord m p.1 p.2 →
      ∃ σ : List (Fin d), σ.length = m ∧
        (SCGen.opState ord p σ).isSome ∧
        pv_multi_opPath ord p σ = γ ∧
        (p :: γ).getLast?.map Prod.snd = (SCGen.opState ord p σ).map Prod.snd := by
  intro m
  induction m with
  | zero =>
    intro p γ _ _ hγ
    simp only [pv_multi_midPaths, List.mem_singleton] at hγ
    subst hγ
    exact ⟨[], rfl, by simp [SCGen.opState], rfl, rfl⟩
  | succ m ih =>
    intro p γ hp hlen hγ
    obtain ⟨hlenγ, hordγ⟩ := (pv_multi_mem_midPaths_iff (H := H) (m + 1) p.1 p.2 γ).1 hγ
    cases γ with
    | nil => simp at hlenγ
    | cons p' γ' =>
      obtain ⟨hp', hγ'⟩ := hordγ
      obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hp'
      have hidx_lt : idx < d := by
        have hklen : (SCGen.kids (p.1.erase p.2) (ord p.1 p.2)).length = (ord p.1 p.2).length :=
          SCGen.length_kids _ _
        omega
      let k : Fin d := ⟨idx, hidx_lt⟩
      have hk_some : (SCGen.kids (p.1.erase p.2) (ord p.1 p.2))[(k : ℕ)]? = some p' := by
        rw [List.getElem?_eq_getElem hidx, hget]
      have hp'root : p'.2 ∈ p'.1 := SCGen.kids_root_mem (fun x hx => by
        have := ((hord p.1 p.2).2 x).1 hx
        exact mem_erase.2 ⟨this.2.1, this.1⟩) (hord p.1 p.2).1 hp'
      have hp'len : (ord p'.1 p'.2).length ≤ d :=
        SCGen.opState_len_le hord hdeg p.1 p.2 hlen [k] p' (by simp [SCGen.opState, hk_some])
      obtain ⟨σ', hσlen, hσsome, hσpath, hσlast⟩ :=
        ih p' γ' hp'root hp'len ((pv_multi_mem_midPaths_iff (H := H) m p'.1 p'.2 γ').2
          ⟨by simp at hlenγ; omega, hγ'⟩)
      refine ⟨k :: σ', by simp [hσlen], ?_, ?_, ?_⟩
      · simpa [SCGen.opState, hk_some] using hσsome
      · simp [pv_multi_opPath, hk_some, hσpath]
      · simp only [List.getLast?_cons_cons, SCGen.opState, hk_some]
        exact hσlast

/-- Ordered-deletion occupancy tree from `(S₁, w₁)` with `≤ d` slots is an `SCAng.IsHCDescent`. -/
private lemma pv_multi_opTree_isHCDescent {d : ℕ} (hd : 2 ≤ d)
    {H : SimpleGraph V} [DecidableRel H.Adj] (hdeg : ∀ v, H.degree v ≤ d + 1)
    {b : V → ℝ} (hb0 : ∀ v, 0 ≤ b v) (hb1 : ∀ v, b v ≤ lamc d)
    {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder H ord)
    {S₁ : Finset V} {w₁ : V} (hw₁ : w₁ ∈ S₁) (hroot : (ord S₁ w₁).length ≤ d) :
    SCAng.IsHCDescent d (pv_multi_pbar d) (SCGen.opAct b ord S₁ w₁) (fun _ => 0)
      (fun σ => 1 - SCGen.opZ H b ord S₁ w₁ σ) := by
  have hlpos : 0 < lamc d := lamc_pos hd
  have hZpos : ∀ τ : List (Fin d), 0 < SCGen.opZ H b ord S₁ w₁ τ := fun τ => by
    unfold SCGen.opZ
    cases SCGen.opState ord (S₁, w₁) τ with
    | none => exact one_pos
    | some q => exact lt_of_lt_of_le (by positivity) (SCGen.vacf_bounds hb0 hb1 q.1 q.2).1
  refine ⟨?_, ?_, fun _ => le_rfl, ?_, ?_, ?_⟩
  · intro γ; unfold SCGen.opAct; cases SCGen.opState ord (S₁, w₁) γ <;> simp [hb0]
  · intro γ; unfold SCGen.opAct; cases SCGen.opState ord (S₁, w₁) γ <;> simp [hlpos.le, hb1]
  · intro γ k
    have hle1 : SCGen.opZ H b ord S₁ w₁ (γ ++ [k]) ≤ 1 := by
      unfold SCGen.opZ; cases SCGen.opState ord (S₁, w₁) (γ ++ [k]) with
      | none => exact le_rfl
      | some q => exact (SCGen.vacf_bounds hb0 hb1 q.1 q.2).2
    linarith
  · intro γ k
    have hge : 1 / (1 + lamc d) ≤ SCGen.opZ H b ord S₁ w₁ (γ ++ [k]) := by
      unfold SCGen.opZ; cases SCGen.opState ord (S₁, w₁) (γ ++ [k]) with
      | none => rw [div_le_one (by linarith)]; linarith
      | some q => exact (SCGen.vacf_bounds hb0 hb1 q.1 q.2).1
    unfold pv_multi_pbar; linarith
  · intro γ
    simp only [neg_zero, Real.exp_zero, mul_one]
    unfold parentOcc
    have hrec := SCGen.opZ_recur b hb0 hord S₁ hw₁ γ (SCGen.opState_len_le hord hdeg S₁ w₁ hroot γ)
    have hPpos : 0 < ∏ k : Fin d, SCGen.opZ H b ord S₁ w₁ (γ ++ [k]) :=
      prod_pos fun k _ => hZpos (γ ++ [k])
    have hZγ := hZpos γ
    have hact0 : 0 ≤ SCGen.opAct b ord S₁ w₁ γ := by
      unfold SCGen.opAct; cases SCGen.opState ord (S₁, w₁) γ <;> simp [hb0]
    have hden1 : 0 < 1 + SCGen.opAct b ord S₁ w₁ γ * ∏ k : Fin d, SCGen.opZ H b ord S₁ w₁ (γ ++ [k]) := by
      nlinarith
    have hden2 : 0 < (∏ k : Fin d, SCGen.opZ H b ord S₁ w₁ (γ ++ [k]))⁻¹ + SCGen.opAct b ord S₁ w₁ γ := by
      have : 0 < (∏ k : Fin d, SCGen.opZ H b ord S₁ w₁ (γ ++ [k]))⁻¹ := inv_pos.2 hPpos
      linarith
    have hsub : ∀ k : Fin d, 1 - (1 - SCGen.opZ H b ord S₁ w₁ (γ ++ [k])) =
        SCGen.opZ H b ord S₁ w₁ (γ ++ [k]) := fun k => by ring
    simp_rw [hsub]
    set P : ℝ := ∏ k : Fin d, SCGen.opZ H b ord S₁ w₁ (γ ++ [k])
    have hz_eq : SCGen.opZ H b ord S₁ w₁ γ = (1 + SCGen.opAct b ord S₁ w₁ γ * P)⁻¹ := by
      rw [← hrec, one_div, inv_inv]
    rw [Finset.prod_inv_distrib]
    change 1 - SCGen.opZ H b ord S₁ w₁ γ =
      SCGen.opAct b ord S₁ w₁ γ / (P⁻¹ + SCGen.opAct b ord S₁ w₁ γ)
    rw [hz_eq]
    have h1 : 1 - (1 + SCGen.opAct b ord S₁ w₁ γ * P)⁻¹ =
        (SCGen.opAct b ord S₁ w₁ γ * P) / (1 + SCGen.opAct b ord S₁ w₁ γ * P) := by
      field_simp [hden1.ne']; ring
    rw [h1, div_eq_div_iff hden1.ne' hden2.ne', mul_add, mul_assoc, mul_inv_cancel₀ hPpos.ne']
    ring

/-- Telescoping bound `∏_{k ≤ m} p_k ≤ ∏_{k < m} √(p_k p_{k+1})` for `p_k ∈ [0, 1]`. -/
private lemma pv_multi_prod_le_sqrt_prod (m : ℕ) (p : ℕ → ℝ)
    (hp : ∀ k ≤ m, 0 ≤ p k ∧ p k ≤ 1) :
    ∏ k ∈ range (m + 1), p k ≤ ∏ k ∈ range m, Real.sqrt (p k * p (k + 1)) := by
  have hid : ∏ k ∈ range (m + 1), p k =
      Real.sqrt (p 0) * Real.sqrt (p m) * ∏ k ∈ range m, Real.sqrt (p k * p (k + 1)) := by
    induction m with
    | zero =>
      simp only [Nat.zero_add, prod_range_one, prod_range_zero, mul_one]
      exact (Real.mul_self_sqrt (hp 0 le_rfl).1).symm
    | succ m ih =>
      have ih' := ih fun k hk => hp k (Nat.le_succ_of_le hk)
      rw [prod_range_succ (f := p) (m + 1), ih',
        prod_range_succ (f := fun k => Real.sqrt (p k * p (k + 1))) m]
      have hm0 := (hp m (Nat.le_succ m)).1
      have hms := (hp (m + 1) le_rfl).1
      rw [Real.sqrt_mul hm0]
      have hsq : p (m + 1) = Real.sqrt (p (m + 1)) * Real.sqrt (p (m + 1)) :=
        (Real.mul_self_sqrt hms).symm
      conv_lhs => rw [hsq]
      ring
  rw [hid]
  have h01 : Real.sqrt (p 0) ≤ 1 := by
    calc Real.sqrt (p 0) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (hp 0 (Nat.zero_le _)).2
      _ = 1 := Real.sqrt_one
  have hm1 : Real.sqrt (p m) ≤ 1 := by
    calc Real.sqrt (p m) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (hp m le_rfl).2
      _ = 1 := Real.sqrt_one
  have hprod0 : 0 ≤ ∏ k ∈ range m, Real.sqrt (p k * p (k + 1)) :=
    prod_nonneg fun _ _ => Real.sqrt_nonneg _
  have hmul1 : Real.sqrt (p 0) * Real.sqrt (p m) ≤ 1 := by
    nlinarith [Real.sqrt_nonneg (p 0), Real.sqrt_nonneg (p m)]
  calc Real.sqrt (p 0) * Real.sqrt (p m) * ∏ k ∈ range m, Real.sqrt (p k * p (k + 1))
      ≤ 1 * ∏ k ∈ range m, Real.sqrt (p k * p (k + 1)) :=
        mul_le_mul_of_nonneg_right hmul1 hprod0
    _ = ∏ k ∈ range m, Real.sqrt (p k * p (k + 1)) := one_mul _

/-- Along a live word `σ`, the occupancy product is at most `d^{-|σ|} * pathW (hcW d 0 occ₁) σ`. -/
private lemma pv_multi_opPath_prod_le_pathW {d : ℕ} (hd : 2 ≤ d)
    {H : SimpleGraph V} [DecidableRel H.Adj]
    {b : V → ℝ} (hb0 : ∀ v, 0 ≤ b v) (hb1 : ∀ v, b v ≤ lamc d)
    {ord : Finset V → V → List V}
    {S₁ : Finset V} {w₁ : V} (σ : List (Fin d)) {q : Finset V × V}
    (hq : SCGen.opState ord (S₁, w₁) σ = some q) :
    let occ₁ : List (Fin d) → ℝ := fun τ => 1 - SCGen.opZ H b ord S₁ w₁ τ
    (((S₁, w₁) :: pv_multi_opPath ord (S₁, w₁) σ).map (fun r => SCGen.occf H b r.1 r.2)).prod ≤
      ((d : ℝ)⁻¹) ^ σ.length * SCAng.pathW (SCAng.hcW d (fun _ => 0) occ₁) σ := by
  dsimp only
  set occ₁ : List (Fin d) → ℝ := fun τ => 1 - SCGen.opZ H b ord S₁ w₁ τ
  have hocc_take : ∀ (σ' : List (Fin d)) (p : Finset V × V) (q' : Finset V × V),
      SCGen.opState ord p σ' = some q' →
      ((p :: pv_multi_opPath ord p σ').map (fun r => SCGen.occf H b r.1 r.2)).prod =
        ∏ k ∈ range (σ'.length + 1), (1 - SCGen.opZ H b ord p.1 p.2 (σ'.take k)) := by
    intro σ'
    induction σ' with
    | nil =>
      intro p q' _
      simp only [pv_multi_opPath, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        mul_one, List.length_nil, Nat.zero_add, prod_range_one, List.take_zero, SCGen.opZ,
        SCGen.opState]
      linarith [pv_multi_vacf_add_occf H hb0 p.1 p.2]
    | cons a rest ih =>
      intro p q' hq'
      simp only [SCGen.opState] at hq'
      cases ha : (SCGen.kids (p.1.erase p.2) (ord p.1 p.2))[(a : ℕ)]? with
      | none => rw [ha] at hq'; simp at hq'
      | some p' =>
        rw [ha] at hq'
        have hstep : pv_multi_opPath ord p (a :: rest) = p' :: pv_multi_opPath ord p' rest := by
          simp [pv_multi_opPath, ha]
        rw [hstep, List.map_cons, List.prod_cons, ih p' q' hq', List.length_cons]
        rw [Finset.prod_range_succ' (n := rest.length + 1)]
        have h0 : 1 - SCGen.opZ H b ord p.1 p.2 ((a :: rest).take 0) = SCGen.occf H b p.1 p.2 := by
          simp only [List.take_zero, SCGen.opZ, SCGen.opState]
          linarith [pv_multi_vacf_add_occf H hb0 p.1 p.2]
        have hshift : ∀ k : ℕ, SCGen.opZ H b ord p.1 p.2 ((a :: rest).take (k + 1)) =
            SCGen.opZ H b ord p'.1 p'.2 (rest.take k) := fun k => by
          simp [List.take_succ_cons, SCGen.opZ, SCGen.opState, ha]
        simp_rw [hshift, h0]
        ring
  have hpathW_eq : ∀ (τ : List (Fin d)),
      SCAng.pathW (SCAng.hcW d (fun _ => 0) occ₁) τ =
        (d : ℝ) ^ τ.length *
          ∏ k ∈ range τ.length, Real.sqrt (occ₁ (τ.take k) * occ₁ (τ.take (k + 1))) := by
    intro τ
    induction τ using List.reverseRecOn with
    | nil => simp
    | append_singleton τ a ih =>
      rw [SCAng.pathW_append_single, ih, List.length_append, List.length_singleton,
        pow_succ, prod_range_succ]
      have hhc : SCAng.hcW d (fun _ => 0) occ₁ τ a =
          (d : ℝ) * Real.sqrt (occ₁ τ * occ₁ (τ ++ [a])) := by
        unfold SCAng.hcW; simp only [mul_zero, Real.exp_zero, one_mul]
      rw [hhc]
      have htake_le : ∀ k ∈ range τ.length,
          (τ ++ [a]).take k = τ.take k ∧ (τ ++ [a]).take (k + 1) = τ.take (k + 1) := fun k hk => by
        have hk' := mem_range.1 hk
        exact ⟨List.take_append_of_le_length (by omega), List.take_append_of_le_length (by omega)⟩
      have hprod_eq : ∏ k ∈ range τ.length,
            Real.sqrt (occ₁ ((τ ++ [a]).take k) * occ₁ ((τ ++ [a]).take (k + 1))) =
          ∏ k ∈ range τ.length, Real.sqrt (occ₁ (τ.take k) * occ₁ (τ.take (k + 1))) :=
        prod_congr rfl fun k hk => by rw [(htake_le k hk).1, (htake_le k hk).2]
      have ht1 : (τ ++ [a]).take τ.length = τ := by simp
      have ht2 : (τ ++ [a]).take (τ.length + 1) = τ ++ [a] :=
        List.take_of_length_le (by rw [List.length_append, List.length_singleton])
      rw [hprod_eq, ht1, ht2]
      ring
  have hocc_bd : ∀ k ≤ σ.length, 0 ≤ occ₁ (σ.take k) ∧ occ₁ (σ.take k) ≤ 1 := fun k _ => by
    simp only [occ₁, SCGen.opZ]
    cases SCGen.opState ord (S₁, w₁) (σ.take k) with
    | none => norm_num
    | some r =>
      obtain ⟨h1, h2⟩ := SCGen.vacf_bounds (G := H) hb0 hb1 r.1 r.2
      have hv0 : 0 ≤ SCGen.vacf H b r.1 r.2 :=
        le_trans (by have := lamc_pos hd; positivity) h1
      exact ⟨by linarith, by linarith⟩
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  rw [hocc_take σ (S₁, w₁) q hq, hpathW_eq σ, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hd_pos.ne',
    one_pow, one_mul]
  exact pv_multi_prod_le_sqrt_prod σ.length (fun k => occ₁ (σ.take k)) hocc_bd

/-- **(S14)** (`sparse.md:175-189`): the middle operator `M_t` has `L^2 → L^2` norm at most
`C14 * exp(-c_* * t)` for all `t ≥ 1` and `L ≥ L14`, with constants `c_* > 0`, `C14 ≥ 0`, `L14`
independent of `L` and `V`. -/
private lemma pv_multi_s14 {d : ℕ} (hd : 2 ≤ d) (H_s7_nb : S7Stmt d) :
    ∃ L14 : ℕ, ∃ cstar C14 : ℝ, 0 < cstar ∧ 0 ≤ C14 ∧
    ∀ L : ℕ, L14 ≤ L →
    ∀ (V : Type) [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
      (X : Finset V) (par : V → Option V), (∀ v, H.degree v ≤ d + 1) → IsBFSForest H X par →
      ∀ (b : V → ℝ), (∀ v, 0 ≤ b v) → (∀ v, b v ≤ lamc d) →
      ∀ (ord : Finset V → V → List V), SCGen.IsSlotOrder H ord →
      ∀ (J : Finset V), (∀ v ∈ J, v ∉ crowdSet H X par L) →
      ∀ (t : ℕ), 1 ≤ t → ∀ (h : V → ℝ), (∀ v, 0 ≤ h v) →
        ∑ x : V, ∑ y : V, h x * pv_multi_Mt H X par b ord J t x y * h y ≤
          C14 * Real.exp (-(cstar * t)) * ∑ x : V, h x ^ 2 := by
  obtain ⟨s, hs, hstop⟩ := SCAng.angPower_hc_stopped_desc hd (pv_multi_pbar_mem hd).1 (pv_multi_pbar_mem hd).2
  set aexp : ℝ := 2 + 2 * s
  have ha_gt2 : 2 < aexp := by simp only [aexp]; linarith
  have ha_pos : 0 < aexp := by linarith
  have ha_gt1 : 1 < aexp := by linarith
  set bexp : ℝ := aexp / (aexp - 1)
  have hb_gt1 : 1 < bexp := by
    simp only [bexp]; rw [one_lt_div (by linarith)]; linarith
  have hb_lt2 : bexp < 2 := by
    simp only [bexp]; rw [div_lt_iff₀ (by linarith)]; linarith
  have hb_pos : 0 < bexp := by linarith
  have hHC : Real.HolderConjugate aexp bexp :=
    (Real.holderConjugate_iff_eq_conjExponent ha_gt1).2 rfl
  set q7 : ℝ := 2 / bexp
  have hq7 : 1 < q7 := by simp only [q7]; rw [one_lt_div hb_pos]; exact hb_lt2
  obtain ⟨L14, c7, C7, hc7, hC7, h7⟩ := H_s7_nb q7 hq7
  set cstar : ℝ := c7 / bexp
  have hcstar : 0 < cstar := div_pos hc7 hb_pos
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  set C14 : ℝ := ((d : ℝ) + 1) * ((d : ℝ) * C7) ^ (1 / bexp)
  have hC14 : 0 ≤ C14 := mul_nonneg (by positivity) (Real.rpow_nonneg (mul_nonneg hd_pos.le hC7) _)
  refine ⟨L14, cstar, C14, hcstar, hC14, ?_⟩
  intro L hL V _ _ H _ X par hdeg hpar b hb0 hb1 ord hord J hJ t ht h hh0
  classical
  set Tr : Finset V := J.filter (Rooted H X)
  have hTr : ∀ v ∈ Tr, Rooted H X v ∧ v ∉ crowdSet H X par L := fun v hv => by
    obtain ⟨hvJ, hvr⟩ := mem_filter.1 hv; exact ⟨hvr, hJ v hvJ⟩
  set G := SCClkRows.restr H Tr
  have hnbP0 : ∀ l x y, 0 ≤ nbP G d l x y := fun l x y => by unfold nbP; positivity
  obtain ⟨m, rfl⟩ : ∃ m, t = m + 1 := ⟨t - 1, by omega⟩
  -- Pointwise bound on `(M_{m+1} h)(x)`!
  have hpt : ∀ x : V,
      ∑ y : V, pv_multi_Mt H X par b ord J (m + 1) x y * h y ≤
        ((d : ℝ) + 1) * ((d : ℝ) * ∑ y : V, nbP G d (m + 1) x y * h y ^ bexp) ^ (1 / bexp) := by
    intro x
    have hRHS0 : 0 ≤ ((d : ℝ) + 1) * ((d : ℝ) * ∑ y : V, nbP G d (m + 1) x y * h y ^ bexp) ^ (1 / bexp) :=
      mul_nonneg (by positivity) (Real.rpow_nonneg (mul_nonneg hd_pos.le
        (sum_nonneg fun y _ => mul_nonneg (hnbP0 _ _ _) (Real.rpow_nonneg (hh0 y) _))) _)
    unfold pv_multi_Mt
    cases hwalk : pv_multi_walkOrd ord J (treeRoot H X par x)
        ((SCForest.N.fdArm par (depth H X x) x).reverse.tail) with
    | none => simpa using hRHS0
    | some p =>
      by_cases hcond : Rooted H X x ∧ p.2 = x ∧ p.2 ∈ p.1 ∧ p.1 ⊆ J
      · obtain ⟨hx_root, hpx, hpx1, hp1J⟩ := hcond
        have hif_true : ∀ y : V,
            (if Rooted H X x ∧ p.2 = x ∧ p.2 ∈ p.1 ∧ p.1 ⊆ J then
              ∑ γ ∈ (pv_multi_midPaths ord (m + 1) p.1 x).toFinset.filter
                  (fun γ => γ.getLast?.map Prod.snd = some y),
                (γ.map (fun q => SCGen.occf H b q.1 q.2)).prod
            else 0) * h y =
            ∑ γ ∈ (pv_multi_midPaths ord (m + 1) p.1 x).toFinset.filter
                (fun γ => γ.getLast?.map Prod.snd = some y),
              (γ.map (fun q => SCGen.occf H b q.1 q.2)).prod * h y := fun y => by
          rw [if_pos ⟨hx_root, hpx, hpx1, hp1J⟩, sum_mul]
        simp_rw [hif_true]
        -- Collapse the double sum over `y` and `γ` into a single sum over `γ ∈ midPaths`!
        set AllMid := (pv_multi_midPaths ord (m + 1) p.1 x).toFinset
        have hmap_y : ∀ γ ∈ AllMid, (γ.getLast?.map Prod.snd).getD x ∈ (univ : Finset V) :=
          fun _ _ => mem_univ _
        have hcollapse : ∑ y : V, ∑ γ ∈ AllMid.filter (fun γ => γ.getLast?.map Prod.snd = some y),
              (γ.map (fun q => SCGen.occf H b q.1 q.2)).prod * h y =
            ∑ γ ∈ AllMid, (γ.map (fun q => SCGen.occf H b q.1 q.2)).prod *
              h ((γ.getLast?.map Prod.snd).getD x) := by
          rw [← Finset.sum_fiberwise_of_maps_to hmap_y]
          refine sum_congr rfl fun y _ => ?_
          have hfilt_eq : AllMid.filter (fun γ => γ.getLast?.map Prod.snd = some y) =
              AllMid.filter (fun γ => (γ.getLast?.map Prod.snd).getD x = y) := by
            ext γ; simp only [mem_filter, and_congr_right_iff]; intro hγ
            have hlen : γ.length = m + 1 := ((pv_multi_mem_midPaths_iff (H := H) _ _ _ _).1
              (List.mem_toFinset.1 hγ)).1
            have hne : γ ≠ [] := by intro h; simp [h] at hlen
            rw [List.getLast?_eq_some_getLast hne]; simp
          rw [hfilt_eq]
          exact sum_congr rfl fun γ hγ => by rw [(mem_filter.1 hγ).2]
        rw [hcollapse]
        -- Split `AllMid` by the first child `p₁ ∈ (SCGen.kids (p.1.erase x) (ord p.1 x)).toFinset`!
        set K0 := (SCGen.kids (p.1.erase x) (ord p.1 x)).toFinset
        have hK0_card : (K0.card : ℝ) ≤ (d : ℝ) + 1 := by
          have h1 : K0.card ≤ (SCGen.kids (p.1.erase x) (ord p.1 x)).length := List.toFinset_card_le _
          rw [SCGen.length_kids] at h1
          have h2 : (ord p.1 x).length ≤ H.degree x := by
            rw [← List.toFinset_card_of_nodup (hord p.1 x).1, ← H.card_neighborFinset_eq_degree]
            refine card_le_card fun z hz => ?_
            rw [List.mem_toFinset, (hord p.1 x).2 z] at hz
            exact (H.mem_neighborFinset _ _).2 hz.2.2
          have h3 := hdeg x
          have h4 : K0.card ≤ d + 1 := by omega
          exact_mod_cast h4
        have hpart : AllMid ⊆ K0.biUnion (fun p₁ =>
            (pv_multi_midPaths ord m p₁.1 p₁.2).toFinset.image (fun γ' => p₁ :: γ')) := by
          intro γ hγ
          obtain ⟨hlen, hordγ⟩ := (pv_multi_mem_midPaths_iff (H := H) (m + 1) p.1 x γ).1
            (List.mem_toFinset.1 hγ)
          cases γ with
          | nil => simp at hlen
          | cons p₁ γ' =>
            obtain ⟨hp₁, hγ'⟩ := hordγ
            exact mem_biUnion.2 ⟨p₁, List.mem_toFinset.2 hp₁,
              mem_image.2 ⟨γ', List.mem_toFinset.2 ((pv_multi_mem_midPaths_iff (H := H) m p₁.1 p₁.2 γ').2
                ⟨by simp at hlen; omega, hγ'⟩), rfl⟩⟩
        have hterm0 : ∀ γ : List (Finset V × V),
            0 ≤ (γ.map (fun q => SCGen.occf H b q.1 q.2)).prod * h ((γ.getLast?.map Prod.snd).getD x) :=
          fun γ => mul_nonneg (List.prod_nonneg fun r hr => by
            obtain ⟨q, _, rfl⟩ := List.mem_map.1 hr
            unfold SCGen.occf
            exact div_nonneg (sum_nonneg fun I _ => prod_nonneg fun v _ => hb0 v)
              (lt_of_lt_of_le one_pos (SCGen.one_le_Zf hb0 q.1)).le) (hh0 _)
        -- Bound each first-step subtree `p₁ ∈ K0`!
        have hsub_bd : ∀ p₁ ∈ K0,
            ∑ γ ∈ (pv_multi_midPaths ord m p₁.1 p₁.2).toFinset.image (fun γ' => p₁ :: γ'),
              (γ.map (fun q => SCGen.occf H b q.1 q.2)).prod * h ((γ.getLast?.map Prod.snd).getD x) ≤
            ((d : ℝ) * ∑ y : V, nbP G d (m + 1) x y * h y ^ bexp) ^ (1 / bexp) := by
          intro p₁ hp₁_mem
          have hp₁ : p₁ ∈ SCGen.kids (p.1.erase x) (ord p.1 x) := List.mem_toFinset.1 hp₁_mem
          have hp₁_sub : p₁.1 ⊆ p.1.erase x := (SCGen.mem_kids hp₁).1
          have hp₁_adj : H.Adj x p₁.2 := (((hord p.1 x).2 p₁.2).1 (SCGen.mem_kids hp₁).2).2.2
          have hp₁_root_mem : p₁.2 ∈ p₁.1 := SCGen.kids_root_mem (fun z hz => by
            have := ((hord p.1 x).2 z).1 hz; exact mem_erase.2 ⟨this.2.1, this.1⟩) (hord p.1 x).1 hp₁
          have hp₁_len : (ord p₁.1 p₁.2).length ≤ d := by
            rw [← List.toFinset_card_of_nodup (hord p₁.1 p₁.2).1]
            have hsub_nb : (ord p₁.1 p₁.2).toFinset ⊆ (H.neighborFinset p₁.2).erase x := by
              intro z hz
              rw [List.mem_toFinset, (hord p₁.1 p₁.2).2 z] at hz
              exact mem_erase.2 ⟨fun h => (notMem_erase x p.1) (hp₁_sub (h ▸ hz.1)),
                (H.mem_neighborFinset _ _).2 hz.2.2⟩
            have h1 := card_le_card hsub_nb
            rw [card_erase_of_mem ((H.mem_neighborFinset _ _).2 hp₁_adj.symm),
              H.card_neighborFinset_eq_degree] at h1
            have := hdeg p₁.2; omega
          set S_live : Finset (List (Fin d)) :=
            ((univ : Finset (Fin m → Fin d)).image List.ofFn).filter
              (fun σ => (SCGen.opState ord p₁ σ).isSome)
          have hS_len : ∀ σ ∈ S_live, σ.length = m := fun σ hσ => by
            obtain ⟨f, _, rfl⟩ := mem_image.1 (mem_filter.1 hσ).1; simp
          have hS_pf : SCAng.PrefixFree S_live := fun σ₁ h1 σ₂ h2 hpref => by
            have hl1 := hS_len σ₁ h1; have hl2 := hS_len σ₂ h2
            exact hpref.eq_of_length (by omega)
          have hcov_σ : (pv_multi_midPaths ord m p₁.1 p₁.2).toFinset.image (fun γ' => p₁ :: γ') ⊆
              S_live.image (fun σ => p₁ :: pv_multi_opPath ord p₁ σ) := by
            intro γ hγ
            obtain ⟨γ', hγ', rfl⟩ := mem_image.1 hγ
            obtain ⟨σ, hσlen, hσsome, hσpath, _⟩ :=
              pv_multi_opPath_of_midPaths hdeg hord m p₁ γ' hp₁_root_mem hp₁_len (List.mem_toFinset.1 hγ')
            refine mem_image.2 ⟨σ, mem_filter.2 ⟨mem_image.2 ⟨fun i => σ[i.1]'(by omega), mem_univ _, ?_⟩,
              hσsome⟩, by rw [hσpath]⟩
            refine List.ext_getElem (by simp [hσlen]) fun k hk1 hk2 => by rw [List.getElem_ofFn]
          have hinj_σ : Set.InjOn (fun σ => p₁ :: pv_multi_opPath ord p₁ σ) (S_live : Set (List (Fin d))) := by
            intro σ₁ h1 σ₂ h2 heq
            exact pv_multi_opPath_inj hord σ₁ σ₂ p₁ (mem_filter.1 h1).2 (mem_filter.1 h2).2
              (List.cons.inj heq).2
          -- Apply `pv_multi_opPath_prod_le_pathW` + Hölder `(aexp, bexp)` on `S_live`!
          set occ₁ : List (Fin d) → ℝ := fun τ => 1 - SCGen.opZ H b ord p₁.1 p₁.2 τ
          set W : List (Fin d) → ℝ := SCAng.pathW (SCAng.hcW d (fun _ => 0) occ₁)
          have hW0 : ∀ σ, 0 ≤ W σ := fun σ => SCAng.pathW_nonneg (fun _ _ => SCAng.hcW_nonneg _ _ _ _ _) σ
          let endS : List (Fin d) → V := fun σ => ((SCGen.opState ord p₁ σ).map Prod.snd).getD x
          have hlast_eq : ∀ σ ∈ S_live,
              ((p₁ :: pv_multi_opPath ord p₁ σ).getLast?.map Prod.snd).getD x = endS σ := by
            intro σ hσ
            obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 (mem_filter.1 hσ).2
            have hspec := pv_multi_opStateVerts_spec hord σ p₁ q hp₁_root_mem hq
            have hv := pv_multi_opPath_verts ord σ p₁
            have hl1 : ((p₁ :: pv_multi_opPath ord p₁ σ).map Prod.snd).getLast? = some q.2 := by
              rw [List.map_cons, hv]; exact hspec.2.2.1
            rw [List.getLast?_map] at hl1
            simp [endS, hq, hl1]
          have hstep1 : ∑ γ ∈ (pv_multi_midPaths ord m p₁.1 p₁.2).toFinset.image (fun γ' => p₁ :: γ'),
                (γ.map (fun q => SCGen.occf H b q.1 q.2)).prod * h ((γ.getLast?.map Prod.snd).getD x) ≤
              ∑ σ ∈ S_live, (((d : ℝ)⁻¹) ^ (m / aexp) * W σ) *
                (((d : ℝ)⁻¹) ^ (m / bexp) * h (endS σ)) := by
            calc _ ≤ ∑ γ ∈ S_live.image (fun σ => p₁ :: pv_multi_opPath ord p₁ σ),
                    (γ.map (fun q => SCGen.occf H b q.1 q.2)).prod * h ((γ.getLast?.map Prod.snd).getD x) :=
                  sum_le_sum_of_subset_of_nonneg hcov_σ fun γ _ _ => hterm0 γ
              _ = ∑ σ ∈ S_live,
                    (((p₁ :: pv_multi_opPath ord p₁ σ).map (fun q => SCGen.occf H b q.1 q.2)).prod *
                      h (((p₁ :: pv_multi_opPath ord p₁ σ).getLast?.map Prod.snd).getD x)) :=
                  Finset.sum_image (f := fun γ => (γ.map (fun q => SCGen.occf H b q.1 q.2)).prod *
                    h ((γ.getLast?.map Prod.snd).getD x)) (fun σ₁ h1 σ₂ h2 heq => hinj_σ h1 h2 heq)
              _ ≤ ∑ σ ∈ S_live, ((d : ℝ)⁻¹) ^ m * W σ * h (endS σ) := by
                  refine sum_le_sum fun σ hσ => ?_
                  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 (mem_filter.1 hσ).2
                  rw [hlast_eq σ hσ]
                  have hbd := pv_multi_opPath_prod_le_pathW (H := H) hd hb0 hb1 σ hq
                  rw [hS_len σ hσ] at hbd
                  exact mul_le_mul_of_nonneg_right hbd (hh0 _)
              _ = ∑ σ ∈ S_live, (((d : ℝ)⁻¹) ^ (m / aexp) * W σ) *
                    (((d : ℝ)⁻¹) ^ (m / bexp) * h (endS σ)) := by
                  refine sum_congr rfl fun σ _ => ?_
                  have hadd : (m : ℝ) / aexp + (m : ℝ) / bexp = (m : ℝ) := by
                    have hinv : aexp⁻¹ + bexp⁻¹ = 1 := (Real.holderConjugate_iff.1 hHC).2
                    calc (m : ℝ) / aexp + (m : ℝ) / bexp = (m : ℝ) * (aexp⁻¹ + bexp⁻¹) := by ring
                      _ = (m : ℝ) := by rw [hinv, mul_one]
                  have hpow : ((d : ℝ)⁻¹) ^ (m / aexp) * ((d : ℝ)⁻¹) ^ (m / bexp) = ((d : ℝ)⁻¹) ^ m := by
                    rw [← Real.rpow_add (by positivity), hadd, Real.rpow_natCast]
                  calc ((d : ℝ)⁻¹) ^ m * W σ * h (endS σ)
                      = (((d : ℝ)⁻¹) ^ (m / aexp) * ((d : ℝ)⁻¹) ^ (m / bexp)) * W σ * h (endS σ) := by
                        rw [hpow]
                    _ = (((d : ℝ)⁻¹) ^ (m / aexp) * W σ) * (((d : ℝ)⁻¹) ^ (m / bexp) * h (endS σ)) := by ring
          have hhold := Real.inner_le_Lp_mul_Lq_of_nonneg (s := S_live)
            (f := fun σ => ((d : ℝ)⁻¹) ^ ((m : ℝ) / aexp) * W σ)
            (g := fun σ => ((d : ℝ)⁻¹) ^ ((m : ℝ) / bexp) * h (endS σ)) hHC
            (fun σ _ => mul_nonneg (Real.rpow_nonneg (by positivity) _) (hW0 σ))
            (fun σ _ => mul_nonneg (Real.rpow_nonneg (by positivity) _) (hh0 _))
          -- First Hölder factor `≤ 1` by `SCAng.angPower_hc_stopped_desc`!
          have hdesc := pv_multi_opTree_isHCDescent hd hdeg hb0 hb1 hord hp₁_root_mem hp₁_len
          have hF1 : (∑ σ ∈ S_live, (((d : ℝ)⁻¹) ^ (m / aexp) * W σ) ^ aexp) ^ (1 / aexp) ≤ 1 := by
            have hsum_le1 : ∑ σ ∈ S_live, (((d : ℝ)⁻¹) ^ (m / aexp) * W σ) ^ aexp ≤ 1 := by
              have hrew : ∑ σ ∈ S_live, (((d : ℝ)⁻¹) ^ (m / aexp) * W σ) ^ aexp =
                  ∑ σ ∈ S_live, ((d : ℝ)⁻¹) ^ σ.length * W σ ^ aexp := by
                refine sum_congr rfl fun σ hσ => ?_
                rw [Real.mul_rpow (Real.rpow_nonneg (by positivity) _) (hW0 σ),
                  ← Real.rpow_mul (by positivity), div_mul_cancel₀ _ ha_pos.ne',
                  Real.rpow_natCast, hS_len σ hσ]
              rw [hrew]
              exact hstop aexp ha_pos le_rfl _ _ _ hdesc S_live hS_pf
            calc _ ≤ (1 : ℝ) ^ (1 / aexp) :=
                  Real.rpow_le_rpow (sum_nonneg fun σ _ => Real.rpow_nonneg (mul_nonneg
                    (Real.rpow_nonneg (by positivity) _) (hW0 σ)) _) hsum_le1 (by positivity)
              _ = 1 := Real.one_rpow _
          -- Second Hölder factor `≤ (d * ∑ y, nbP G d (m + 1) x y * h y ^ bexp) ^ (1 / bexp)`!
          have hF2 : ∑ σ ∈ S_live, (((d : ℝ)⁻¹) ^ (m / bexp) * h (endS σ)) ^ bexp ≤
              (d : ℝ) * ∑ y : V, nbP G d (m + 1) x y * h y ^ bexp := by
            have hrew : ∑ σ ∈ S_live, (((d : ℝ)⁻¹) ^ (m / bexp) * h (endS σ)) ^ bexp =
                ∑ σ ∈ S_live, ((d : ℝ)⁻¹) ^ m * h (endS σ) ^ bexp := by
              refine sum_congr rfl fun σ _ => ?_
              rw [Real.mul_rpow (Real.rpow_nonneg (by positivity) _) (hh0 _),
                ← Real.rpow_mul (by positivity), div_mul_cancel₀ _ hb_pos.ne', Real.rpow_natCast]
            rw [hrew, ← Finset.sum_fiberwise_of_maps_to (t := (univ : Finset V)) (g := endS)
              (fun _ _ => mem_univ _), mul_sum]
            refine sum_le_sum fun y _ => ?_
            set Fib := S_live.filter (fun σ => endS σ = y)
            have hcard_nbw : Fib.card ≤
                ((SCGen.nbw G (m + 1)).filter (fun c => c.head? = some x ∧ c.getLast? = some y)).card := by
              refine Finset.card_le_card_of_injOn
                (fun σ => x :: pv_multi_opStateVerts ord p₁ σ) ?_ ?_
              · intro σ hσ
                obtain ⟨hσS, hσy⟩ := mem_filter.1 hσ
                obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 (mem_filter.1 hσS).2
                obtain ⟨hlen, hhead, hlast, hndσ, hchσ, hmemp1⟩ :=
                  pv_multi_opStateVerts_spec hord σ p₁ q hp₁_root_mem hq
                have hqy : q.2 = y := by simpa [endS, hq] using hσy
                have hx_not : x ∉ pv_multi_opStateVerts ord p₁ σ := fun h =>
                  (notMem_erase x p.1) (hp₁_sub (hmemp1 x h))
                have hnd_x : (x :: pv_multi_opStateVerts ord p₁ σ).Nodup :=
                  List.nodup_cons.2 ⟨hx_not, hndσ⟩
                have hch_x : (x :: pv_multi_opStateVerts ord p₁ σ).IsChain H.Adj := by
                  cases hL : pv_multi_opStateVerts ord p₁ σ with
                  | nil => simp [hL] at hlen
                  | cons a rest =>
                    have ha : a = p₁.2 := by simpa [hL] using hhead
                    rw [hL] at hchσ
                    exact List.isChain_cons_cons.2 ⟨ha.symm ▸ hp₁_adj, hchσ⟩
                have hroot_idx : ∀ idx (hidx : idx < (x :: pv_multi_opStateVerts ord p₁ σ).length),
                    Rooted H X ((x :: pv_multi_opStateVerts ord p₁ σ)[idx]'hidx) := by
                  intro idx hidx
                  induction idx with
                  | zero => simpa using hx_root
                  | succ idx ih =>
                    exact SCForest.N.fd_rooted_of_adj (ih (by omega))
                      (List.isChain_iff_getElem.1 hch_x idx (by omega)).symm
                have hmemJ_x : ∀ z ∈ x :: pv_multi_opStateVerts ord p₁ σ, z ∈ J := fun z hz => by
                  rcases List.mem_cons.1 hz with rfl | hz'
                  · exact hp1J (hpx ▸ hpx1)
                  · exact hp1J (mem_of_mem_erase (hp₁_sub (hmemp1 z hz')))
                have hch_G : (x :: pv_multi_opStateVerts ord p₁ σ).IsChain G.Adj := by
                  rw [List.isChain_iff_getElem]
                  intro idx hidx
                  refine ⟨List.isChain_iff_getElem.1 hch_x idx hidx,
                    mem_filter.2 ⟨hmemJ_x _ (List.getElem_mem _), hroot_idx idx (by omega)⟩,
                    mem_filter.2 ⟨hmemJ_x _ (List.getElem_mem _), hroot_idx (idx + 1) hidx⟩⟩
                have hlen_x : (x :: pv_multi_opStateVerts ord p₁ σ).length = (m + 1) + 1 := by
                  simp [hlen, hS_len σ hσS]
                have hlast_x : (x :: pv_multi_opStateVerts ord p₁ σ).getLast? = some y := by
                  cases hL : pv_multi_opStateVerts ord p₁ σ with
                  | nil => simp [hL] at hlen
                  | cons a rest =>
                    rw [List.getLast?_cons_cons, ← hL, hlast, hqy]
                exact mem_filter.2 ⟨pv_multi_mem_nbw hlen_x
                  (pv_multi_nodup_chain_isNBW _ (by simp) hnd_x hch_G), rfl, hlast_x⟩
              · intro σ₁ h1 σ₂ h2 heq
                exact pv_multi_opStateVerts_inj hord σ₁ σ₂ p₁
                  (mem_filter.1 (mem_filter.1 h1).1).2
                  (mem_filter.1 (mem_filter.1 h2).1).2 (List.cons.inj heq).2
            have hpow_d : ((d : ℝ)⁻¹) ^ m = (d : ℝ) * ((d : ℝ)⁻¹) ^ (m + 1) := by
              rw [pow_succ', ← mul_assoc, mul_inv_cancel₀ hd_pos.ne', one_mul]
            calc ∑ σ ∈ Fib, ((d : ℝ)⁻¹) ^ m * h (endS σ) ^ bexp
                = (Fib.card : ℝ) * (((d : ℝ)⁻¹) ^ m * h y ^ bexp) := by
                  rw [sum_congr rfl fun σ hσ => by rw [(mem_filter.1 hσ).2], sum_const, nsmul_eq_mul]
              _ ≤ (((SCGen.nbw G (m + 1)).filter (fun c => c.head? = some x ∧ c.getLast? = some y)).card : ℝ) *
                    (((d : ℝ)⁻¹) ^ m * h y ^ bexp) :=
                  mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_nbw)
                    (mul_nonneg (by positivity) (Real.rpow_nonneg (hh0 y) _))
              _ = (d : ℝ) * (nbP G d (m + 1) x y * h y ^ bexp) := by
                  unfold nbP; rw [hpow_d]; ring
          calc _ ≤ (∑ σ ∈ S_live, (((d : ℝ)⁻¹) ^ (m / aexp) * W σ) ^ aexp) ^ (1 / aexp) *
                  (∑ σ ∈ S_live, (((d : ℝ)⁻¹) ^ (m / bexp) * h (endS σ)) ^ bexp) ^ (1 / bexp) :=
                hstep1.trans hhold
            _ ≤ 1 * ((d : ℝ) * ∑ y : V, nbP G d (m + 1) x y * h y ^ bexp) ^ (1 / bexp) := by
                refine mul_le_mul hF1 (Real.rpow_le_rpow
                  (sum_nonneg fun σ _ => Real.rpow_nonneg (mul_nonneg
                    (Real.rpow_nonneg (by positivity) _) (hh0 _)) _) hF2 (by positivity))
                  (Real.rpow_nonneg (sum_nonneg fun σ _ => Real.rpow_nonneg (mul_nonneg
                    (Real.rpow_nonneg (by positivity) _) (hh0 _)) _) _) zero_le_one
            _ = ((d : ℝ) * ∑ y : V, nbP G d (m + 1) x y * h y ^ bexp) ^ (1 / bexp) := one_mul _
        calc ∑ γ ∈ AllMid, (γ.map (fun q => SCGen.occf H b q.1 q.2)).prod *
                h ((γ.getLast?.map Prod.snd).getD x)
            ≤ ∑ γ ∈ K0.biUnion (fun p₁ =>
                (pv_multi_midPaths ord m p₁.1 p₁.2).toFinset.image (fun γ' => p₁ :: γ')),
                (γ.map (fun q => SCGen.occf H b q.1 q.2)).prod * h ((γ.getLast?.map Prod.snd).getD x) :=
              sum_le_sum_of_subset_of_nonneg hpart fun γ _ _ => hterm0 γ
          _ ≤ ∑ p₁ ∈ K0, ∑ γ ∈ (pv_multi_midPaths ord m p₁.1 p₁.2).toFinset.image (fun γ' => p₁ :: γ'),
                (γ.map (fun q => SCGen.occf H b q.1 q.2)).prod * h ((γ.getLast?.map Prod.snd).getD x) :=
              pv_multi_sum_biUnion_le K0 _ _ hterm0
          _ ≤ ∑ _p₁ ∈ K0, ((d : ℝ) * ∑ y : V, nbP G d (m + 1) x y * h y ^ bexp) ^ (1 / bexp) :=
              sum_le_sum hsub_bd
          _ = (K0.card : ℝ) * ((d : ℝ) * ∑ y : V, nbP G d (m + 1) x y * h y ^ bexp) ^ (1 / bexp) := by
              rw [sum_const, nsmul_eq_mul]
          _ ≤ ((d : ℝ) + 1) * ((d : ℝ) * ∑ y : V, nbP G d (m + 1) x y * h y ^ bexp) ^ (1 / bexp) :=
              mul_le_mul_of_nonneg_right hK0_card (Real.rpow_nonneg (mul_nonneg hd_pos.le
                (sum_nonneg fun y _ => mul_nonneg (hnbP0 _ _ _) (Real.rpow_nonneg (hh0 y) _))) _)
      · have hzero : ∀ y : V,
            (if Rooted H X x ∧ p.2 = x ∧ p.2 ∈ p.1 ∧ p.1 ⊆ J then
              ∑ γ ∈ (pv_multi_midPaths ord (m + 1) p.1 x).toFinset.filter
                  (fun γ => γ.getLast?.map Prod.snd = some y),
                (γ.map (fun q => SCGen.occf H b q.1 q.2)).prod
            else 0) * h y = 0 := fun y => by rw [if_neg hcond, zero_mul]
        simp_rw [hzero, sum_const_zero]
        exact hRHS0
  -- Square, sum over `x`, apply `H_s7_nb q7` to `fun y => h y ^ bexp`, and finish by Cauchy–Schwarz!
  have hM0 : ∀ x : V, 0 ≤ ∑ y : V, pv_multi_Mt H X par b ord J (m + 1) x y * h y := fun x =>
    sum_nonneg fun y _ => mul_nonneg (by
      unfold pv_multi_Mt
      cases pv_multi_walkOrd ord J (treeRoot H X par x)
        ((SCForest.N.fdArm par (depth H X x) x).reverse.tail) with
      | none => exact le_rfl
      | some p =>
        dsimp only
        split_ifs
        · exact sum_nonneg fun γ _ => List.prod_nonneg fun r hr => by
            obtain ⟨q, _, rfl⟩ := List.mem_map.1 hr
            unfold SCGen.occf
            exact div_nonneg (sum_nonneg fun I _ => prod_nonneg fun v _ => hb0 v)
              (lt_of_lt_of_le one_pos (SCGen.one_le_Zf hb0 q.1)).le
        · exact le_rfl) (hh0 y)
  have hL2_sq : ∑ x : V, (∑ y : V, pv_multi_Mt H X par b ord J (m + 1) x y * h y) ^ 2 ≤
      (C14 * Real.exp (-(cstar * ((m + 1 : ℕ) : ℝ)))) ^ 2 * ∑ x : V, h x ^ 2 := by
    have h7app := h7 L hL V H X par hdeg hpar Tr hTr (m + 1) (fun y => h y ^ bexp)
      (fun y => Real.rpow_nonneg (hh0 y) _)
    have hb_q7 : ∀ y : V, (h y ^ bexp) ^ q7 = h y ^ 2 := fun y => by
      rw [← Real.rpow_mul (hh0 y), show bexp * q7 = 2 by simp only [q7]; field_simp, Real.rpow_two]
    simp_rw [hb_q7] at h7app
    have hconst_eq : ((d : ℝ) + 1) ^ 2 * (d : ℝ) ^ q7 *
        (C7 * Real.exp (-(c7 * ((m + 1 : ℕ) : ℝ)))) ^ q7 =
        (C14 * Real.exp (-(cstar * ((m + 1 : ℕ) : ℝ)))) ^ 2 := by
      rw [Real.mul_rpow hC7 (Real.exp_pos _).le, ← Real.exp_mul]
      have hdC : (d : ℝ) ^ q7 * C7 ^ q7 = (((d : ℝ) * C7) ^ (1 / bexp)) ^ 2 := by
        rw [← Real.mul_rpow hd_pos.le hC7, ← Real.rpow_natCast,
          ← Real.rpow_mul (mul_nonneg hd_pos.le hC7)]
        congr 1; simp only [q7]; push_cast; ring
      have hexp : Real.exp (-(c7 * ((m + 1 : ℕ) : ℝ)) * q7) =
          Real.exp (-(cstar * ((m + 1 : ℕ) : ℝ))) ^ 2 := by
        rw [sq, ← Real.exp_add]; congr 1; simp only [cstar, q7]; ring
      calc ((d : ℝ) + 1) ^ 2 * (d : ℝ) ^ q7 * (C7 ^ q7 * Real.exp (-(c7 * ((m + 1 : ℕ) : ℝ)) * q7))
          = ((d : ℝ) + 1) ^ 2 * ((d : ℝ) ^ q7 * C7 ^ q7) *
              Real.exp (-(c7 * ((m + 1 : ℕ) : ℝ)) * q7) := by ring
        _ = ((d : ℝ) + 1) ^ 2 * (((d : ℝ) * C7) ^ (1 / bexp)) ^ 2 *
              Real.exp (-(cstar * ((m + 1 : ℕ) : ℝ))) ^ 2 := by rw [hdC, hexp]
        _ = (C14 * Real.exp (-(cstar * ((m + 1 : ℕ) : ℝ)))) ^ 2 := by simp only [C14]; ring
    calc ∑ x : V, (∑ y : V, pv_multi_Mt H X par b ord J (m + 1) x y * h y) ^ 2
        ≤ ∑ x : V, (((d : ℝ) + 1) *
            ((d : ℝ) * ∑ y : V, nbP G d (m + 1) x y * h y ^ bexp) ^ (1 / bexp)) ^ 2 :=
          sum_le_sum fun x _ => pow_le_pow_left₀ (hM0 x) (hpt x) 2
      _ = ∑ x : V, ((d : ℝ) + 1) ^ 2 * (d : ℝ) ^ q7 *
            (∑ y : V, nbP G d (m + 1) x y * h y ^ bexp) ^ q7 := by
          refine sum_congr rfl fun x _ => ?_
          have hsum0 : 0 ≤ ∑ y : V, nbP G d (m + 1) x y * h y ^ bexp :=
            sum_nonneg fun y _ => mul_nonneg (hnbP0 _ _ _) (Real.rpow_nonneg (hh0 y) _)
          rw [mul_pow, ← Real.rpow_natCast (((d : ℝ) * ∑ y : V, nbP G d (m + 1) x y * h y ^ bexp) ^ (1 / bexp)) 2,
            ← Real.rpow_mul (mul_nonneg hd_pos.le hsum0),
            show 1 / bexp * ((2 : ℕ) : ℝ) = q7 by simp only [q7]; push_cast; ring,
            Real.mul_rpow hd_pos.le hsum0, mul_assoc]
      _ = ((d : ℝ) + 1) ^ 2 * (d : ℝ) ^ q7 *
            ∑ x : V, (∑ y : V, nbP G d (m + 1) x y * h y ^ bexp) ^ q7 := by rw [← mul_sum]
      _ ≤ ((d : ℝ) + 1) ^ 2 * (d : ℝ) ^ q7 *
            ((C7 * Real.exp (-(c7 * ((m + 1 : ℕ) : ℝ)))) ^ q7 * ∑ y : V, h y ^ 2) :=
          mul_le_mul_of_nonneg_left h7app (by positivity)
      _ = (C14 * Real.exp (-(cstar * ((m + 1 : ℕ) : ℝ)))) ^ 2 * ∑ x : V, h x ^ 2 := by
          rw [← mul_assoc, hconst_eq]
  -- Finish via Cauchy–Schwarz!
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset V) h
    (fun x => ∑ y : V, pv_multi_Mt H X par b ord J (m + 1) x y * h y)
  have hrew_lhs : ∑ x : V, ∑ y : V, h x * pv_multi_Mt H X par b ord J (m + 1) x y * h y =
      ∑ x : V, h x * (∑ y : V, pv_multi_Mt H X par b ord J (m + 1) x y * h y) :=
    sum_congr rfl fun x _ => by rw [mul_sum]; exact sum_congr rfl fun y _ => by ring
  rw [hrew_lhs]
  have hnonneg_lhs : 0 ≤ ∑ x : V, h x * (∑ y : V, pv_multi_Mt H X par b ord J (m + 1) x y * h y) :=
    sum_nonneg fun x _ => mul_nonneg (hh0 x) (hM0 x)
  have hsq_bd : (∑ x : V, h x * (∑ y : V, pv_multi_Mt H X par b ord J (m + 1) x y * h y)) ^ 2 ≤
      (C14 * Real.exp (-(cstar * ((m + 1 : ℕ) : ℝ))) * ∑ x : V, h x ^ 2) ^ 2 := by
    calc _ ≤ (∑ x : V, h x ^ 2) *
              (∑ x : V, (∑ y : V, pv_multi_Mt H X par b ord J (m + 1) x y * h y) ^ 2) := hcs
      _ ≤ (∑ x : V, h x ^ 2) *
            ((C14 * Real.exp (-(cstar * ((m + 1 : ℕ) : ℝ)))) ^ 2 * ∑ x : V, h x ^ 2) :=
          mul_le_mul_of_nonneg_left hL2_sq (sum_nonneg fun _ _ => sq_nonneg _)
      _ = (C14 * Real.exp (-(cstar * ((m + 1 : ℕ) : ℝ))) * ∑ x : V, h x ^ 2) ^ 2 := by ring
  calc ∑ x : V, h x * (∑ y : V, pv_multi_Mt H X par b ord J (m + 1) x y * h y)
      = Real.sqrt ((∑ x : V, h x * (∑ y : V, pv_multi_Mt H X par b ord J (m + 1) x y * h y)) ^ 2) :=
        (Real.sqrt_sq hnonneg_lhs).symm
    _ ≤ Real.sqrt ((C14 * Real.exp (-(cstar * ((m + 1 : ℕ) : ℝ))) * ∑ x : V, h x ^ 2) ^ 2) :=
        Real.sqrt_le_sqrt hsq_bd
    _ = C14 * Real.exp (-(cstar * ((m + 1 : ℕ) : ℝ))) * ∑ x : V, h x ^ 2 :=
        Real.sqrt_sq (mul_nonneg (mul_nonneg hC14 (Real.exp_pos _).le)
          (sum_nonneg fun _ _ => sq_nonneg _))

end s14

/-! ## Section 7: Complex variation regimes, `‖h_t‖₂²`, and proof of `PVMultiStmt d` -/

section pv_multi_final

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `SCGen.opathsN` produces a duplicate-free list of ordered paths. -/
private lemma pv_multi_opathsN_nodup {H : SimpleGraph V} [DecidableRel H.Adj]
    {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder H ord) :
    ∀ (n : ℕ) (T : Finset V) (i j : V), (SCGen.opathsN ord n T i j).Nodup
  | 0, _, _, _ => List.nodup_nil
  | n + 1, T, i, j => by
    unfold SCGen.opathsN
    split_ifs with hij
    · exact List.nodup_singleton _
    · rw [List.nodup_flatMap]
      refine ⟨fun p _ => (pv_multi_opathsN_nodup hord n p.1 p.2 j).map (List.cons_injective), ?_⟩
      have hkids_nd : (SCGen.kids (T.erase i) (ord T i)).Nodup :=
        List.Nodup.of_map Prod.snd (by rw [pv_multi_kids_map_snd]; exact (hord T i).1)
      refine hkids_nd.imp ?_
      intro p₁ p₂ hne
      dsimp only [Function.onFun]
      rw [List.disjoint_left]
      intro γ h1 h2
      obtain ⟨γ₁, _, rfl⟩ := List.mem_map.1 h1
      obtain ⟨γ₂, _, heq⟩ := List.mem_map.1 h2
      exact hne (List.cons.inj heq).1.symm

/-- `fdArm par m z` lists the parent iterates `(par)^[k] z` for `k ≤ m`. -/
private lemma pv_multi_fdArm_getElem (par : V → Option V) :
    ∀ (m : ℕ) (z : V) (k : ℕ) (hk : k ≤ m),
      (SCForest.N.fdArm par m z)[k]'(by rw [SCForest.N.fd_arm_length]; omega) =
        (fun w => (par w).getD w)^[k] z
  | 0, z, k, hk => by
    have hk0 : k = 0 := by omega
    subst hk0; rfl
  | m + 1, z, 0, _ => rfl
  | m + 1, z, k + 1, hk => by
    simp only [SCForest.N.fdArm, List.getElem_cons_succ, Function.iterate_succ_apply]
    exact pv_multi_fdArm_getElem par m ((par z).getD z) k (by omega)

/-- Every endpoint of a surviving chord in `J` is a non-crowded chord endpoint (`W_* ⊆ ncEnds L`). -/
private lemma pv_multi_wStar_subset_ncEnds {H : SimpleGraph V} {X : Finset V}
    {par : V → Option V} {L : ℕ} {J : Finset V}
    (hJ : ∀ v ∈ J, v ∉ crowdSet H X par L) :
    wStar H X par J ⊆ ncEnds H X par L := by
  classical
  intro z hz
  obtain ⟨e, he, heJ, hze⟩ := (mem_filter.1 hz).2
  refine mem_filter.2 ⟨mem_univ _, e, he, fun hcr => ?_, hze⟩
  exact hJ z (heJ z hze) (mem_filter.2 ⟨mem_univ _, e, he, hcr, hze⟩)

/-- Along an arm `armSet x` of a chord `s(x, x')`, removing `{x, x'}` from `W` changes
`∑_{v ∈ armSet x} expDistWt H δ v W` by at most `exp δ / (1 - exp (-δ))`. -/
private lemma pv_multi_arm_own_chord_sum {H : SimpleGraph V} {X : Finset V}
    {par : V → Option V} (hpar : IsBFSForest H X par) {δ : ℝ} (hδ : 0 < δ)
    {x x' : V} (hchord : s(x, x') ∈ chords H X par) (W : Finset V) :
    ∑ v ∈ armSet H X par x, expDistWt H δ v W ≤
      alphaArm H X par δ W x x' + Real.exp δ / (1 - Real.exp (-δ)) := by
  classical
  have hx_root : Rooted H X x := (mem_filter.1 hchord).2.2.1 x (Sym2.mem_mk_left _ _)
  have hadj : H.Adj x x' := (SimpleGraph.mem_edgeSet H).1 (mem_filter.1 hchord).2.1
  have hinj : Set.InjOn (armAt H X par x) ((range (depth H X x + 1) : Finset ℕ) : Set ℕ) := by
    intro k₁ h1 k₂ h2 heq
    have hk1 : k₁ ≤ depth H X x := by have := mem_range.1 h1; omega
    have hk2 : k₂ ≤ depth H X x := by have := mem_range.1 h2; omega
    have hd1 := (SCArms.N.geo_space_arm_spec hpar hx_root k₁ hk1).2.2
    have hd2 := (SCArms.N.geo_space_arm_spec hpar hx_root k₂ hk2).2.2
    rw [heq] at hd1; omega
  have hpt : ∀ k ∈ range (depth H X x + 1),
      expDistWt H δ (armAt H X par x k) W ≤
        expDistWt H δ (armAt H X par x k) (W \ {x, x'}) +
          Real.exp δ * Real.exp (-(δ * (k : ℝ))) := by
    intro k hk_mem
    have hk : k ≤ depth H X x := by have := mem_range.1 hk_mem; omega
    set v := armAt H X par x k
    have hed_xv : H.edist x v = (k : ℕ∞) := by
      have h1 := SCArms.N.geo_space_edist_arm hpar x (Nat.zero_le k) hk
      simpa [SCArms.N.a7_unus_armAt_zero] using h1
    by_cases htop : setEDist H v W = ⊤
    · unfold expDistWt; rw [if_pos htop]
      exact add_nonneg (SCArms.expDistWt_nonneg H δ v _) (by positivity)
    · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 htop
      have hle : setEDist H v W ≤ (n : ℕ∞) := hn.symm.le
      obtain ⟨z, hzW, hdz⟩ := (Finset.inf_le_iff (ENat.natCast_lt_top n)).1 hle
      have hwt_eq : expDistWt H δ v W = Real.exp (-δ * (n : ℝ)) := by
        unfold expDistWt; rw [if_neg htop, ← hn, ENat.toNat_natCast]
      rw [hwt_eq]
      by_cases hzx : z = x ∨ z = x'
      · have hkn : k ≤ n + 1 := by
          rcases hzx with rfl | rfl
          · rw [SimpleGraph.edist_comm, hed_xv] at hdz
            have : k ≤ n := by exact_mod_cast hdz
            omega
          · have htri : (k : ℕ∞) ≤ 1 + (n : ℕ∞) := by
              rw [← hed_xv]
              exact SimpleGraph.edist_triangle.trans
                (add_le_add (SimpleGraph.edist_eq_one_iff_adj.2 hadj).le (SimpleGraph.edist_comm ▸ hdz))
            have htri' : (k : ℕ∞) ≤ ((n + 1 : ℕ) : ℕ∞) := by
              rwa [show (1 : ℕ∞) + (n : ℕ∞) = ((n + 1 : ℕ) : ℕ∞) by push_cast; rw [add_comm]] at htri
            exact_mod_cast htri'
        have hexp : Real.exp (-δ * (n : ℝ)) ≤ Real.exp δ * Real.exp (-(δ * (k : ℝ))) := by
          rw [← Real.exp_add]
          refine Real.exp_le_exp.2 ?_
          have hkn' : (k : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hkn
          nlinarith
        linarith [SCArms.expDistWt_nonneg H δ v (W \ {x, x'})]
      · have hz_diff : z ∈ W \ {x, x'} := mem_sdiff.2 ⟨hzW, by simp [hzx]⟩
        have hle' : setEDist H v (W \ {x, x'}) ≤ (n : ℕ∞) := Finset.inf_le_of_le hz_diff hdz
        have hnt' : setEDist H v (W \ {x, x'}) ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle'
        obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 hnt'
        have hmn : m ≤ n := by rw [← hm] at hle'; exact_mod_cast hle'
        have hwt' : Real.exp (-δ * (n : ℝ)) ≤ expDistWt H δ v (W \ {x, x'}) := by
          unfold expDistWt; rw [if_neg hnt', ← hm, ENat.toNat_natCast]
          refine Real.exp_le_exp.2 ?_
          have hmn' : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
          nlinarith
        linarith [mul_pos (Real.exp_pos δ) (Real.exp_pos (-(δ * (k : ℝ))))]
  have hsum_arm : ∀ f : V → ℝ, ∑ v ∈ armSet H X par x, f v =
      ∑ k ∈ range (depth H X x + 1), f (armAt H X par x k) := fun f => by
    unfold armSet; exact Finset.sum_image (fun a ha b hb hab => hinj ha hb hab)
  unfold alphaArm
  rw [hsum_arm, hsum_arm]
  calc ∑ k ∈ range (depth H X x + 1), expDistWt H δ (armAt H X par x k) W
      ≤ ∑ k ∈ range (depth H X x + 1),
          (expDistWt H δ (armAt H X par x k) (W \ {x, x'}) +
            Real.exp δ * Real.exp (-(δ * (k : ℝ)))) := sum_le_sum hpt
    _ = (∑ k ∈ range (depth H X x + 1), expDistWt H δ (armAt H X par x k) (W \ {x, x'})) +
          Real.exp δ * ∑ k ∈ range (depth H X x + 1), Real.exp (-(δ * (k : ℝ))) := by
        rw [sum_add_distrib, ← mul_sum]
    _ ≤ (∑ k ∈ range (depth H X x + 1), expDistWt H δ (armAt H X par x k) (W \ {x, x'})) +
          Real.exp δ * (1 / (1 - Real.exp (-δ))) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left (pv_multi_geom_sum_exp hδ _) (Real.exp_pos _).le)
    _ = _ := by ring

/-- `|SCGen.opathW H b Γ| = (Γ.map (fun q => SCGen.occf H b q.1 q.2)).prod` when `b ≥ 0`. -/
private lemma pv_multi_abs_opathW {H : SimpleGraph V} [DecidableRel H.Adj]
    {b : V → ℝ} (hb0 : ∀ v, 0 ≤ b v) (Γ : List (Finset V × V)) :
    |SCGen.opathW H b Γ| = (Γ.map (fun q => SCGen.occf H b q.1 q.2)).prod := by
  induction Γ with
  | nil => simp [SCGen.opathW]
  | cons p γ ih =>
    have hocc0 : 0 ≤ SCGen.occf H b p.1 p.2 := by
      unfold SCGen.occf
      exact div_nonneg (sum_nonneg fun I _ => prod_nonneg fun v _ => hb0 v)
        (lt_of_lt_of_le one_pos (SCGen.one_le_Zf hb0 p.1)).le
    change |-SCGen.occf H b p.1 p.2 * SCGen.opathW H b γ| =
      SCGen.occf H b p.1 p.2 * (γ.map (fun q => SCGen.occf H b q.1 q.2)).prod
    rw [abs_mul, abs_neg, abs_of_nonneg hocc0, ih]

/-- Product of `f` over a list equals product over `range L.length`. -/
private lemma pv_multi_list_prod_eq_range {α : Type*} (L : List α) (f : α → ℝ) :
    (L.map f).prod = ∏ k ∈ range L.length, if hk : k < L.length then f (L[k]'hk) else 1 := by
  induction L with
  | nil => simp
  | cons a rest ih =>
    rw [List.map_cons, List.prod_cons, ih]
    have h1 : (∏ k ∈ range (a :: rest).length, if hk : k < (a :: rest).length then f ((a :: rest)[k]'hk) else 1) =
        (∏ k ∈ range rest.length, if hk : k + 1 < (a :: rest).length then f ((a :: rest)[k + 1]'hk) else 1) *
          (if hk : 0 < (a :: rest).length then f ((a :: rest)[0]'hk) else 1) :=
      Finset.prod_range_succ' (fun k => if hk : k < (a :: rest).length then f ((a :: rest)[k]'hk) else 1) rest.length
    rw [h1, dif_pos (by simp : 0 < (a :: rest).length), List.getElem_cons_zero, mul_comm]
    congr 1
    refine Finset.prod_congr rfl fun k hk => ?_
    have hklt : k < rest.length := mem_range.1 hk
    rw [dif_pos hklt, dif_pos (show k + 1 < (a :: rest).length by simp; exact hklt)]
    rfl

/-- Bound on the reference path weight `‖varf(bu, J, i) * opathW(bu, Γ)‖` in terms of `g_x`, `g_y`,
`α_x`, `α_y`, `exp((cstar / 4) * D.t)`, and the middle occupancy product. -/
private lemma pv_multi_arm_prod_bound {d : ℕ} (hd : 2 ≤ d) {a : ℝ} (ha : 0 < a)
    {H : SimpleGraph V} [DecidableRel H.Adj] {X Y' Y : Finset V} {par : V → Option V}
    (hdeg : ∀ v, H.degree v ≤ d + 1) (hpar : IsBFSForest H X par)
    (hY'Y : Y' ⊆ Y) (hYX : Y ⊆ X) {L : ℕ} (hfar : FarFromD H (crowdSet H X par L) Y')
    {u : V → ℝ} (hadm : LabelsAdm a X Y' Y u) {ω : Finset V}
    {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder H ord)
    {i j : V} (hiY' : i ∈ Y') (_hjY' : j ∈ Y')
    {Γ : List (Finset V × V)}
    (hΓ : Γ ∈ SCGen.opaths ord (jSet H (extAct d X u) (crowdSet H X par L) ω) i j)
    {D : MultiDecomp V}
    (hab : D.aIdx < D.bIdx) (hblt : D.bIdx < Γ.length)
    (ht_eq : D.t = D.bIdx + 1 - D.aIdx)
    (hnc_bd : (nChords H X par i Γ - 1) * (L + 2) ≤ D.t - 1)
    (hch_x : (D.x, D.x') ∈ chordPairs H X par) (hch_y : (D.y, D.y') ∈ chordPairs H X par)
    (hdx : D.aIdx = depth H X D.x)
    (hinit : (opVerts i Γ).take (D.aIdx + 1) = (SCForest.N.fdArm par (depth H X D.x) D.x).reverse)
    (hdy : Γ.length - (D.bIdx + 1) = depth H X D.y)
    (hfin : (opVerts i Γ).drop (D.bIdx + 1) = SCForest.N.fdArm par (depth H X D.y) D.y)
    (hmid : D.mid = (Γ.drop D.aIdx).take D.t)
    {δ C11 Csp cstar : ℝ} (hδ : 0 < δ) (hC11 : 0 ≤ C11) (hcstar : 0 < cstar)
    (hL_C11 : C11 / ((L : ℝ) + 2) ≤ cstar / 8)
    (hs11 : ∑ k ∈ (range D.aIdx ∪ Ico (D.bIdx + 1) Γ.length),
      (if hk : k < Γ.length then
        |Real.log (SCGen.occf H (extAct d X u) Γ[k].1 Γ[k].2 /
          (SCGen.occf H (extAct d X u) (jSet H (extAct d X u) (crowdSet H X par L) ω)
              ((opVerts i Γ)[k + 1]'(by simp [opVerts]; omega)) /
            (1 - SCGen.occf H (extAct d X u) (jSet H (extAct d X u) (crowdSet H X par L) ω)
              ((opVerts i Γ)[k]'(by simp [opVerts]; omega)))))|
      else 0) ≤
      C11 * ((nChords H X par i Γ : ℝ) +
        ∑ v ∈ (opVerts i Γ).toFinset,
          expDistWt H δ v (wStar H X par (jSet H (extAct d X u) (crowdSet H X par L) ω))))
    (hmid_sp : ∑ v ∈ (((opVerts i Γ).drop (D.aIdx + 1)).take (D.t - 1)).toFinset,
        expDistWt H δ v (wStar H X par (jSet H (extAct d X u) (crowdSet H X par L) ω)) ≤
      Csp + (cstar / (8 * (C11 + 1))) * ((D.t - 1 : ℕ) : ℝ)) :
    let J := jSet H (extAct d X u) (crowdSet H X par L) ω
    let bu := extAct d X u
    let Cown := Real.exp δ / (1 - Real.exp (-δ))
    let Carm := (1 / Real.sqrt (pv_multi_pmin d a * (1 - pv_multi_pbar d))) *
      Real.exp (C11 * (1 + 2 * Cown + Csp))
    ‖SCGen.varf H (fun w => (bu w : ℂ)) J i * SCGen.opathW H (fun w => (bu w : ℂ)) Γ‖ ≤
      Carm * gArm H X par (hcOcc H bu J) D.x * gArm H X par (hcOcc H bu J) D.y *
        Real.exp (C11 * (alphaArm H X par δ (wStar H X par J) D.x D.x' +
                         alphaArm H X par δ (wStar H X par J) D.y D.y')) *
        Real.exp ((cstar / 4) * D.t) *
        (D.mid.map (fun q => SCGen.occf H bu q.1 q.2)).prod := by
  classical
  dsimp only
  set J := jSet H (extAct d X u) (crowdSet H X par L) ω
  set bu := extAct d X u
  set W := wStar H X par J
  set Cown := Real.exp δ / (1 - Real.exp (-δ))
  have hbu0 : ∀ v, 0 ≤ bu v := fun v => (SCArms.extAct_mem (X := X) hd ha hadm v).1
  have hiJ : i ∈ J := pv_multi_jSet_mem_of_far hd ha hY'Y hYX hfar hadm hiY'
  obtain ⟨hordΓ, hnd, hch, hlast, hmemJ, _⟩ := pv_multi_opathsN_spec hord _ J i j Γ hiJ hΓ
  have hVlen : (opVerts i Γ).length = Γ.length + 1 := by simp [opVerts]
  have hpmin_pos : 0 < pv_multi_pmin d a := pv_multi_pmin_pos hd ha
  have hpbar_lt1 : pv_multi_pbar d < 1 := (pv_multi_pbar_mem hd).2
  have hwin : ∀ v ∈ J, pv_multi_pmin d a ≤ SCGen.occf H bu J v ∧
      SCGen.occf H bu J v ≤ pv_multi_pbar d := fun v hv =>
    pv_multi_occ_window hd hdeg ha hadm (subset_refl J) hv
  have hwin_k : ∀ k (hk : k < Γ.length),
      pv_multi_pmin d a ≤ SCGen.occf H bu Γ[k].1 Γ[k].2 ∧
      SCGen.occf H bu Γ[k].1 Γ[k].2 ≤ pv_multi_pbar d := fun k hk => by
    obtain ⟨hsub, hmem⟩ := pv_multi_isOrdPath_step_subset hord Γ J i hordΓ k hk
    exact pv_multi_occ_window hd hdeg ha hadm (hsub.trans (erase_subset _ _)) hmem
  have hpi_win := hwin i hiJ
  have hvarf_eq : SCGen.varf H bu J i = varB (SCGen.occf H bu J i) := rfl
  have hvarf_pos : 0 < varB (SCGen.occf H bu J i) := by
    unfold varB; exact mul_pos (lt_of_lt_of_le hpmin_pos hpi_win.1) (by linarith [hpi_win.2, hpbar_lt1])
  -- Convert complex norm to product of real occupancies!
  have hnorm_eq : ‖SCGen.varf H (fun w => (bu w : ℂ)) J i * SCGen.opathW H (fun w => (bu w : ℂ)) Γ‖ =
      varB (SCGen.occf H bu J i) * (Γ.map (fun q => SCGen.occf H bu q.1 q.2)).prod := by
    rw [pv_multi_varf_ofReal, pv_multi_opathW_ofReal, norm_mul, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, hvarf_eq,
      abs_of_pos hvarf_pos, pv_multi_abs_opathW hbu0]
  rw [hnorm_eq]
  -- Partition `range Γ.length` into `range D.aIdx`, `Ico D.aIdx (D.bIdx + 1)` (= `D.mid`), `Ico (D.bIdx + 1) Γ.length`.
  set armIdxs : Finset ℕ := range D.aIdx ∪ Ico (D.bIdx + 1) Γ.length
  have hdisj_arm : Disjoint (range D.aIdx) (Ico (D.bIdx + 1) Γ.length) := by
    rw [Finset.disjoint_left]; intro k h1 h2; rw [mem_range] at h1; rw [mem_Ico] at h2; omega
  have hdisj_mid : Disjoint armIdxs (Ico D.aIdx (D.bIdx + 1)) := by
    rw [Finset.disjoint_left]; intro k h1 h2
    rw [mem_Ico] at h2
    rcases mem_union.1 h1 with h | h
    · rw [mem_range] at h; omega
    · rw [mem_Ico] at h; omega
  have hunion_all : armIdxs ∪ Ico D.aIdx (D.bIdx + 1) = range Γ.length := by
    ext k; simp only [armIdxs, mem_union, mem_range, mem_Ico]; omega
  let pOrd : ℕ → ℝ := fun k => if hk : k < Γ.length then SCGen.occf H bu Γ[k].1 Γ[k].2 else 1
  let pStar : ℕ → ℝ := fun k => if hk : k < Γ.length then
    SCGen.occf H bu J ((opVerts i Γ)[k + 1]'(by omega)) /
      (1 - SCGen.occf H bu J ((opVerts i Γ)[k]'(by omega))) else 1
  have hmid_prod : ∏ k ∈ Ico D.aIdx (D.bIdx + 1), pOrd k =
      (D.mid.map (fun q => SCGen.occf H bu q.1 q.2)).prod := by
    rw [pv_multi_list_prod_eq_range]
    have hmlen : D.mid.length = D.t := by rw [hmid, List.length_take, List.length_drop]; omega
    refine Finset.prod_bij (fun k _ => k - D.aIdx) ?_ ?_ ?_ ?_
    · intro k hk; rw [mem_Ico] at hk; rw [mem_range]; omega
    · intro k₁ h1 k₂ h2 heq; rw [mem_Ico] at h1 h2; omega
    · intro r hr; rw [mem_range] at hr
      exact ⟨D.aIdx + r, mem_Ico.2 ⟨by omega, by omega⟩, by omega⟩
    · intro k hk
      rw [mem_Ico] at hk
      simp only [pOrd, dif_pos (show k < Γ.length by omega), dif_pos (show k - D.aIdx < D.mid.length by omega)]
      have hget : D.mid[k - D.aIdx]'(by omega) = Γ[k]'(by omega) := by
        simp only [hmid, List.getElem_take, List.getElem_drop]
        congr 1; omega
      rw [hget]
  have hprod_split : (Γ.map (fun q => SCGen.occf H bu q.1 q.2)).prod =
      (∏ k ∈ armIdxs, pOrd k) * (D.mid.map (fun q => SCGen.occf H bu q.1 q.2)).prod := by
    rw [pv_multi_list_prod_eq_range, ← hunion_all, Finset.prod_union hdisj_mid, hmid_prod]
  -- Compare `∏ k ∈ armIdxs, pOrd k` to `∏ k ∈ armIdxs, pStar k` via `exp (∑ |log (pOrd/pStar)|)`!
  have hpStar_pos : ∀ k ∈ armIdxs, 0 < pStar k := fun k hk => by
    have hklt : k < Γ.length := by
      rcases mem_union.1 hk with h | h
      · have := mem_range.1 h; omega
      · exact (mem_Ico.1 h).2
    simp only [pStar, dif_pos hklt]
    have h1 := hwin _ (hmemJ _ (List.getElem_mem (by omega : k + 1 < (opVerts i Γ).length)))
    have h2 := hwin _ (hmemJ _ (List.getElem_mem (by omega : k < (opVerts i Γ).length)))
    exact div_pos (lt_of_lt_of_le hpmin_pos h1.1) (by linarith [h2.2, hpbar_lt1])
  have hpOrd_le : ∏ k ∈ armIdxs, pOrd k ≤
      (∏ k ∈ armIdxs, pStar k) * Real.exp (∑ k ∈ armIdxs,
        if hk : k < Γ.length then |Real.log (pOrd k / pStar k)| else 0) := by
    rw [Real.exp_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun k hk => ?_) (fun k hk => ?_)
    · have hklt : k < Γ.length := by
        rcases mem_union.1 hk with h | h
        · have := mem_range.1 h; omega
        · exact (mem_Ico.1 h).2
      simp only [pOrd, dif_pos hklt]
      exact le_trans hpmin_pos.le (hwin_k k hklt).1
    · have hklt : k < Γ.length := by
        rcases mem_union.1 hk with h | h
        · have := mem_range.1 h; omega
        · exact (mem_Ico.1 h).2
      rw [dif_pos hklt]
      have hps := hpStar_pos k hk
      have hpo : 0 < pOrd k := by
        simp only [pOrd, dif_pos hklt]; exact lt_of_lt_of_le hpmin_pos (hwin_k k hklt).1
      have heq : pOrd k = pStar k * Real.exp (Real.log (pOrd k / pStar k)) := by
        rw [Real.exp_log (div_pos hpo hps), mul_div_cancel₀ _ hps.ne']
      conv_lhs => rw [heq]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (le_abs_self _)) hps.le
  -- Evaluate initial and final arm products via `pv_multi_s10`!
  have hinit_s10 : varB (SCGen.occf H bu J i) * (∏ k ∈ range D.aIdx, pStar k) ≤
      gArm H X par (hcOcc H bu J) D.x := by
    let pI : ℕ → ℝ := fun r => if hr : r ≤ D.aIdx then
      SCGen.occf H bu J ((opVerts i Γ)[r]'(by omega)) else 1 / 2
    have hpI : ∀ r ≤ D.aIdx, 0 < pI r ∧ pI r < 1 := fun r hr => by
      simp only [pI, dif_pos hr]
      have h1 := hwin _ (hmemJ _ (List.getElem_mem (by omega : r < (opVerts i Γ).length)))
      exact ⟨lt_of_lt_of_le hpmin_pos h1.1, lt_of_le_of_lt h1.2 hpbar_lt1⟩
    have hs10 := pv_multi_s10 D.aIdx pI hpI
    have hpI0 : pI 0 = SCGen.occf H bu J i := by simp [pI, opVerts]
    have hprod_p : ∏ k ∈ range D.aIdx, pStar k = ∏ k ∈ range D.aIdx, (pI (k + 1) / (1 - pI k)) :=
      prod_congr rfl fun k hk => by
        have hka := mem_range.1 hk
        simp only [pStar, pI, dif_pos (show k < Γ.length by omega), dif_pos (show k + 1 ≤ D.aIdx by omega),
          dif_pos (show k ≤ D.aIdx by omega)]
    have hprod_g : ∏ k ∈ range D.aIdx,
        Real.sqrt (pI k * pI (k + 1) / ((1 - pI k) * (1 - pI (k + 1)))) =
        gArm H X par (hcOcc H bu J) D.x := by
      unfold gArm kEdge
      rw [← hdx, ← Finset.prod_range_reflect]
      refine prod_congr rfl fun k hk => ?_
      have hka := mem_range.1 hk
      have hget_arm : ∀ r (hr : r ≤ D.aIdx),
          (opVerts i Γ)[r]'(by omega) = armAt H X par D.x (D.aIdx - r) := by
        intro r hr
        have h1 : ((opVerts i Γ).take (D.aIdx + 1))[r]'(by simp [hVlen]; omega) =
            ((SCForest.N.fdArm par (depth H X D.x) D.x).reverse)[r]'(by
              rw [List.length_reverse, SCForest.N.fd_arm_length]; omega) := by
          congr 1
        rw [List.getElem_take, List.getElem_reverse] at h1
        rw [h1]
        have h2 := pv_multi_fdArm_getElem par (depth H X D.x) D.x (D.aIdx - r) (by omega)
        have hidx_eq : (SCForest.N.fdArm par (depth H X D.x) D.x).length - 1 - r = D.aIdx - r := by
          rw [SCForest.N.fd_arm_length]; omega
        have h3 : (SCForest.N.fdArm par (depth H X D.x) D.x)[(SCForest.N.fdArm par (depth H X D.x) D.x).length - 1 - r]'(by
            rw [SCForest.N.fd_arm_length]; omega) =
            (fun w => (par w).getD w)^[D.aIdx - r] D.x := by
          convert h2 using 2
        rw [h3]
        unfold armAt; rw [Nat.min_eq_left (by omega)]
      simp only [pI, dif_pos (show D.aIdx - 1 - k ≤ D.aIdx by omega),
        dif_pos (show D.aIdx - 1 - k + 1 ≤ D.aIdx by omega)]
      rw [hget_arm (D.aIdx - 1 - k) (by omega), hget_arm (D.aIdx - 1 - k + 1) (by omega),
        show D.aIdx - (D.aIdx - 1 - k) = k + 1 by omega,
        show D.aIdx - (D.aIdx - 1 - k + 1) = k by omega,
        SCGen.occf_eq_hcOcc, SCGen.occf_eq_hcOcc]
      congr 1; ring
    rw [hpI0] at hs10
    rw [hprod_p, hs10, hprod_g]
    have hV_le1 : Real.sqrt (varB (SCGen.occf H bu J i) * varB (pI D.aIdx)) ≤ 1 := by
      have h1 := hpI 0 (Nat.zero_le _); rw [hpI0] at h1
      have h2 := hpI D.aIdx le_rfl
      have hv1 : varB (SCGen.occf H bu J i) ≤ 1 := by
        unfold varB; exact mul_le_one₀ h1.2.le (by linarith [h1.2]) (by linarith [h1.1])
      have hv2 : varB (pI D.aIdx) ≤ 1 := by
        unfold varB; exact mul_le_one₀ h2.2.le (by linarith [h2.2]) (by linarith [h2.1])
      have hv20 : 0 ≤ varB (pI D.aIdx) := mul_nonneg h2.1.le (by linarith [h2.2])
      calc Real.sqrt (varB (SCGen.occf H bu J i) * varB (pI D.aIdx))
          ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (mul_le_one₀ hv1 hv20 hv2)
        _ = 1 := Real.sqrt_one
    have hg0 : 0 ≤ gArm H X par (hcOcc H bu J) D.x :=
      prod_nonneg fun _ _ => Real.sqrt_nonneg _
    calc Real.sqrt (varB (SCGen.occf H bu J i) * varB (pI D.aIdx)) * gArm H X par (hcOcc H bu J) D.x
        ≤ 1 * gArm H X par (hcOcc H bu J) D.x := mul_le_mul_of_nonneg_right hV_le1 hg0
      _ = gArm H X par (hcOcc H bu J) D.x := one_mul _
  have hfin_s10 : ∏ k ∈ Ico (D.bIdx + 1) Γ.length, pStar k ≤
      (1 / Real.sqrt (pv_multi_pmin d a * (1 - pv_multi_pbar d))) *
        gArm H X par (hcOcc H bu J) D.y := by
    let pF : ℕ → ℝ := fun r => if hr : r ≤ depth H X D.y then
      SCGen.occf H bu J ((opVerts i Γ)[D.bIdx + 1 + r]'(by omega)) else 1 / 2
    have hpF : ∀ r ≤ depth H X D.y, 0 < pF r ∧ pF r < 1 := fun r hr => by
      simp only [pF, dif_pos hr]
      have h1 := hwin _ (hmemJ _ (List.getElem_mem (by omega : D.bIdx + 1 + r < (opVerts i Γ).length)))
      exact ⟨lt_of_lt_of_le hpmin_pos h1.1, lt_of_le_of_lt h1.2 hpbar_lt1⟩
    have hs10 := pv_multi_s10 (depth H X D.y) pF hpF
    have hprod_p : ∏ k ∈ Ico (D.bIdx + 1) Γ.length, pStar k =
        ∏ r ∈ range (depth H X D.y), (pF (r + 1) / (1 - pF r)) := by
      refine Finset.prod_bij (fun k _ => k - (D.bIdx + 1)) ?_ ?_ ?_ ?_
      · intro k hk; rw [mem_Ico] at hk; rw [mem_range]; omega
      · intro k₁ h1 k₂ h2 heq; rw [mem_Ico] at h1 h2; omega
      · intro r hr; rw [mem_range] at hr
        exact ⟨D.bIdx + 1 + r, mem_Ico.2 ⟨by omega, by omega⟩, by omega⟩
      · intro k hk
        rw [mem_Ico] at hk
        simp only [pStar, pF, dif_pos hk.2, dif_pos (show k - (D.bIdx + 1) + 1 ≤ depth H X D.y by omega),
          dif_pos (show k - (D.bIdx + 1) ≤ depth H X D.y by omega)]
        have h1 : D.bIdx + 1 + (k - (D.bIdx + 1)) = k := by omega
        have h2 : D.bIdx + 1 + (k - (D.bIdx + 1) + 1) = k + 1 := by omega
        simp only [h1, h2]
    have hprod_g : ∏ r ∈ range (depth H X D.y),
        Real.sqrt (pF r * pF (r + 1) / ((1 - pF r) * (1 - pF (r + 1)))) =
        gArm H X par (hcOcc H bu J) D.y := by
      unfold gArm kEdge
      refine prod_congr rfl fun r hr => ?_
      have hr' := mem_range.1 hr
      have hget_arm : ∀ s (hs : s ≤ depth H X D.y),
          (opVerts i Γ)[D.bIdx + 1 + s]'(by omega) = armAt H X par D.y s := by
        intro s hs
        have h1 : ((opVerts i Γ).drop (D.bIdx + 1))[s]'(by simp [hVlen]; omega) =
            (SCForest.N.fdArm par (depth H X D.y) D.y)[s]'(by rw [SCForest.N.fd_arm_length]; omega) := by
          congr 1
        rw [List.getElem_drop] at h1
        rw [h1, pv_multi_fdArm_getElem par (depth H X D.y) D.y s hs]
        unfold armAt; rw [Nat.min_eq_left hs]
      simp only [pF, dif_pos (show r ≤ depth H X D.y by omega),
        dif_pos (show r + 1 ≤ depth H X D.y by omega)]
      rw [hget_arm r (by omega), hget_arm (r + 1) (by omega),
        SCGen.occf_eq_hcOcc, SCGen.occf_eq_hcOcc]
    have hVy_lo : pv_multi_pmin d a * (1 - pv_multi_pbar d) ≤ varB (pF 0) := by
      simp only [pF, dif_pos (Nat.zero_le _), Nat.add_zero]
      have h1 := hwin _ (hmemJ _ (List.getElem_mem (by omega : D.bIdx + 1 < (opVerts i Γ).length)))
      unfold varB
      exact mul_le_mul h1.1 (by linarith only [h1.2]) (by linarith only [hpbar_lt1]) (le_trans hpmin_pos.le h1.1)
    have hVy_pos : 0 < varB (pF 0) := lt_of_lt_of_le (mul_pos hpmin_pos (by linarith only [hpbar_lt1])) hVy_lo
    have hVj_le1 : varB (pF (depth H X D.y)) ≤ 1 := by
      have h1 := hpF (depth H X D.y) le_rfl
      unfold varB
      exact mul_le_one₀ h1.2.le (by linarith only [h1.2]) (by linarith only [h1.1])
    have hratio : Real.sqrt (varB (pF 0) * varB (pF (depth H X D.y))) / varB (pF 0) ≤
        1 / Real.sqrt (pv_multi_pmin d a * (1 - pv_multi_pbar d)) := by
      have hsq : varB (pF 0) = Real.sqrt (varB (pF 0)) * Real.sqrt (varB (pF 0)) :=
        (Real.mul_self_sqrt hVy_pos.le).symm
      have hspos : 0 < Real.sqrt (varB (pF 0)) := Real.sqrt_pos.2 hVy_pos
      have heq1 : Real.sqrt (varB (pF 0) * varB (pF (depth H X D.y))) / varB (pF 0) =
          (1 / Real.sqrt (varB (pF 0))) * Real.sqrt (varB (pF (depth H X D.y))) := by
        rw [Real.sqrt_mul hVy_pos.le]
        conv_lhs => rhs; rw [hsq]
        field_simp [hspos.ne']
      rw [heq1]
      have h2 : Real.sqrt (varB (pF (depth H X D.y))) ≤ 1 := by
        calc _ ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hVj_le1
          _ = 1 := Real.sqrt_one
      have h3 : 1 / Real.sqrt (varB (pF 0)) ≤ 1 / Real.sqrt (pv_multi_pmin d a * (1 - pv_multi_pbar d)) :=
        one_div_le_one_div_of_le (Real.sqrt_pos.2 (mul_pos hpmin_pos (by linarith only [hpbar_lt1])))
          (Real.sqrt_le_sqrt hVy_lo)
      calc (1 / Real.sqrt (varB (pF 0))) * Real.sqrt (varB (pF (depth H X D.y)))
          ≤ (1 / Real.sqrt (varB (pF 0))) * 1 := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = 1 / Real.sqrt (varB (pF 0)) := mul_one _
        _ ≤ 1 / Real.sqrt (pv_multi_pmin d a * (1 - pv_multi_pbar d)) := h3
    rw [hprod_p]
    have heq_f : ∏ r ∈ range (depth H X D.y), (pF (r + 1) / (1 - pF r)) =
        (Real.sqrt (varB (pF 0) * varB (pF (depth H X D.y))) / varB (pF 0)) *
          gArm H X par (hcOcc H bu J) D.y := by
      rw [← hprod_g, div_mul_eq_mul_div, ← hs10, mul_div_cancel_left₀ _ hVy_pos.ne']
    rw [heq_f]
    exact mul_le_mul_of_nonneg_right hratio (prod_nonneg fun _ _ => Real.sqrt_nonneg _)
  -- Bound the exponent from (S11) + `pv_multi_arm_own_chord_sum` + `hmid_sp`!
  have hsub_V : (opVerts i Γ).toFinset ⊆
      (armSet H X par D.x ∪ armSet H X par D.y) ∪
        (((opVerts i Γ).drop (D.aIdx + 1)).take (D.t - 1)).toFinset := by
    intro v hv
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.1 hv)
    by_cases h1 : k ≤ D.aIdx
    · refine mem_union_left _ (mem_union_left _ ?_)
      rw [← pv_multi_fdArm_toFinset, List.mem_toFinset, ← List.mem_reverse, ← hinit]
      have hkt : k < ((opVerts i Γ).take (D.aIdx + 1)).length := by simp [hVlen]; omega
      have heq : ((opVerts i Γ).take (D.aIdx + 1))[k]'hkt = (opVerts i Γ)[k]'hk := by simp
      rw [← heq]; exact List.getElem_mem hkt
    · by_cases h2 : k ≤ D.bIdx
      · refine mem_union_right _ (List.mem_toFinset.2 ?_)
        have hkt : k - (D.aIdx + 1) < (((opVerts i Γ).drop (D.aIdx + 1)).take (D.t - 1)).length := by
          simp [hVlen]; omega
        have heq : (((opVerts i Γ).drop (D.aIdx + 1)).take (D.t - 1))[k - (D.aIdx + 1)]'hkt =
            (opVerts i Γ)[k]'hk := by
          simp only [List.getElem_take, List.getElem_drop]
          congr 1; omega
        rw [← heq]; exact List.getElem_mem hkt
      · refine mem_union_left _ (mem_union_right _ ?_)
        rw [← pv_multi_fdArm_toFinset, List.mem_toFinset, ← hfin]
        have hkt : k - (D.bIdx + 1) < ((opVerts i Γ).drop (D.bIdx + 1)).length := by
          simp [hVlen]; omega
        have heq : ((opVerts i Γ).drop (D.bIdx + 1))[k - (D.bIdx + 1)]'hkt = (opVerts i Γ)[k]'hk := by
          simp only [List.getElem_drop]; congr 1; omega
        rw [← heq]; exact List.getElem_mem hkt
  have hsum_V : ∑ v ∈ (opVerts i Γ).toFinset, expDistWt H δ v W ≤
      alphaArm H X par δ W D.x D.x' + alphaArm H X par δ W D.y D.y' +
        2 * Cown + Csp + (cstar / (8 * (C11 + 1))) * (D.t : ℝ) := by
    have hwt0 : ∀ v : V, 0 ≤ expDistWt H δ v W := fun v => SCArms.expDistWt_nonneg H δ v W
    have hsplit : ∑ v ∈ (opVerts i Γ).toFinset, expDistWt H δ v W ≤
        (∑ v ∈ armSet H X par D.x, expDistWt H δ v W) +
        (∑ v ∈ armSet H X par D.y, expDistWt H δ v W) +
        (∑ v ∈ (((opVerts i Γ).drop (D.aIdx + 1)).take (D.t - 1)).toFinset, expDistWt H δ v W) := by
      calc ∑ v ∈ (opVerts i Γ).toFinset, expDistWt H δ v W
          ≤ ∑ v ∈ (armSet H X par D.x ∪ armSet H X par D.y) ∪
              (((opVerts i Γ).drop (D.aIdx + 1)).take (D.t - 1)).toFinset, expDistWt H δ v W :=
            sum_le_sum_of_subset_of_nonneg hsub_V fun v _ _ => hwt0 v
        _ ≤ (∑ v ∈ armSet H X par D.x ∪ armSet H X par D.y, expDistWt H δ v W) +
              (∑ v ∈ (((opVerts i Γ).drop (D.aIdx + 1)).take (D.t - 1)).toFinset, expDistWt H δ v W) := by
            rw [← sum_union_inter]
            exact le_add_of_nonneg_right (sum_nonneg fun v _ => hwt0 v)
        _ ≤ _ := by
            refine add_le_add ?_ le_rfl
            rw [← sum_union_inter]
            exact le_add_of_nonneg_right (sum_nonneg fun v _ => hwt0 v)
    have hax := pv_multi_arm_own_chord_sum hpar hδ (mem_filter.1 hch_x).2 W
    have hay := pv_multi_arm_own_chord_sum hpar hδ (mem_filter.1 hch_y).2 W
    have ht1 : ((D.t - 1 : ℕ) : ℝ) ≤ (D.t : ℝ) := by exact_mod_cast Nat.sub_le D.t 1
    have hsp' : Csp + (cstar / (8 * (C11 + 1))) * ((D.t - 1 : ℕ) : ℝ) ≤
        Csp + (cstar / (8 * (C11 + 1))) * (D.t : ℝ) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left ht1 (by positivity))
    linarith only [hsplit, hax, hay, hmid_sp, hsp']
  have hnc_real : C11 * (nChords H X par i Γ : ℝ) ≤ C11 + (cstar / 8) * (D.t : ℝ) := by
    have hL2 : (0 : ℝ) < (L : ℝ) + 2 := by positivity
    have hnc1 : ((nChords H X par i Γ : ℝ) - 1) * ((L : ℝ) + 2) ≤ (D.t : ℝ) := by
      have h1 : ((nChords H X par i Γ - 1 : ℕ) : ℝ) * ((L + 2 : ℕ) : ℝ) ≤ ((D.t - 1 : ℕ) : ℝ) := by
        exact_mod_cast hnc_bd
      have h2 : ((D.t - 1 : ℕ) : ℝ) ≤ (D.t : ℝ) := by exact_mod_cast Nat.sub_le D.t 1
      by_cases h0 : nChords H X par i Γ = 0
      · rw [h0, Nat.cast_zero]
        have hdt0 : (0 : ℝ) ≤ (D.t : ℝ) := Nat.cast_nonneg _
        linarith only [hL2, hdt0]
      · rw [Nat.cast_sub (by omega), Nat.cast_one, Nat.cast_add, Nat.cast_ofNat] at h1
        linarith only [h1, h2]
    have hdiv : (nChords H X par i Γ : ℝ) ≤ 1 + (D.t : ℝ) / ((L : ℝ) + 2) := by
      have : (nChords H X par i Γ : ℝ) - 1 ≤ (D.t : ℝ) / ((L : ℝ) + 2) :=
        (le_div_iff₀ hL2).2 hnc1
      linarith only [this]
    calc C11 * (nChords H X par i Γ : ℝ)
        ≤ C11 * (1 + (D.t : ℝ) / ((L : ℝ) + 2)) := mul_le_mul_of_nonneg_left hdiv hC11
      _ = C11 + (C11 / ((L : ℝ) + 2)) * (D.t : ℝ) := by ring
      _ ≤ C11 + (cstar / 8) * (D.t : ℝ) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_right hL_C11 (Nat.cast_nonneg _))
  have hexp_tot : ∑ k ∈ armIdxs, (if hk : k < Γ.length then |Real.log (pOrd k / pStar k)| else 0) ≤
      C11 * (1 + 2 * Cown + Csp) +
        C11 * (alphaArm H X par δ W D.x D.x' + alphaArm H X par δ W D.y D.y') +
        (cstar / 4) * (D.t : ℝ) := by
    have hC11_div : C11 * (cstar / (8 * (C11 + 1))) ≤ cstar / 8 := by
      have h1 : 0 < C11 + 1 := by linarith only [hC11]
      rw [show C11 * (cstar / (8 * (C11 + 1))) = (C11 / (C11 + 1)) * (cstar / 8) by
        field_simp [h1.ne']]
      have hle1 : C11 / (C11 + 1) ≤ 1 := by rw [div_le_one h1]; linarith only []
      calc (C11 / (C11 + 1)) * (cstar / 8) ≤ 1 * (cstar / 8) :=
            mul_le_mul_of_nonneg_right hle1 (by linarith only [hcstar])
        _ = cstar / 8 := one_mul _
    have hmul_sum' : C11 * ∑ v ∈ (opVerts i Γ).toFinset, expDistWt H δ v W ≤
        C11 * (2 * Cown + Csp) +
        C11 * (alphaArm H X par δ W D.x D.x' + alphaArm H X par δ W D.y D.y') +
        C11 * ((cstar / (8 * (C11 + 1))) * (D.t : ℝ)) := by
      calc C11 * ∑ v ∈ (opVerts i Γ).toFinset, expDistWt H δ v W
          ≤ C11 * (alphaArm H X par δ W D.x D.x' + alphaArm H X par δ W D.y D.y' +
              2 * Cown + Csp + (cstar / (8 * (C11 + 1))) * (D.t : ℝ)) :=
            mul_le_mul_of_nonneg_left hsum_V hC11
        _ = _ := by ring
    have hdt0 : (0 : ℝ) ≤ (D.t : ℝ) := Nat.cast_nonneg _
    have hprod_dt : C11 * ((cstar / (8 * (C11 + 1))) * (D.t : ℝ)) ≤ (cstar / 8) * (D.t : ℝ) := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hC11_div hdt0
    have hsum_eq : (∑ k ∈ armIdxs, if hk : k < Γ.length then |Real.log (pOrd k / pStar k)| else 0) =
        ∑ k ∈ armIdxs, if hk : k < Γ.length then
          |Real.log (SCGen.occf H bu Γ[k].1 Γ[k].2 /
            (SCGen.occf H bu J ((opVerts i Γ)[k + 1]'(by omega)) /
              (1 - SCGen.occf H bu J ((opVerts i Γ)[k]'(by omega)))))| else 0 :=
      sum_congr rfl fun k _ => by by_cases hk : k < Γ.length <;> simp [pOrd, pStar, hk]
    rw [hsum_eq]
    calc _ ≤ C11 * ((nChords H X par i Γ : ℝ) + ∑ v ∈ (opVerts i Γ).toFinset, expDistWt H δ v W) := hs11
      _ = C11 * (nChords H X par i Γ : ℝ) + C11 * ∑ v ∈ (opVerts i Γ).toFinset, expDistWt H δ v W := by ring
      _ ≤ (C11 + (cstar / 8) * (D.t : ℝ)) +
          (C11 * (2 * Cown + Csp) +
           C11 * (alphaArm H X par δ W D.x D.x' + alphaArm H X par δ W D.y D.y') +
           (cstar / 8) * (D.t : ℝ)) :=
        add_le_add hnc_real (hmul_sum'.trans (add_le_add le_rfl hprod_dt))
      _ = _ := by ring
  -- Combine all factors!
  have hmid0 : 0 ≤ (D.mid.map (fun q => SCGen.occf H bu q.1 q.2)).prod :=
    List.prod_nonneg fun r hr => by
      obtain ⟨q, _, rfl⟩ := List.mem_map.1 hr
      unfold SCGen.occf
      exact div_nonneg (sum_nonneg fun I _ => prod_nonneg fun v _ => hbu0 v)
        (lt_of_lt_of_le one_pos (SCGen.one_le_Zf hbu0 q.1)).le
  have hg_x0 : 0 ≤ gArm H X par (hcOcc H bu J) D.x := prod_nonneg fun _ _ => Real.sqrt_nonneg _
  have hg_y0 : 0 ≤ gArm H X par (hcOcc H bu J) D.y := prod_nonneg fun _ _ => Real.sqrt_nonneg _
  rw [hprod_split, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ hmid0
  calc varB (SCGen.occf H bu J i) * ∏ k ∈ armIdxs, pOrd k
      ≤ varB (SCGen.occf H bu J i) *
          ((∏ k ∈ armIdxs, pStar k) * Real.exp (∑ k ∈ armIdxs,
            if hk : k < Γ.length then |Real.log (pOrd k / pStar k)| else 0)) :=
        mul_le_mul_of_nonneg_left hpOrd_le hvarf_pos.le
    _ = (varB (SCGen.occf H bu J i) * ∏ k ∈ range D.aIdx, pStar k) *
          (∏ k ∈ Ico (D.bIdx + 1) Γ.length, pStar k) *
          Real.exp (∑ k ∈ armIdxs, if hk : k < Γ.length then |Real.log (pOrd k / pStar k)| else 0) := by
        rw [Finset.prod_union hdisj_arm]; ring
    _ ≤ gArm H X par (hcOcc H bu J) D.x *
          ((1 / Real.sqrt (pv_multi_pmin d a * (1 - pv_multi_pbar d))) *
            gArm H X par (hcOcc H bu J) D.y) *
          Real.exp (C11 * (1 + 2 * Cown + Csp) +
            C11 * (alphaArm H X par δ W D.x D.x' + alphaArm H X par δ W D.y D.y') +
            (cstar / 4) * (D.t : ℝ)) := by
        refine mul_le_mul
          (mul_le_mul hinit_s10 hfin_s10
            (prod_nonneg fun k hk => (hpStar_pos k (mem_union_right _ hk)).le) hg_x0)
          (Real.exp_le_exp.2 hexp_tot)
          (Real.exp_pos _).le
          (mul_nonneg hg_x0 (mul_nonneg (by positivity) hg_y0))
    _ = ((1 / Real.sqrt (pv_multi_pmin d a * (1 - pv_multi_pbar d))) *
          Real.exp (C11 * (1 + 2 * Cown + Csp))) *
          gArm H X par (hcOcc H bu J) D.x * gArm H X par (hcOcc H bu J) D.y *
          Real.exp (C11 * (alphaArm H X par δ W D.x D.x' + alphaArm H X par δ W D.y D.y')) *
          Real.exp ((cstar / 4) * (D.t : ℝ)) := by
        rw [Real.exp_add, Real.exp_add]; ring

/-- **Regime 1 (large `t`, `m ≤ 2t`)**: partitioning `Γ` into `nChords + 1` forest segments gives
`‖W_y(Γ) - W_u(Γ)‖ ≤ (1 + exp C8 * Kseg^(nChords + 1)) * ‖W_u(Γ)‖`. -/
private lemma pv_multi_regime_large {d : ℕ} (hd : 2 ≤ d) {a : ℝ} (ha : 0 < a)
    {L08 : ℕ} {τ8 c8 C8 : ℝ} (hc8 : 0 < c8) (hC8 : 0 ≤ C8)
    (hs8 : ∀ (V : Type) [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
      (X : Finset V) (par : V → Option V), (∀ v, H.degree v ≤ d + 1) → IsBFSForest H X par →
      ∀ T : Finset V, (∀ v ∈ T, v ∉ crowdSet H X par L08) →
      ∀ b₀ : V → ℝ, (∀ v, 0 ≤ b₀ v ∧ b₀ v ≤ lamc d) →
      ∀ Ch : Finset V, Ch ⊆ X → ∀ u : V → ℝ, (∀ i ∈ Ch, 0 ≤ u i ∧ u i ≤ 1 - a) →
      ∀ y : V → ℂ, InDom τ8 Ch y →
        (∀ v ∈ T, v ∉ Ch → 0 < b₀ v → ∀ m : ℕ, PathFar H T v Ch m →
          ∃ ℓ₁ ℓ₂ : ℂ, ‖ℓ₁‖ ≤ C8 * Real.exp (-(c8 * m)) ∧ ‖ℓ₂‖ ≤ C8 * Real.exp (-(c8 * m)) ∧
            SCGen.occf H (actC d b₀ Ch y) T v =
              SCGen.occf H (actC d b₀ Ch (cl u)) T v * Complex.exp ℓ₁ ∧
            SCGen.varf H (actC d b₀ Ch y) T v =
              SCGen.varf H (actC d b₀ Ch (cl u)) T v * Complex.exp ℓ₂) ∧
        ∀ v ∈ T, v ∈ Ch →
          ‖SCGen.occf H (actC d b₀ Ch y) T v‖ ≤ C8 * ‖SCGen.occf H (actC d b₀ Ch (cl u)) T v‖)
    {L : ℕ} (hL : L08 ≤ L)
    {V : Type} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]
    {X Y' Y : Finset V} {par : V → Option V}
    (hdeg : ∀ v, H.degree v ≤ d + 1) (hpar : IsBFSForest H X par)
    (hY'Y : Y' ⊆ Y) (hYX : Y ⊆ X) (hfar : FarFromD H (crowdSet H X par L) Y')
    {u : V → ℝ} (hadm : LabelsAdm a X Y' Y u) {ω : Finset V}
    {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder H ord)
    {i j : V} (hiY' : i ∈ Y') (hjY' : j ∈ Y')
    {y : V → ℂ} (hyDom : InDom τ8 Y' y) (hyi : y i = cl u i) (hyj : y j = cl u j)
    {Γ : List (Finset V × V)}
    (hΓ : Γ ∈ SCGen.opaths ord (jSet H (extAct d X u) (crowdSet H X par L) ω) i j) :
    let J := jSet H (extAct d X u) (crowdSet H X par L) ω
    let Kseg := max 1 C8 * Real.exp (2 * C8 / (1 - Real.exp (-c8)))
    ‖SCGen.varf H (actLab X d u Y' y) J i * SCGen.opathW H (actLab X d u Y' y) Γ -
      SCGen.varf H (actLab X d u Y' (cl u)) J i * SCGen.opathW H (actLab X d u Y' (cl u)) Γ‖ ≤
      (1 + Real.exp C8 * Kseg ^ (nChords H X par i Γ + 1)) *
        ‖SCGen.varf H (actLab X d u Y' (cl u)) J i * SCGen.opathW H (actLab X d u Y' (cl u)) Γ‖ := by
  classical
  dsimp only
  set J := jSet H (extAct d X u) (crowdSet H X par L) ω
  set bu := extAct d X u
  set Ch := (Y'.erase i).erase j
  set Kseg := max 1 C8 * Real.exp (2 * C8 / (1 - Real.exp (-c8)))
  have hY'X : Y' ⊆ X := hY'Y.trans hYX
  have hChY' : Ch ⊆ Y' := (erase_subset _ _).trans (erase_subset _ _)
  have hChX : Ch ⊆ X := hChY'.trans hY'X
  have hiJ : i ∈ J := pv_multi_jSet_mem_of_far hd ha hY'Y hYX hfar hadm hiY'
  have hbu_mem : ∀ v, 0 ≤ bu v ∧ bu v ≤ lamc d := SCArms.extAct_mem (X := X) hd ha hadm
  have huCh : ∀ r ∈ Ch, 0 ≤ u r ∧ u r ≤ 1 - a := fun r hr => hadm.1 r (hChY' hr)
  have hyCh : InDom τ8 Ch y := fun r hr => hyDom r (hChY' hr)
  have hact_y : actLab X d u Y' y = actC d bu Ch y :=
    pv_multi_actLab_eq_actC_erase X d u hY'X hiY' hjY' hyi hyj
  have hact_u : actLab X d u Y' (cl u) = actC d bu Ch (cl u) := by
    rw [pv_multi_actLab_cl X d u hY'X, pv_multi_actC_cl X d u hChX]
  rw [hact_y, hact_u]
  obtain ⟨hordΓ, hnd, hch, _, hmemJ, _⟩ := pv_multi_opathsN_spec hord _ J i j Γ hiJ hΓ
  have hVlen : (opVerts i Γ).length = Γ.length + 1 := by simp [opVerts]
  have hrooted : ∀ k (hk : k < (opVerts i Γ).length), Rooted H X (opVerts i Γ)[k] := by
    intro k hk
    induction k with
    | zero => exact ⟨i, hY'X hiY', Reachable.refl _⟩
    | succ k ih =>
      exact SCForest.N.fd_rooted_of_adj (ih (by omega))
        (List.isChain_iff_getElem.1 hch k (by omega)).symm
  have hsub_notD : ∀ T : Finset V, T ⊆ J → ∀ v ∈ T, v ∉ crowdSet H X par L08 := fun T hTJ v hv =>
    fun hcr => (mem_filter.1 (hTJ hv)).2.1 (pv_multi_crowdSet_mono H X par hL hcr)
  have hbu_pos : ∀ v ∈ J, 0 < bu v := fun v hv =>
    lt_of_le_of_ne (hbu_mem v).1 (Ne.symm (mem_filter.1 hv).2.2.1)
  -- Variance factor at `i ∉ Ch`:
  have hvar_bd : ‖SCGen.varf H (actC d bu Ch y) J i‖ ≤
      Real.exp C8 * ‖SCGen.varf H (actC d bu Ch (cl u)) J i‖ := by
    have hs8J := (hs8 V H X par hdeg hpar J (hsub_notD J (subset_refl J)) bu hbu_mem Ch hChX u huCh y hyCh).1
    have hiNotCh : i ∉ Ch := fun h => notMem_erase i Y' (mem_of_mem_erase h)
    obtain ⟨_, ℓ₂, _, hℓ₂, _, hveq⟩ := hs8J i hiJ hiNotCh (hbu_pos i hiJ) 0 (fun _ _ _ _ _ => Nat.zero_le _)
    rw [hveq, norm_mul, Complex.norm_exp]
    have hre : ℓ₂.re ≤ C8 := by
      have h1 := (Complex.re_le_norm ℓ₂).trans hℓ₂
      simpa using h1
    calc ‖SCGen.varf H (actC d bu Ch (cl u)) J i‖ * Real.exp ℓ₂.re
        ≤ ‖SCGen.varf H (actC d bu Ch (cl u)) J i‖ * Real.exp C8 :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hre) (norm_nonneg _)
      _ = Real.exp C8 * ‖SCGen.varf H (actC d bu Ch (cl u)) J i‖ := mul_comm _ _
  -- Partition `range Γ.length` into `nChords + 1` forest segments using `segOf k := (C.filter (· ≤ k)).card`!
  set C := (range Γ.length).filter (fun k => ∃ hk : k < Γ.length,
    s((opVerts i Γ)[k]'(by omega), (opVerts i Γ)[k + 1]'(by omega)) ∈ chords H X par)
  have hCcard : C.card = nChords H X par i Γ := (pv_multi_nChords_eq_card (H := H) (X := X) (par := par) i Γ).symm
  set cs : List ℕ := C.sort (· ≤ ·)
  have hcs_len : cs.length = C.card := Finset.length_sort _
  have hcs_mem : ∀ q (hq : q < cs.length), cs[q]'hq ∈ C := fun q hq =>
    (Finset.mem_sort (· ≤ ·)).1 (List.getElem_mem hq)
  have hcs_mono : ∀ p q (hp : p < cs.length) (hq : q < cs.length), p < q → cs[p]'hp < cs[q]'hq := by
    intro p q hp hq hpq
    have hle : cs[p]'hp ≤ cs[q]'hq :=
      List.pairwise_iff_getElem.1 (Finset.pairwise_sort C (· ≤ ·)) p q hp hq hpq
    have hne : cs[p]'hp ≠ cs[q]'hq := fun heq => by
      have := (List.nodup_iff_injective_getElem.1 (Finset.sort_nodup C (· ≤ ·)))
        (a₁ := ⟨p, hp⟩) (a₂ := ⟨q, hq⟩) heq
      simp only [Fin.mk.injEq] at this; omega
    omega
  let lo : ℕ → ℕ := fun q => if h : 0 < q ∧ q - 1 < cs.length then cs[q - 1]'h.2 + 1 else 0
  let hi : ℕ → ℕ := fun q => if h : q < cs.length then cs[q]'h else Γ.length
  let seg : ℕ → List V := fun q => ((opVerts i Γ).drop (lo q)).take (hi q + 1 - lo q)
  have hseg_bds : ∀ q (hq : q < cs.length + 1), lo q ≤ hi q ∧ hi q ≤ Γ.length := by
    intro q hq
    have hhi_le : hi q ≤ Γ.length := by
      simp only [hi]; split_ifs with h1
      · exact (mem_range.1 (mem_filter.1 (hcs_mem q h1)).1).le
      · exact le_rfl
    refine ⟨?_, hhi_le⟩
    by_cases h0 : q = 0
    · subst h0; simp [lo]
    · have hlo : lo q = cs[q - 1]'(by omega) + 1 := dif_pos ⟨by omega, by omega⟩
      by_cases hlt : q < cs.length
      · have hhi : hi q = cs[q]'hlt := dif_pos hlt
        have := hcs_mono (q - 1) q (by omega) hlt (by omega)
        omega
      · have hhi : hi q = Γ.length := dif_neg hlt
        have hlt1 : cs[q - 1]'(by omega) < Γ.length := mem_range.1 (mem_filter.1 (hcs_mem (q - 1) (by omega))).1
        omega
  have hseg_len : ∀ q (hq : q < cs.length + 1), (seg q).length = hi q + 1 - lo q := by
    intro q hq; obtain ⟨h1, h2⟩ := hseg_bds q hq
    simp only [seg, List.length_take, List.length_drop, hVlen]; omega
  have hseg_ch : ∀ q (hq : q < cs.length + 1), (seg q).IsChain (fun a b => IsForestEdge par s(a, b)) := by
    intro q hq
    obtain ⟨h1, h2⟩ := hseg_bds q hq
    rw [List.isChain_iff_getElem]
    intro t ht
    rw [hseg_len q hq] at ht
    set m := lo q + t
    have hm_lt : m < hi q := by omega
    have hm_Γ : m < Γ.length := by omega
    have hm_notC : m ∉ C := by
      intro hmC
      obtain ⟨p, hp0, hpeq⟩ := List.getElem_of_mem ((Finset.mem_sort (· ≤ ·)).2 hmC)
      have hp : p < cs.length := hp0
      have hcs_m : cs[p]'hp = m := hpeq
      have hlt_pq : p < q := by
        by_contra hge
        have hql : q < cs.length := by omega
        have hhi : hi q = cs[q]'hql := dif_pos hql
        rcases eq_or_lt_of_le (not_lt.1 hge) with rfl | hqp
        · omega
        · have := hcs_mono q p hql hp hqp; omega
      have hlo : lo q = cs[q - 1]'(by omega) + 1 := dif_pos ⟨by omega, by omega⟩
      have hle_p : cs[p]'hp ≤ cs[q - 1]'(by omega) := by
        by_cases hpe : p = q - 1
        · subst hpe; exact le_rfl
        · exact (hcs_mono p (q - 1) hp (by omega) (by omega)).le
      omega
    have hfe : IsForestEdge par s((opVerts i Γ)[m]'(by omega), (opVerts i Γ)[m + 1]'(by omega)) := by
      by_contra hnf
      apply hm_notC
      refine mem_filter.2 ⟨mem_range.2 hm_Γ, hm_Γ, mem_filter.2 ⟨mem_univ _,
        (SimpleGraph.mem_edgeSet H).2 (List.isChain_iff_getElem.1 hch m (by omega)), fun z hz => ?_, hnf⟩⟩
      rcases Sym2.mem_iff.1 hz with rfl | rfl
      · exact hrooted m (by omega)
      · exact hrooted (m + 1) (by omega)
    simpa [seg, m, Nat.add_assoc] using hfe
  let segOf : ℕ → ℕ := fun k => (C.filter (· ≤ k)).card
  have hsegOf_maps : ∀ k ∈ range Γ.length, segOf k ∈ range (cs.length + 1) := fun k _ => by
    rw [mem_range, hcs_len]
    exact Nat.lt_succ_of_le (card_filter_le _ _)
  have hsegOf_mem : ∀ k (hk : k < Γ.length),
      (opVerts i Γ)[k + 1]'(by omega) ∈ seg (segOf k) := by
    intro k hk
    set q := segOf k
    have hq : q < cs.length + 1 := mem_range.1 (hsegOf_maps k (mem_range.2 hk))
    obtain ⟨h1, h2⟩ := hseg_bds q hq
    -- Show `lo q ≤ k + 1` and `k + 1 ≤ hi q`!
    have hlo_le : lo q ≤ k + 1 := by
      by_cases h0 : q = 0
      · rw [h0]; simp [lo]
      · have hlo_eq : lo q = cs[q - 1]'(by omega) + 1 := dif_pos ⟨by omega, by omega⟩
        -- If `k < cs[q - 1]`, every `c ∈ C` with `c ≤ k` has index `< q - 1`, so `q = (C.filter (· ≤ k)).card ≤ q - 1`!
        by_contra hgt
        have hsub : C.filter (· ≤ k) ⊆ (range (q - 1)).image (fun p => if hp : p < cs.length then cs[p]'hp else 0) := by
          intro c hc
          obtain ⟨hcC, hck⟩ := mem_filter.1 hc
          obtain ⟨p, hp0, hpeq⟩ := List.getElem_of_mem ((Finset.mem_sort (· ≤ ·)).2 hcC)
          have hp : p < cs.length := hp0
          have hcs_c : cs[p]'hp = c := hpeq
          have hp_lt : p < q - 1 := by
            by_contra hge
            rcases eq_or_lt_of_le (not_lt.1 hge) with rfl | hlt
            · omega
            · have := hcs_mono (q - 1) p (by omega) hp hlt; omega
          exact mem_image.2 ⟨p, mem_range.2 hp_lt, by rw [dif_pos hp, hcs_c]⟩
        have hle := (card_le_card hsub).trans (card_image_le.trans (by rw [card_range]))
        change q ≤ q - 1 at hle; omega
    have hhi_ge : k + 1 ≤ hi q := by
      by_cases hlt : q < cs.length
      · have hhi_eq : hi q = cs[q]'hlt := dif_pos hlt
        -- If `cs[q] ≤ k`, then all `cs[0], ..., cs[q]` lie in `C.filter (· ≤ k)`, so `q + 1 ≤ q`!
        by_contra hgt
        have hinj : Set.InjOn (fun p => if hp : p < cs.length then cs[p]'hp else 0)
            ((range (q + 1) : Finset ℕ) : Set ℕ) := by
          intro p₁ h1 p₂ h2 heq
          have hp1 : p₁ < cs.length := by have := mem_range.1 h1; omega
          have hp2 : p₂ < cs.length := by have := mem_range.1 h2; omega
          dsimp only at heq; rw [dif_pos hp1, dif_pos hp2] at heq
          have := (List.nodup_iff_injective_getElem.1 (Finset.sort_nodup C (· ≤ ·)))
            (a₁ := ⟨p₁, hp1⟩) (a₂ := ⟨p₂, hp2⟩) heq
          simp only [Fin.mk.injEq] at this; exact this
        have hsub : (range (q + 1)).image (fun p => if hp : p < cs.length then cs[p]'hp else 0) ⊆
            C.filter (· ≤ k) := by
          intro c hc
          obtain ⟨p, hp_mem, rfl⟩ := mem_image.1 hc
          have hp : p < cs.length := by have := mem_range.1 hp_mem; omega
          rw [dif_pos hp]
          refine mem_filter.2 ⟨hcs_mem p hp, ?_⟩
          by_cases hpq : p = q
          · subst hpq; omega
          · have := hcs_mono p q hp hlt (by have := mem_range.1 hp_mem; omega); omega
        have hge := (card_le_card hsub)
        rw [card_image_of_injOn hinj, card_range] at hge
        change q + 1 ≤ q at hge; omega
      · have hhi_eq : hi q = Γ.length := dif_neg hlt; omega
    have ht : k + 1 - lo q < (seg q).length := by rw [hseg_len q hq]; omega
    have heq : (seg q)[k + 1 - lo q]'ht = (opVerts i Γ)[k + 1]'(by omega) := by
      have : lo q + (k + 1 - lo q) = k + 1 := by omega
      simp [seg, this]
    rw [← heq]; exact List.getElem_mem ht
  -- Bound the product ratio on each segment `q ∈ range (cs.length + 1)` by `Kseg`!
  have hseg_ratio : ∀ q ∈ range (cs.length + 1),
      ∏ k ∈ (range Γ.length).filter (fun k => segOf k = q),
          (if hk : k < Γ.length then ‖SCGen.occf H (actC d bu Ch y) Γ[k].1 Γ[k].2‖ else 1) ≤
      Kseg * ∏ k ∈ (range Γ.length).filter (fun k => segOf k = q),
          (if hk : k < Γ.length then ‖SCGen.occf H (actC d bu Ch (cl u)) Γ[k].1 Γ[k].2‖ else 1) := by
    intro q hq_mem
    have hq : q < cs.length + 1 := mem_range.1 hq_mem
    set Fq := (range Γ.length).filter (fun k => segOf k = q)
    let rFac : ℕ → ℝ := fun k => if hk : k < Γ.length then
      if Γ[k].2 ∈ Ch then max 1 C8 else Real.exp (C8 * Real.exp (-(c8 * (depth H X Γ[k].2 : ℝ)))) else 1
    have hrFac_pt : ∀ k ∈ Fq,
        (if hk : k < Γ.length then ‖SCGen.occf H (actC d bu Ch y) Γ[k].1 Γ[k].2‖ else 1) ≤
        rFac k * (if hk : k < Γ.length then ‖SCGen.occf H (actC d bu Ch (cl u)) Γ[k].1 Γ[k].2‖ else 1) := by
      intro k hk_in
      have hk : k < Γ.length := mem_range.1 (mem_filter.1 hk_in).1
      rw [dif_pos hk, dif_pos hk]
      simp only [rFac, dif_pos hk]
      obtain ⟨hsub_k, hmem_k⟩ := pv_multi_isOrdPath_step_subset hord Γ J i hordΓ k hk
      have hTJ : Γ[k].1 ⊆ J := hsub_k.trans (erase_subset _ _)
      have hs8k := hs8 V H X par hdeg hpar Γ[k].1 (hsub_notD _ hTJ) bu hbu_mem Ch hChX u huCh y hyCh
      by_cases hch_in : Γ[k].2 ∈ Ch
      · rw [if_pos hch_in]
        exact (hs8k.2 _ hmem_k hch_in).trans (mul_le_mul_of_nonneg_right (le_max_right 1 C8) (norm_nonneg _))
      · rw [if_neg hch_in]
        have hpf : PathFar H Γ[k].1 Γ[k].2 Ch (depth H X Γ[k].2) := fun r hr p _ _ =>
          SCForest.N.fd_depth_le_walk (hChX hr) p
        obtain ⟨ℓ₁, _, hℓ₁, _, ho_eq, _⟩ := hs8k.1 _ hmem_k hch_in (hbu_pos _ (hTJ hmem_k)) _ hpf
        rw [ho_eq, norm_mul, Complex.norm_exp, mul_comm]
        exact mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.2 ((Complex.re_le_norm ℓ₁).trans hℓ₁)) (norm_nonneg _)
    have hprod_rFac : ∏ k ∈ Fq, rFac k ≤ Kseg := by
      rw [← Finset.prod_filter_mul_prod_filter_not Fq (fun k => ∃ hk : k < Γ.length, Γ[k].2 ∈ Ch)]
      have hseg_nd : (seg q).Nodup :=
        (hnd.sublist (List.drop_sublist _ _)).sublist (List.take_sublist _ _)
      have hdep2 := pv_multi_forest_depth_card_le_two hpar (seg q) hseg_nd (hseg_ch q hq)
      let fV : ℕ → V := fun k => if hk : k < Γ.length then Γ[k].2 else i
      have hfV_inj : Set.InjOn fV (Fq : Set ℕ) := by
        intro k₁ h1 k₂ h2 heq
        have hk1 : k₁ < Γ.length := mem_range.1 (mem_filter.1 h1).1
        have hk2 : k₂ < Γ.length := mem_range.1 (mem_filter.1 h2).1
        dsimp only [fV] at heq; rw [dif_pos hk1, dif_pos hk2] at heq
        have heq' : (opVerts i Γ)[k₁ + 1]'(by omega) = (opVerts i Γ)[k₂ + 1]'(by omega) := by
          simpa [opVerts] using heq
        have := (List.nodup_iff_injective_getElem.1 hnd)
          (a₁ := ⟨k₁ + 1, by omega⟩) (a₂ := ⟨k₂ + 1, by omega⟩) heq'
        simp only [Fin.mk.injEq] at this; omega
      have hfV_mem : ∀ k ∈ Fq, fV k ∈ (seg q).toFinset := fun k hk => by
        have hklt : k < Γ.length := mem_range.1 (mem_filter.1 hk).1
        have hqeq : segOf k = q := (mem_filter.1 hk).2
        simp only [fV, dif_pos hklt, List.mem_toFinset]
        have hv : Γ[k].2 = (opVerts i Γ)[k + 1]'(by omega) := by simp [opVerts]
        rw [hv, ← hqeq]; exact hsegOf_mem k hklt
      -- Changed roots in `Fq`: card ≤ 1, so product ≤ `max 1 C8`!
      have hP1 : ∏ k ∈ Fq.filter (fun k => ∃ hk : k < Γ.length, Γ[k].2 ∈ Ch), rFac k ≤ max 1 C8 := by
        set Fch := Fq.filter (fun k => ∃ hk : k < Γ.length, Γ[k].2 ∈ Ch)
        have hcard1 : Fch.card ≤ 1 := by
          have hsub : Fch.image fV ⊆ (seg q).toFinset.filter (fun v => v ∈ X) := by
            intro v hv
            obtain ⟨k, hk, rfl⟩ := mem_image.1 hv
            obtain ⟨hkFq, hklt, hkCh⟩ := mem_filter.1 hk
            exact mem_filter.2 ⟨hfV_mem k hkFq, by simp [fV, hklt, hChX hkCh]⟩
          have h1 := (card_le_card hsub).trans hdep2.2
          rwa [card_image_of_injOn (hfV_inj.mono (filter_subset _ _))] at h1
        have heq_const : ∏ k ∈ Fch, rFac k = (max 1 C8) ^ Fch.card := by
          calc ∏ k ∈ Fch, rFac k = ∏ _k ∈ Fch, max 1 C8 :=
                Finset.prod_congr rfl fun k hk => by
                  obtain ⟨_, hklt, hkCh⟩ := mem_filter.1 hk
                  simp only [rFac, dif_pos hklt, if_pos hkCh]
            _ = (max 1 C8) ^ Fch.card := Finset.prod_const _
        rw [heq_const]
        have hge1 : (1 : ℝ) ≤ max 1 C8 := le_max_left 1 C8
        calc (max 1 C8) ^ Fch.card ≤ (max 1 C8) ^ 1 := pow_le_pow_right₀ hge1 hcard1
          _ = max 1 C8 := pow_one _
      -- Unchanged vertices in `Fq`: product ≤ `exp (2 * C8 / (1 - exp (-c8)))`!
      have hP2 : ∏ k ∈ Fq.filter (fun k => ¬ ∃ hk : k < Γ.length, Γ[k].2 ∈ Ch), rFac k ≤
          Real.exp (2 * C8 / (1 - Real.exp (-c8))) := by
        set Func := Fq.filter (fun k => ¬ ∃ hk : k < Γ.length, Γ[k].2 ∈ Ch)
        have heq_exp : ∏ k ∈ Func, rFac k =
            Real.exp (∑ k ∈ Func, C8 * Real.exp (-(c8 * (depth H X (fV k) : ℝ)))) := by
          rw [Real.exp_sum]
          refine prod_congr rfl fun k hk => ?_
          obtain ⟨hkFq, hnot⟩ := mem_filter.1 hk
          have hklt : k < Γ.length := mem_range.1 (mem_filter.1 hkFq).1
          have hnotCh : Γ[k].2 ∉ Ch := fun h => hnot ⟨hklt, h⟩
          simp only [rFac, fV, dif_pos hklt, if_neg hnotCh]
        rw [heq_exp]
        refine Real.exp_le_exp.2 ?_
        have hsum_img : ∑ k ∈ Func, C8 * Real.exp (-(c8 * (depth H X (fV k) : ℝ))) ≤
            ∑ v ∈ (seg q).toFinset, C8 * Real.exp (-(c8 * (depth H X v : ℝ))) := by
          rw [← Finset.sum_image (f := fun v => C8 * Real.exp (-(c8 * (depth H X v : ℝ))))
            (fun a ha b hb hab => hfV_inj (mem_of_mem_filter _ ha) (mem_of_mem_filter _ hb) hab)]
          refine sum_le_sum_of_subset_of_nonneg (fun v hv => ?_) (fun _ _ _ => by positivity)
          obtain ⟨k, hk, rfl⟩ := mem_image.1 hv
          exact hfV_mem k (mem_of_mem_filter _ hk)
        set M := (seg q).toFinset.sup (depth H X) + 1
        have hmap_dep : ∀ v ∈ (seg q).toFinset, depth H X v ∈ range M := fun v hv =>
          mem_range.2 (Nat.lt_succ_of_le (le_sup (f := depth H X) hv))
        have hsum_seg : ∑ v ∈ (seg q).toFinset, C8 * Real.exp (-(c8 * (depth H X v : ℝ))) ≤
            2 * C8 / (1 - Real.exp (-c8)) := by
          rw [← Finset.sum_fiberwise_of_maps_to hmap_dep]
          calc ∑ m ∈ range M, ∑ v ∈ (seg q).toFinset.filter (fun v => depth H X v = m),
                  C8 * Real.exp (-(c8 * (depth H X v : ℝ)))
              = ∑ m ∈ range M, (((seg q).toFinset.filter (fun v => depth H X v = m)).card : ℝ) *
                  (C8 * Real.exp (-(c8 * (m : ℝ)))) :=
                sum_congr rfl fun m _ => by
                  rw [sum_congr rfl fun v hv => by rw [(mem_filter.1 hv).2], sum_const, nsmul_eq_mul]
            _ ≤ ∑ m ∈ range M, 2 * (C8 * Real.exp (-(c8 * (m : ℝ)))) :=
                sum_le_sum fun m _ => mul_le_mul_of_nonneg_right
                  (by exact_mod_cast hdep2.1 m) (by positivity)
            _ = (2 * C8) * ∑ m ∈ range M, Real.exp (-(c8 * (m : ℝ))) := by
                rw [mul_sum]; exact sum_congr rfl fun m _ => by ring
            _ ≤ (2 * C8) * (1 / (1 - Real.exp (-c8))) :=
                mul_le_mul_of_nonneg_left (pv_multi_geom_sum_exp hc8 M) (by positivity)
            _ = 2 * C8 / (1 - Real.exp (-c8)) := by ring
        exact hsum_img.trans hsum_seg
      exact mul_le_mul hP1 hP2 (prod_nonneg fun k _ => by
        simp only [rFac]; split_ifs <;> positivity) (le_trans zero_le_one (le_max_left 1 C8))
    calc ∏ k ∈ Fq, (if hk : k < Γ.length then ‖SCGen.occf H (actC d bu Ch y) Γ[k].1 Γ[k].2‖ else 1)
        ≤ ∏ k ∈ Fq, (rFac k * if hk : k < Γ.length then ‖SCGen.occf H (actC d bu Ch (cl u)) Γ[k].1 Γ[k].2‖ else 1) :=
          prod_le_prod₀ (fun k _ => by split_ifs <;> positivity) hrFac_pt
      _ = (∏ k ∈ Fq, rFac k) *
            ∏ k ∈ Fq, (if hk : k < Γ.length then ‖SCGen.occf H (actC d bu Ch (cl u)) Γ[k].1 Γ[k].2‖ else 1) :=
          prod_mul_distrib
      _ ≤ Kseg * ∏ k ∈ Fq, (if hk : k < Γ.length then ‖SCGen.occf H (actC d bu Ch (cl u)) Γ[k].1 Γ[k].2‖ else 1) :=
          mul_le_mul_of_nonneg_right hprod_rFac (prod_nonneg fun k _ => by split_ifs <;> positivity)
  -- Multiply across all `q ∈ range (cs.length + 1)`!
  have hnorm_opathW : ∀ b : V → ℂ,
      ‖SCGen.opathW H b Γ‖ =
        ∏ k ∈ range Γ.length, if hk : k < Γ.length then ‖SCGen.occf H b Γ[k].1 Γ[k].2‖ else 1 := fun b => by
    have h1 : ∀ L : List (Finset V × V),
        ‖SCGen.opathW H b L‖ = (L.map (fun p => ‖SCGen.occf H b p.1 p.2‖)).prod := fun L => by
      induction L with
      | nil => simp [SCGen.opathW]
      | cons p γ ih =>
        change ‖-SCGen.occf H b p.1 p.2 * SCGen.opathW H b γ‖ =
          ‖SCGen.occf H b p.1 p.2‖ * (γ.map (fun q => ‖SCGen.occf H b q.1 q.2‖)).prod
        rw [norm_mul, norm_neg, ih]
    rw [h1 Γ, pv_multi_list_prod_eq_range]
  have hop_bd : ‖SCGen.opathW H (actC d bu Ch y) Γ‖ ≤
      Kseg ^ (nChords H X par i Γ + 1) * ‖SCGen.opathW H (actC d bu Ch (cl u)) Γ‖ := by
    rw [hnorm_opathW, hnorm_opathW,
      ← Finset.prod_fiberwise_of_maps_to hsegOf_maps,
      ← Finset.prod_fiberwise_of_maps_to hsegOf_maps]
    calc ∏ q ∈ range (cs.length + 1),
            ∏ k ∈ (range Γ.length).filter (fun k => segOf k = q),
              (if hk : k < Γ.length then ‖SCGen.occf H (actC d bu Ch y) Γ[k].1 Γ[k].2‖ else 1)
        ≤ ∏ q ∈ range (cs.length + 1),
            (Kseg * ∏ k ∈ (range Γ.length).filter (fun k => segOf k = q),
              (if hk : k < Γ.length then ‖SCGen.occf H (actC d bu Ch (cl u)) Γ[k].1 Γ[k].2‖ else 1)) :=
          prod_le_prod₀ (fun q _ => prod_nonneg fun k _ => by split_ifs <;> positivity) hseg_ratio
      _ = Kseg ^ (cs.length + 1) * _ := by rw [prod_mul_distrib, prod_const, card_range]
      _ = Kseg ^ (nChords H X par i Γ + 1) * _ := by rw [hcs_len, hCcard]
  have htot : ‖SCGen.varf H (actC d bu Ch y) J i * SCGen.opathW H (actC d bu Ch y) Γ‖ ≤
      (Real.exp C8 * Kseg ^ (nChords H X par i Γ + 1)) *
        ‖SCGen.varf H (actC d bu Ch (cl u)) J i * SCGen.opathW H (actC d bu Ch (cl u)) Γ‖ := by
    rw [norm_mul, norm_mul]
    calc ‖SCGen.varf H (actC d bu Ch y) J i‖ * ‖SCGen.opathW H (actC d bu Ch y) Γ‖
        ≤ (Real.exp C8 * ‖SCGen.varf H (actC d bu Ch (cl u)) J i‖) *
            (Kseg ^ (nChords H X par i Γ + 1) * ‖SCGen.opathW H (actC d bu Ch (cl u)) Γ‖) :=
          mul_le_mul hvar_bd hop_bd (norm_nonneg _) (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
      _ = _ := by ring
  calc ‖SCGen.varf H (actC d bu Ch y) J i * SCGen.opathW H (actC d bu Ch y) Γ -
          SCGen.varf H (actC d bu Ch (cl u)) J i * SCGen.opathW H (actC d bu Ch (cl u)) Γ‖
      ≤ ‖SCGen.varf H (actC d bu Ch y) J i * SCGen.opathW H (actC d bu Ch y) Γ‖ +
          ‖SCGen.varf H (actC d bu Ch (cl u)) J i * SCGen.opathW H (actC d bu Ch (cl u)) Γ‖ :=
        norm_sub_le _ _
    _ ≤ _ := by linarith

/-- **Regime 2 (small `t`, `2 * D.t < m`)**: every vertex of `Γ` is unchanged (`∉ Ch`) and far
from `Ch` under `ChordFar m`, giving decay `exp(-(c8 / 4) * m)` with NO `t` in the exponential. -/
private lemma pv_multi_regime_small {d : ℕ} (hd : 2 ≤ d) {a : ℝ} (ha : 0 < a)
    {L08 : ℕ} {τ8 c8 C8 : ℝ} (hc8 : 0 < c8) (hC8 : 0 ≤ C8)
    (hs8 : ∀ (V : Type) [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
      (X : Finset V) (par : V → Option V), (∀ v, H.degree v ≤ d + 1) → IsBFSForest H X par →
      ∀ T : Finset V, (∀ v ∈ T, v ∉ crowdSet H X par L08) →
      ∀ b₀ : V → ℝ, (∀ v, 0 ≤ b₀ v ∧ b₀ v ≤ lamc d) →
      ∀ Ch : Finset V, Ch ⊆ X → ∀ u : V → ℝ, (∀ i ∈ Ch, 0 ≤ u i ∧ u i ≤ 1 - a) →
      ∀ y : V → ℂ, InDom τ8 Ch y →
        (∀ v ∈ T, v ∉ Ch → 0 < b₀ v → ∀ m : ℕ, PathFar H T v Ch m →
          ∃ ℓ₁ ℓ₂ : ℂ, ‖ℓ₁‖ ≤ C8 * Real.exp (-(c8 * m)) ∧ ‖ℓ₂‖ ≤ C8 * Real.exp (-(c8 * m)) ∧
            SCGen.occf H (actC d b₀ Ch y) T v =
              SCGen.occf H (actC d b₀ Ch (cl u)) T v * Complex.exp ℓ₁ ∧
            SCGen.varf H (actC d b₀ Ch y) T v =
              SCGen.varf H (actC d b₀ Ch (cl u)) T v * Complex.exp ℓ₂) ∧
        ∀ v ∈ T, v ∈ Ch →
          ‖SCGen.occf H (actC d b₀ Ch y) T v‖ ≤ C8 * ‖SCGen.occf H (actC d b₀ Ch (cl u)) T v‖)
    {δ : ℝ} (hδ : 0 < δ) (hδc8 : δ ≤ c8) {L : ℕ} (hL : L08 ≤ L)
    {V : Type} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]
    {X Y' Y : Finset V} {par : V → Option V}
    (hdeg : ∀ v, H.degree v ≤ d + 1) (hpar : IsBFSForest H X par)
    (hY'Y : Y' ⊆ Y) (hYX : Y ⊆ X) (hfar : FarFromD H (crowdSet H X par L) Y')
    {u : V → ℝ} (hadm : LabelsAdm a X Y' Y u) {ω : Finset V}
    {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder H ord)
    {i j : V} (hiY' : i ∈ Y') (hjY' : j ∈ Y')
    {y : V → ℂ} (hyDom : InDom τ8 Y' y) (hyi : y i = cl u i) (hyj : y j = cl u j)
    {Γ : List (Finset V × V)}
    (hΓ : Γ ∈ SCGen.opaths ord (jSet H (extAct d X u) (crowdSet H X par L) ω) i j)
    {D : MultiDecomp V}
    (hab : D.aIdx < D.bIdx) (hblt : D.bIdx < Γ.length)
    (ht_eq : D.t = D.bIdx + 1 - D.aIdx)
    (hx_at : (opVerts i Γ)[D.aIdx]? = some D.x)
    (hch_x : (D.x, D.x') ∈ chordPairs H X par) (hus_x : Usable H X par (jSet H (extAct d X u) (crowdSet H X par L) ω) Y' (D.x, D.x'))
    (hch_y : (D.y, D.y') ∈ chordPairs H X par) (hus_y : Usable H X par (jSet H (extAct d X u) (crowdSet H X par L) ω) Y' (D.y, D.y'))
    (htrx : treeRoot H X par D.x = i)
    (hinit : (opVerts i Γ).take (D.aIdx + 1) = (SCForest.N.fdArm par (depth H X D.x) D.x).reverse)
    (htry : treeRoot H X par D.y = j)
    (hfin : (opVerts i Γ).drop (D.bIdx + 1) = SCForest.N.fdArm par (depth H X D.y) D.y)
    {m : ℕ} (hcf : ChordFar H X par Y' m) (h2tm : 2 * D.t < m) :
    let J := jSet H (extAct d X u) (crowdSet H X par L) ω
    let Cown := Real.exp δ / (1 - Real.exp (-δ))
    let K0 := C8 * (2 * Cown + 2 / c8)
    let Csm := 2 * (K0 + C8) * Real.exp K0
    ‖SCGen.varf H (actLab X d u Y' y) J i * SCGen.opathW H (actLab X d u Y' y) Γ -
      SCGen.varf H (actLab X d u Y' (cl u)) J i * SCGen.opathW H (actLab X d u Y' (cl u)) Γ‖ ≤
      Csm * Real.exp (-((c8 / 4) * m)) *
        Real.exp ((C8 + 1) * (alphaArm H X par δ (wStar H X par J) D.x D.x' +
                              alphaArm H X par δ (wStar H X par J) D.y D.y')) *
        ‖SCGen.varf H (actLab X d u Y' (cl u)) J i * SCGen.opathW H (actLab X d u Y' (cl u)) Γ‖ := by
  classical
  dsimp only
  set J := jSet H (extAct d X u) (crowdSet H X par L) ω
  set bu := extAct d X u
  set Ch := (Y'.erase i).erase j
  set W := wStar H X par J
  set Cown := Real.exp δ / (1 - Real.exp (-δ))
  set K0 := C8 * (2 * Cown + 2 / c8)
  have hY'X : Y' ⊆ X := hY'Y.trans hYX
  have hChY' : Ch ⊆ Y' := (erase_subset _ _).trans (erase_subset _ _)
  have hChX : Ch ⊆ X := hChY'.trans hY'X
  have hiJ : i ∈ J := pv_multi_jSet_mem_of_far hd ha hY'Y hYX hfar hadm hiY'
  have hbu_mem : ∀ v, 0 ≤ bu v ∧ bu v ≤ lamc d := SCArms.extAct_mem (X := X) hd ha hadm
  have huCh : ∀ r ∈ Ch, 0 ≤ u r ∧ u r ≤ 1 - a := fun r hr => hadm.1 r (hChY' hr)
  have hyCh : InDom τ8 Ch y := fun r hr => hyDom r (hChY' hr)
  have hact_y : actLab X d u Y' y = actC d bu Ch y :=
    pv_multi_actLab_eq_actC_erase X d u hY'X hiY' hjY' hyi hyj
  have hact_u : actLab X d u Y' (cl u) = actC d bu Ch (cl u) := by
    rw [pv_multi_actLab_cl X d u hY'X, pv_multi_actC_cl X d u hChX]
  rw [hact_y, hact_u]
  obtain ⟨hordΓ, hnd, hch, _, hmemJ, _⟩ := pv_multi_opathsN_spec hord _ J i j Γ hiJ hΓ
  have hVlen : (opVerts i Γ).length = Γ.length + 1 := by simp [opVerts]
  have hsub_notD : ∀ T : Finset V, T ⊆ J → ∀ v ∈ T, v ∉ crowdSet H X par L08 := fun T hTJ v hv =>
    fun hcr => (mem_filter.1 (hTJ hv)).2.1 (pv_multi_crowdSet_mono H X par hL hcr)
  have hbu_pos : ∀ v ∈ J, 0 < bu v := fun v hv =>
    lt_of_le_of_ne (hbu_mem v).1 (Ne.symm (mem_filter.1 hv).2.2.1)
  have hx_root : Rooted H X D.x := (mem_filter.1 (mem_filter.1 hch_x).2).2.2.1 D.x (Sym2.mem_mk_left _ _)
  have hy_root : Rooted H X D.y := (mem_filter.1 (mem_filter.1 hch_y).2).2.2.1 D.y (Sym2.mem_mk_left _ _)
  have hxW : D.x ∈ W := mem_filter.2 ⟨mem_univ _, s(D.x, D.x'), (mem_filter.1 hch_x).2,
    fun z hz => by rcases Sym2.mem_iff.1 hz with rfl | rfl; exacts [hus_x.1, hus_x.2.1], Sym2.mem_mk_left _ _⟩
  have hyW : D.y ∈ W := mem_filter.2 ⟨mem_univ _, s(D.y, D.y'), (mem_filter.1 hch_y).2,
    fun z hz => by rcases Sym2.mem_iff.1 hz with rfl | rfl; exacts [hus_y.1, hus_y.2.1], Sym2.mem_mk_left _ _⟩
  -- Any walk in `H[J]` between different trees hits `W = wStar H X par J`!
  have hwalk_hits_W : ∀ {a b : V} (p : H.Walk a b),
      Rooted H X a → treeRoot H X par a ≠ treeRoot H X par b →
      (∀ z ∈ p.support, z ∈ J) → ∃ u ∈ p.support, u ∈ W := by
    intro a b p
    induction p with
    | nil => intro _ hne _; exact absurd rfl hne
    | @cons u₀ v₀ w₀ hadj q ih =>
      intro hu hne hsupp
      by_cases hfe : IsForestEdge par s(u₀, v₀)
      · have htru : treeRoot H X par u₀ = treeRoot H X par v₀ := pv_multi_forestEdge_treeRoot hpar hfe
        have hv : Rooted H X v₀ := SCForest.N.fd_rooted_of_adj hu hadj.symm
        obtain ⟨z, hz, hzW⟩ := ih hv (htru ▸ hne) (fun r hr => hsupp r (List.mem_cons_of_mem u₀ hr))
        exact ⟨z, List.mem_cons_of_mem u₀ hz, hzW⟩
      · refine ⟨u₀, Walk.start_mem_support (Walk.cons hadj q),
            mem_filter.2 ⟨mem_univ _, s(u₀, v₀), ?_, ?_, Sym2.mem_mk_left _ _⟩⟩
        · refine mem_filter.2 ⟨mem_univ _, (SimpleGraph.mem_edgeSet H).2 hadj, fun z hz => ?_, hfe⟩
          rcases Sym2.mem_iff.1 hz with rfl | rfl
          · exact hu
          · exact SCForest.N.fd_rooted_of_adj hu hadj.symm
        · intro z hz
          rcases Sym2.mem_iff.1 hz with rfl | rfl
          · exact hsupp z (Walk.start_mem_support (Walk.cons hadj q))
          · exact hsupp z (List.mem_cons_of_mem u₀ (Walk.start_mem_support q))
  -- Arm vertices: `v ∉ Ch`, `setEDist H v W ≠ ⊤`, `PathFar H T v Ch ((setEDist H v W).toNat + m)`.
  have harm_pf : ∀ v ∈ armSet H X par D.x ∪ armSet H X par D.y,
      v ∉ Ch ∧ setEDist H v W ≠ ⊤ ∧
      ∀ T : Finset V, T ⊆ J → PathFar H T v Ch ((setEDist H v W).toNat + m) := by
    intro v hv
    have hv_info : Rooted H X v ∧ (treeRoot H X par v = i ∨ treeRoot H X par v = j) ∧
        setEDist H v W ≠ ⊤ := by
      rcases mem_union.1 hv with hvx | hvy
      · obtain ⟨k, hk_mem, rfl⟩ := mem_image.1 hvx
        have hk : k ≤ depth H X D.x := by have := mem_range.1 hk_mem; omega
        have hspec := SCArms.N.geo_space_arm_spec hpar hx_root k hk
        have htr : treeRoot H X par (armAt H X par D.x k) = i := by
          rw [← htrx]; unfold treeRoot
          rw [← hspec.2.2, Function.iterate_add_apply]
          unfold armAt; rw [Nat.min_eq_left hk]
        have hed : H.edist (armAt H X par D.x k) D.x = (k : ℕ∞) := by
          rw [SimpleGraph.edist_comm]
          simpa [SCArms.N.a7_unus_armAt_zero] using SCArms.N.geo_space_edist_arm hpar D.x (Nat.zero_le k) hk
        have hle : setEDist H (armAt H X par D.x k) W ≤ (k : ℕ∞) :=
          Finset.inf_le_of_le hxW hed.le
        exact ⟨hspec.2.1, Or.inl htr, ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle⟩
      · obtain ⟨k, hk_mem, rfl⟩ := mem_image.1 hvy
        have hk : k ≤ depth H X D.y := by have := mem_range.1 hk_mem; omega
        have hspec := SCArms.N.geo_space_arm_spec hpar hy_root k hk
        have htr : treeRoot H X par (armAt H X par D.y k) = j := by
          rw [← htry]; unfold treeRoot
          rw [← hspec.2.2, Function.iterate_add_apply]
          unfold armAt; rw [Nat.min_eq_left hk]
        have hed : H.edist (armAt H X par D.y k) D.y = (k : ℕ∞) := by
          rw [SimpleGraph.edist_comm]
          simpa [SCArms.N.a7_unus_armAt_zero] using SCArms.N.geo_space_edist_arm hpar D.y (Nat.zero_le k) hk
        have hle : setEDist H (armAt H X par D.y k) W ≤ (k : ℕ∞) :=
          Finset.inf_le_of_le hyW hed.le
        exact ⟨hspec.2.1, Or.inr htr, ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle⟩
    have hv_notCh : v ∉ Ch := fun h => by
      change v ∈ (Y'.erase i).erase j at h
      have htr_v : treeRoot H X par v = v := by
        unfold treeRoot; rw [SCForest.N.fd_depth_mem (hChX h)]; rfl
      rcases hv_info.2.1 with hi_eq | hj_eq
      · exact notMem_erase i Y' (mem_of_mem_erase ((htr_v.symm.trans hi_eq) ▸ h))
      · exact notMem_erase j (Y'.erase i) ((htr_v.symm.trans hj_eq) ▸ h)
    refine ⟨hv_notCh, hv_info.2.2, fun T hTJ r hr p _ hsupp => ?_⟩
    have hr' : r ∈ (Y'.erase i).erase j := hr
    have htr_r : treeRoot H X par r = r := by
      unfold treeRoot; rw [SCForest.N.fd_depth_mem (hChX hr)]; rfl
    have htr_ne : treeRoot H X par v ≠ treeRoot H X par r := by
      rw [htr_r]
      rcases hv_info.2.1 with hi_eq | hj_eq
      · rw [hi_eq]; rintro rfl; exact notMem_erase _ Y' (mem_of_mem_erase hr')
      · rw [hj_eq]; rintro rfl; exact notMem_erase _ (Y'.erase i) hr'
    obtain ⟨u_hit, hu_supp, huW⟩ := hwalk_hits_W p hv_info.1 htr_ne (fun z hz => hTJ (hsupp z hz))
    have hspec_p := p.take_spec hu_supp
    have hlen_split : p.length = (p.takeUntil u_hit hu_supp).length + (p.dropUntil u_hit hu_supp).length := by
      rw [← Walk.length_append, hspec_p]
    have h1 : (setEDist H v W).toNat ≤ (p.takeUntil u_hit hu_supp).length := by
      have hle : setEDist H v W ≤ ((p.takeUntil u_hit hu_supp).length : ℕ∞) :=
        Finset.inf_le_of_le huW (SimpleGraph.edist_le _)
      obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 hv_info.2.2
      rw [← hn, ENat.toNat_natCast]
      rw [← hn] at hle; exact_mod_cast hle
    have h2 : m ≤ (p.dropUntil u_hit hu_supp).length := by
      obtain ⟨e, he, _, hue⟩ := (mem_filter.1 huW).2
      have := hcf r (hChY' hr) e he u_hit hue (p.dropUntil u_hit hu_supp).reverse
      simpa using this
    omega
  -- Walk along `opVerts i Γ` from `D.x` to `(opVerts i Γ)[k + 1]` for `k ∈ Ico D.aIdx D.bIdx`.
  have hwalk_mid : ∀ k (hk_lo : D.aIdx ≤ k) (hk_hi : k < D.bIdx),
      ∃ q : H.Walk ((opVerts i Γ)[k + 1]'(by omega)) D.x, q.length = k + 1 - D.aIdx := by
    intro k hk_lo hk_hi
    have hbuild : ∀ s (hs : D.aIdx + s < (opVerts i Γ).length),
        ∃ q : H.Walk ((opVerts i Γ)[D.aIdx + s]'hs) D.x, q.length = s := by
      intro s
      induction s with
      | zero =>
        intro hs
        have hxeq : (opVerts i Γ)[D.aIdx + 0]'hs = D.x := by
          simp only [Nat.add_zero]
          rw [List.getElem?_eq_getElem (by omega)] at hx_at
          exact Option.some.inj hx_at
        exact ⟨Walk.copy Walk.nil hxeq.symm rfl, by simp⟩
      | succ s ih =>
        intro hs
        obtain ⟨q, hq⟩ := ih (by omega)
        have hadj := List.isChain_iff_getElem.1 hch (D.aIdx + s) (by omega)
        exact ⟨Walk.cons hadj.symm q, by simp [hq]⟩
    obtain ⟨q, hq⟩ := hbuild (k + 1 - D.aIdx) (by omega)
    exact ⟨Walk.copy q (by congr 1; omega) rfl, by simp [hq]⟩
  -- Build exponential factors `ℓ₀` (for `varf` at `i`) and `ℓ k` (for `occf` at `Γ[k]`)!
  have hi_arm : i ∈ armSet H X par D.x ∪ armSet H X par D.y := by
    refine mem_union_left _ ?_
    rw [← htrx, ← SCArms.N.a7_unus_armAt_depth]
    exact mem_image.2 ⟨depth H X D.x, mem_range.2 (Nat.lt_succ_self _), rfl⟩
  have hℓ0_ex : ∃ ℓ₀ : ℂ, ‖ℓ₀‖ ≤ C8 * Real.exp (-(c8 * m)) * expDistWt H δ i W ∧
      SCGen.varf H (actC d bu Ch y) J i = SCGen.varf H (actC d bu Ch (cl u)) J i * Complex.exp ℓ₀ := by
    obtain ⟨hiNotCh, hint, hpf⟩ := harm_pf i hi_arm
    have hs8J := (hs8 V H X par hdeg hpar J (hsub_notD J (subset_refl J)) bu hbu_mem Ch hChX u huCh y hyCh).1
    obtain ⟨_, ℓ₀, _, hℓ₀, _, hveq⟩ := hs8J i hiJ hiNotCh (hbu_pos i hiJ) _ (hpf J (subset_refl J))
    refine ⟨ℓ₀, ?_, hveq⟩
    have hle : C8 * Real.exp (-(c8 * (((setEDist H i W).toNat + m : ℕ) : ℝ))) ≤
        C8 * Real.exp (-(c8 * m)) * expDistWt H δ i W := by
      unfold expDistWt; rw [if_neg hint, mul_assoc, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC8
      push_cast; have : (0 : ℝ) ≤ ((setEDist H i W).toNat : ℝ) := Nat.cast_nonneg _
      nlinarith
    exact hℓ₀.trans hle
  obtain ⟨ℓ₀, hℓ₀_bd, hvar_eq⟩ := hℓ0_ex
  have hℓk_ex : ∀ k ∈ range Γ.length, ∃ ℓ : ℂ,
      (if hk : k < Γ.length then
        SCGen.occf H (actC d bu Ch y) Γ[k].1 Γ[k].2 =
          SCGen.occf H (actC d bu Ch (cl u)) Γ[k].1 Γ[k].2 * Complex.exp ℓ ∧
        ‖ℓ‖ ≤ (if k < D.aIdx ∨ D.bIdx ≤ k then
            C8 * Real.exp (-(c8 * m)) * expDistWt H δ ((opVerts i Γ)[k + 1]'(by omega)) W
          else C8 * Real.exp (-((c8 / 2) * m)))
      else True) := by
    intro k hk_mem
    have hk : k < Γ.length := mem_range.1 hk_mem
    obtain ⟨hsub_k, hmem_k⟩ := pv_multi_isOrdPath_step_subset hord Γ J i hordΓ k hk
    have hTJ : Γ[k].1 ⊆ J := hsub_k.trans (erase_subset _ _)
    have hv_eq : Γ[k].2 = (opVerts i Γ)[k + 1]'(by omega) := by simp [opVerts]
    have hs8k := (hs8 V H X par hdeg hpar Γ[k].1 (hsub_notD _ hTJ) bu hbu_mem Ch hChX u huCh y hyCh).1
    by_cases harm_k : k < D.aIdx ∨ D.bIdx ≤ k
    · have hv_arm : (opVerts i Γ)[k + 1]'(by omega) ∈ armSet H X par D.x ∪ armSet H X par D.y := by
        rcases harm_k with h1 | h2
        · refine mem_union_left _ ?_
          rw [← pv_multi_fdArm_toFinset, List.mem_toFinset, ← List.mem_reverse, ← hinit]
          have hkt : k + 1 < ((opVerts i Γ).take (D.aIdx + 1)).length := by simp [hVlen]; omega
          have heq : ((opVerts i Γ).take (D.aIdx + 1))[k + 1]'hkt = (opVerts i Γ)[k + 1]'(by omega) := by simp
          rw [← heq]; exact List.getElem_mem hkt
        · refine mem_union_right _ ?_
          rw [← pv_multi_fdArm_toFinset, List.mem_toFinset, ← hfin]
          have hkt : k - D.bIdx < ((opVerts i Γ).drop (D.bIdx + 1)).length := by simp [hVlen]; omega
          have heq : ((opVerts i Γ).drop (D.bIdx + 1))[k - D.bIdx]'hkt = (opVerts i Γ)[k + 1]'(by omega) := by
            simp only [List.getElem_drop]; congr 1; omega
          rw [← heq]; exact List.getElem_mem hkt
      obtain ⟨hvNotCh, hint, hpf⟩ := harm_pf _ hv_arm
      obtain ⟨ℓ, _, hℓ, _, hoeq, _⟩ := hs8k _ hmem_k (hv_eq ▸ hvNotCh) (hbu_pos _ (hTJ hmem_k)) _
        (hv_eq ▸ hpf Γ[k].1 hTJ)
      refine ⟨ℓ, ?_⟩
      rw [dif_pos hk, if_pos harm_k]
      refine ⟨hoeq, hℓ.trans ?_⟩
      unfold expDistWt; rw [if_neg hint, mul_assoc, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC8
      rw [hv_eq]
      push_cast; have : (0 : ℝ) ≤ ((setEDist H ((opVerts i Γ)[k + 1]'(by omega)) W).toNat : ℝ) := Nat.cast_nonneg _
      nlinarith
    · push Not at harm_k
      obtain ⟨q_mid, hq_mid⟩ := hwalk_mid k harm_k.1 (by omega)
      have hvNotCh : (opVerts i Γ)[k + 1]'(by omega) ∉ Ch := fun h => by
        have hle := hcf _ (hChY' h) s(D.x, D.x') (mem_filter.1 hch_x).2 D.x (Sym2.mem_mk_left _ _) q_mid
        omega
      have hpf : PathFar H Γ[k].1 ((opVerts i Γ)[k + 1]'(by omega)) Ch (m - D.t) := fun r hr p _ _ => by
        have hle := hcf r (hChY' hr) s(D.x, D.x') (mem_filter.1 hch_x).2 D.x (Sym2.mem_mk_left _ _)
          (p.reverse.append q_mid)
        rw [Walk.length_append, Walk.length_reverse, hq_mid] at hle
        omega
      obtain ⟨ℓ, _, hℓ, _, hoeq, _⟩ := hs8k _ hmem_k (hv_eq ▸ hvNotCh) (hbu_pos _ (hTJ hmem_k)) _
        (hv_eq ▸ hpf)
      refine ⟨ℓ, ?_⟩
      rw [dif_pos hk, if_neg (by omega)]
      refine ⟨hoeq, hℓ.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC8)⟩
      have hmt : (m : ℝ) / 2 ≤ ((m - D.t : ℕ) : ℝ) := by
        have h1 : m ≤ 2 * (m - D.t) := by omega
        have h2 : (m : ℝ) ≤ 2 * ((m - D.t : ℕ) : ℝ) := by exact_mod_cast h1
        linarith
      nlinarith
  let ℓfn : ℕ → ℂ := fun k => if hk : k ∈ range Γ.length then (hℓk_ex k hk).choose else 0
  have hℓfn_spec : ∀ k (hk : k < Γ.length),
      SCGen.occf H (actC d bu Ch y) Γ[k].1 Γ[k].2 =
        SCGen.occf H (actC d bu Ch (cl u)) Γ[k].1 Γ[k].2 * Complex.exp (ℓfn k) ∧
      ‖ℓfn k‖ ≤ (if k < D.aIdx ∨ D.bIdx ≤ k then
          C8 * Real.exp (-(c8 * m)) * expDistWt H δ ((opVerts i Γ)[k + 1]'(by omega)) W
        else C8 * Real.exp (-((c8 / 2) * m))) := fun k hk => by
    have hsp := (hℓk_ex k (mem_range.2 hk)).choose_spec
    rw [dif_pos hk] at hsp
    have hfn : ℓfn k = (hℓk_ex k (mem_range.2 hk)).choose := dif_pos (mem_range.2 hk)
    rw [hfn]; exact hsp
  -- Factor `opathW H (actC y) Γ = opathW H (actC u) Γ * Complex.exp (∑ k ∈ range Γ.length, ℓfn k)`!
  have hop_eq : SCGen.opathW H (actC d bu Ch y) Γ =
      SCGen.opathW H (actC d bu Ch (cl u)) Γ * Complex.exp (∑ k ∈ range Γ.length, ℓfn k) := by
    have hlist : ∀ (L : List (Finset V × V)) (g : ℕ → ℂ),
        (∀ k (hk : k < L.length),
          SCGen.occf H (actC d bu Ch y) L[k].1 L[k].2 =
            SCGen.occf H (actC d bu Ch (cl u)) L[k].1 L[k].2 * Complex.exp (g k)) →
        SCGen.opathW H (actC d bu Ch y) L =
          SCGen.opathW H (actC d bu Ch (cl u)) L * Complex.exp (∑ k ∈ range L.length, g k) := by
      intro L
      induction L with
      | nil => intro g _; simp [SCGen.opathW]
      | cons p rest ih =>
        intro g hg
        have h0 : SCGen.occf H (actC d bu Ch y) p.1 p.2 =
            SCGen.occf H (actC d bu Ch (cl u)) p.1 p.2 * Complex.exp (g 0) := hg 0 (by simp)
        have hrest := ih (fun k => g (k + 1)) (fun k hk => hg (k + 1) (by simp; omega))
        change (-SCGen.occf H (actC d bu Ch y) p.1 p.2) * SCGen.opathW H (actC d bu Ch y) rest =
          (-SCGen.occf H (actC d bu Ch (cl u)) p.1 p.2) * SCGen.opathW H (actC d bu Ch (cl u)) rest *
            Complex.exp (∑ k ∈ range (rest.length + 1), g k)
        rw [h0, hrest, Finset.sum_range_succ', Complex.exp_add]
        ring
    exact hlist Γ ℓfn (fun k hk => (hℓfn_spec k hk).1)
  set Zsum : ℂ := ℓ₀ + ∑ k ∈ range Γ.length, ℓfn k
  have hprod_eq : SCGen.varf H (actC d bu Ch y) J i * SCGen.opathW H (actC d bu Ch y) Γ -
      SCGen.varf H (actC d bu Ch (cl u)) J i * SCGen.opathW H (actC d bu Ch (cl u)) Γ =
      (SCGen.varf H (actC d bu Ch (cl u)) J i * SCGen.opathW H (actC d bu Ch (cl u)) Γ) *
        (Complex.exp Zsum - 1) := by
    rw [hvar_eq, hop_eq, show Zsum = ℓ₀ + ∑ k ∈ range Γ.length, ℓfn k from rfl, Complex.exp_add]
    ring
  rw [hprod_eq, norm_mul, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  -- Bound `‖Zsum‖`!
  have hZsum_bd : ‖Zsum‖ ≤ Real.exp (-((c8 / 4) * m)) *
      (K0 + C8 * (alphaArm H X par δ W D.x D.x' + alphaArm H X par δ W D.y D.y')) := by
    have htri : ‖Zsum‖ ≤ ‖ℓ₀‖ + ∑ k ∈ range Γ.length, ‖ℓfn k‖ :=
      (norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
    -- Partition `range Γ.length` into `range D.aIdx`, `Ico D.aIdx D.bIdx`, `Ico D.bIdx Γ.length`!
    have hpart1 : range D.aIdx ∪ Ico D.aIdx D.bIdx = range D.bIdx := by
      ext k; simp only [mem_union, mem_range, mem_Ico]; omega
    have hpart2 : range D.bIdx ∪ Ico D.bIdx Γ.length = range Γ.length := by
      ext k; simp only [mem_union, mem_range, mem_Ico]; omega
    have hd1 : Disjoint (range D.aIdx) (Ico D.aIdx D.bIdx) := by
      rw [Finset.disjoint_left]; intro k h1 h2; rw [mem_range] at h1; rw [mem_Ico] at h2; omega
    have hd2 : Disjoint (range D.bIdx) (Ico D.bIdx Γ.length) := by
      rw [Finset.disjoint_left]; intro k h1 h2; rw [mem_range] at h1; rw [mem_Ico] at h2; omega
    have hsplit : ∑ k ∈ range Γ.length, ‖ℓfn k‖ =
        (∑ k ∈ range D.aIdx, ‖ℓfn k‖) + (∑ k ∈ Ico D.aIdx D.bIdx, ‖ℓfn k‖) +
          (∑ k ∈ Ico D.bIdx Γ.length, ‖ℓfn k‖) := by
      rw [← hpart2, sum_union hd2, ← hpart1, sum_union hd1]
    -- Part A: `‖ℓ₀‖ + ∑ k ∈ range D.aIdx, ‖ℓfn k‖ ≤ C8 * exp(-c8 * m) * (α_x + Cown)`!
    have hA : ‖ℓ₀‖ + ∑ k ∈ range D.aIdx, ‖ℓfn k‖ ≤
        C8 * Real.exp (-(c8 * m)) * (alphaArm H X par δ W D.x D.x' + Cown) := by
      let fA : ℕ → V := fun r => if hr : r < (opVerts i Γ).length then (opVerts i Γ)[r]'hr else i
      have hfA0 : fA 0 = i := by simp [fA, opVerts]
      have hfA_inj : Set.InjOn fA ((range (D.aIdx + 1) : Finset ℕ) : Set ℕ) := by
        intro r₁ h1 r₂ h2 heq
        have hr1 : r₁ < (opVerts i Γ).length := by have := mem_range.1 h1; omega
        have hr2 : r₂ < (opVerts i Γ).length := by have := mem_range.1 h2; omega
        dsimp only [fA] at heq; rw [dif_pos hr1, dif_pos hr2] at heq
        have := (List.nodup_iff_injective_getElem.1 hnd)
          (a₁ := ⟨r₁, hr1⟩) (a₂ := ⟨r₂, hr2⟩) heq
        simpa using this
      have hfA_sub : (range (D.aIdx + 1)).image fA ⊆ armSet H X par D.x := by
        intro v hv
        obtain ⟨r, hr_mem, rfl⟩ := mem_image.1 hv
        have hr : r < D.aIdx + 1 := mem_range.1 hr_mem
        rw [← pv_multi_fdArm_toFinset, List.mem_toFinset, ← List.mem_reverse, ← hinit]
        have hrt : r < ((opVerts i Γ).take (D.aIdx + 1)).length := by simp [hVlen]; omega
        have heq : ((opVerts i Γ).take (D.aIdx + 1))[r]'hrt = fA r := by
          simp [fA, show r < (opVerts i Γ).length by omega]
        rw [← heq]; exact List.getElem_mem hrt
      have h1 : ‖ℓ₀‖ + ∑ k ∈ range D.aIdx, ‖ℓfn k‖ ≤
          C8 * Real.exp (-(c8 * m)) * ∑ r ∈ range (D.aIdx + 1), expDistWt H δ (fA r) W := by
        rw [Finset.sum_range_succ', hfA0, mul_add, mul_sum, add_comm (∑ _ ∈ _, _)]
        refine add_le_add hℓ₀_bd (sum_le_sum fun k hk => ?_)
        have hka : k < D.aIdx := mem_range.1 hk
        have hsp := (hℓfn_spec k (by omega)).2
        rw [if_pos (Or.inl hka)] at hsp
        simpa [fA, show k + 1 < (opVerts i Γ).length by omega] using hsp
      have h2 : ∑ r ∈ range (D.aIdx + 1), expDistWt H δ (fA r) W ≤
          alphaArm H X par δ W D.x D.x' + Cown := by
        calc ∑ r ∈ range (D.aIdx + 1), expDistWt H δ (fA r) W
            = ∑ v ∈ (range (D.aIdx + 1)).image fA, expDistWt H δ v W :=
              (Finset.sum_image (f := fun v => expDistWt H δ v W)
                (fun r₁ h1 r₂ h2 heq => hfA_inj h1 h2 heq)).symm
          _ ≤ ∑ v ∈ armSet H X par D.x, expDistWt H δ v W :=
              sum_le_sum_of_subset_of_nonneg hfA_sub fun v _ _ => SCArms.expDistWt_nonneg H δ v W
          _ ≤ alphaArm H X par δ W D.x D.x' + Cown :=
              pv_multi_arm_own_chord_sum hpar hδ (mem_filter.1 hch_x).2 W
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (mul_nonneg hC8 (Real.exp_pos _).le))
    -- Part B: `∑ k ∈ Ico D.aIdx D.bIdx, ‖ℓfn k‖ ≤ (2 * C8 / c8) * exp(-((c8 / 4) * m))`!
    have hB : ∑ k ∈ Ico D.aIdx D.bIdx, ‖ℓfn k‖ ≤
        (2 * C8 / c8) * Real.exp (-((c8 / 4) * m)) := by
      have h1 : ∑ k ∈ Ico D.aIdx D.bIdx, ‖ℓfn k‖ ≤
          ((Ico D.aIdx D.bIdx).card : ℝ) * (C8 * Real.exp (-((c8 / 2) * m))) := by
        calc ∑ k ∈ Ico D.aIdx D.bIdx, ‖ℓfn k‖
            ≤ ∑ _k ∈ Ico D.aIdx D.bIdx, (C8 * Real.exp (-((c8 / 2) * m))) :=
              sum_le_sum fun k hk => by
                obtain ⟨hlo, hhi⟩ := mem_Ico.1 hk
                have hsp := (hℓfn_spec k (by omega)).2
                rwa [if_neg (by omega)] at hsp
          _ = ((Ico D.aIdx D.bIdx).card : ℝ) * (C8 * Real.exp (-((c8 / 2) * m))) := by
              rw [sum_const, nsmul_eq_mul]
      have hcard_le : ((Ico D.aIdx D.bIdx).card : ℝ) ≤ (m : ℝ) / 2 := by
        have hnat : 2 * (Ico D.aIdx D.bIdx).card ≤ m := by rw [Nat.card_Ico]; omega
        have hreal : 2 * ((Ico D.aIdx D.bIdx).card : ℝ) ≤ (m : ℝ) := by exact_mod_cast hnat
        linarith
      have hsplit_exp : Real.exp (-((c8 / 2) * (m : ℝ))) =
          Real.exp (-((c8 / 4) * (m : ℝ))) * Real.exp (-((c8 / 4) * (m : ℝ))) := by
        rw [← Real.exp_add]; congr 1; ring
      have hme : (m : ℝ) * Real.exp (-((c8 / 4) * (m : ℝ))) ≤ 4 / c8 := by
        have h := pv_multi_mul_exp_neg_le (c := c8 / 4) (x := (m : ℝ)) (by positivity)
        have heq : 1 / (c8 / 4) = 4 / c8 := by field_simp
        rwa [heq] at h
      calc ∑ k ∈ Ico D.aIdx D.bIdx, ‖ℓfn k‖
          ≤ ((m : ℝ) / 2) * (C8 * Real.exp (-((c8 / 2) * (m : ℝ)))) :=
            h1.trans (mul_le_mul_of_nonneg_right hcard_le (mul_nonneg hC8 (Real.exp_pos _).le))
        _ = (C8 / 2) * ((m : ℝ) * Real.exp (-((c8 / 4) * (m : ℝ)))) *
              Real.exp (-((c8 / 4) * (m : ℝ))) := by rw [hsplit_exp]; ring
        _ ≤ (C8 / 2) * (4 / c8) * Real.exp (-((c8 / 4) * (m : ℝ))) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hme (by positivity))
              (Real.exp_pos _).le
        _ = (2 * C8 / c8) * Real.exp (-((c8 / 4) * (m : ℝ))) := by ring
    -- Part C: `∑ k ∈ Ico D.bIdx Γ.length, ‖ℓfn k‖ ≤ C8 * exp(-c8 * m) * (α_y + Cown)`!
    have hC : ∑ k ∈ Ico D.bIdx Γ.length, ‖ℓfn k‖ ≤
        C8 * Real.exp (-(c8 * m)) * (alphaArm H X par δ W D.y D.y' + Cown) := by
      let fC : ℕ → V := fun k => if hk : k + 1 < (opVerts i Γ).length then (opVerts i Γ)[k + 1]'hk else j
      have hfC_inj : Set.InjOn fC ((Ico D.bIdx Γ.length : Finset ℕ) : Set ℕ) := by
        intro k₁ h1 k₂ h2 heq
        have hk1 : k₁ + 1 < (opVerts i Γ).length := by have := (mem_Ico.1 h1).2; omega
        have hk2 : k₂ + 1 < (opVerts i Γ).length := by have := (mem_Ico.1 h2).2; omega
        dsimp only [fC] at heq; rw [dif_pos hk1, dif_pos hk2] at heq
        have := (List.nodup_iff_injective_getElem.1 hnd)
          (a₁ := ⟨k₁ + 1, hk1⟩) (a₂ := ⟨k₂ + 1, hk2⟩) heq
        simp only [Fin.mk.injEq] at this; omega
      have hfC_sub : (Ico D.bIdx Γ.length).image fC ⊆ armSet H X par D.y := by
        intro v hv
        obtain ⟨k, hk_mem, rfl⟩ := mem_image.1 hv
        obtain ⟨hlo, hhi⟩ := mem_Ico.1 hk_mem
        rw [← pv_multi_fdArm_toFinset, List.mem_toFinset, ← hfin]
        have hkt : k - D.bIdx < ((opVerts i Γ).drop (D.bIdx + 1)).length := by simp [hVlen]; omega
        have heq : ((opVerts i Γ).drop (D.bIdx + 1))[k - D.bIdx]'hkt = fC k := by
          simp only [fC, dif_pos (show k + 1 < (opVerts i Γ).length by omega), List.getElem_drop]
          congr 1; omega
        rw [← heq]; exact List.getElem_mem hkt
      have h1 : ∑ k ∈ Ico D.bIdx Γ.length, ‖ℓfn k‖ ≤
          C8 * Real.exp (-(c8 * m)) * ∑ k ∈ Ico D.bIdx Γ.length, expDistWt H δ (fC k) W := by
        rw [mul_sum]
        refine sum_le_sum fun k hk => ?_
        obtain ⟨hlo, hhi⟩ := mem_Ico.1 hk
        have hsp := (hℓfn_spec k hhi).2
        rw [if_pos (Or.inr hlo)] at hsp
        simpa [fC, show k + 1 < (opVerts i Γ).length by omega] using hsp
      have h2 : ∑ k ∈ Ico D.bIdx Γ.length, expDistWt H δ (fC k) W ≤
          alphaArm H X par δ W D.y D.y' + Cown := by
        calc ∑ k ∈ Ico D.bIdx Γ.length, expDistWt H δ (fC k) W
            = ∑ v ∈ (Ico D.bIdx Γ.length).image fC, expDistWt H δ v W :=
              (Finset.sum_image (f := fun v => expDistWt H δ v W)
                (fun k₁ h1 k₂ h2 heq => hfC_inj h1 h2 heq)).symm
          _ ≤ ∑ v ∈ armSet H X par D.y, expDistWt H δ v W :=
              sum_le_sum_of_subset_of_nonneg hfC_sub fun v _ _ => SCArms.expDistWt_nonneg H δ v W
          _ ≤ alphaArm H X par δ W D.y D.y' + Cown :=
              pv_multi_arm_own_chord_sum hpar hδ (mem_filter.1 hch_y).2 W
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (mul_nonneg hC8 (Real.exp_pos _).le))
    -- Combine Parts A, B, C!
    have hexp_le : Real.exp (-(c8 * (m : ℝ))) ≤ Real.exp (-((c8 / 4) * (m : ℝ))) :=
      Real.exp_le_exp.2 (by have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _; nlinarith)
    have hCown0 : 0 ≤ Cown := by
      have : Real.exp (-δ) < 1 := Real.exp_lt_one_iff.2 (by linarith)
      exact div_nonneg (Real.exp_pos _).le (by linarith)
    have hS0 : 0 ≤ alphaArm H X par δ W D.x D.x' + alphaArm H X par δ W D.y D.y' + 2 * Cown := by
      have := SCArms.alphaArm_nonneg H X par δ W D.x D.x'
      have := SCArms.alphaArm_nonneg H X par δ W D.y D.y'
      linarith
    have hAC : C8 * Real.exp (-(c8 * (m : ℝ))) *
          (alphaArm H X par δ W D.x D.x' + alphaArm H X par δ W D.y D.y' + 2 * Cown) ≤
        C8 * Real.exp (-((c8 / 4) * (m : ℝ))) *
          (alphaArm H X par δ W D.x D.x' + alphaArm H X par δ W D.y D.y' + 2 * Cown) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_le hC8) hS0
    have hsum_eq : C8 * Real.exp (-((c8 / 4) * (m : ℝ))) *
          (alphaArm H X par δ W D.x D.x' + alphaArm H X par δ W D.y D.y' + 2 * Cown) +
        (2 * C8 / c8) * Real.exp (-((c8 / 4) * (m : ℝ))) =
        Real.exp (-((c8 / 4) * (m : ℝ))) *
          (K0 + C8 * (alphaArm H X par δ W D.x D.x' + alphaArm H X par δ W D.y D.y')) := by
      simp only [K0]; ring
    linarith [htri, hsplit, hA, hB, hC, hAC, hsum_eq]
  -- Finish via `pv_multi_norm_exp_sub_one_le`!
  set S : ℝ := alphaArm H X par δ W D.x D.x' + alphaArm H X par δ W D.y D.y'
  have hS0 : 0 ≤ S := add_nonneg (SCArms.alphaArm_nonneg H X par δ W D.x D.x')
    (SCArms.alphaArm_nonneg H X par δ W D.y D.y')
  have hCown0 : 0 ≤ Cown := by
    have : Real.exp (-δ) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    exact div_nonneg (Real.exp_pos _).le (by linarith)
  have hK0_nn : 0 ≤ K0 := mul_nonneg hC8 (by positivity)
  have hexp_le1 : Real.exp (-((c8 / 4) * (m : ℝ))) ≤ 1 :=
    Real.exp_le_one_iff.2 (by have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _; nlinarith)
  have hZ_no_m : ‖Zsum‖ ≤ K0 + C8 * S := by
    calc ‖Zsum‖ ≤ Real.exp (-((c8 / 4) * (m : ℝ))) * (K0 + C8 * S) := hZsum_bd
      _ ≤ 1 * (K0 + C8 * S) := mul_le_mul_of_nonneg_right hexp_le1 (by nlinarith)
      _ = K0 + C8 * S := one_mul _
  have hlin_exp : K0 + C8 * S ≤ (K0 + C8) * Real.exp S := by
    have h1 : K0 + C8 * S ≤ (K0 + C8) * (1 + S) := by nlinarith
    have h2 : 1 + S ≤ Real.exp S := by linarith [Real.add_one_le_exp S]
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (by linarith))
  calc ‖Complex.exp Zsum - 1‖
      ≤ 2 * ‖Zsum‖ * Real.exp ‖Zsum‖ := pv_multi_norm_exp_sub_one_le Zsum
    _ ≤ 2 * (Real.exp (-((c8 / 4) * (m : ℝ))) * ((K0 + C8) * Real.exp S)) *
          Real.exp (K0 + C8 * S) := by
        refine mul_le_mul
          (mul_le_mul_of_nonneg_left
            (hZsum_bd.trans (mul_le_mul_of_nonneg_left hlin_exp (Real.exp_pos _).le)) (by norm_num))
          (Real.exp_le_exp.2 hZ_no_m) (Real.exp_pos _).le (by positivity)
    _ = 2 * (K0 + C8) * Real.exp K0 * Real.exp (-((c8 / 4) * (m : ℝ))) *
          Real.exp ((C8 + 1) * S) := by
        rw [Real.exp_add K0 (C8 * S), show (C8 + 1) * S = C8 * S + S by ring,
          Real.exp_add (C8 * S) S]
        ring

/-- Uniform upper bound `cRef d r ^ 2 ≤ (d + 1)^2 / d^2` for `r ∈ [0, 1]`. -/
private lemma pv_multi_cRef_sq_le {d : ℕ} (hd : 2 ≤ d) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    cRef d r ^ 2 ≤ ((d : ℝ) + 1) ^ 2 / (d : ℝ) ^ 2 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hb0 : 0 ≤ bRef d r := div_nonneg (by linarith) hd_pos.le
  have hb_le : bRef d r ≤ 1 / (d : ℝ) := div_le_div_of_nonneg_right (by linarith) hd_pos.le
  have hb1 : bRef d r ≤ 1 := hb_le.trans (by rw [div_le_one hd_pos]; exact_mod_cast (by omega : 1 ≤ d))
  have hvarb0 : 0 ≤ varB (bRef d r) := mul_nonneg hb0 (by linarith)
  have hvarb_le : varB (bRef d r) ≤ 1 / (d : ℝ) := by
    unfold varB
    calc bRef d r * (1 - bRef d r) ≤ bRef d r * 1 := mul_le_mul_of_nonneg_left (by linarith) hb0
      _ = bRef d r := mul_one _
      _ ≤ 1 / (d : ℝ) := hb_le
  have hvp0 : varB (pZero d) = (d : ℝ) / ((d : ℝ) + 1) ^ 2 := by
    unfold varB pZero; field_simp; ring
  have hvp_pos : 0 < varB (pZero d) := by rw [hvp0]; positivity
  unfold cRef
  rw [Real.sq_sqrt (div_nonneg hvarb0 hvp_pos.le)]
  calc varB (bRef d r) / varB (pZero d)
      ≤ (1 / (d : ℝ)) / ((d : ℝ) / ((d : ℝ) + 1) ^ 2) := by
        rw [hvp0]; exact div_le_div_of_nonneg_right hvarb_le (by positivity)
    _ = ((d : ℝ) + 1) ^ 2 / (d : ℝ) ^ 2 := by field_simp

/-- The endpoint vector `h_t(x) = g_x * exp(Ctot * α_x)` supported on usable `t`-crowded chord
endpoints (`sparse.md:179`). -/
private def pv_multi_ht (H : SimpleGraph V) [DecidableRel H.Adj] (X : Finset V)
    (par : V → Option V) (bu : V → ℝ) (J Y' : Finset V) (δ Ctot : ℝ) (t : ℕ) (x : V) : ℝ :=
  open Classical in
  if h : ∃ x' : V, (x, x') ∈ chordPairs H X par ∧ Usable H X par J Y' (x, x') ∧
      Crowded H X par t s(x, x') then
    gArm H X par (hcOcc H bu J) x *
      Real.exp (Ctot * alphaArm H X par δ (wStar H X par J) x h.choose)
  else 0

private lemma pv_multi_ht_nonneg (H : SimpleGraph V) [DecidableRel H.Adj] (X : Finset V)
    (par : V → Option V) (bu : V → ℝ) (J Y' : Finset V) (δ Ctot : ℝ) (t : ℕ) (x : V) :
    0 ≤ pv_multi_ht H X par bu J Y' δ Ctot t x := by
  classical
  unfold pv_multi_ht
  split_ifs
  · exact mul_nonneg (prod_nonneg fun _ _ => Real.sqrt_nonneg _) (Real.exp_pos _).le
  · exact le_rfl

private lemma pv_multi_ht_eq {H : SimpleGraph V} [DecidableRel H.Adj] {X : Finset V}
    {par : V → Option V} {L : ℕ} {bu : V → ℝ} {J Y' : Finset V}
    (hJ_notD : ∀ v ∈ J, v ∉ crowdSet H X par L) {δ Ctot : ℝ} {t : ℕ} {x x' : V}
    (hch : (x, x') ∈ chordPairs H X par) (hus : Usable H X par J Y' (x, x'))
    (hcr : Crowded H X par t s(x, x')) :
    pv_multi_ht H X par bu J Y' δ Ctot t x =
      gArm H X par (hcOcc H bu J) x *
        Real.exp (Ctot * alphaArm H X par δ (wStar H X par J) x x') := by
  classical
  unfold pv_multi_ht
  have hex : ∃ z : V, (x, z) ∈ chordPairs H X par ∧ Usable H X par J Y' (x, z) ∧
      Crowded H X par t s(x, z) := ⟨x', hch, hus, hcr⟩
  rw [dif_pos hex]
  have hspec := hex.choose_spec
  have heq_e : s(x, x') = s(x, hex.choose) :=
    pv_multi_unique_chord (hJ_notD x hus.1) (mem_filter.1 hch).2 (mem_filter.1 hspec.1).2
      (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)
  have hne : x ≠ x' := H.ne_of_adj ((SimpleGraph.mem_edgeSet H).1 (mem_filter.1 (mem_filter.1 hch).2).2.1)
  have hx'eq : hex.choose = x' := by
    rcases Sym2.eq_iff.1 heq_e with ⟨_, h2⟩ | ⟨_, h2⟩
    · exact h2.symm
    · exact absurd h2.symm hne
  rw [hx'eq]

/-- Squared `L^2` norm bound `‖h_t‖₂² ≤ s9Lhs + (2(d+1)²/d²) * crowdW t` (`sparse.md:179`). -/
private lemma pv_multi_ht_norm_sq {d : ℕ} (hd : 2 ≤ d) {a : ℝ} (ha : 0 < a)
    {H : SimpleGraph V} [DecidableRel H.Adj] {X Y' Y : Finset V} {par : V → Option V}
    {L : ℕ} {u : V → ℝ} (hadm : LabelsAdm a X Y' Y u) {ω : Finset V}
    {A δ Ctot : ℝ} (hA : 2 * Ctot ≤ A) (hA0 : 0 ≤ A) (t : ℕ) :
    let J := jSet H (extAct d X u) (crowdSet H X par L) ω
    ∑ x : V, pv_multi_ht H X par (extAct d X u) J Y' δ Ctot t x ^ 2 ≤
      s9Lhs H X d par u Y' Y (crowdSet H X par L) A δ ω +
        (2 * ((d : ℝ) + 1) ^ 2 / (d : ℝ) ^ 2) * crowdW H X d par t := by
  classical
  dsimp only
  set J := jSet H (extAct d X u) (crowdSet H X par L) ω
  set bu := extAct d X u
  set W := wStar H X par J
  set St : Finset V := univ.filter (fun x : V =>
    ∃ x' : V, (x, x') ∈ chordPairs H X par ∧ Usable H X par J Y' (x, x') ∧
      Crowded H X par t s(x, x'))
  set Tt : Finset (V × V) := (chordPairs H X par).filter
    (fun xy => Usable H X par J Y' xy ∧ Crowded H X par t s(xy.1, xy.2))
  let pairOf : V → V × V := fun x =>
    if h : ∃ x' : V, (x, x') ∈ chordPairs H X par ∧ Usable H X par J Y' (x, x') ∧
        Crowded H X par t s(x, x') then (x, h.choose) else (x, x)
  have hpair_inj : Set.InjOn pairOf (St : Set V) := by
    intro x₁ h1 x₂ h2 heq
    have hp1 : (pairOf x₁).1 = x₁ := by simp only [pairOf]; split_ifs <;> rfl
    have hp2 : (pairOf x₂).1 = x₂ := by simp only [pairOf]; split_ifs <;> rfl
    rw [← hp1, ← hp2, heq]
  have hpair_sub : St.image pairOf ⊆ Tt := by
    intro xy hxy
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hxy
    have hex := (mem_filter.1 hx).2
    simp only [pairOf, dif_pos hex]
    exact mem_filter.2 ⟨hex.choose_spec.1, hex.choose_spec.2.1, hex.choose_spec.2.2⟩
  have hsum_St : ∑ x : V, pv_multi_ht H X par bu J Y' δ Ctot t x ^ 2 =
      ∑ x ∈ St, pv_multi_ht H X par bu J Y' δ Ctot t x ^ 2 := by
    rw [← sum_subset (subset_univ St)]
    intro x _ hx
    have hnot : ¬ ∃ x' : V, (x, x') ∈ chordPairs H X par ∧ Usable H X par J Y' (x, x') ∧
        Crowded H X par t s(x, x') := fun h => hx (mem_filter.2 ⟨mem_univ _, h⟩)
    simp [pv_multi_ht, hnot]
  have hstep1 : ∑ x ∈ St, pv_multi_ht H X par bu J Y' δ Ctot t x ^ 2 ≤
      ∑ xy ∈ Tt, gArm H X par (hcOcc H bu J) xy.1 ^ 2 *
        Real.exp (2 * Ctot * alphaArm H X par δ W xy.1 xy.2) := by
    have heq : ∑ x ∈ St, pv_multi_ht H X par bu J Y' δ Ctot t x ^ 2 =
        ∑ x ∈ St, gArm H X par (hcOcc H bu J) (pairOf x).1 ^ 2 *
          Real.exp (2 * Ctot * alphaArm H X par δ W (pairOf x).1 (pairOf x).2) :=
      sum_congr rfl fun x hx => by
        have hex := (mem_filter.1 hx).2
        simp only [pv_multi_ht, pairOf, dif_pos hex, mul_pow, ← Real.exp_nat_mul]
        congr 2; push_cast; ring
    rw [heq, ← Finset.sum_image (f := fun xy : V × V =>
      gArm H X par (hcOcc H bu J) xy.1 ^ 2 *
        Real.exp (2 * Ctot * alphaArm H X par δ W xy.1 xy.2))
      (fun a ha b hb hab => hpair_inj ha hb hab)]
    exact sum_le_sum_of_subset_of_nonneg hpair_sub fun _ _ _ =>
      mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  -- Pointwise bound on `Tt`: `g_x² exp(2 Ctot α) ≤ s9Term + ((d+1)²/d²) * d^{-2 edgeDepth}`!
  have hpt : ∀ xy ∈ Tt,
      gArm H X par (hcOcc H bu J) xy.1 ^ 2 *
        Real.exp (2 * Ctot * alphaArm H X par δ W xy.1 xy.2) ≤
      s9Term H X d par u (hcOcc H bu J) W A δ xy +
        (((d : ℝ) + 1) ^ 2 / (d : ℝ) ^ 2) * ((d : ℝ)⁻¹) ^ (2 * edgeDepth H X s(xy.1, xy.2)) := by
    intro xy hxy
    obtain ⟨_, hus, _⟩ := mem_filter.1 hxy
    have hα0 : 0 ≤ alphaArm H X par δ W xy.1 xy.2 := SCArms.alphaArm_nonneg H X par δ W xy.1 xy.2
    have hexp_le : Real.exp (2 * Ctot * alphaArm H X par δ W xy.1 xy.2) ≤
        Real.exp (A * alphaArm H X par δ W xy.1 xy.2) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hA hα0)
    have h1 : gArm H X par (hcOcc H bu J) xy.1 ^ 2 *
          Real.exp (2 * Ctot * alphaArm H X par δ W xy.1 xy.2) ≤
        gArm H X par (hcOcc H bu J) xy.1 ^ 2 +
          gArm H X par (hcOcc H bu J) xy.1 ^ 2 *
            (Real.exp (A * alphaArm H X par δ W xy.1 xy.2) - 1) := by
      have := mul_le_mul_of_nonneg_left hexp_le (sq_nonneg (gArm H X par (hcOcc H bu J) xy.1))
      linarith
    have h2 : gArm H X par (hcOcc H bu J) xy.1 ^ 2 ≤
        |gArm H X par (hcOcc H bu J) xy.1 ^ 2 -
          cRef d (u (treeRoot H X par xy.1)) ^ 2 * ((d : ℝ)⁻¹) ^ (2 * depth H X xy.1)| +
        cRef d (u (treeRoot H X par xy.1)) ^ 2 * ((d : ℝ)⁻¹) ^ (2 * depth H X xy.1) := by
      linarith [le_abs_self (gArm H X par (hcOcc H bu J) xy.1 ^ 2 -
        cRef d (u (treeRoot H X par xy.1)) ^ 2 * ((d : ℝ)⁻¹) ^ (2 * depth H X xy.1))]
    have hu_mem := hadm.1 _ hus.2.2.2
    have hc_le : cRef d (u (treeRoot H X par xy.1)) ^ 2 ≤ ((d : ℝ) + 1) ^ 2 / (d : ℝ) ^ 2 :=
      pv_multi_cRef_sq_le hd hu_mem.1 (by linarith)
    have hdi0 : 0 ≤ (d : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg _)
    have hdi1 : (d : ℝ)⁻¹ ≤ 1 := by
      rw [inv_le_one₀ (by exact_mod_cast (by omega : 0 < d))]; exact_mod_cast (by omega : 1 ≤ d)
    have hed_le : edgeDepth H X s(xy.1, xy.2) ≤ depth H X xy.1 := Nat.min_le_left _ _
    have hpow_le : ((d : ℝ)⁻¹) ^ (2 * depth H X xy.1) ≤
        ((d : ℝ)⁻¹) ^ (2 * edgeDepth H X s(xy.1, xy.2)) :=
      pow_le_pow_of_le_one hdi0 hdi1 (by omega)
    have h3 : cRef d (u (treeRoot H X par xy.1)) ^ 2 * ((d : ℝ)⁻¹) ^ (2 * depth H X xy.1) ≤
        (((d : ℝ) + 1) ^ 2 / (d : ℝ) ^ 2) * ((d : ℝ)⁻¹) ^ (2 * edgeDepth H X s(xy.1, xy.2)) :=
      mul_le_mul hc_le hpow_le (pow_nonneg hdi0 _) (by positivity)
    have hterm3 : 0 ≤ ((d : ℝ)⁻¹) ^ (2 * depth H X xy.1) *
        (|hcOcc H bu J xy.1 - pZero d| +
          |hcOcc H bu J (treeRoot H X par xy.1) - bRef d (u (treeRoot H X par xy.1))|) :=
      mul_nonneg (pow_nonneg hdi0 _) (add_nonneg (abs_nonneg _) (abs_nonneg _))
    unfold s9Term
    linarith
  have hs9_nn : ∀ xy : V × V, 0 ≤ s9Term H X d par u (hcOcc H bu J) W A δ xy := fun xy => by
    unfold s9Term
    have h1 : 0 ≤ A * alphaArm H X par δ W xy.1 xy.2 :=
      mul_nonneg hA0 (SCArms.alphaArm_nonneg H X par δ W xy.1 xy.2)
    have h2 : 0 ≤ Real.exp (A * alphaArm H X par δ W xy.1 xy.2) - 1 := by
      linarith [Real.one_le_exp h1]
    have h3 : 0 ≤ gArm H X par (hcOcc H bu J) xy.1 ^ 2 *
        (Real.exp (A * alphaArm H X par δ W xy.1 xy.2) - 1) := mul_nonneg (sq_nonneg _) h2
    have h4 : 0 ≤ ((d : ℝ)⁻¹) ^ (2 * depth H X xy.1) *
        (|hcOcc H bu J xy.1 - pZero d| +
          |hcOcc H bu J (treeRoot H X par xy.1) - bRef d (u (treeRoot H X par xy.1))|) :=
      mul_nonneg (pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) _)
        (add_nonneg (abs_nonneg _) (abs_nonneg _))
    linarith [abs_nonneg (gArm H X par (hcOcc H bu J) xy.1 ^ 2 -
      cRef d (u (treeRoot H X par xy.1)) ^ 2 * ((d : ℝ)⁻¹) ^ (2 * depth H X xy.1))]
  have hsum_s9 : ∑ xy ∈ Tt, s9Term H X d par u (hcOcc H bu J) W A δ xy ≤
      s9Lhs H X d par u Y' Y (crowdSet H X par L) A δ ω := by
    unfold s9Lhs
    have hsub : Tt ⊆ (chordPairs H X par).filter (Usable H X par J Y') := fun xy hxy =>
      mem_filter.2 ⟨(mem_filter.1 hxy).1, (mem_filter.1 hxy).2.1⟩
    have hpart1 : ∑ xy ∈ Tt, s9Term H X d par u (hcOcc H bu J) W A δ xy ≤
        ∑ xy ∈ (chordPairs H X par).filter (Usable H X par J Y'),
          s9Term H X d par u (hcOcc H bu J) W A δ xy :=
      sum_le_sum_of_subset_of_nonneg hsub fun xy _ _ => hs9_nn xy
    have hpart2 : 0 ≤ ∑ xy ∈ (chordPairs H X par).filter
        (fun xy => ¬ Usable H X par J Y' xy ∧ treeRoot H X par xy.1 ∉ Y \ Y'),
        ((d : ℝ)⁻¹) ^ (2 * depth H X xy.1) :=
      sum_nonneg fun _ _ => pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) _
    have hcongr : ∑ xy ∈ (chordPairs H X par).filter (Usable H X par J Y'),
          s9Term H X d par u (hcOcc H bu J) W A δ xy =
        ∑ xy ∈ (chordPairs H X par).filter
            (Usable H X par (jSet H (extAct d X u) (crowdSet H X par L) ω) Y'),
          s9Term H X d par u (hcOcc H (extAct d X u) (jSet H (extAct d X u) (crowdSet H X par L) ω))
            (wStar H X par (jSet H (extAct d X u) (crowdSet H X par L) ω)) A δ xy :=
      Finset.sum_congr (by ext; simp [J]) fun _ _ => rfl
    linarith
  have hsum_cr : ∑ xy ∈ Tt, (((d : ℝ) + 1) ^ 2 / (d : ℝ) ^ 2) *
        ((d : ℝ)⁻¹) ^ (2 * edgeDepth H X s(xy.1, xy.2)) ≤
      (2 * ((d : ℝ) + 1) ^ 2 / (d : ℝ) ^ 2) * crowdW H X d par t := by
    rw [← mul_sum]
    have hφ : ∑ xy ∈ Tt, ((d : ℝ)⁻¹) ^ (2 * edgeDepth H X s(xy.1, xy.2)) ≤
        2 * crowdW H X d par t := by
      have h1 : ∑ xy ∈ Tt, ((d : ℝ)⁻¹) ^ (2 * edgeDepth H X s(xy.1, xy.2)) =
          ∑ xy ∈ Tt, if Crowded H X par t s(xy.1, xy.2) then
            ((d : ℝ)⁻¹) ^ (2 * edgeDepth H X s(xy.1, xy.2)) else 0 :=
        sum_congr rfl fun xy hxy => (if_pos (mem_filter.1 hxy).2.2).symm
      rw [h1]
      calc ∑ xy ∈ Tt, (if Crowded H X par t s(xy.1, xy.2) then
              ((d : ℝ)⁻¹) ^ (2 * edgeDepth H X s(xy.1, xy.2)) else 0)
          ≤ ∑ xy ∈ chordPairs H X par, (if Crowded H X par t s(xy.1, xy.2) then
              ((d : ℝ)⁻¹) ^ (2 * edgeDepth H X s(xy.1, xy.2)) else 0) :=
            sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by
              split_ifs <;> positivity
        _ ≤ 2 * crowdW H X d par t :=
            SCArms.N.a7_unus_pairs_le_two H X par
              (fun e => if Crowded H X par t e then ((d : ℝ)⁻¹) ^ (2 * edgeDepth H X e) else 0)
              (fun _ => by split_ifs <;> positivity)
    calc (((d : ℝ) + 1) ^ 2 / (d : ℝ) ^ 2) *
            ∑ xy ∈ Tt, ((d : ℝ)⁻¹) ^ (2 * edgeDepth H X s(xy.1, xy.2))
        ≤ (((d : ℝ) + 1) ^ 2 / (d : ℝ) ^ 2) * (2 * crowdW H X d par t) :=
          mul_le_mul_of_nonneg_left hφ (by positivity)
      _ = (2 * ((d : ℝ) + 1) ^ 2 / (d : ℝ) ^ 2) * crowdW H X d par t := by ring
  calc ∑ x : V, pv_multi_ht H X par bu J Y' δ Ctot t x ^ 2
      = ∑ x ∈ St, pv_multi_ht H X par bu J Y' δ Ctot t x ^ 2 := hsum_St
    _ ≤ ∑ xy ∈ Tt, gArm H X par (hcOcc H bu J) xy.1 ^ 2 *
          Real.exp (2 * Ctot * alphaArm H X par δ W xy.1 xy.2) := hstep1
    _ ≤ ∑ xy ∈ Tt, (s9Term H X d par u (hcOcc H bu J) W A δ xy +
          (((d : ℝ) + 1) ^ 2 / (d : ℝ) ^ 2) * ((d : ℝ)⁻¹) ^ (2 * edgeDepth H X s(xy.1, xy.2))) :=
        sum_le_sum hpt
    _ = (∑ xy ∈ Tt, s9Term H X d par u (hcOcc H bu J) W A δ xy) +
          (∑ xy ∈ Tt, (((d : ℝ) + 1) ^ 2 / (d : ℝ) ^ 2) *
            ((d : ℝ)⁻¹) ^ (2 * edgeDepth H X s(xy.1, xy.2))) := sum_add_distrib
    _ ≤ s9Lhs H X d par u Y' Y (crowdSet H X par L) A δ ω +
          (2 * ((d : ℝ) + 1) ^ 2 / (d : ℝ) ^ 2) * crowdW H X d par t :=
        add_le_add hsum_s9 hsum_cr

private lemma pv_multi_Mt_nonneg {H : SimpleGraph V} [DecidableRel H.Adj]
    {X : Finset V} {par : V → Option V} {b : V → ℝ} (hb0 : ∀ v, 0 ≤ b v)
    (ord : Finset V → V → List V) (J : Finset V) (t : ℕ) (x y : V) :
    0 ≤ pv_multi_Mt H X par b ord J t x y := by
  classical
  unfold pv_multi_Mt
  cases pv_multi_walkOrd ord J (treeRoot H X par x)
      ((SCForest.N.fdArm par (depth H X x) x).reverse.tail) with
  | none => exact le_rfl
  | some p =>
    dsimp only
    split_ifs
    · exact sum_nonneg fun γ _ => List.prod_nonneg fun r hr => by
        obtain ⟨q, _, rfl⟩ := List.mem_map.1 hr
        unfold SCGen.occf
        exact div_nonneg (sum_nonneg fun I _ => prod_nonneg fun v _ => hb0 v)
          (lt_of_lt_of_le one_pos (SCGen.one_le_Zf hb0 q.1)).le
    · exact le_rfl

private lemma pv_multi_list_sum_sub_eq {α : Type*} [DecidableEq α]
    (L : List α) (hnd : L.Nodup) (c₁ c₂ : ℂ) (f₁ f₂ : α → ℂ) :
    c₁ * (L.map f₁).sum - c₂ * (L.map f₂).sum =
      ∑ x ∈ L.toFinset, (c₁ * f₁ x - c₂ * f₂ x) := by
  induction L with
  | nil => simp
  | cons a rest ih =>
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, List.toFinset_cons,
      Finset.sum_insert (by simpa using hnd.1), ← ih hnd.2]
    ring

end pv_multi_final

/-- **[PV-MULTI] proved from [S8-DECAY], [ZF-NEAR], [ROOT-PATHS], [S7-NB]** (`SCSparseDefsPlan.lean:183`,
`SCSparseSubNodes.lean:51`; `proof/sparse.md` §§4–5, `proof/chain.md` (R1)). -/
theorem pv_multi_proof {d : ℕ} (hd : 2 ≤ d)
    (H_s8_decay : S8Stmt d)
    (H_zf_near : ZFStmt d)
    (H_root_paths : RPCStmt d)
    (H_s7_nb : S7Stmt d) :
    PVMultiStmt d := by
  let _ := H_zf_near
  let _ := H_root_paths
  intro a ha
  obtain ⟨L08, hL08⟩ := H_s8_decay a ha
  obtain ⟨τ8, c8, C8, hτ8, hc8, hC8, hs8⟩ := hL08 L08 le_rfl
  obtain ⟨L14, cstar, C14, hcstar, hC14, hs14⟩ := pv_multi_s14 hd H_s7_nb
  obtain ⟨δ0_11, hδ0_11, L72, C11, hC11, hs11⟩ := pv_multi_s11 hd H_s7_nb ha
  set Ctot : ℝ := C11 + C8 + 1
  have hCtot : 0 < Ctot := by simp only [Ctot]; linarith
  set A₀ : ℝ := 2 * Ctot
  set δ₀ : ℝ := min δ0_11 c8
  refine ⟨A₀, δ₀, by positivity, lt_min hδ0_11 hc8, ?_⟩
  intro A δ hA hδ hδle
  have hδ11 : δ ≤ δ0_11 := hδle.trans (min_le_left _ _)
  have hδc8 : δ ≤ c8 := hδle.trans (min_le_right _ _)
  have hA0 : 0 ≤ A := le_trans (by positivity : (0 : ℝ) ≤ A₀) hA
  set κ : ℝ := cstar / 4
  have hκ : 0 < κ := by positivity
  obtain ⟨Csp, hCsp, Lsp, hsp⟩ := pv_multi_middle_spacing (d := d) hδ
    (show 0 < cstar / (8 * (C11 + 1)) by positivity)
  set Kseg : ℝ := max 1 C8 * Real.exp (2 * C8 / (1 - Real.exp (-c8)))
  have hKseg1 : 1 ≤ Kseg := by
    have h1 : (1 : ℝ) ≤ max 1 C8 := le_max_left 1 C8
    have h2 : 1 - Real.exp (-c8) > 0 := by linarith [Real.exp_lt_one_iff.2 (show -c8 < 0 by linarith)]
    have h3 : 1 ≤ Real.exp (2 * C8 / (1 - Real.exp (-c8))) :=
      Real.one_le_exp (div_nonneg (by positivity) h2.le)
    nlinarith
  have hlogK0 : 0 ≤ Real.log Kseg := Real.log_nonneg hKseg1
  set L₀ : ℕ := max (max (max L08 L72) (max L14 Lsp))
    (max ⌈8 * C11 / cstar⌉₊ ⌈4 * Real.log Kseg / cstar⌉₊)
  refine ⟨κ, hκ, L₀, ?_⟩
  intro L hL
  have hL08' : L08 ≤ L := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hL
  have hL72' : L72 ≤ L := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hL
  have hL14' : L14 ≤ L := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hL
  have hLsp' : Lsp ≤ L := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hL
  have hL_C11 : C11 / ((L : ℝ) + 2) ≤ cstar / 8 := by
    have h1 : ⌈8 * C11 / cstar⌉₊ ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL
    have h2 : 8 * C11 / cstar ≤ (L : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast h1)
    rw [div_le_iff₀ hcstar] at h2
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (L : ℝ) + 2)]
    linarith
  have hL_Kseg : Real.log Kseg / ((L : ℝ) + 2) ≤ cstar / 4 := by
    have h1 : ⌈4 * Real.log Kseg / cstar⌉₊ ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL
    have h2 : 4 * Real.log Kseg / cstar ≤ (L : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast h1)
    rw [div_le_iff₀ hcstar] at h2
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (L : ℝ) + 2)]
    linarith
  set τ : ℝ := τ8
  set c : ℝ := min (c8 / 4) (cstar / 8)
  have hc : 0 < c := lt_min (by positivity) (by positivity)
  set Cown : ℝ := Real.exp δ / (1 - Real.exp (-δ))
  have hCown0 : 0 ≤ Cown := by
    have : Real.exp (-δ) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    exact div_nonneg (Real.exp_pos _).le (by linarith)
  set K0 : ℝ := C8 * (2 * Cown + 2 / c8)
  have hK0_nn : 0 ≤ K0 := mul_nonneg hC8 (by positivity)
  set Csm : ℝ := 2 * (K0 + C8) * Real.exp K0
  have hCsm0 : 0 ≤ Csm := by positivity
  set Carm : ℝ := (1 / Real.sqrt (pv_multi_pmin d a * (1 - pv_multi_pbar d))) *
    Real.exp (C11 * (1 + 2 * Cown + Csp))
  have hCarm0 : 0 ≤ Carm := by
    have := pv_multi_pmin_pos hd ha
    have := (pv_multi_pbar_mem hd).2
    positivity
  set Creg : ℝ := max (1 + Real.exp C8 * Kseg ^ 2) Csm
  have hCreg0 : 0 ≤ Creg := le_trans hCsm0 (le_max_right _ _)
  set Cpath : ℝ := (1 / a + 1) ^ 2 * Creg * Carm
  have hCpath0 : 0 ≤ Cpath := mul_nonneg (mul_nonneg (sq_nonneg _) hCreg0) hCarm0
  set Cbud : ℝ := max (1 / (1 - Real.exp (-κ))) (2 * ((d : ℝ) + 1) ^ 2 / (d : ℝ) ^ 2)
  have hCbud0 : 0 ≤ Cbud := le_trans (by positivity) (le_max_right _ _)
  set C : ℝ := Cpath * C14 * Cbud
  refine ⟨τ, c, C, hτ8, hc, mul_nonneg (mul_nonneg hCpath0 hC14) hCbud0, ?_⟩
  intro V _ _ H _ X par hdeg hpar Y' Y hY'Y hYX hfar u hadm ω ord hord m hcf
  classical
  set J := jSet H (extAct d X u) (crowdSet H X par L) ω
  set bu := extAct d X u
  set W := wStar H X par J
  have hY'X : Y' ⊆ X := hY'Y.trans hYX
  have hbu_mem : ∀ v, 0 ≤ bu v ∧ bu v ≤ lamc d := SCArms.extAct_mem (X := X) hd ha hadm
  have hbu0 : ∀ v, 0 ≤ bu v := fun v => (hbu_mem v).1
  have hbu1 : ∀ v, bu v ≤ lamc d := fun v => (hbu_mem v).2
  have hJ_notD : ∀ v ∈ J, v ∉ crowdSet H X par L := fun v hv => (mem_filter.1 hv).2.1
  -- Any path `Γ ∈ opaths ord J i j` between distinct roots `i ≠ j ∈ Y'` with `nChords ≠ 1` has `2 ≤ nChords`.
  have hnch2 : ∀ {i j : V}, i ∈ Y' → j ∈ Y' → i ≠ j →
      ∀ {Γ : List (Finset V × V)}, Γ ∈ SCGen.opaths ord J i j → nChords H X par i Γ ≠ 1 →
      2 ≤ nChords H X par i Γ := by
    intro i j hiY' hjY' hij Γ hΓ hne1
    have hiJ : i ∈ J := pv_multi_jSet_mem_of_far hd ha hY'Y hYX hfar hadm hiY'
    obtain ⟨_, _, hch, hlast, _, _⟩ := pv_multi_opathsN_spec hord _ J i j Γ hiJ hΓ
    have hVlen : (opVerts i Γ).length = Γ.length + 1 := by simp [opVerts]
    by_contra hlt2
    have hnc0 : nChords H X par i Γ = 0 := by omega
    have hrooted : ∀ k (hk : k < (opVerts i Γ).length), Rooted H X (opVerts i Γ)[k] := by
      intro k hk
      induction k with
      | zero => exact ⟨i, hY'X hiY', Reachable.refl _⟩
      | succ k ih =>
        exact SCForest.N.fd_rooted_of_adj (ih (by omega))
          (List.isChain_iff_getElem.1 hch k (by omega)).symm
    have htr_const : ∀ k (hk : k < (opVerts i Γ).length),
        treeRoot H X par (opVerts i Γ)[k] = i := by
      intro k hk
      induction k with
      | zero =>
        change treeRoot H X par i = i
        unfold treeRoot; rw [SCForest.N.fd_depth_mem (hY'X hiY')]; rfl
      | succ k ih =>
        have hnotC : s((opVerts i Γ)[k]'(by omega), (opVerts i Γ)[k + 1]'(by omega)) ∉ chords H X par := by
          intro hc
          have hcard0 : ((range Γ.length).filter (fun r => ∃ hr : r < Γ.length,
              s((opVerts i Γ)[r]'(by omega), (opVerts i Γ)[r + 1]'(by omega)) ∈ chords H X par)).card = 0 := by
            rw [← pv_multi_nChords_eq_card]; exact hnc0
          have hmem : k ∈ (range Γ.length).filter (fun r => ∃ hr : r < Γ.length,
              s((opVerts i Γ)[r]'(by omega), (opVerts i Γ)[r + 1]'(by omega)) ∈ chords H X par) :=
            mem_filter.2 ⟨mem_range.2 (by omega), by omega, hc⟩
          exact absurd (card_pos.2 ⟨k, hmem⟩) (by omega)
        have hfe : IsForestEdge par s((opVerts i Γ)[k]'(by omega), (opVerts i Γ)[k + 1]'(by omega)) := by
          by_contra hnf
          apply hnotC
          refine mem_filter.2 ⟨mem_univ _,
            (SimpleGraph.mem_edgeSet H).2 (List.isChain_iff_getElem.1 hch k (by omega)), fun z hz => ?_, hnf⟩
          rcases Sym2.mem_iff.1 hz with rfl | rfl
          · exact hrooted k (by omega)
          · exact hrooted (k + 1) (by omega)
        rw [← pv_multi_forestEdge_treeRoot hpar hfe, ih (by omega)]
    have hlast_eq : (opVerts i Γ)[Γ.length]'(by omega) = j := by
      have h1 : (opVerts i Γ).getLast? = some ((opVerts i Γ)[Γ.length]'(by omega)) := by
        rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
        congr 2; omega
      rw [hlast] at h1; exact (Option.some.inj h1).symm
    have htrj := htr_const Γ.length (by omega)
    rw [hlast_eq] at htrj
    have htrj' : treeRoot H X par j = j := by
      unfold treeRoot; rw [SCForest.N.fd_depth_mem (hY'X hjY')]; rfl
    exact hij (htrj.symm.trans htrj')
  -- Deterministic (`y`-independent) decomposition and path weight for each multi-crossing path.
  let Lij : V → V → Finset (List (Finset V × V)) := fun i j =>
    ((SCGen.opaths ord J i j).filter (fun Γ => nChords H X par i Γ ≠ 1)).toFinset
  let decompOf : V → V → List (Finset V × V) → Option (MultiDecomp V) := fun i j Γ =>
    if h : i ∈ Y' ∧ j ∈ Y' ∧ i ≠ j ∧ Γ ∈ Lij i j then
      let hΓ := (List.mem_filter.1 (List.mem_toFinset.1 h.2.2.2)).1
      let hne1 : nChords H X par i Γ ≠ 1 := of_decide_eq_true
        (List.mem_filter.1 (List.mem_toFinset.1 h.2.2.2)).2
      some (pv_multi_opaths_decomp hpar hY'X hord h.1 h.2.1
        (pv_multi_jSet_mem_of_far hd ha hY'Y hYX hfar hadm h.1) hΓ
        (hnch2 h.1 h.2.1 h.2.2.1 hΓ hne1)).choose
    else none
  let pathWt : MultiDecomp V → ℝ := fun D =>
    Cpath * Real.exp (-(c * (m : ℝ))) * Real.exp ((cstar - κ) * (D.t : ℝ)) *
      pv_multi_ht H X par bu J Y' δ Ctot D.t D.x *
      pv_multi_ht H X par bu J Y' δ Ctot D.t D.y *
      (D.mid.map (fun q => SCGen.occf H bu q.1 q.2)).prod
  have hpathWt_nn : ∀ D : MultiDecomp V, 0 ≤ pathWt D := fun D => by
    refine mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCpath0 (Real.exp_pos _).le)
      (Real.exp_pos _).le) (pv_multi_ht_nonneg _ _ _ _ _ _ _ _ _ _))
      (pv_multi_ht_nonneg _ _ _ _ _ _ _ _ _ _)) ?_
    exact List.prod_nonneg fun r hr => by
      obtain ⟨q, _, rfl⟩ := List.mem_map.1 hr
      unfold SCGen.occf
      exact div_nonneg (sum_nonneg fun I _ => prod_nonneg fun v _ => hbu0 v)
        (lt_of_lt_of_le one_pos (SCGen.one_le_Zf hbu0 q.1)).le
  let Ev : V → V → ℝ := fun i j =>
    if i ∈ Y' ∧ j ∈ Y' ∧ i ≠ j then
      ∑ Γ ∈ Lij i j, match decompOf i j Γ with | some D => pathWt D | none => 0
    else 0
  refine ⟨Ev, ?_, ?_, ?_⟩
  -- (1) Nonnegativity of `Ev`:
  · intro i j
    simp only [Ev]
    split_ifs
    · exact sum_nonneg fun Γ _ => by
        cases decompOf i j Γ with
        | none => exact le_rfl
        | some D => exact hpathWt_nn D
    · exact le_rfl
  -- (2) Pointwise complex variation bound `‖covMulti(y) - covMulti(u)‖ ≤ Ev i j`:
  · intro i hiY' j hjY' hij y hyDom hyi hyj
    have hcond : i ∈ Y' ∧ j ∈ Y' ∧ i ≠ j := ⟨hiY', hjY', hij⟩
    have hiJ : i ∈ J := pv_multi_jSet_mem_of_far hd ha hY'Y hYX hfar hadm hiY'
    set Llist := (SCGen.opaths ord J i j).filter (fun Γ => nChords H X par i Γ ≠ 1)
    have hLnd : Llist.Nodup := (pv_multi_opathsN_nodup hord _ J i j).filter _
    have hcov_diff : covMulti H X d par (actLab X d u Y' y) ord J y i j -
        covMulti H X d par (actLab X d u Y' (cl u)) ord J (cl u) i j =
        (kappaC d (cl u i) * kappaC d (cl u j)) *
          ∑ Γ ∈ Lij i j,
            (SCGen.varf H (actLab X d u Y' y) J i * SCGen.opathW H (actLab X d u Y' y) Γ -
             SCGen.varf H (actLab X d u Y' (cl u)) J i * SCGen.opathW H (actLab X d u Y' (cl u)) Γ) := by
      unfold covMulti
      rw [hyi, hyj, mul_assoc (kappaC d (cl u i) * kappaC d (cl u j)),
        mul_assoc (kappaC d (cl u i) * kappaC d (cl u j)), ← mul_sub]
      congr 1
      exact pv_multi_list_sum_sub_eq Llist hLnd _ _ _ _
    have hkap_bd : ‖kappaC d (cl u i) * kappaC d (cl u j)‖ ≤ (1 / a + 1) ^ 2 := by
      rw [norm_mul, sq]
      exact mul_le_mul (pv_multi_kappaC_le hd ha (hadm.1 i hiY').1 (hadm.1 i hiY').2)
        (pv_multi_kappaC_le hd ha (hadm.1 j hjY').1 (hadm.1 j hjY').2) (norm_nonneg _) (by positivity)
    -- Per-path variation bound:
    have hΓ_bd : ∀ Γ ∈ Lij i j,
        (1 / a + 1) ^ 2 *
          ‖SCGen.varf H (actLab X d u Y' y) J i * SCGen.opathW H (actLab X d u Y' y) Γ -
           SCGen.varf H (actLab X d u Y' (cl u)) J i * SCGen.opathW H (actLab X d u Y' (cl u)) Γ‖ ≤
        match decompOf i j Γ with | some D => pathWt D | none => 0 := by
      intro Γ hΓ_mem
      have hhex : i ∈ Y' ∧ j ∈ Y' ∧ i ≠ j ∧ Γ ∈ Lij i j := ⟨hiY', hjY', hij, hΓ_mem⟩
      have hΓ : Γ ∈ SCGen.opaths ord J i j := (List.mem_filter.1 (List.mem_toFinset.1 hΓ_mem)).1
      have hne1 : nChords H X par i Γ ≠ 1 := of_decide_eq_true
        (List.mem_filter.1 (List.mem_toFinset.1 hΓ_mem)).2
      have h2 := hnch2 hiY' hjY' hij hΓ hne1
      set hexD := pv_multi_opaths_decomp hpar hY'X hord hiY' hjY' hiJ hΓ h2
      have hDspec := hexD.choose_spec
      set D := hexD.choose
      have hdecomp_eq : decompOf i j Γ = some D := by simp only [decompOf, dif_pos hhex]; rfl
      rw [hdecomp_eq]
      obtain ⟨hab, hblt, ht_eq, _, ht1, _, hnc_bd, hx_at, _, hy'_at, hy_at,
        hch_x, hus_x, hcr_x, hch_y, hus_y, hcr_y,
        hdx, htrx, hinit, hdy, htry, hfin, hmid, _, hinit_ch, hfin_ch⟩ := hDspec
      obtain ⟨_, hnd, hch, _, _, _⟩ := pv_multi_opathsN_spec hord _ J i j Γ hiJ hΓ
      have hVlen : (opVerts i Γ).length = Γ.length + 1 := by simp [opVerts]
      -- Reference path weight bound via `pv_multi_arm_prod_bound`!
      have hb_chord : s((opVerts i Γ)[D.bIdx]'(by simp [opVerts]; omega),
          (opVerts i Γ)[D.bIdx + 1]'(by simp [opVerts]; omega)) ∈ chords H X par := by
        have hy'eq : (opVerts i Γ)[D.bIdx]'(by simp [opVerts]; omega) = D.y' := by
          rw [List.getElem?_eq_getElem (by simp [opVerts]; omega)] at hy'_at
          exact Option.some.inj hy'_at
        have hyeq : (opVerts i Γ)[D.bIdx + 1]'(by simp [opVerts]; omega) = D.y := by
          rw [List.getElem?_eq_getElem (by simp [opVerts]; omega)] at hy_at
          exact Option.some.inj hy_at
        rw [hy'eq, hyeq, Sym2.eq_swap]; exact (mem_filter.1 hch_y).2
      have hs11_app := hs11 δ hδ hδ11 L hL72' V H X par hdeg hpar Y' Y hY'Y hYX hfar u hadm ω
        ord hord i hiY' j hjY' Γ hΓ D hab hblt hinit hfin hdy htry hinit_ch hfin_ch hb_chord
      set M := ((opVerts i Γ).drop (D.aIdx + 1)).take (D.t - 1)
      have hMlen : M.length = D.t - 1 := by simp only [M, List.length_take, List.length_drop, hVlen]; omega
      have hMnd : M.Nodup := (hnd.sublist (List.drop_sublist _ _)).sublist (List.take_sublist _ _)
      have hMch : M.IsChain H.Adj := by
        rw [List.isChain_iff_getElem]
        intro k hk
        rw [hMlen] at hk
        have h1 := List.isChain_iff_getElem.1 hch (D.aIdx + 1 + k) (by omega)
        simpa [M, Nat.add_assoc] using h1
      have hmid_sp : ∑ v ∈ M.toFinset, expDistWt H δ v W ≤
          Csp + (cstar / (8 * (C11 + 1))) * ((D.t - 1 : ℕ) : ℝ) := by
        simpa only [hMlen] using hsp L hLsp' V H X par hdeg W (pv_multi_wStar_subset_ncEnds hJ_notD) M hMnd hMch
      have href_bd := pv_multi_arm_prod_bound hd ha hdeg hpar hY'Y hYX hfar hadm hord hiY' hjY'
        hΓ hab hblt ht_eq hnc_bd hch_x hch_y hdx hinit hdy hfin hmid hδ hC11 hcstar hL_C11
        hs11_app hmid_sp
      dsimp only at href_bd
      rw [← pv_multi_actLab_cl X d u hY'X] at href_bd
      have hht_x := pv_multi_ht_eq (bu := bu) hJ_notD (δ := δ) (Ctot := Ctot) hch_x hus_x hcr_x
      have hht_y := pv_multi_ht_eq (bu := bu) hJ_notD (δ := δ) (Ctot := Ctot) hch_y hus_y hcr_y
      have hmid0 : 0 ≤ (D.mid.map (fun q => SCGen.occf H bu q.1 q.2)).prod :=
        List.prod_nonneg fun r hr => by
          obtain ⟨q, _, rfl⟩ := List.mem_map.1 hr
          unfold SCGen.occf
          exact div_nonneg (sum_nonneg fun I _ => prod_nonneg fun v _ => hbu0 v)
            (lt_of_lt_of_le one_pos (SCGen.one_le_Zf hbu0 q.1)).le
      have hαx0 : 0 ≤ alphaArm H X par δ W D.x D.x' := SCArms.alphaArm_nonneg H X par δ W D.x D.x'
      have hαy0 : 0 ≤ alphaArm H X par δ W D.y D.y' := SCArms.alphaArm_nonneg H X par δ W D.y D.y'
      have hgx0 : 0 ≤ gArm H X par (hcOcc H bu J) D.x := prod_nonneg fun _ _ => Real.sqrt_nonneg _
      have hgy0 : 0 ≤ gArm H X par (hcOcc H bu J) D.y := prod_nonneg fun _ _ => Real.sqrt_nonneg _
      -- Split into Regime 1 (`m ≤ 2 * D.t`) and Regime 2 (`2 * D.t < m`)!
      have hdiff_bd : ‖SCGen.varf H (actLab X d u Y' y) J i * SCGen.opathW H (actLab X d u Y' y) Γ -
          SCGen.varf H (actLab X d u Y' (cl u)) J i * SCGen.opathW H (actLab X d u Y' (cl u)) Γ‖ ≤
          Creg * Carm * Real.exp (-(c * (m : ℝ))) * Real.exp ((cstar - κ) * (D.t : ℝ)) *
            pv_multi_ht H X par bu J Y' δ Ctot D.t D.x *
            pv_multi_ht H X par bu J Y' δ Ctot D.t D.y *
            (D.mid.map (fun q => SCGen.occf H bu q.1 q.2)).prod := by
        by_cases hreg : m ≤ 2 * D.t
        · have hrl := pv_multi_regime_large hd ha hc8 hC8 hs8 hL08' hdeg hpar hY'Y hYX hfar
            hadm hord hiY' hjY' hyDom hyi hyj hΓ
          have hKpow : Kseg ^ (nChords H X par i Γ + 1) ≤
              Kseg ^ 2 * Real.exp ((cstar / 4) * (D.t : ℝ)) := by
            have hKpos : 0 < Kseg := lt_of_lt_of_le one_pos hKseg1
            have hL2 : (0 : ℝ) < (L : ℝ) + 2 := by positivity
            have hnc1 : ((nChords H X par i Γ : ℝ) - 1) * ((L : ℝ) + 2) ≤ (D.t : ℝ) := by
              have h1 : ((nChords H X par i Γ - 1 : ℕ) : ℝ) * ((L + 2 : ℕ) : ℝ) ≤
                  ((D.t - 1 : ℕ) : ℝ) := by exact_mod_cast hnc_bd
              have h2 : ((D.t - 1 : ℕ) : ℝ) ≤ (D.t : ℝ) := by exact_mod_cast Nat.sub_le D.t 1
              rw [Nat.cast_sub (by omega), Nat.cast_one, Nat.cast_add, Nat.cast_ofNat] at h1
              linarith only [h1, h2]
            have hdiv : (nChords H X par i Γ : ℝ) + 1 ≤ 2 + (D.t : ℝ) / ((L : ℝ) + 2) := by
              have : (nChords H X par i Γ : ℝ) - 1 ≤ (D.t : ℝ) / ((L : ℝ) + 2) :=
                (le_div_iff₀ hL2).2 hnc1
              linarith only [this]
            have hKeq : Kseg ^ (nChords H X par i Γ + 1) =
                Real.exp (((nChords H X par i Γ : ℝ) + 1) * Real.log Kseg) := by
              conv_lhs => rw [← Real.exp_log hKpos, ← Real.exp_nat_mul]
              congr 1; push_cast; ring
            have hK2eq : Kseg ^ 2 = Real.exp (2 * Real.log Kseg) := by
              conv_lhs => rw [← Real.exp_log hKpos, ← Real.exp_nat_mul]
              congr 1
            rw [hKeq, hK2eq, ← Real.exp_add]
            refine Real.exp_le_exp.2 ?_
            have h1 := mul_le_mul_of_nonneg_right hdiv hlogK0
            have h3 := mul_le_mul_of_nonneg_right hL_Kseg (Nat.cast_nonneg D.t)
            calc ((nChords H X par i Γ : ℝ) + 1) * Real.log Kseg
                ≤ (2 + (D.t : ℝ) / ((L : ℝ) + 2)) * Real.log Kseg := h1
              _ = 2 * Real.log Kseg + (Real.log Kseg / ((L : ℝ) + 2)) * (D.t : ℝ) := by ring
              _ ≤ 2 * Real.log Kseg + (cstar / 4) * (D.t : ℝ) := add_le_add le_rfl h3
          have hpref_bd : 1 + Real.exp C8 * Kseg ^ (nChords H X par i Γ + 1) ≤
              Creg * Real.exp ((cstar / 4) * (D.t : ℝ)) := by
            have h1e : 1 ≤ Real.exp ((cstar / 4) * (D.t : ℝ)) :=
              Real.one_le_exp (mul_nonneg (by positivity) (Nat.cast_nonneg _))
            have h1 : 1 + Real.exp C8 * Kseg ^ (nChords H X par i Γ + 1) ≤
                (1 + Real.exp C8 * Kseg ^ 2) * Real.exp ((cstar / 4) * (D.t : ℝ)) := by
              have hmul := mul_le_mul_of_nonneg_left hKpow (Real.exp_pos C8).le
              calc 1 + Real.exp C8 * Kseg ^ (nChords H X par i Γ + 1)
                  ≤ 1 * Real.exp ((cstar / 4) * (D.t : ℝ)) +
                    Real.exp C8 * (Kseg ^ 2 * Real.exp ((cstar / 4) * (D.t : ℝ))) :=
                    add_le_add (by linarith only [h1e]) hmul
                _ = (1 + Real.exp C8 * Kseg ^ 2) * Real.exp ((cstar / 4) * (D.t : ℝ)) := by ring
            exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
          have hexp_t : Real.exp ((cstar / 4) * (D.t : ℝ)) * Real.exp ((cstar / 4) * (D.t : ℝ)) ≤
              Real.exp (-(c * (m : ℝ))) * Real.exp ((cstar - κ) * (D.t : ℝ)) := by
            rw [← Real.exp_add, ← Real.exp_add]
            refine Real.exp_le_exp.2 ?_
            have hm2t : (m : ℝ) ≤ 2 * (D.t : ℝ) := by exact_mod_cast hreg
            have hcs : c ≤ cstar / 8 := min_le_right _ _
            have hcm : c * (m : ℝ) ≤ (cstar / 4) * (D.t : ℝ) := by
              calc c * (m : ℝ) ≤ (cstar / 8) * (2 * (D.t : ℝ)) :=
                    mul_le_mul hcs hm2t (Nat.cast_nonneg _) (by positivity)
                _ = (cstar / 4) * (D.t : ℝ) := by ring
            simp only [κ]; linarith only [hcm]
          have hexp_α : Real.exp (C11 * (alphaArm H X par δ W D.x D.x' + alphaArm H X par δ W D.y D.y')) ≤
              Real.exp (Ctot * alphaArm H X par δ W D.x D.x') *
              Real.exp (Ctot * alphaArm H X par δ W D.y D.y') := by
            rw [← Real.exp_add]
            refine Real.exp_le_exp.2 ?_
            have hC11_le : C11 ≤ Ctot := by simp only [Ctot]; linarith only [hC8]
            calc C11 * (alphaArm H X par δ W D.x D.x' + alphaArm H X par δ W D.y D.y')
                ≤ Ctot * (alphaArm H X par δ W D.x D.x' + alphaArm H X par δ W D.y D.y') :=
                  mul_le_mul_of_nonneg_right hC11_le (add_nonneg hαx0 hαy0)
              _ = Ctot * alphaArm H X par δ W D.x D.x' + Ctot * alphaArm H X par δ W D.y D.y' := by ring
          have hStep1 : ‖SCGen.varf H (actLab X d u Y' y) J i * SCGen.opathW H (actLab X d u Y' y) Γ -
              SCGen.varf H (actLab X d u Y' (cl u)) J i * SCGen.opathW H (actLab X d u Y' (cl u)) Γ‖ ≤
              (Creg * Real.exp ((cstar / 4) * (D.t : ℝ))) *
              (Carm * gArm H X par (hcOcc H bu J) D.x * gArm H X par (hcOcc H bu J) D.y *
                Real.exp (C11 * (alphaArm H X par δ W D.x D.x' + alphaArm H X par δ W D.y D.y')) *
                Real.exp ((cstar / 4) * (D.t : ℝ)) *
                (D.mid.map (fun q => SCGen.occf H bu q.1 q.2)).prod) :=
            hrl.trans (mul_le_mul hpref_bd href_bd (norm_nonneg _) (by positivity))
          rw [hht_x, hht_y]
          calc _ ≤ Creg * Carm * gArm H X par (hcOcc H bu J) D.x * gArm H X par (hcOcc H bu J) D.y *
                Real.exp (C11 * (alphaArm H X par δ W D.x D.x' + alphaArm H X par δ W D.y D.y')) *
                (Real.exp ((cstar / 4) * (D.t : ℝ)) * Real.exp ((cstar / 4) * (D.t : ℝ))) *
                (D.mid.map (fun q => SCGen.occf H bu q.1 q.2)).prod := hStep1.trans_eq (by ring)
            _ ≤ Creg * Carm * gArm H X par (hcOcc H bu J) D.x * gArm H X par (hcOcc H bu J) D.y *
                (Real.exp (Ctot * alphaArm H X par δ W D.x D.x') *
                 Real.exp (Ctot * alphaArm H X par δ W D.y D.y')) *
                (Real.exp (-(c * (m : ℝ))) * Real.exp ((cstar - κ) * (D.t : ℝ))) *
                (D.mid.map (fun q => SCGen.occf H bu q.1 q.2)).prod := by
                refine mul_le_mul_of_nonneg_right ?_ hmid0
                refine mul_le_mul
                  (mul_le_mul_of_nonneg_left hexp_α (by positivity)) hexp_t
                  (by positivity) (by positivity)
            _ = _ := by ring
        · have h2tm : 2 * D.t < m := not_le.1 hreg
          have hrs := pv_multi_regime_small hd ha hc8 hC8 hs8 hδ hδc8 hL08' hdeg hpar hY'Y hYX
            hfar hadm hord hiY' hjY' hyDom hyi hyj hΓ hab hblt ht_eq hx_at hch_x hus_x hch_y hus_y
            htrx hinit htry hfin hcf h2tm
          have hexp_m : Real.exp (-((c8 / 4) * (m : ℝ))) ≤ Real.exp (-(c * (m : ℝ))) :=
            Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right
              (min_le_left (c8 / 4) (cstar / 8)) (Nat.cast_nonneg _)))
          have hexp_t : Real.exp ((cstar / 4) * (D.t : ℝ)) ≤ Real.exp ((cstar - κ) * (D.t : ℝ)) :=
            Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by simp only [κ]; linarith only [hcstar])
              (Nat.cast_nonneg _))
          have hCsm_le : Csm ≤ Creg := le_max_right _ _
          have hStep1 := hrs.trans (mul_le_mul_of_nonneg_left href_bd (by positivity))
          rw [hht_x, hht_y]
          have hα_comb : Real.exp ((C8 + 1) * (alphaArm H X par δ W D.x D.x' + alphaArm H X par δ W D.y D.y')) *
              Real.exp (C11 * (alphaArm H X par δ W D.x D.x' + alphaArm H X par δ W D.y D.y')) =
              Real.exp (Ctot * alphaArm H X par δ W D.x D.x') *
              Real.exp (Ctot * alphaArm H X par δ W D.y D.y') := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; simp only [Ctot]; ring
          calc _ ≤ Csm * Carm * Real.exp (-((c8 / 4) * (m : ℝ))) *
                Real.exp ((cstar / 4) * (D.t : ℝ)) *
                (gArm H X par (hcOcc H bu J) D.x * Real.exp (Ctot * alphaArm H X par δ W D.x D.x')) *
                (gArm H X par (hcOcc H bu J) D.y * Real.exp (Ctot * alphaArm H X par δ W D.y D.y')) *
                (D.mid.map (fun q => SCGen.occf H bu q.1 q.2)).prod := by
                have hrew : Csm * Real.exp (-((c8 / 4) * (m : ℝ))) *
                    Real.exp ((C8 + 1) * (alphaArm H X par δ W D.x D.x' + alphaArm H X par δ W D.y D.y')) *
                    (Carm * gArm H X par (hcOcc H bu J) D.x * gArm H X par (hcOcc H bu J) D.y *
                      Real.exp (C11 * (alphaArm H X par δ W D.x D.x' + alphaArm H X par δ W D.y D.y')) *
                      Real.exp ((cstar / 4) * (D.t : ℝ)) *
                      (D.mid.map (fun q => SCGen.occf H bu q.1 q.2)).prod) =
                    Csm * Carm * Real.exp (-((c8 / 4) * (m : ℝ))) *
                    Real.exp ((cstar / 4) * (D.t : ℝ)) *
                    (gArm H X par (hcOcc H bu J) D.x * Real.exp (Ctot * alphaArm H X par δ W D.x D.x')) *
                    (gArm H X par (hcOcc H bu J) D.y * Real.exp (Ctot * alphaArm H X par δ W D.y D.y')) *
                    (D.mid.map (fun q => SCGen.occf H bu q.1 q.2)).prod := by
                  calc _ = Csm * Carm * Real.exp (-((c8 / 4) * (m : ℝ))) *
                        Real.exp ((cstar / 4) * (D.t : ℝ)) *
                        gArm H X par (hcOcc H bu J) D.x * gArm H X par (hcOcc H bu J) D.y *
                        (Real.exp ((C8 + 1) * (alphaArm H X par δ W D.x D.x' + alphaArm H X par δ W D.y D.y')) *
                         Real.exp (C11 * (alphaArm H X par δ W D.x D.x' + alphaArm H X par δ W D.y D.y'))) *
                        (D.mid.map (fun q => SCGen.occf H bu q.1 q.2)).prod := by ring
                    _ = _ := by rw [hα_comb]; ring
                exact hStep1.trans_eq hrew
            _ ≤ Creg * Carm * Real.exp (-(c * (m : ℝ))) * Real.exp ((cstar - κ) * (D.t : ℝ)) *
                (gArm H X par (hcOcc H bu J) D.x * Real.exp (Ctot * alphaArm H X par δ W D.x D.x')) *
                (gArm H X par (hcOcc H bu J) D.y * Real.exp (Ctot * alphaArm H X par δ W D.y D.y')) *
                (D.mid.map (fun q => SCGen.occf H bu q.1 q.2)).prod := by
                refine mul_le_mul_of_nonneg_right ?_ hmid0
                refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hgy0 (Real.exp_pos _).le)
                refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hgx0 (Real.exp_pos _).le)
                exact mul_le_mul
                  (mul_le_mul (mul_le_mul_of_nonneg_right hCsm_le hCarm0) hexp_m
                    (Real.exp_pos _).le (mul_nonneg hCreg0 hCarm0))
                  hexp_t (Real.exp_pos _).le (by positivity)
      calc (1 / a + 1) ^ 2 *
            ‖SCGen.varf H (actLab X d u Y' y) J i * SCGen.opathW H (actLab X d u Y' y) Γ -
             SCGen.varf H (actLab X d u Y' (cl u)) J i * SCGen.opathW H (actLab X d u Y' (cl u)) Γ‖
          ≤ (1 / a + 1) ^ 2 *
            (Creg * Carm * Real.exp (-(c * (m : ℝ))) * Real.exp ((cstar - κ) * (D.t : ℝ)) *
              pv_multi_ht H X par bu J Y' δ Ctot D.t D.x *
              pv_multi_ht H X par bu J Y' δ Ctot D.t D.y *
              (D.mid.map (fun q => SCGen.occf H bu q.1 q.2)).prod) :=
            mul_le_mul_of_nonneg_left hdiff_bd (sq_nonneg _)
        _ = pathWt D := by simp only [pathWt, Cpath]; ring
    rw [hcov_diff, norm_mul]
    calc ‖kappaC d (cl u i) * kappaC d (cl u j)‖ *
          ‖∑ Γ ∈ Lij i j,
            (SCGen.varf H (actLab X d u Y' y) J i * SCGen.opathW H (actLab X d u Y' y) Γ -
             SCGen.varf H (actLab X d u Y' (cl u)) J i * SCGen.opathW H (actLab X d u Y' (cl u)) Γ)‖
        ≤ (1 / a + 1) ^ 2 *
          ∑ Γ ∈ Lij i j,
            ‖SCGen.varf H (actLab X d u Y' y) J i * SCGen.opathW H (actLab X d u Y' y) Γ -
             SCGen.varf H (actLab X d u Y' (cl u)) J i * SCGen.opathW H (actLab X d u Y' (cl u)) Γ‖ :=
          mul_le_mul hkap_bd (norm_sum_le _ _) (norm_nonneg _) (sq_nonneg _)
      _ = ∑ Γ ∈ Lij i j, (1 / a + 1) ^ 2 *
            ‖SCGen.varf H (actLab X d u Y' y) J i * SCGen.opathW H (actLab X d u Y' y) Γ -
             SCGen.varf H (actLab X d u Y' (cl u)) J i * SCGen.opathW H (actLab X d u Y' (cl u)) Γ‖ :=
          mul_sum _ _ _
      _ ≤ ∑ Γ ∈ Lij i j, match decompOf i j Γ with | some D => pathWt D | none => 0 :=
          sum_le_sum hΓ_bd
      _ = Ev i j := by simp only [Ev, if_pos hcond]
  -- (3) Global budget bound `∑ i ∈ Y', ∑ j ∈ Y'.erase i, Ev i j ≤ C * exp(-(c * m)) * peBudget`:
  · set AllT : Finset (V × V × List (Finset V × V)) :=
      Y'.biUnion fun i => (Y'.erase i).biUnion fun j => (Lij i j).image fun Γ => (i, j, Γ)
    let wtT : V × V × List (Finset V × V) → ℝ := fun tr =>
      match decompOf tr.1 tr.2.1 tr.2.2 with | some D => pathWt D | none => 0
    have hsum_flat : ∑ i ∈ Y', ∑ j ∈ Y'.erase i, Ev i j = ∑ tr ∈ AllT, wtT tr := by
      have hdisj1 : (Y' : Set V).PairwiseDisjoint
          (fun i => (Y'.erase i).biUnion fun j => (Lij i j).image fun Γ => (i, j, Γ)) := by
        intro i₁ _ i₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro tr h1 h2
        obtain ⟨_, _, h1'⟩ := mem_biUnion.1 h1
        obtain ⟨_, _, rfl⟩ := mem_image.1 h1'
        obtain ⟨_, _, h2'⟩ := mem_biUnion.1 h2
        obtain ⟨_, _, heq⟩ := mem_image.1 h2'
        exact hne (Prod.mk.inj heq).1.symm
      rw [Finset.sum_biUnion hdisj1]
      refine sum_congr rfl fun i hiY' => ?_
      have hdisj2 : ((Y'.erase i : Finset V) : Set V).PairwiseDisjoint
          (fun j => (Lij i j).image fun Γ => (i, j, Γ)) := by
        intro j₁ _ j₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro tr h1 h2
        obtain ⟨_, _, rfl⟩ := mem_image.1 h1
        obtain ⟨_, _, heq⟩ := mem_image.1 h2
        exact hne (Prod.mk.inj (Prod.mk.inj heq).2).1.symm
      rw [Finset.sum_biUnion hdisj2]
      refine sum_congr rfl fun j hjE => ?_
      have hjY' : j ∈ Y' := mem_of_mem_erase hjE
      have hij : i ≠ j := (mem_erase.1 hjE).1.symm
      rw [Finset.sum_image (fun Γ₁ _ Γ₂ _ heq => (Prod.mk.inj (Prod.mk.inj heq).2).2)]
      simp only [Ev, if_pos (show i ∈ Y' ∧ j ∈ Y' ∧ i ≠ j from ⟨hiY', hjY', hij⟩), wtT]
    let key : V × V × List (Finset V × V) → ℕ × V × V := fun tr =>
      match decompOf tr.1 tr.2.1 tr.2.2 with
      | some D => (D.t, D.x, D.y)
      | none => (1, tr.1, tr.2.1)
    set Idx : Finset (ℕ × V × V) := Icc 1 (Fintype.card V) ×ˢ (univ : Finset V) ×ˢ (univ : Finset V)
    have hkey_maps : ∀ tr ∈ AllT, key tr ∈ Idx := by
      intro tr htr
      obtain ⟨i, hiY', h1⟩ := mem_biUnion.1 htr
      obtain ⟨j, hjE, h2⟩ := mem_biUnion.1 h1
      obtain ⟨Γ, hΓ_mem, rfl⟩ := mem_image.1 h2
      have hhex : i ∈ Y' ∧ j ∈ Y' ∧ i ≠ j ∧ Γ ∈ Lij i j :=
        ⟨hiY', mem_of_mem_erase hjE, (mem_erase.1 hjE).1.symm, hΓ_mem⟩
      have hΓ := (List.mem_filter.1 (List.mem_toFinset.1 hΓ_mem)).1
      have hne1 : nChords H X par i Γ ≠ 1 := of_decide_eq_true
        (List.mem_filter.1 (List.mem_toFinset.1 hΓ_mem)).2
      set hexD := pv_multi_opaths_decomp hpar hY'X hord hhex.1 hhex.2.1
        (pv_multi_jSet_mem_of_far hd ha hY'Y hYX hfar hadm hhex.1) hΓ
        (hnch2 hhex.1 hhex.2.1 hhex.2.2.1 hΓ hne1)
      have hdec : decompOf i j Γ = some hexD.choose := by simp only [decompOf, dif_pos hhex]
      have hsp := hexD.choose_spec
      simp only [key, hdec, Idx, mem_product, mem_Icc, mem_univ, and_true]
      exact ⟨hsp.2.2.2.2.1, hsp.2.2.2.2.2.1⟩
    -- Fiber bound for fixed `(t, x, y) ∈ Idx`!
    have hfib : ∀ k ∈ Idx,
        ∑ tr ∈ AllT.filter (fun tr => key tr = k), wtT tr ≤
        Cpath * Real.exp (-(c * (m : ℝ))) * Real.exp ((cstar - κ) * (k.1 : ℝ)) *
          (pv_multi_ht H X par bu J Y' δ Ctot k.1 k.2.1 *
           pv_multi_Mt H X par bu ord J k.1 k.2.1 k.2.2 *
           pv_multi_ht H X par bu J Y' δ Ctot k.1 k.2.2) := by
      rintro ⟨t, x, y⟩ hkIdx
      set F := AllT.filter (fun tr => key tr = (t, x, y))
      by_cases hFne : F.Nonempty
      · -- Extract properties of every `tr ∈ F`!
        have htr_info : ∀ tr ∈ F, ∃ D : MultiDecomp V,
            decompOf tr.1 tr.2.1 tr.2.2 = some D ∧
            D.t = t ∧ D.x = x ∧ D.y = y ∧
            tr.1 = treeRoot H X par x ∧ tr.2.1 = treeRoot H X par y ∧
            Rooted H X x ∧
            pv_multi_IsOrdPath H ord J tr.1 tr.2.2 ∧
            tr.1 ∈ J ∧
            D.aIdx < D.bIdx ∧ D.bIdx < tr.2.2.length ∧ D.t = D.bIdx + 1 - D.aIdx ∧
            (opVerts tr.1 tr.2.2)[D.aIdx]? = some x ∧
            (opVerts tr.1 tr.2.2)[D.bIdx + 1]? = some y ∧
            (opVerts tr.1 tr.2.2).take (D.aIdx + 1) = (SCForest.N.fdArm par (depth H X x) x).reverse ∧
            (opVerts tr.1 tr.2.2).drop (D.bIdx + 1) = SCForest.N.fdArm par (depth H X y) y ∧
            D.mid = (tr.2.2.drop D.aIdx).take t ∧ D.mid.length = t := by
          intro tr htr
          obtain ⟨htrAll, hkey_eq⟩ := mem_filter.1 htr
          obtain ⟨i, hiY', h1⟩ := mem_biUnion.1 htrAll
          obtain ⟨j, hjE, h2⟩ := mem_biUnion.1 h1
          obtain ⟨Γ, hΓ_mem, rfl⟩ := mem_image.1 h2
          have hhex : i ∈ Y' ∧ j ∈ Y' ∧ i ≠ j ∧ Γ ∈ Lij i j :=
            ⟨hiY', mem_of_mem_erase hjE, (mem_erase.1 hjE).1.symm, hΓ_mem⟩
          have hiJ : i ∈ J := pv_multi_jSet_mem_of_far hd ha hY'Y hYX hfar hadm hiY'
          have hΓ := (List.mem_filter.1 (List.mem_toFinset.1 hΓ_mem)).1
          have hne1 : nChords H X par i Γ ≠ 1 := of_decide_eq_true
            (List.mem_filter.1 (List.mem_toFinset.1 hΓ_mem)).2
          set hexD := pv_multi_opaths_decomp hpar hY'X hord hhex.1 hhex.2.1 hiJ hΓ
            (hnch2 hhex.1 hhex.2.1 hhex.2.2.1 hΓ hne1)
          have hdec : decompOf i j Γ = some hexD.choose := by simp only [decompOf, dif_pos hhex]
          simp only [key, hdec, Prod.mk.injEq] at hkey_eq
          obtain ⟨hDt, hDx, hDy⟩ := hkey_eq
          obtain ⟨hab, hblt, ht_eq, _, _, _, _, hx_at, _, _, hy_at,
            hch_x, _, _, _, _, _, _, htrx, hinit, _, htry, hfin, hmid, hmidlen, _, _⟩ := hexD.choose_spec
          have hordΓ := (pv_multi_opathsN_spec hord _ J i j Γ hiJ hΓ).1
          have hx_root : Rooted H X x :=
            hDx ▸ (mem_filter.1 (mem_filter.1 hch_x).2).2.2.1 hexD.choose.x (Sym2.mem_mk_left _ _)
          refine ⟨hexD.choose, hdec, hDt, hDx, hDy, hDx ▸ htrx.symm, hDy ▸ htry.symm, hx_root,
            hordΓ, hiJ, hab, hblt, ht_eq, hDx ▸ hx_at, hDy ▸ hy_at,
            hDx ▸ hinit, hDy ▸ hfin, hDt ▸ hmid, hDt ▸ hmidlen⟩
        -- Use any `tr₀ ∈ F` to evaluate `pv_multi_walkOrd` and unfold `pv_multi_Mt`!
        obtain ⟨tr₀, htr₀⟩ := hFne
        obtain ⟨D₀, _, hD0t, _, _, htr0_i, _, hx_root, hord0, hiJ0, hab0, hblt0, ht_eq0,
          hx_at0, _, hinit0, _, _, _⟩ := htr_info tr₀ htr₀
        have htake_tail0 : (tr₀.2.2.take D₀.aIdx).map Prod.snd =
            (SCForest.N.fdArm par (depth H X x) x).reverse.tail := by
          have h := congrArg List.tail hinit0
          simpa [opVerts, List.take_succ_cons, List.map_take] using h
        obtain ⟨hwalk0, _, hp0_v, hp0_mem, hp0_sub⟩ :=
          pv_multi_isOrdPath_drop_split hord D₀.aIdx tr₀.2.2 J tr₀.1 (by omega) hiJ0 hord0
        set p := (tr₀.2.2.take D₀.aIdx).getLast?.getD (J, tr₀.1)
        have hwalk_eq : pv_multi_walkOrd ord J (treeRoot H X par x)
            ((SCForest.N.fdArm par (depth H X x) x).reverse.tail) = some p := by
          rw [← htr0_i, ← htake_tail0]; exact hwalk0
        have hp_x : p.2 = x := by
          rw [hp0_v]
          have h1 : D₀.aIdx < (opVerts tr₀.1 tr₀.2.2).length := by simp [opVerts]; omega
          rw [List.getElem?_eq_getElem h1] at hx_at0; exact Option.some.inj hx_at0
        have hMt_eq : pv_multi_Mt H X par bu ord J t x y =
            ∑ γ ∈ (pv_multi_midPaths ord t p.1 x).toFinset.filter
                (fun γ => γ.getLast?.map Prod.snd = some y),
              (γ.map (fun q => SCGen.occf H bu q.1 q.2)).prod := by
          unfold pv_multi_Mt
          rw [hwalk_eq]
          dsimp only
          rw [if_pos ⟨hx_root, hp_x, hp0_mem, hp0_sub⟩]
        -- Map `tr ∈ F ↦ D.mid` injectively into `(pv_multi_midPaths ord t p.1 x).toFinset.filter (last = y)`!
        let midOf : V × V × List (Finset V × V) → List (Finset V × V) := fun tr =>
          match decompOf tr.1 tr.2.1 tr.2.2 with | some D => D.mid | none => []
        have hmid_mem : ∀ tr ∈ F, midOf tr ∈
            (pv_multi_midPaths ord t p.1 x).toFinset.filter (fun γ => γ.getLast?.map Prod.snd = some y) := by
          intro tr htr
          obtain ⟨D, hdec, hDt, _, _, htri, _, _, hordΓ, hiJ, hab, hblt, ht_eq,
            _, hy_at, hinit, _, hmid, hmidlen⟩ := htr_info tr htr
          have htake_tail : (tr.2.2.take D.aIdx).map Prod.snd =
              (SCForest.N.fdArm par (depth H X x) x).reverse.tail := by
            have h := congrArg List.tail hinit
            simpa [opVerts, List.take_succ_cons, List.map_take] using h
          obtain ⟨hwalk, hdrop, _, _, _⟩ :=
            pv_multi_isOrdPath_drop_split hord D.aIdx tr.2.2 J tr.1 (by omega) hiJ hordΓ
          have hwalk' : pv_multi_walkOrd ord J (treeRoot H X par x)
              ((SCForest.N.fdArm par (depth H X x) x).reverse.tail) =
              some ((tr.2.2.take D.aIdx).getLast?.getD (J, tr.1)) := by
            rw [← htri, ← htake_tail]; exact hwalk
          have hpeq : (tr.2.2.take D.aIdx).getLast?.getD (J, tr.1) = p :=
            Option.some.inj (hwalk'.symm.trans hwalk_eq)
          rw [hpeq, hp_x] at hdrop
          have hmid_ord : pv_multi_IsOrdPath H ord p.1 x D.mid := by
            rw [hmid]; exact pv_multi_isOrdPath_take hdrop t
          have hmid_last : D.mid.getLast?.map Prod.snd = some y := by
            have ht1 : 1 ≤ t := by omega
            have hget : D.mid[t - 1]'(by omega) = tr.2.2[D.bIdx]'(by omega) := by
              simp only [hmid, List.getElem_take, List.getElem_drop]
              congr 1; omega
            have hgl : D.mid.getLast? = some (D.mid[t - 1]'(by omega)) := by
              rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
              congr 2; omega
            rw [hgl, hget, Option.map_some]
            have hy_get : (opVerts tr.1 tr.2.2)[D.bIdx + 1]'(by simp [opVerts]; omega) = y := by
              rw [List.getElem?_eq_getElem (by simp [opVerts]; omega)] at hy_at
              exact Option.some.inj hy_at
            have : (tr.2.2[D.bIdx]'(by omega)).2 = (opVerts tr.1 tr.2.2)[D.bIdx + 1]'(by simp [opVerts]; omega) := by
              simp [opVerts]
            rw [this, hy_get]
          simp only [midOf, hdec, mem_filter, List.mem_toFinset]
          exact ⟨(pv_multi_mem_midPaths_iff (H := H) t p.1 x D.mid).2 ⟨hmidlen, hmid_ord⟩, hmid_last⟩
        have hmid_inj : Set.InjOn midOf (F : Set (V × V × List (Finset V × V))) := by
          intro tr₁ h1 tr₂ h2 heq
          obtain ⟨D₁, hdec1, hDt1, _, _, htri1, htrj1, _, hord1, _, hab1, hblt1, ht_eq1,
            _, _, hinit1, hfin1, hmid1, _⟩ := htr_info tr₁ h1
          obtain ⟨D₂, hdec2, hDt2, _, _, htri2, htrj2, _, hord2, _, hab2, hblt2, ht_eq2,
            _, _, hinit2, hfin2, hmid2, _⟩ := htr_info tr₂ h2
          simp only [midOf, hdec1, hdec2] at heq
          have hverts_eq : ∀ (tr : V × V × List (Finset V × V)) (D : MultiDecomp V),
              D.aIdx < D.bIdx → D.bIdx < tr.2.2.length → t = D.bIdx + 1 - D.aIdx →
              (opVerts tr.1 tr.2.2).take (D.aIdx + 1) = (SCForest.N.fdArm par (depth H X x) x).reverse →
              (opVerts tr.1 tr.2.2).drop (D.bIdx + 1) = SCForest.N.fdArm par (depth H X y) y →
              D.mid = (tr.2.2.drop D.aIdx).take t →
              tr.2.2.map Prod.snd =
                (SCForest.N.fdArm par (depth H X x) x).reverse.tail ++
                D.mid.map Prod.snd ++
                (SCForest.N.fdArm par (depth H X y) y).tail := by
            intro tr D hab hblt hteq hinit hfin hmid
            have h1 : (tr.2.2.take D.aIdx).map Prod.snd =
                (SCForest.N.fdArm par (depth H X x) x).reverse.tail := by
              have h := congrArg List.tail hinit
              simpa [opVerts, List.take_succ_cons, List.map_take] using h
            have h3 : (tr.2.2.drop (D.bIdx + 1)).map Prod.snd =
                (SCForest.N.fdArm par (depth H X y) y).tail := by
              have h := congrArg List.tail hfin
              simp only [opVerts, List.drop_succ_cons, ← List.map_drop] at h
              have htm : ∀ l : List (Finset V × V), (l.map Prod.snd).tail = l.tail.map Prod.snd :=
                fun l => by cases l <;> rfl
              rw [← h, htm, List.tail_drop]
            have hdecomp_list : tr.2.2 =
                tr.2.2.take D.aIdx ++ (tr.2.2.drop D.aIdx).take t ++ tr.2.2.drop (D.bIdx + 1) := by
              rw [List.append_assoc, show D.bIdx + 1 = D.aIdx + t by omega,
                ← List.drop_drop, List.take_append_drop, List.take_append_drop]
            conv_lhs => rw [hdecomp_list]
            rw [List.map_append, List.map_append, h1, h3, ← hmid]
          have hmap_eq : tr₁.2.2.map Prod.snd = tr₂.2.2.map Prod.snd := by
            rw [hverts_eq tr₁ D₁ hab1 hblt1 (hDt1 ▸ ht_eq1) hinit1 hfin1 hmid1,
              hverts_eq tr₂ D₂ hab2 hblt2 (hDt2 ▸ ht_eq2) hinit2 hfin2 hmid2, heq]
          have hi_eq : tr₁.1 = tr₂.1 := htri1.trans htri2.symm
          have hj_eq : tr₁.2.1 = tr₂.2.1 := htrj1.trans htrj2.symm
          have hΓ_eq : tr₁.2.2 = tr₂.2.2 :=
            pv_multi_isOrdPath_inj hord hord1 (hi_eq ▸ hord2) hmap_eq
          exact Prod.ext hi_eq (Prod.ext hj_eq hΓ_eq)
        have hsum_mid : ∑ tr ∈ F, (midOf tr |>.map (fun q => SCGen.occf H bu q.1 q.2)).prod ≤
            pv_multi_Mt H X par bu ord J t x y := by
          rw [hMt_eq, ← Finset.sum_image (f := fun γ : List (Finset V × V) =>
              (γ.map (fun q => SCGen.occf H bu q.1 q.2)).prod)
            (fun a ha b hb hab => hmid_inj ha hb hab)]
          refine sum_le_sum_of_subset_of_nonneg (fun γ hγ => ?_) (fun γ _ _ => ?_)
          · obtain ⟨tr, htr, rfl⟩ := mem_image.1 hγ; exact hmid_mem tr htr
          · exact List.prod_nonneg fun r hr => by
              obtain ⟨q, _, rfl⟩ := List.mem_map.1 hr
              unfold SCGen.occf
              exact div_nonneg (sum_nonneg fun I _ => prod_nonneg fun v _ => hbu0 v)
                (lt_of_lt_of_le one_pos (SCGen.one_le_Zf hbu0 q.1)).le
        have hrew : ∑ tr ∈ F, wtT tr =
            Cpath * Real.exp (-(c * (m : ℝ))) * Real.exp ((cstar - κ) * (t : ℝ)) *
              pv_multi_ht H X par bu J Y' δ Ctot t x *
              pv_multi_ht H X par bu J Y' δ Ctot t y *
              ∑ tr ∈ F, (midOf tr |>.map (fun q => SCGen.occf H bu q.1 q.2)).prod := by
          rw [mul_sum]
          refine sum_congr rfl fun tr htr => ?_
          obtain ⟨D, hdec, hDt, hDx, hDy, _⟩ := htr_info tr htr
          simp only [wtT, midOf, pathWt, hdec, hDt, hDx, hDy]
        rw [hrew]
        calc _ ≤ Cpath * Real.exp (-(c * (m : ℝ))) * Real.exp ((cstar - κ) * (t : ℝ)) *
              pv_multi_ht H X par bu J Y' δ Ctot t x *
              pv_multi_ht H X par bu J Y' δ Ctot t y *
              pv_multi_Mt H X par bu ord J t x y :=
            mul_le_mul_of_nonneg_left hsum_mid
              (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCpath0 (Real.exp_pos _).le)
                (Real.exp_pos _).le) (pv_multi_ht_nonneg _ _ _ _ _ _ _ _ _ _))
                (pv_multi_ht_nonneg _ _ _ _ _ _ _ _ _ _))
          _ = _ := by ring
      · rw [Finset.not_nonempty_iff_eq_empty.1 hFne, sum_empty]
        exact mul_nonneg (mul_nonneg (mul_nonneg hCpath0 (Real.exp_pos _).le) (Real.exp_pos _).le)
          (mul_nonneg (mul_nonneg (pv_multi_ht_nonneg _ _ _ _ _ _ _ _ _ _)
            (pv_multi_Mt_nonneg hbu0 ord J t x y)) (pv_multi_ht_nonneg _ _ _ _ _ _ _ _ _ _))
    -- Sum over `(t, x, y) ∈ Idx`, apply (S14) and `pv_multi_ht_norm_sq`!
    have hsum_t : ∀ t ∈ Icc 1 (Fintype.card V),
        Real.exp ((cstar - κ) * (t : ℝ)) *
          ∑ x : V, ∑ y : V,
            pv_multi_ht H X par bu J Y' δ Ctot t x *
            pv_multi_Mt H X par bu ord J t x y *
            pv_multi_ht H X par bu J Y' δ Ctot t y ≤
        C14 * Real.exp (-(κ * (t : ℝ))) *
          (s9Lhs H X d par u Y' Y (crowdSet H X par L) A δ ω +
            (2 * ((d : ℝ) + 1) ^ 2 / (d : ℝ) ^ 2) * crowdW H X d par t) := by
      intro t ht
      have ht1 : 1 ≤ t := (mem_Icc.1 ht).1
      have h14 := hs14 L hL14' V H X par hdeg hpar bu hbu0 hbu1 ord hord J hJ_notD t ht1
        (pv_multi_ht H X par bu J Y' δ Ctot t) (pv_multi_ht_nonneg _ _ _ _ _ _ _ _ _)
      have hsq := pv_multi_ht_norm_sq (H := H) (par := par) (L := L) (ω := ω) (δ := δ)
        hd ha hadm (show 2 * Ctot ≤ A from hA) hA0 t
      dsimp only at hsq
      have hexp_cancel : Real.exp ((cstar - κ) * (t : ℝ)) * Real.exp (-(cstar * (t : ℝ))) =
          Real.exp (-(κ * (t : ℝ))) := by
        rw [← Real.exp_add]; congr 1; ring
      calc Real.exp ((cstar - κ) * (t : ℝ)) *
            ∑ x : V, ∑ y : V,
              pv_multi_ht H X par bu J Y' δ Ctot t x *
              pv_multi_Mt H X par bu ord J t x y *
              pv_multi_ht H X par bu J Y' δ Ctot t y
          ≤ Real.exp ((cstar - κ) * (t : ℝ)) *
              (C14 * Real.exp (-(cstar * (t : ℝ))) *
                ∑ x : V, pv_multi_ht H X par bu J Y' δ Ctot t x ^ 2) :=
            mul_le_mul_of_nonneg_left h14 (Real.exp_pos _).le
        _ = C14 * (Real.exp ((cstar - κ) * (t : ℝ)) * Real.exp (-(cstar * (t : ℝ)))) *
              ∑ x : V, pv_multi_ht H X par bu J Y' δ Ctot t x ^ 2 := by ring
        _ = C14 * Real.exp (-(κ * (t : ℝ))) *
              ∑ x : V, pv_multi_ht H X par bu J Y' δ Ctot t x ^ 2 := by rw [hexp_cancel]
        _ ≤ C14 * Real.exp (-(κ * (t : ℝ))) *
              (s9Lhs H X d par u Y' Y (crowdSet H X par L) A δ ω +
                (2 * ((d : ℝ) + 1) ^ 2 / (d : ℝ) ^ 2) * crowdW H X d par t) :=
            mul_le_mul_of_nonneg_left hsq (mul_nonneg hC14 (Real.exp_pos _).le)
    -- Bound the `t`-sum by `Cbud * peBudget`!
    have hs9_nn_tot : 0 ≤ s9Lhs H X d par u Y' Y (crowdSet H X par L) A δ ω := by
      unfold s9Lhs
      refine add_nonneg (sum_nonneg fun xy _ => ?_)
        (sum_nonneg fun _ _ => pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) _)
      unfold s9Term
      have h1 : 0 ≤ A * alphaArm H X par δ W xy.1 xy.2 :=
        mul_nonneg hA0 (SCArms.alphaArm_nonneg H X par δ W xy.1 xy.2)
      have h2 : 0 ≤ gArm H X par (hcOcc H bu J) xy.1 ^ 2 *
          (Real.exp (A * alphaArm H X par δ W xy.1 xy.2) - 1) :=
        mul_nonneg (sq_nonneg _) (sub_nonneg.2 (Real.one_le_exp h1))
      have h3 : 0 ≤ ((d : ℝ)⁻¹) ^ (2 * depth H X xy.1) *
          (|hcOcc H bu J xy.1 - pZero d| +
            |hcOcc H bu J (treeRoot H X par xy.1) - bRef d (u (treeRoot H X par xy.1))|) :=
        mul_nonneg (pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) _)
          (add_nonneg (abs_nonneg _) (abs_nonneg _))
      linarith only [h2, h3, abs_nonneg (gArm H X par (hcOcc H bu J) xy.1 ^ 2 -
        cRef d (u (treeRoot H X par xy.1)) ^ 2 * ((d : ℝ)⁻¹) ^ (2 * depth H X xy.1))]
    have hcrW_nn : ∀ t, 0 ≤ crowdW H X d par t := fun t =>
      sum_nonneg fun _ _ => by split_ifs <;> positivity
    have hgeom_t : ∑ t ∈ Icc 1 (Fintype.card V), Real.exp (-(κ * (t : ℝ))) ≤
        1 / (1 - Real.exp (-κ)) := by
      have hsub : Icc 1 (Fintype.card V) ⊆ range (Fintype.card V + 1) := fun t ht =>
        mem_range.2 (Nat.lt_succ_of_le (mem_Icc.1 ht).2)
      exact (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => (Real.exp_pos _).le).trans
        (pv_multi_geom_sum_exp hκ (Fintype.card V + 1))
    have hbud_sum : ∑ t ∈ Icc 1 (Fintype.card V),
        Real.exp (-(κ * (t : ℝ))) *
          (s9Lhs H X d par u Y' Y (crowdSet H X par L) A δ ω +
            (2 * ((d : ℝ) + 1) ^ 2 / (d : ℝ) ^ 2) * crowdW H X d par t) ≤
        Cbud * peBudget H X d par u Y' Y (crowdSet H X par L) A δ κ ω := by
      have hexp : ∑ t ∈ Icc 1 (Fintype.card V),
          Real.exp (-(κ * (t : ℝ))) *
            (s9Lhs H X d par u Y' Y (crowdSet H X par L) A δ ω +
              (2 * ((d : ℝ) + 1) ^ 2 / (d : ℝ) ^ 2) * crowdW H X d par t) =
          (∑ t ∈ Icc 1 (Fintype.card V), Real.exp (-(κ * (t : ℝ)))) *
            s9Lhs H X d par u Y' Y (crowdSet H X par L) A δ ω +
          (2 * ((d : ℝ) + 1) ^ 2 / (d : ℝ) ^ 2) *
            ∑ t ∈ Icc 1 (Fintype.card V), Real.exp (-(κ * (t : ℝ))) * crowdW H X d par t := by
        simp_rw [mul_add, sum_add_distrib, ← sum_mul]
        congr 1; rw [mul_sum]
        exact sum_congr rfl fun t _ => by ring
      rw [hexp]
      unfold peBudget
      rw [mul_add]
      exact add_le_add
        (mul_le_mul_of_nonneg_right (hgeom_t.trans (le_max_left _ _)) hs9_nn_tot)
        (mul_le_mul_of_nonneg_right (le_max_right _ _)
          (sum_nonneg fun t _ => mul_nonneg (Real.exp_pos _).le (hcrW_nn t)))
    calc ∑ i ∈ Y', ∑ j ∈ Y'.erase i, Ev i j
        = ∑ tr ∈ AllT, wtT tr := hsum_flat
      _ = ∑ k ∈ Idx, ∑ tr ∈ AllT.filter (fun tr => key tr = k), wtT tr :=
          (Finset.sum_fiberwise_of_maps_to hkey_maps wtT).symm
      _ ≤ ∑ k ∈ Idx,
            Cpath * Real.exp (-(c * (m : ℝ))) * Real.exp ((cstar - κ) * (k.1 : ℝ)) *
              (pv_multi_ht H X par bu J Y' δ Ctot k.1 k.2.1 *
               pv_multi_Mt H X par bu ord J k.1 k.2.1 k.2.2 *
               pv_multi_ht H X par bu J Y' δ Ctot k.1 k.2.2) := sum_le_sum hfib
      _ = Cpath * Real.exp (-(c * (m : ℝ))) *
            ∑ t ∈ Icc 1 (Fintype.card V),
              Real.exp ((cstar - κ) * (t : ℝ)) *
                ∑ x : V, ∑ y : V,
                  pv_multi_ht H X par bu J Y' δ Ctot t x *
                  pv_multi_Mt H X par bu ord J t x y *
                  pv_multi_ht H X par bu J Y' δ Ctot t y := by
          simp only [Idx, Finset.sum_product]
          rw [mul_sum]
          refine sum_congr rfl fun t _ => ?_
          rw [mul_sum, mul_sum]
          refine sum_congr rfl fun x _ => ?_
          rw [mul_sum, mul_sum]
          exact sum_congr rfl fun y _ => by ring
      _ ≤ Cpath * Real.exp (-(c * (m : ℝ))) *
            ∑ t ∈ Icc 1 (Fintype.card V),
              C14 * Real.exp (-(κ * (t : ℝ))) *
                (s9Lhs H X d par u Y' Y (crowdSet H X par L) A δ ω +
                  (2 * ((d : ℝ) + 1) ^ 2 / (d : ℝ) ^ 2) * crowdW H X d par t) :=
          mul_le_mul_of_nonneg_left (sum_le_sum hsum_t) (mul_nonneg hCpath0 (Real.exp_pos _).le)
      _ = Cpath * Real.exp (-(c * (m : ℝ))) * C14 *
            ∑ t ∈ Icc 1 (Fintype.card V),
              Real.exp (-(κ * (t : ℝ))) *
                (s9Lhs H X d par u Y' Y (crowdSet H X par L) A δ ω +
                  (2 * ((d : ℝ) + 1) ^ 2 / (d : ℝ) ^ 2) * crowdW H X d par t) := by
          rw [mul_assoc (Cpath * Real.exp (-(c * (m : ℝ)))) C14]
          congr 1; rw [mul_sum]
          exact sum_congr rfl fun t _ => by ring
      _ ≤ Cpath * Real.exp (-(c * (m : ℝ))) * C14 *
            (Cbud * peBudget H X d par u Y' Y (crowdSet H X par L) A δ κ ω) :=
          mul_le_mul_of_nonneg_left hbud_sum
            (mul_nonneg (mul_nonneg hCpath0 (Real.exp_pos _).le) hC14)
      _ = C * Real.exp (-(c * (m : ℝ))) *
            peBudget H X d par u Y' Y (crowdSet H X par L) A δ κ ω := by
          simp only [C]; ring

namespace N

/-- **[PV-MULTI] proved from [S8-DECAY], [ZF-NEAR], [ROOT-PATHS], [S7-NB]** (`SCSparseSubNodes.lean:51`). -/
theorem pv_multi {d : ℕ} (hd : 2 ≤ d)
    (H_s8_decay : S8Stmt d)
    (H_zf_near : ZFStmt d)
    (H_root_paths : RPCStmt d)
    (H_s7_nb : S7Stmt d) :
    PVMultiStmt d :=
  pv_multi_proof hd H_s8_decay H_zf_near H_root_paths H_s7_nb

end N

end SCSparse
end CritFPTAS
