import CritFPTAS.SCSparseDefsNodes
import CritFPTAS.SCGenOrdPath

/-!
# SPARSE-CORE node [ONE-SITE] `onesite`

Proves `OneSiteStmt d` from `ZFStmt d` (`SCSparseDefsNodes.lean:159`, `proof/sparse.md:100`).
-/

set_option linter.unusedSectionVars false
set_option autoImplicit false

noncomputable section

namespace CritFPTAS
namespace SCSparse

open Finset SimpleGraph SCArms SCClock

section

variable {V : Type*} [DecidableEq V]

/-- Real root activity bounds on `[0, 1]` (`SCArmsDefs.lean:87`). -/
private lemma onesite_rootAct_bounds {d : ℕ} (hd : 2 ≤ d) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ rootAct d t ∧ rootAct d t ≤ lamc d := by
  have hlam : 0 < lamc d := lamc_pos hd
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hden : 1 ≤ 1 + t / ((d : ℝ) - 1) := by
    have : 0 ≤ t / ((d : ℝ) - 1) := div_nonneg ht0 hd1.le
    linarith
  unfold rootAct
  refine ⟨div_nonneg (mul_nonneg hlam.le (by linarith)) (by linarith), ?_⟩
  rw [div_le_iff₀ (by linarith)]
  nlinarith

/-- Strict positivity of real root activity on `[0, 1)` (`SCArmsDefs.lean:87`). -/
private lemma onesite_rootAct_pos {d : ℕ} (hd : 2 ≤ d) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    0 < rootAct d t := by
  have hlam : 0 < lamc d := lamc_pos hd
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hden : 0 < 1 + t / ((d : ℝ) - 1) := by
    have : 0 ≤ t / ((d : ℝ) - 1) := div_nonneg ht0 hd1.le
    linarith
  unfold rootAct
  exact div_pos (mul_pos hlam (by linarith)) hden

/-- Exterior activities under `LabelsAdm` lie in `[0, λ_c]` (`SCArmsDefs.lean:102-110`). -/
private lemma onesite_extAct_bounds {d : ℕ} (hd : 2 ≤ d) {a : ℝ} (ha : 0 < a)
    {X Y' Y : Finset V} (hY'Y : Y' ⊆ Y) (hYX : Y ⊆ X) {u : V → ℝ}
    (hAdm : LabelsAdm a X Y' Y u) :
    (∀ v, 0 ≤ extAct d X u v ∧ extAct d X u v ≤ lamc d) ∧
      (∀ i ∈ Y', 0 ≤ u i ∧ u i < 1 ∧ 0 < extAct d X u i) := by
  have hlam : 0 < lamc d := lamc_pos hd
  constructor
  · intro v
    unfold extAct
    split_ifs with hvX
    · have hu01 : 0 ≤ u v ∧ u v ≤ 1 := by
        by_cases hvY' : v ∈ Y'
        · exact ⟨(hAdm.1 v hvY').1, by linarith [(hAdm.1 v hvY').2]⟩
        · by_cases hvY : v ∈ Y
          · have h1 : u v = 1 := hAdm.2.1 v (mem_sdiff.2 ⟨hvY, hvY'⟩)
            rw [h1]; exact ⟨zero_le_one, le_rfl⟩
          · rcases hAdm.2.2 v (mem_sdiff.2 ⟨hvX, hvY⟩) with ⟨h0, h1⟩ | h1
            · exact ⟨h0, by linarith⟩
            · rw [h1]; exact ⟨zero_le_one, le_rfl⟩
      exact onesite_rootAct_bounds hd hu01.1 hu01.2
    · exact ⟨hlam.le, le_rfl⟩
  · intro i hi
    have hi0 : 0 ≤ u i := (hAdm.1 i hi).1
    have hi1 : u i < 1 := by linarith [(hAdm.1 i hi).2]
    have hiX : i ∈ X := hYX (hY'Y hi)
    refine ⟨hi0, hi1, ?_⟩
    unfold extAct
    rw [if_pos hiX]
    exact onesite_rootAct_pos hd hi0 hi1

/-- Active ordinary roots far from `D` survive in `J` (`proof/sparse.md:23`). -/
private lemma onesite_mem_jSet [Fintype V] {H : SimpleGraph V} [DecidableRel H.Adj]
    {X Y' D ω : Finset V} {d : ℕ} {u : V → ℝ} (hFar : FarFromD H D Y')
    (hpos : ∀ i ∈ Y', 0 < extAct d X u i) {i : V} (hi : i ∈ Y') :
    i ∈ jSet H (extAct d X u) D ω := by
  unfold jSet
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨fun hiD => (hFar i hi i hiD).1 rfl, (hpos i hi).ne', fun z hz _ => (hFar i hi z hz).2⟩

/-- `ℓ_z(0) = 1 + z/(d−1)` is nonzero on the closed tube of radius `τ ≤ 1/2` (`proof/sparse.md:95`). -/
private lemma onesite_ellC_false_ne_zero {d : ℕ} (hd : 2 ≤ d) {τ : ℝ} (hτ : τ ≤ 1 / 2)
    {z : ℂ} (hz : z ∈ InterpLog.tube τ) : ellC d z false ≠ 0 := by
  obtain ⟨x, hx0, _hx1, hzx⟩ := hz
  have hd1 : (1 : ℝ) ≤ (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hreal_ge : (1 : ℝ) ≤ 1 + x * (1 / ((d : ℝ) - 1)) := by
    have : 0 ≤ x * (1 / ((d : ℝ) - 1)) := mul_nonneg hx0 (by positivity)
    linarith
  have hdiff : ellC d z false - ellC d (x : ℂ) false =
      (z - (x : ℂ)) * ((1 / ((d : ℝ) - 1) : ℝ) : ℂ) := by
    unfold ellC xSpin
    simp only [Bool.false_eq_true, if_false]
    ring
  have hdiff_norm : ‖ellC d z false - ellC d (x : ℂ) false‖ ≤ 1 / 2 := by
    rw [hdiff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hinv : 1 / ((d : ℝ) - 1) ≤ 1 := by
      rw [div_le_one hd1_pos]; exact hd1
    calc ‖z - (x : ℂ)‖ * (1 / ((d : ℝ) - 1))
        ≤ τ * 1 := mul_le_mul hzx hinv (by positivity) (by linarith [norm_nonneg (z - (x : ℂ))])
      _ = τ := mul_one _
      _ ≤ 1 / 2 := hτ
  have hreal_norm : ‖ellC d (x : ℂ) false‖ = 1 + x * (1 / ((d : ℝ) - 1)) := by
    have heq : ellC d (x : ℂ) false = ((1 + x * (1 / ((d : ℝ) - 1)) : ℝ) : ℂ) := by
      unfold ellC xSpin
      simp only [Bool.false_eq_true, if_false]
      push_cast
      rfl
    rw [heq, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hnorm_ge : (1 / 2 : ℝ) ≤ ‖ellC d z false‖ := by
    have htri : ‖ellC d (x : ℂ) false‖ ≤
        ‖ellC d (x : ℂ) false - ellC d z false‖ + ‖ellC d z false‖ := by
      simpa [sub_add_cancel] using norm_add_le (ellC d (x : ℂ) false - ellC d z false) (ellC d z false)
    rw [norm_sub_rev] at htri
    linarith
  exact norm_pos_iff.1 (by linarith)

/-- `ℓ_u(σ) ≠ 0` at real labels `u ∈ [0, 1)` (`SCSparseDefs.lean:87`). -/
private lemma onesite_ellC_u_ne_zero {d : ℕ} (hd : 2 ≤ d) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1)
    (b : Bool) : ellC d (u : ℂ) b ≠ 0 := by
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  unfold ellC xSpin
  cases b
  · have hpos : (0 : ℝ) < 1 + u * (1 / ((d : ℝ) - 1)) := by
      have : 0 ≤ u * (1 / ((d : ℝ) - 1)) := mul_nonneg hu0 (by positivity)
      linarith
    intro h
    have h' : ((1 + u * (1 / ((d : ℝ) - 1)) : ℝ) : ℂ) = 0 := by
      push_cast at h ⊢; simpa using h
    exact hpos.ne' (Complex.ofReal_eq_zero.1 h')
  · have hpos : (0 : ℝ) < 1 - u := by linarith
    intro h
    have h' : ((1 - u : ℝ) : ℂ) = 0 := by
      push_cast at h ⊢; simpa [sub_eq_add_neg] using h
    exact hpos.ne' (Complex.ofReal_eq_zero.1 h')

/-- Nonvanishing of `fNum` at reference labels `cl u` (`SCSparseDefs.lean:192`). -/
private lemma onesite_fNum_cl_u_ne_zero [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (X : Finset V) {d : ℕ} (hd : 2 ≤ d) (u : V → ℝ) (Y' D ω : Finset V)
    (hact : ∀ v, 0 ≤ extAct d X u v) (hu : ∀ i ∈ Y', 0 ≤ u i ∧ u i < 1) :
    fNum H X d u Y' D ω (cl u) ≠ 0 := by
  have hnum : fNum H X d u Y' D ω (cl u) =
      ((∑ I ∈ indepSets H (jSet H (extAct d X u) D ω), ∏ v ∈ I, extAct d X u v : ℝ) : ℂ) := by
    unfold fNum
    push_cast
    refine sum_congr rfl fun I _ => ?_
    have h1 : ∏ k ∈ Y', ellC d (cl u k) (decide (k ∈ I)) / ellC d (u k : ℂ) (decide (k ∈ I)) = 1 :=
      prod_eq_one fun k hk => by
        simpa [cl] using div_self (onesite_ellC_u_ne_zero hd (hu k hk).1 (hu k hk).2 (decide (k ∈ I)))
    rw [h1, mul_one]
  have hpos : (1 : ℝ) ≤ ∑ I ∈ indepSets H (jSet H (extAct d X u) D ω), ∏ v ∈ I, extAct d X u v := by
    have h0 : (∅ : Finset V) ∈ indepSets H (jSet H (extAct d X u) D ω) :=
      mem_indepSets.2 ⟨empty_subset _, fun x hx => absurd hx (notMem_empty x)⟩
    have := single_le_sum (f := fun I => ∏ v ∈ I, extAct d X u v)
      (fun I _ => prod_nonneg fun v _ => hact v) h0
    simpa using this
  rw [hnum]
  exact_mod_cast (show (∑ I ∈ indepSets H (jSet H (extAct d X u) D ω), ∏ v ∈ I, extAct d X u v) ≠ 0
    by linarith)

/-- Pointwise identity between `rootAct` and `rootActC` at an occupied root (`SCSparseN_fw_zf.lean:22`). -/
private lemma onesite_fw_zf_point {d : ℕ} {u : ℝ} {y : ℂ} (hu1 : u ≠ 1)
    (hu0 : ellC d (u : ℂ) false ≠ 0) (hy0 : ellC d y false ≠ 0) :
    ((rootAct d u : ℝ) : ℂ) * (ellC d y true / ellC d (u : ℂ) true) =
      ellC d y false / ellC d (u : ℂ) false * rootActC d y := by
  have hu1' : (1 : ℂ) - (u : ℂ) ≠ 0 := by
    intro h; apply hu1; exact_mod_cast (sub_eq_zero.1 h).symm
  unfold ellC xSpin at *
  unfold rootAct rootActC
  simp only [Bool.false_eq_true, if_false, if_true] at *
  push_cast at *
  have e1 : (1 : ℂ) + (u : ℂ) * -1 = 1 - u := by ring
  have e2 : (1 : ℂ) + y * -1 = 1 - y := by ring
  have e3 : (1 : ℂ) + (u : ℂ) / ((d : ℂ) - 1) = 1 + (u : ℂ) * (1 / ((d : ℂ) - 1)) := by ring
  have e4 : (1 : ℂ) + y / ((d : ℂ) - 1) = 1 + y * (1 / ((d : ℂ) - 1)) := by ring
  have hu0' : (1 : ℂ) + (u : ℂ) / ((d : ℂ) - 1) ≠ 0 := by rw [e3]; exact hu0
  have hy0' : (1 : ℂ) + y / ((d : ℂ) - 1) ≠ 0 := by rw [e4]; exact hy0
  rw [e1, e2, div_mul_div_comm, mul_div_assoc]
  field_simp

/-- Partition-function form of `fNum` (`SCSparseDefsNodes.lean:115`, `proof/sparse.md:13`). -/
private lemma onesite_fw_zf [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (X : Finset V) (d : ℕ) (u : V → ℝ) (Y' D ω : Finset V)
    (hY : ∀ i ∈ Y', i ∈ X ∧ u i ≠ 1 ∧ ellC d (u i : ℂ) false ≠ 0)
    (y : V → ℂ) (hy : ∀ i ∈ Y', ellC d (y i) false ≠ 0) :
    fNum H X d u Y' D ω y =
      (∏ i ∈ Y', ellC d (y i) false / ellC d (u i : ℂ) false) *
        SCGen.Zf H (actLab X d u Y' y) (jSet H (extAct d X u) D ω) := by
  classical
  unfold fNum SCGen.Zf
  rw [mul_sum]
  refine sum_congr rfl fun I _ => ?_
  have hY1 : ∏ k ∈ Y', ellC d (y k) (decide (k ∈ I)) / ellC d (u k : ℂ) (decide (k ∈ I)) =
      (∏ k ∈ Y'.filter (· ∈ I), ellC d (y k) true / ellC d (u k : ℂ) true) *
        ∏ k ∈ Y'.filter (· ∉ I), ellC d (y k) false / ellC d (u k : ℂ) false := by
    rw [← prod_filter_mul_prod_filter_not Y' (· ∈ I)]
    congr 1
    · exact prod_congr rfl fun k hk => by rw [decide_eq_true (mem_filter.1 hk).2]
    · exact prod_congr rfl fun k hk => by rw [decide_eq_false (mem_filter.1 hk).2]
  have hY2 : ∏ k ∈ Y', ellC d (y k) false / ellC d (u k : ℂ) false =
      (∏ k ∈ Y'.filter (· ∈ I), ellC d (y k) false / ellC d (u k : ℂ) false) *
        ∏ k ∈ Y'.filter (· ∉ I), ellC d (y k) false / ellC d (u k : ℂ) false :=
    (prod_filter_mul_prod_filter_not Y' (· ∈ I) _).symm
  have hI1 : ((∏ v ∈ I, extAct d X u v : ℝ) : ℂ) =
      (∏ v ∈ I.filter (· ∈ Y'), ((extAct d X u v : ℝ) : ℂ)) *
        ∏ v ∈ I.filter (· ∉ Y'), ((extAct d X u v : ℝ) : ℂ) := by
    push_cast
    exact (prod_filter_mul_prod_filter_not I (· ∈ Y') _).symm
  have hI2 : ∏ v ∈ I, actLab X d u Y' y v =
      (∏ v ∈ I.filter (· ∈ Y'), rootActC d (y v)) *
        ∏ v ∈ I.filter (· ∉ Y'), ((extAct d X u v : ℝ) : ℂ) := by
    rw [← prod_filter_mul_prod_filter_not I (· ∈ Y')]
    congr 1
    · exact prod_congr rfl fun v hv => by unfold actLab; rw [if_pos (mem_filter.1 hv).2]
    · exact prod_congr rfl fun v hv => by unfold actLab; rw [if_neg (mem_filter.1 hv).2]
  have hfil : I.filter (· ∈ Y') = Y'.filter (· ∈ I) := by
    ext v; simp [and_comm]
  have hpt : (∏ v ∈ Y'.filter (· ∈ I), ((extAct d X u v : ℝ) : ℂ)) *
      ∏ k ∈ Y'.filter (· ∈ I), ellC d (y k) true / ellC d (u k : ℂ) true =
      (∏ k ∈ Y'.filter (· ∈ I), ellC d (y k) false / ellC d (u k : ℂ) false) *
        ∏ v ∈ Y'.filter (· ∈ I), rootActC d (y v) := by
    rw [← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun k hk => ?_
    have hkY := (mem_filter.1 hk).1
    obtain ⟨hkX, hu1, hu0⟩ := hY k hkY
    have hext : extAct d X u k = rootAct d (u k) := by unfold extAct; rw [if_pos hkX]
    rw [hext]
    exact onesite_fw_zf_point hu1 hu0 (hy k hkY)
  rw [hY1, hI1, hY2, hI2, hfil]
  calc (∏ v ∈ Y'.filter (· ∈ I), ((extAct d X u v : ℝ) : ℂ)) *
        (∏ v ∈ I.filter (· ∉ Y'), ((extAct d X u v : ℝ) : ℂ)) *
        ((∏ k ∈ Y'.filter (· ∈ I), ellC d (y k) true / ellC d (u k : ℂ) true) *
          ∏ k ∈ Y'.filter (· ∉ I), ellC d (y k) false / ellC d (u k : ℂ) false)
      = ((∏ v ∈ Y'.filter (· ∈ I), ((extAct d X u v : ℝ) : ℂ)) *
          ∏ k ∈ Y'.filter (· ∈ I), ellC d (y k) true / ellC d (u k : ℂ) true) *
        ((∏ v ∈ I.filter (· ∉ Y'), ((extAct d X u v : ℝ) : ℂ)) *
          ∏ k ∈ Y'.filter (· ∉ I), ellC d (y k) false / ellC d (u k : ℂ) false) := by ring
    _ = _ := by rw [hpt]; ring

/-- Congruence of `SCGen.Zf` on subsets (`SCGenOrdPath.lean:70`). -/
private lemma onesite_Zf_congr {H : SimpleGraph V} [DecidableRel H.Adj]
    {b₁ b₂ : V → ℂ} {R : Finset V} (hb : ∀ v ∈ R, b₁ v = b₂ v) :
    SCGen.Zf H b₁ R = SCGen.Zf H b₂ R := by
  unfold SCGen.Zf
  refine sum_congr rfl fun I hI => prod_congr rfl fun v hv =>
    hb v ((SCGen.op_mem_indepSets.1 hI).1 hv)

/-- Congruence of `SCGen.vacf` on subsets (`SCGenOrdPath.lean:88`). -/
private lemma onesite_vacf_congr {H : SimpleGraph V} [DecidableRel H.Adj]
    {b₁ b₂ : V → ℂ} {R : Finset V} (hb : ∀ v ∈ R, b₁ v = b₂ v) (v : V) :
    SCGen.vacf H b₁ R v = SCGen.vacf H b₂ R v := by
  unfold SCGen.vacf
  rw [onesite_Zf_congr (fun w hw => hb w (erase_subset v R hw)), onesite_Zf_congr hb]

/-- Coercion of real `SCGen.Zf` into `ℂ` (`SCGenOrdPath.lean:70`). -/
private lemma onesite_Zf_ofReal {H : SimpleGraph V} [DecidableRel H.Adj]
    (b : V → ℝ) (R : Finset V) :
    SCGen.Zf H (fun v => (b v : ℂ)) R = ((SCGen.Zf H b R : ℝ) : ℂ) := by
  unfold SCGen.Zf
  push_cast
  rfl

/-- Coercion of real `SCGen.vacf` into `ℂ` (`SCGenOrdPath.lean:88`). -/
private lemma onesite_vacf_ofReal {H : SimpleGraph V} [DecidableRel H.Adj]
    (b : V → ℝ) (R : Finset V) (v : V) :
    SCGen.vacf H (fun w => (b w : ℂ)) R v = ((SCGen.vacf H b R v : ℝ) : ℂ) := by
  unfold SCGen.vacf
  rw [onesite_Zf_ofReal, onesite_Zf_ofReal]
  push_cast
  rfl

/-- `actC` at real labels `cl x` is the coercion of real activities (`SCSparseDefs.lean:212`). -/
private lemma onesite_actC_cl (d : ℕ) (b₀ : V → ℝ) (Ch : Finset V) (x : V → ℝ) :
    actC d b₀ Ch (cl x) = fun v => ((if v ∈ Ch then rootAct d (x v) else b₀ v : ℝ) : ℂ) := by
  funext v
  unfold actC cl rootActC rootAct
  split_ifs <;> push_cast <;> rfl

/-- Elementary binomial bound `(1 + ε)^n − 1 ≤ 2^n ε` for `ε ∈ [0, 1]`. -/
private lemma onesite_pow_sub_one_le (n : ℕ) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    (1 + ε) ^ n - 1 ≤ (2 : ℝ) ^ n * ε := by
  induction n with
  | zero => simp [hε0]
  | succ n ih =>
    have hpow : (1 + ε) ^ n ≤ (2 : ℝ) ^ n :=
      pow_le_pow_left₀ (by linarith) (by linarith) n
    have hstep : (1 + ε) ^ (n + 1) - 1 = ((1 + ε) ^ n - 1) + ε * (1 + ε) ^ n := by ring
    rw [hstep, pow_succ]
    nlinarith

/-- Norm bound for a product of complex factors bounded by `1 + ε`. -/
private lemma onesite_list_prod_norm_le {α : Type*} (L : List α) (f : α → ℂ) {r : ℝ}
    (hr : 0 ≤ r) (hf : ∀ p ∈ L, ‖f p‖ ≤ r) :
    ‖(L.map f).prod‖ ≤ r ^ L.length := by
  induction L with
  | nil => simp
  | cons p L ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, norm_mul, pow_succ']
    refine mul_le_mul (hf p List.mem_cons_self)
      (ih fun q hq => hf q (List.mem_cons_of_mem p hq)) (norm_nonneg _) hr

/-- Perturbation bound for a finite product of factors close to norm-`≤ 1` values. -/
private lemma onesite_list_prod_sub_le {α : Type*} (L : List α) (f g : α → ℂ) {ε : ℝ}
    (hε : 0 ≤ ε) (hg : ∀ p ∈ L, ‖g p‖ ≤ 1) (hfg : ∀ p ∈ L, ‖f p - g p‖ ≤ ε) :
    ‖(L.map f).prod - (L.map g).prod‖ ≤ (1 + ε) ^ L.length - 1 := by
  induction L with
  | nil => simp
  | cons p L ih =>
    have hf_le : ∀ q ∈ L, ‖f q‖ ≤ 1 + ε := by
      intro q hq
      have h1 := hfg q (List.mem_cons_of_mem p hq)
      have h2 := hg q (List.mem_cons_of_mem p hq)
      have htri : ‖f q‖ ≤ ‖f q - g q‖ + ‖g q‖ := by
        simpa [sub_add_cancel] using norm_add_le (f q - g q) (g q)
      linarith
    have hprod_f : ‖(L.map f).prod‖ ≤ (1 + ε) ^ L.length :=
      onesite_list_prod_norm_le L f (by linarith) hf_le
    have hih := ih (fun q hq => hg q (List.mem_cons_of_mem p hq))
      (fun q hq => hfg q (List.mem_cons_of_mem p hq))
    have hsplit : f p * (L.map f).prod - g p * (L.map g).prod =
        (f p - g p) * (L.map f).prod + g p * ((L.map f).prod - (L.map g).prod) := by ring
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    rw [hsplit]
    have h1 : ‖(f p - g p) * (L.map f).prod‖ ≤ ε * (1 + ε) ^ L.length := by
      rw [norm_mul]
      exact mul_le_mul (hfg p List.mem_cons_self) hprod_f (norm_nonneg _) hε
    have h2 : ‖g p * ((L.map f).prod - (L.map g).prod)‖ ≤ 1 * ((1 + ε) ^ L.length - 1) := by
      rw [norm_mul]
      exact mul_le_mul (hg p List.mem_cons_self) hih (norm_nonneg _) zero_le_one
    have htri := norm_add_le ((f p - g p) * (L.map f).prod)
      (g p * ((L.map f).prod - (L.map g).prod))
    rw [pow_succ']
    linarith

/-- Product of real numbers in `[0, 1]` lies in `[0, 1]`. -/
private lemma onesite_list_prod_real_bounds {α : Type*} (L : List α) (g : α → ℝ)
    (hg : ∀ p ∈ L, 0 ≤ g p ∧ g p ≤ 1) :
    0 ≤ (L.map g).prod ∧ (L.map g).prod ≤ 1 := by
  induction L with
  | nil => simp
  | cons p L ih =>
    obtain ⟨hp0, hp1⟩ := hg p List.mem_cons_self
    obtain ⟨hL0, hL1⟩ := ih fun q hq => hg q (List.mem_cons_of_mem p hq)
    simp only [List.map_cons, List.prod_cons]
    exact ⟨mul_nonneg hp0 hL0, by nlinarith⟩

/-- Isolating site `i ∈ Y'` in `fNum` (`proof/sparse.md:100`). -/
private lemma onesite_factor_eq [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (X : Finset V) (d : ℕ) (u : V → ℝ) (Y' D ω : Finset V)
    (hY : ∀ k ∈ Y', k ∈ X ∧ u k ≠ 1 ∧ ellC d (u k : ℂ) false ≠ 0)
    (y : V → ℂ) (hy : ∀ k ∈ Y', ellC d (y k) false ≠ 0)
    {i : V} (hi : i ∈ Y') (hiJ : i ∈ jSet H (extAct d X u) D ω)
    (hZ : ∀ R ⊆ jSet H (extAct d X u) D ω, SCGen.Zf H (actLab X d u Y' y) R ≠ 0) :
    let J := jSet H (extAct d X u) D ω
    let l := ((J.erase i).filter (H.Adj i)).toList
    let W := ((SCGen.kids (J.erase i) l).map
      (fun p => SCGen.vacf H (actLab X d u Y' y) p.1 p.2)).prod
    fNum H X d u Y' D ω y =
      ((∏ k ∈ Y'.erase i, ellC d (y k) false / ellC d (u k : ℂ) false) /
          ellC d (u i : ℂ) false * SCGen.Zf H (actLab X d u Y' y) (J.erase i)) *
        ((1 + y i / ((d : ℂ) - 1)) + (lamc d : ℂ) * (1 - y i) * W) := by
  intro J l W
  have hl : (J.erase i) \ l.toFinset = delN H J i := by
    ext x
    simp only [l, mem_sdiff, List.mem_toFinset, mem_toList, mem_filter, delN, mem_erase]
    tauto
  have hZf : SCGen.Zf H (actLab X d u Y' y) J =
      SCGen.Zf H (actLab X d u Y' y) (J.erase i) * (1 + rootActC d (y i) * W) := by
    rw [SCGen.Zf_delete (actLab X d u Y' y) hiJ,
      SCGen.vacf_kids_prod (actLab X d u Y' y) l hl hZ]
    have hact_i : actLab X d u Y' y i = rootActC d (y i) := by
      unfold actLab; rw [if_pos hi]
    rw [hact_i]
    ring
  have hell_eq : ellC d (y i) false = 1 + y i / ((d : ℂ) - 1) := by
    unfold ellC xSpin
    simp only [Bool.false_eq_true, if_false]
    push_cast
    ring
  have hden_ne : (1 : ℂ) + y i / ((d : ℂ) - 1) ≠ 0 := by
    rw [← hell_eq]; exact hy i hi
  have hell_mul : ellC d (y i) false * rootActC d (y i) = (lamc d : ℂ) * (1 - y i) := by
    rw [hell_eq]
    unfold rootActC
    exact mul_div_cancel₀ _ hden_ne
  rw [onesite_fw_zf H X d u Y' D ω hY y hy, ← mul_prod_erase Y' _ hi, hZf]
  have hstep : ellC d (y i) false * (1 + rootActC d (y i) * W) =
      (1 + y i / ((d : ℂ) - 1)) + (lamc d : ℂ) * (1 - y i) * W := by
    calc ellC d (y i) false * (1 + rootActC d (y i) * W)
        = ellC d (y i) false + (ellC d (y i) false * rootActC d (y i)) * W := by ring
      _ = (1 + y i / ((d : ℂ) - 1)) + (lamc d : ℂ) * (1 - y i) * W := by
          rw [hell_mul, hell_eq]
  calc ellC d (y i) false / ellC d (u i : ℂ) false *
        (∏ k ∈ Y'.erase i, ellC d (y k) false / ellC d (u k : ℂ) false) *
        (SCGen.Zf H (actLab X d u Y' y) (J.erase i) * (1 + rootActC d (y i) * W))
      = ((∏ k ∈ Y'.erase i, ellC d (y k) false / ellC d (u k : ℂ) false) /
          ellC d (u i : ℂ) false * SCGen.Zf H (actLab X d u Y' y) (J.erase i)) *
        (ellC d (y i) false * (1 + rootActC d (y i) * W)) := by ring
    _ = _ := by rw [hstep]

/-- Two-sided modulus bound on `(1 + z/(d−1)) + λ_c(1 − z)W` (`proof/sparse.md:100`). -/
private lemma onesite_g_bounds {d : ℕ} (hd : 2 ≤ d) {τ ε : ℝ} (hτ0 : 0 ≤ τ)
    (hτ1 : τ ≤ 1 / 2) (hτ2 : τ ≤ 1 / (4 * (1 + lamc d)))
    (hε2 : ε ≤ 1 / (8 * lamc d * (2 : ℝ) ^ (d + 1)))
    {z W : ℂ} {W₀ : ℝ} (hz : z ∈ InterpLog.tube τ) (hW₀ : 0 ≤ W₀ ∧ W₀ ≤ 1)
    (hWW₀ : ‖W - (W₀ : ℂ)‖ ≤ (2 : ℝ) ^ (d + 1) * ε) :
    (1 / 2 : ℝ) ≤ ‖(1 + z / ((d : ℂ) - 1)) + (lamc d : ℂ) * (1 - z) * W‖ ∧
      ‖(1 + z / ((d : ℂ) - 1)) + (lamc d : ℂ) * (1 - z) * W‖ ≤ 5 / 2 + lamc d := by
  obtain ⟨t, ht0, ht1, hzt⟩ := hz
  have hlam : 0 < lamc d := lamc_pos hd
  have hd1 : (1 : ℝ) ≤ (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  set gC : ℂ := (1 + z / ((d : ℂ) - 1)) + (lamc d : ℂ) * (1 - z) * W
  set gR : ℝ := (1 + t / ((d : ℝ) - 1)) + lamc d * (1 - t) * W₀
  have ht_div_nonneg : 0 ≤ t / ((d : ℝ) - 1) := div_nonneg ht0 hd1_pos.le
  have ht_div_le : t / ((d : ℝ) - 1) ≤ 1 := by
    rw [div_le_one hd1_pos]; linarith
  have hterm_nonneg : 0 ≤ lamc d * (1 - t) * W₀ :=
    mul_nonneg (mul_nonneg hlam.le (by linarith)) hW₀.1
  have hterm_le : lamc d * (1 - t) * W₀ ≤ lamc d := by
    have h1 : lamc d * (1 - t) ≤ lamc d := by nlinarith
    calc lamc d * (1 - t) * W₀ ≤ lamc d * 1 := mul_le_mul h1 hW₀.2 hW₀.1 hlam.le
      _ = lamc d := mul_one _
  have hgR_ge : 1 ≤ gR := by linarith
  have hgR_le : gR ≤ 2 + lamc d := by linarith
  have hdiff_eq : gC - (gR : ℂ) =
      (z - (t : ℂ)) / ((d : ℂ) - 1) +
        (lamc d : ℂ) * ((1 - z) * (W - (W₀ : ℂ)) - (z - (t : ℂ)) * (W₀ : ℂ)) := by
    simp only [gC, gR]
    push_cast
    ring
  have h1z_le : ‖(1 : ℂ) - z‖ ≤ 2 := by
    have heq : (1 : ℂ) - z = ((1 - t : ℝ) : ℂ) - (z - (t : ℂ)) := by push_cast; ring
    rw [heq]
    have htri := norm_sub_le ((1 - t : ℝ) : ℂ) (z - (t : ℂ))
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)] at htri
    linarith
  have hpart1 : ‖(z - (t : ℂ)) / ((d : ℂ) - 1)‖ ≤ τ := by
    rw [norm_div]
    have hd_norm : ‖((d : ℂ) - 1)‖ = (d : ℝ) - 1 := by
      have : ((d : ℂ) - 1) = (((d : ℝ) - 1 : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.norm_real, Real.norm_of_nonneg hd1_pos.le]
    rw [hd_norm, div_le_iff₀ hd1_pos]
    nlinarith
  have hpart2 : ‖(lamc d : ℂ) * ((1 - z) * (W - (W₀ : ℂ)) - (z - (t : ℂ)) * (W₀ : ℂ))‖ ≤
      lamc d * (2 * ((2 : ℝ) ^ (d + 1) * ε) + τ) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam.le]
    refine mul_le_mul_of_nonneg_left ?_ hlam.le
    have htri := norm_sub_le ((1 - z) * (W - (W₀ : ℂ))) ((z - (t : ℂ)) * (W₀ : ℂ))
    have ha : ‖(1 - z) * (W - (W₀ : ℂ))‖ ≤ 2 * ((2 : ℝ) ^ (d + 1) * ε) := by
      rw [norm_mul]
      exact mul_le_mul h1z_le hWW₀ (norm_nonneg _) (by positivity)
    have hb : ‖(z - (t : ℂ)) * (W₀ : ℂ)‖ ≤ τ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hW₀.1]
      calc ‖z - (t : ℂ)‖ * W₀ ≤ τ * 1 := mul_le_mul hzt hW₀.2 hW₀.1 hτ0
        _ = τ := mul_one _
    linarith
  have hτ_term : (1 + lamc d) * τ ≤ 1 / 4 := by
    have hpos : 0 < 1 + lamc d := by linarith
    have h := mul_le_mul_of_nonneg_left hτ2 hpos.le
    have hsimp : (1 + lamc d) * (1 / (4 * (1 + lamc d))) = 1 / 4 := by field_simp
    linarith
  have hε_term : 2 * lamc d * (2 : ℝ) ^ (d + 1) * ε ≤ 1 / 4 := by
    have hpos : 0 < 2 * lamc d * (2 : ℝ) ^ (d + 1) := by positivity
    have h := mul_le_mul_of_nonneg_left hε2 hpos.le
    have hsimp : 2 * lamc d * (2 : ℝ) ^ (d + 1) * (1 / (8 * lamc d * (2 : ℝ) ^ (d + 1))) = 1 / 4 := by
      field_simp; ring
    linarith
  have hdiff_le : ‖gC - (gR : ℂ)‖ ≤ 1 / 2 := by
    rw [hdiff_eq]
    have htri := norm_add_le ((z - (t : ℂ)) / ((d : ℂ) - 1))
      ((lamc d : ℂ) * ((1 - z) * (W - (W₀ : ℂ)) - (z - (t : ℂ)) * (W₀ : ℂ)))
    nlinarith
  have hgR_norm : ‖(gR : ℂ)‖ = gR := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  constructor
  · have htri : ‖(gR : ℂ)‖ ≤ ‖(gR : ℂ) - gC‖ + ‖gC‖ := by
      simpa [sub_add_cancel] using norm_add_le ((gR : ℂ) - gC) gC
    rw [norm_sub_rev, hgR_norm] at htri
    linarith
  · have htri : ‖gC‖ ≤ ‖gC - (gR : ℂ)‖ + ‖(gR : ℂ)‖ := by
      simpa [sub_add_cancel] using norm_add_le (gC - (gR : ℂ)) (gR : ℂ)
    rw [hgR_norm] at htri
    linarith

end

/-- **[ONE-SITE]** (`SCSparseDefsNodes.lean:159`, `proof/sparse.md:100`). -/
theorem onesite_proof {d : ℕ} (hd : 2 ≤ d) (H_zf_near : ZFStmt d) : OneSiteStmt d := by
  intro a ha
  have hlam : 0 < lamc d := lamc_pos hd
  let ε : ℝ := min 1 (1 / (8 * lamc d * (2 : ℝ) ^ (d + 1)))
  have hε_pos : 0 < ε := lt_min zero_lt_one (by positivity)
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hε2 : ε ≤ 1 / (8 * lamc d * (2 : ℝ) ^ (d + 1)) := min_le_right _ _
  obtain ⟨L₀, hL₀⟩ := H_zf_near ε hε_pos
  refine ⟨L₀, fun L hL => ?_⟩
  obtain ⟨τ_zf, hτ_zf_pos, hZF⟩ := hL₀ L hL
  let τ : ℝ := min τ_zf (min (1 / 2) (1 / (4 * (1 + lamc d))))
  let C₁ : ℝ := 5 + 2 * lamc d
  let C : ℝ := 2 * C₁
  have hτ_pos : 0 < τ :=
    lt_min hτ_zf_pos (lt_min (by norm_num) (by positivity))
  have hτ_zf : τ ≤ τ_zf := min_le_left _ _
  have hτ1 : τ ≤ 1 / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hτ2 : τ ≤ 1 / (4 * (1 + lamc d)) := le_trans (min_le_right _ _) (min_le_right _ _)
  have hC₁_pos : 0 ≤ C₁ := by linarith
  have hC_nonneg : 0 ≤ C := by linarith
  refine ⟨τ, C, hτ_pos, hC_nonneg, ?_⟩
  intro V _ _ H _ X par hdeg hBFS Y' Y hY'Y hYX hFar u hAdm ω
  set D := crowdSet H X par L
  set J := jSet H (extAct d X u) D ω
  have hY'X : Y' ⊆ X := hY'Y.trans hYX
  obtain ⟨hb0, huY'⟩ := onesite_extAct_bounds hd ha hY'Y hYX hAdm
  have hJ_notD : ∀ v ∈ J, v ∉ D := fun v hv => (mem_filter.1 hv).2.1
  have hY'J : ∀ i ∈ Y', i ∈ J := fun i hi =>
    onesite_mem_jSet hFar (fun k hk => (huY' k hk).2.2) hi
  have hY_cond : ∀ k ∈ Y', k ∈ X ∧ u k ≠ 1 ∧ ellC d (u k : ℂ) false ≠ 0 := fun k hk =>
    ⟨hY'X hk, (huY' k hk).2.1.ne, onesite_ellC_u_ne_zero hd (huY' k hk).1 (huY' k hk).2.1 false⟩
  have hfNum_u_ne : fNum H X d u Y' D ω (cl u) ≠ 0 :=
    onesite_fNum_cl_u_ne_zero H X hd u Y' D ω (fun v => (hb0 v).1)
      (fun k hk => ⟨(huY' k hk).1, (huY' k hk).2.1⟩)
  have hinDom_zf : ∀ {y : V → ℂ}, InDom τ Y' y → InDom τ_zf Y' y := by
    intro y hy i hi
    obtain ⟨x, hx0, hx1, hxy⟩ := hy i hi
    exact ⟨x, hx0, hx1, le_trans hxy hτ_zf⟩
  have hZF_y : ∀ {y : V → ℂ}, InDom τ Y' y →
      ∀ R ⊆ J, SCGen.Zf H (actLab X d u Y' y) R ≠ 0 := fun hy =>
    (hZF V H X par hdeg hBFS J hJ_notD (extAct d X u) hb0 Y' hY'X _ (hinDom_zf hy)).1
  have hFw_ne : ∀ y, InDom τ Y' y → Fw H X d u Y' D ω y ≠ 0 := by
    intro y hy
    have hy0 : ∀ k ∈ Y', ellC d (y k) false ≠ 0 := fun k hk =>
      onesite_ellC_false_ne_zero hd hτ1 (hy k hk)
    unfold Fw
    refine div_ne_zero ?_ hfNum_u_ne
    rw [onesite_fw_zf H X d u Y' D ω hY_cond y hy0]
    refine mul_ne_zero ?_ (hZF_y hy J subset_rfl)
    exact prod_ne_zero_iff.2 fun k hk => div_ne_zero (hy0 k hk) (hY_cond k hk).2.2
  have hratio_C₁ : ∀ y y' : V → ℂ, InDom τ Y' y → InDom τ Y' y' →
      ∀ i ∈ Y', (∀ v ∈ Y', v ≠ i → y' v = y v) →
        ‖Fw H X d u Y' D ω y'‖ ≤ C₁ * ‖Fw H X d u Y' D ω y‖ := by
    intro y y' hy hy' i hi hagree
    have hy0 : ∀ k ∈ Y', ellC d (y k) false ≠ 0 := fun k hk =>
      onesite_ellC_false_ne_zero hd hτ1 (hy k hk)
    have hy'0 : ∀ k ∈ Y', ellC d (y' k) false ≠ 0 := fun k hk =>
      onesite_ellC_false_ne_zero hd hτ1 (hy' k hk)
    -- Choose real labels `x` in `[0, 1]` within `τ` of `y` on `Y'`.
    classical
    let x : V → ℝ := fun k =>
      if hk : k ∈ Y' then Classical.choose (hy k hk) else 0
    have hx_spec : ∀ k ∈ Y', 0 ≤ x k ∧ x k ≤ 1 ∧ ‖y k - (x k : ℂ)‖ ≤ τ := by
      intro k hk
      simpa only [x, dif_pos hk] using Classical.choose_spec (hy k hk)
    have hx_zf : ∀ k ∈ Y', 0 ≤ x k ∧ x k ≤ 1 ∧ ‖y k - (x k : ℂ)‖ ≤ τ_zf := fun k hk =>
      ⟨(hx_spec k hk).1, (hx_spec k hk).2.1, le_trans (hx_spec k hk).2.2 hτ_zf⟩
    have hvac_close :=
      (hZF V H X par hdeg hBFS J hJ_notD (extAct d X u) hb0 Y' hY'X y (hinDom_zf hy)).2 x hx_zf
    let l : List V := ((J.erase i).filter (H.Adj i)).toList
    have hl_nodup : l.Nodup := nodup_toList _
    have hl_mem : ∀ v ∈ l, v ∈ J.erase i := fun v hv => (mem_filter.1 (mem_toList.1 hv)).1
    have hl_len : l.length ≤ d + 1 := by
      have hsub : (J.erase i).filter (H.Adj i) ⊆ H.neighborFinset i := by
        intro v hv
        exact (mem_neighborFinset H i v).2 (mem_filter.1 hv).2
      calc l.length = ((J.erase i).filter (H.Adj i)).card := length_toList _
        _ ≤ (H.neighborFinset i).card := card_le_card hsub
        _ = H.degree i := card_neighborFinset_eq_degree H i
        _ ≤ d + 1 := hdeg i
    let kidsL := SCGen.kids (J.erase i) l
    let W : ℂ := (kidsL.map (fun p => SCGen.vacf H (actLab X d u Y' y) p.1 p.2)).prod
    let W' : ℂ := (kidsL.map (fun p => SCGen.vacf H (actLab X d u Y' y') p.1 p.2)).prod
    let bx : V → ℝ := fun v => if v ∈ Y' then rootAct d (x v) else extAct d X u v
    have hbx : ∀ v, 0 ≤ bx v ∧ bx v ≤ lamc d := by
      intro v
      dsimp only [bx]
      split_ifs with hv
      · exact onesite_rootAct_bounds hd (hx_spec v hv).1 (hx_spec v hv).2.1
      · exact hb0 v
    let W₀ : ℝ := (kidsL.map (fun p => SCGen.vacf H bx p.1 p.2)).prod
    have hW₀_bounds : 0 ≤ W₀ ∧ W₀ ≤ 1 := by
      refine onesite_list_prod_real_bounds kidsL (fun p => SCGen.vacf H bx p.1 p.2) fun p _ => ?_
      have hvb := SCGen.vacf_bounds (G := H) (fun v => (hbx v).1) (fun v => (hbx v).2) p.1 p.2
      exact ⟨le_trans (by positivity) hvb.1, hvb.2⟩
    have hWW₀ : ‖W - (W₀ : ℂ)‖ ≤ (2 : ℝ) ^ (d + 1) * ε := by
      have hW₀_cast : (W₀ : ℂ) =
          (kidsL.map (fun p => ((SCGen.vacf H bx p.1 p.2 : ℝ) : ℂ))).prod := by
        dsimp only [W₀]
        generalize kidsL = L
        induction L with
        | nil => simp
        | cons p L ih => simp [ih]
      rw [hW₀_cast]
      have hg_le : ∀ p ∈ kidsL, ‖((SCGen.vacf H bx p.1 p.2 : ℝ) : ℂ)‖ ≤ 1 := by
        intro p _
        have hvb := SCGen.vacf_bounds (G := H) (fun v => (hbx v).1) (fun v => (hbx v).2) p.1 p.2
        rw [Complex.norm_real, Real.norm_of_nonneg (le_trans (by positivity) hvb.1)]
        exact hvb.2
      have hfg_le : ∀ p ∈ kidsL,
          ‖SCGen.vacf H (actLab X d u Y' y) p.1 p.2 - ((SCGen.vacf H bx p.1 p.2 : ℝ) : ℂ)‖ ≤ ε := by
        intro p hp
        have hp1 : p.1 ⊆ J := (SCGen.mem_kids hp).1.trans (erase_subset i J)
        have hp2 : p.2 ∈ p.1 := SCGen.kids_root_mem hl_mem hl_nodup hp
        have hclose := hvac_close p.1 hp1 p.2 hp2
        rw [onesite_actC_cl, onesite_vacf_ofReal] at hclose
        exact hclose
      have hprod_le := onesite_list_prod_sub_le kidsL
        (fun p => SCGen.vacf H (actLab X d u Y' y) p.1 p.2)
        (fun p => ((SCGen.vacf H bx p.1 p.2 : ℝ) : ℂ)) hε_pos.le hg_le hfg_le
      have hkids_len : kidsL.length ≤ d + 1 := by
        dsimp only [kidsL]
        rw [SCGen.length_kids]
        exact hl_len
      have hpow_mono : (1 + ε) ^ kidsL.length ≤ (1 + ε) ^ (d + 1) :=
        pow_le_pow_right₀ (by linarith) hkids_len
      have hpow_le := onesite_pow_sub_one_le (d + 1) hε_pos.le hε1
      linarith
    have hact_eq : ∀ v ∈ J.erase i, actLab X d u Y' y' v = actLab X d u Y' y v := by
      intro v hv
      have hvi : v ≠ i := (mem_erase.1 hv).1
      unfold actLab
      split_ifs with hvY'
      · rw [hagree v hvY' hvi]
      · rfl
    have hW_eq : W' = W := by
      dsimp only [W', W]
      refine congrArg (fun l : List ℂ => l.prod) ?_
      refine List.map_congr_left fun p hp => ?_
      exact onesite_vacf_congr (fun v hv => hact_eq v ((SCGen.mem_kids hp).1 hv)) p.2
    have hZf_erase_eq : SCGen.Zf H (actLab X d u Y' y') (J.erase i) =
        SCGen.Zf H (actLab X d u Y' y) (J.erase i) :=
      onesite_Zf_congr hact_eq
    have hprod_erase_eq :
        ∏ k ∈ Y'.erase i, ellC d (y' k) false / ellC d (u k : ℂ) false =
          ∏ k ∈ Y'.erase i, ellC d (y k) false / ellC d (u k : ℂ) false :=
      prod_congr rfl fun k hk => by
        rw [hagree k (mem_of_mem_erase hk) (ne_of_mem_erase hk)]
    have hfac_y : fNum H X d u Y' D ω y =
        ((∏ k ∈ Y'.erase i, ellC d (y k) false / ellC d (u k : ℂ) false) /
            ellC d (u i : ℂ) false * SCGen.Zf H (actLab X d u Y' y) (J.erase i)) *
          ((1 + y i / ((d : ℂ) - 1)) + (lamc d : ℂ) * (1 - y i) * W) :=
      onesite_factor_eq H X d u Y' D ω hY_cond y hy0 hi (hY'J i hi) (hZF_y hy)
    have hfac_y' : fNum H X d u Y' D ω y' =
        ((∏ k ∈ Y'.erase i, ellC d (y' k) false / ellC d (u k : ℂ) false) /
            ellC d (u i : ℂ) false * SCGen.Zf H (actLab X d u Y' y') (J.erase i)) *
          ((1 + y' i / ((d : ℂ) - 1)) + (lamc d : ℂ) * (1 - y' i) * W') :=
      onesite_factor_eq H X d u Y' D ω hY_cond y' hy'0 hi (hY'J i hi) (hZF_y hy')
    rw [hprod_erase_eq, hZf_erase_eq, hW_eq] at hfac_y'
    set K : ℂ := ((∏ k ∈ Y'.erase i, ellC d (y k) false / ellC d (u k : ℂ) false) /
        ellC d (u i : ℂ) false * SCGen.Zf H (actLab X d u Y' y) (J.erase i)) /
      fNum H X d u Y' D ω (cl u)
    set gy : ℂ := (1 + y i / ((d : ℂ) - 1)) + (lamc d : ℂ) * (1 - y i) * W
    set gy' : ℂ := (1 + y' i / ((d : ℂ) - 1)) + (lamc d : ℂ) * (1 - y' i) * W
    have hFw_y : Fw H X d u Y' D ω y = K * gy := by
      unfold Fw; rw [hfac_y]; dsimp only [K, gy]; ring
    have hFw_y' : Fw H X d u Y' D ω y' = K * gy' := by
      unfold Fw; rw [hfac_y']; dsimp only [K, gy']; ring
    have hgy_ge : (1 / 2 : ℝ) ≤ ‖gy‖ :=
      (onesite_g_bounds hd hτ_pos.le hτ1 hτ2 hε2 (hy i hi) hW₀_bounds hWW₀).1
    have hgy'_le : ‖gy'‖ ≤ 5 / 2 + lamc d :=
      (onesite_g_bounds hd hτ_pos.le hτ1 hτ2 hε2 (hy' i hi) hW₀_bounds hWW₀).2
    rw [hFw_y, hFw_y', norm_mul, norm_mul]
    have hK_nn : 0 ≤ ‖K‖ := norm_nonneg K
    calc ‖K‖ * ‖gy'‖ ≤ ‖K‖ * (5 / 2 + lamc d) := mul_le_mul_of_nonneg_left hgy'_le hK_nn
      _ = C₁ * (‖K‖ * (1 / 2 : ℝ)) := by dsimp only [C₁]; ring
      _ ≤ C₁ * (‖K‖ * ‖gy‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgy_ge hK_nn) hC₁_pos
  refine ⟨hFw_ne, ?_, ?_⟩
  · intro y y' hy hy' i hi hagree
    calc ‖Fw H X d u Y' D ω y'‖ ≤ C₁ * ‖Fw H X d u Y' D ω y‖ :=
          hratio_C₁ y y' hy hy' i hi hagree
      _ ≤ C * ‖Fw H X d u Y' D ω y‖ :=
          mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith) (norm_nonneg _)
  · intro y hy i hi
    have hy1 : InDom τ Y' (Function.update y i 1) := by
      intro k hk
      by_cases hki : k = i
      · subst hki
        rw [Function.update_self]
        exact ⟨1, zero_le_one, le_rfl, by simp [hτ_pos.le]⟩
      · rw [Function.update_of_ne hki]
        exact hy k hk
    have hy0 : InDom τ Y' (Function.update y i 0) := by
      intro k hk
      by_cases hki : k = i
      · subst hki
        rw [Function.update_self]
        exact ⟨0, le_rfl, zero_le_one, by simp [hτ_pos.le]⟩
      · rw [Function.update_of_ne hki]
        exact hy k hk
    have h1 := hratio_C₁ y (Function.update y i 1) hy hy1 i hi
      (fun v _ hvi => Function.update_of_ne hvi _ _)
    have h0 := hratio_C₁ y (Function.update y i 0) hy hy0 i hi
      (fun v _ hvi => Function.update_of_ne hvi _ _)
    have hF_pos : 0 < ‖Fw H X d u Y' D ω y‖ := norm_pos_iff.2 (hFw_ne y hy)
    unfold gradLog dPart
    rw [norm_div, div_le_iff₀ hF_pos]
    have htri := norm_sub_le (Fw H X d u Y' D ω (Function.update y i 1))
      (Fw H X d u Y' D ω (Function.update y i 0))
    dsimp only [C]
    linarith

namespace N

/-- **[ONE-SITE]** `N.onesite` (`SCSparseDefsNodes.lean:159`, `PlanSigs.lean:82`). -/
theorem onesite {d : ℕ} (hd : 2 ≤ d) (H_zf_near : ZFStmt d) : OneSiteStmt d :=
  onesite_proof hd H_zf_near

end N

end SCSparse
end CritFPTAS
